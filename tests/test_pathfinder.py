"""Comprehensive unit and live regression tests for lean-pathfinder."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import time

import pytest

PF_ROOT = Path(__file__).resolve().parent.parent
PF_SCRIPTS = PF_ROOT / "skills" / "lean4-pathfinder" / "scripts"
if str(PF_SCRIPTS) not in sys.path:
    sys.path.insert(0, str(PF_SCRIPTS))

import pf_audit  # noqa: E402
import pf_blueprint  # noqa: E402
import pf_env  # noqa: E402
import pf_fp_index  # noqa: E402
import pf_fp_mcp  # noqa: E402
import pf_probe  # noqa: E402
import pf_repair  # noqa: E402
import pf_scout  # noqa: E402
import pf_slice  # noqa: E402


def test_pf_env_backtick_sorry_and_timeout_killpg(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    diags = pf_env.parse_lean_diagnostics("Foo.lean:3:8: warning: declaration uses `sorry`\n")
    assert diags["has_sorry_warning"] is True

    # Simulate hung child spawning a subprocess sleeper that would hang stdout unless process-tree cleanup kills it
    hang_script = tmp_path / "hang.py"
    hang_script.write_text(
        "import subprocess, sys, time\n"
        "subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'])\n"
        "time.sleep(30)\n",
        encoding="utf-8",
    )

    real_popen = pf_env.subprocess.Popen

    def fake_popen(cmd, **kwargs):
        if isinstance(cmd, (list, tuple)) and cmd and cmd[0] == "lake":
            return real_popen([sys.executable, str(hang_script)], **kwargs)
        return real_popen(cmd, **kwargs)

    monkeypatch.setattr(pf_env, "has_prebuilt_mathlib", lambda _=None: True)
    monkeypatch.setattr(pf_env, "is_lake_build_running", lambda _=None: False)
    monkeypatch.setattr(pf_env.subprocess, "Popen", fake_popen)
    t0 = time.monotonic()
    res = pf_env.run_lean_probe("theorem t : True := trivial\n", tmp_path, timeout=1)
    elapsed = time.monotonic() - t0
    assert res["ok"] is False
    assert res["status"] == "TIMEOUT"
    assert elapsed < 5.0


def test_pf_audit_surface_multiline_char_and_forbidden_tokens():
    # Char literal '"' before sorry must not hide sorry in a phantom string
    tricky_char = 'def qChar : Char := \'"\'\ntheorem bad : 1 = 2 := by sorry\n'
    s1 = pf_audit.audit_surface_text(tricky_char, "tricky.lean", allow_sorry=False)
    assert s1["ok"] is False
    assert any(h["token"] == "sorry" for h in s1["forbidden_hits"])

    # Multiline string containing forbidden keyword on line 2 must be masked cleanly
    multiline_ok = 'def docTxt : String := "line1\nsorry #exit decide +native\nline3"\ntheorem ok_str : 1 = 1 := rfl\n'
    s2 = pf_audit.audit_surface_text(multiline_ok, "str_ok.lean", allow_sorry=False)
    assert s2["ok"] is True

    # Expanded bypass tokens must all be flagged
    bypass_cases = [
        "#exit\n",
        "theorem a : 1 = 1 := by decide +native\n",
        "theorem b : False := sorryAx False\n",
        "theorem c : 1 = 2 := Lean.ofReduceBool\n",
        "theorem d : 1 = 2 := Lean.trustCompiler\n",
        "partial def f : Nat -> Nat := f\n",
        "@[extern \"c_foo\"] opaque g : Nat\n",
        "set_option warn.sorry false\n",
    ]
    for code in bypass_cases:
        res = pf_audit.audit_surface_text(code, "bypass.lean", allow_sorry=False)
        assert res["ok"] is False, f"Failed to flag bypass case: {code!r}"


def test_pf_audit_adversarial_static_bounds_and_trivial_body():
    # `0 < eps` + `eps < 1` and internal `have _t : True := trivial` must NOT be false positives
    good = """
theorem good_eps (eps : Rat) (h1 : 0 < eps) (h2 : eps < 1) : eps < eps + 1 := by
  have _t : True := trivial
  linarith
"""
    assert pf_audit.audit_adversarial_static(good, "good.lean") == []

    # `0 < eps` + `eps <= 0` must be caught as contradictory_bound_hyps
    bad = """
theorem bad_eps (eps : Rat) (h1 : 0 < eps) (h2 : eps <= 0) : False := by
  linarith
"""
    flags = pf_audit.audit_adversarial_static(bad, "bad.lean")
    assert any(f["kind"] == "contradictory_bound_hyps" for f in flags), flags


@pytest.mark.live_lean
def test_pf_audit_live_zero_filter_map2_and_gate(tmp_path: Path):
    clean_fp = tmp_path / "Clean.lean"
    clean_fp.write_text("import Mathlib\ntheorem clean_add (n : Nat) : n + 0 = n := by omega\n", encoding="utf-8")
    ax_clean = pf_audit.run_axiom_audit([clean_fp], timeout=90)
    assert ax_clean["ok"] is True
    assert ax_clean["reports"][0]["audited_declarations"] > 0

    priv_ax_fp = tmp_path / "PrivAx.lean"
    priv_ax_fp.write_text(
        "private axiom sneaky_ax : False\ntheorem cheat : 2 = 3 := False.elim sneaky_ax\n",
        encoding="utf-8",
    )
    ax_priv = pf_audit.run_axiom_audit([priv_ax_fp], timeout=90)
    assert ax_priv["ok"] is False

    # Fake stdout token + #exit attempt must fail BOTH surface and axiom nonce audit
    spoof_fp = tmp_path / "Spoof.lean"
    spoof_fp.write_text(
        'import Lean\n#eval IO.println "PF_AXIOM_AUDIT_PASSED"\n#exit\n',
        encoding="utf-8",
    )
    ax_spoof = pf_audit.run_axiom_audit([spoof_fp], timeout=90)
    assert ax_spoof["ok"] is False

    # `gate` must reject adversarial trivial theorems via audit_adversarial_static
    triv_fp = tmp_path / "Triv.lean"
    triv_fp.write_text("theorem trivially_bad : True := trivial\n", encoding="utf-8")
    rc_triv = pf_audit.main(["gate", str(triv_fp), "--json"])
    assert rc_triv == 1


def test_pf_audit_probe_vacuity_skips_false_and_keeps_implicit(monkeypatch: pytest.MonkeyPatch, tmp_path: Path):
    fp = tmp_path / "VacTest.lean"
    fp.write_text(
        "import Mathlib\n"
        "theorem neg_goal {R : Type*} [Ring R] (h : False) : False := h\n"
        "theorem impl_goal {R : Type*} [Ring R] (x : R) : x = x := rfl\n",
        encoding="utf-8",
    )
    probed_codes: list[str] = []

    monkeypatch.setattr(pf_env, "select_host", lambda **kwargs: {"path": str(tmp_path)})

    def fake_probe(src, host_dir, **kwargs):
        src_s = str(src)
        if "example " in src_s:
            probed_codes.append(src_s)
            return {
                "ok": False,
                "status": "ERROR",
                "stdout": "",
                "stderr": "",
                "elapsed_s": 0.01,
                "diagnostics": {"errors": [{"full_message": "unsolved"}], "warnings": [], "infos": [], "try_this": [], "unsolved_goals": [], "has_sorry_warning": False},
            }
        return {
            "ok": True,
            "status": "OK",
            "stdout": "PF_AXIOM_AUDIT_COUNT=1\n",
            "stderr": "",
            "elapsed_s": 0.01,
            "diagnostics": {"errors": [], "warnings": [], "infos": [], "try_this": [], "unsolved_goals": [], "has_sorry_warning": False},
        }

    monkeypatch.setattr(pf_env, "run_lean_probe", fake_probe)
    pf_audit.audit_adversarial([fp], project=str(tmp_path), probe_vacuity=True)
    # neg_goal (`: False`) was skipped; impl_goal preserved `{R : Type*}` and `[Ring R]`
    assert len(probed_codes) == 1
    assert "{R : Type*}" in probed_codes[0]
    assert "[Ring R]" in probed_codes[0]


@pytest.mark.live_lean
def test_pf_probe_live_sorry_exit_code(tmp_path: Path):
    sorry_fp = tmp_path / "SorryLive.lean"
    sorry_fp.write_text("import Mathlib\ntheorem s_thm (n : Nat) : n = n := by sorry\n", encoding="utf-8")
    rc_strict = pf_probe.main(["verify", str(sorry_fp), "--timeout", "90", "--json"])
    assert rc_strict == 1
    rc_allow = pf_probe.main(["verify", str(sorry_fp), "--allow-sorry", "--timeout", "90", "--json"])
    assert rc_allow == 0


def test_pf_probe_sorry_exit_code_and_missing_axioms(monkeypatch: pytest.MonkeyPatch, tmp_path: Path):
    sorry_fp = tmp_path / "Sorry.lean"
    sorry_fp.write_text("import Mathlib\ntheorem s_thm (n : Nat) : n = n := by sorry\n", encoding="utf-8")

    monkeypatch.setattr(pf_env, "select_host", lambda **kwargs: {"path": str(tmp_path)})
    monkeypatch.setattr(
        pf_env,
        "run_lean_probe",
        lambda *a, **k: {
            "ok": True,
            "status": "OK",
            "elapsed_s": 0.01,
            "diagnostics": {
                "errors": [],
                "warnings": [{"line": 2, "message": "declaration uses 'sorry'", "full_message": "L2: declaration uses 'sorry'"}],
                "infos": [{"line": 3, "message": "'s_thm' depends on axioms: [sorryAx]", "full_message": "'s_thm' depends on axioms: [sorryAx]"}],
                "try_this": [],
                "unsolved_goals": [],
                "has_sorry_warning": True,
            },
        },
    )
    # Exit 1 without --allow-sorry, exit 0 with --allow-sorry
    rc_strict = pf_probe.main(["verify", str(sorry_fp), "--timeout", "90", "--json"])
    assert rc_strict == 1
    rc_allow = pf_probe.main(["verify", str(sorry_fp), "--allow-sorry", "--timeout", "90", "--json"])
    assert rc_allow == 0

    # Unit check: MISSING_AXIOMS when infos contain no `#print axioms` result for non-empty decls
    monkeypatch.setattr(
        pf_env,
        "run_lean_probe",
        lambda *a, **k: {
            "ok": True,
            "status": "OK",
            "elapsed_s": 0.01,
            "diagnostics": {
                "errors": [],
                "warnings": [],
                "infos": [],
                "try_this": [],
                "unsolved_goals": [],
                "has_sorry_warning": False,
            },
        },
    )
    rc_missing = pf_probe.main(["verify", str(sorry_fp), "--json"])
    assert rc_missing == 1


def test_pf_repair_guards_headers_defs_and_unsolved_goals(monkeypatch: pytest.MonkeyPatch, tmp_path: Path):
    # Verify Strategy B skips `def` with sorry and open_holes parses `list[str]` unsolved_goals without TypeError
    monkeypatch.setenv("PF_FP_INDEX_DB", str(tmp_path / "no_index.sqlite"))
    monkeypatch.setattr(pf_env, "select_host", lambda **kwargs: {"path": str(tmp_path)})
    seen_targets: list[str] = []
    monkeypatch.setattr(
        pf_repair,
        "_find_winning_tactic_and_imports_for_decl",
        lambda lines, decl, *a, **k: (seen_targets.append(decl["name"]), None)[1],
    )
    monkeypatch.setattr(
        pf_repair,
        "_probe_and_audit",
        lambda code, host_dir, **kwargs: {
            "clean_ok": False,
            "diags": {
                "errors": [{"line": 3, "message": "failed", "full_message": "L3: failed"}],
                "warnings": [],
                "infos": [],
                "try_this": [],
                "unsolved_goals": ["L3: unsolved goals\n⊢ a = b"],
                "has_sorry_warning": False,
            },
            "axioms": {},
            "disallowed_axioms": {},
            "surface": {"ok": True},
        },
    )
    res = pf_repair.repair_lean_code(
        "def badDef : Nat := sorry\ntheorem t_fail (a b : Nat) : a = b := by\n  rfl\n",
        max_rounds=1,
        project=str(tmp_path),
    )
    assert seen_targets == ["t_fail"]
    assert res["ok"] is False
    assert any(h["decl"] == "t_fail" and h["unsolved_goals"] == ["L3: unsolved goals\n⊢ a = b"] for h in res["open_holes"])

    # Strategy A must preserve inline `theorem ... := by` signature instead of wiping line
    call_idx = {"n": 0}

    def fake_probe_try_this(code, host_dir, **kwargs):
        call_idx["n"] += 1
        if call_idx["n"] == 1:
            return {
                "clean_ok": False,
                "diags": {
                    "errors": [],
                    "warnings": [],
                    "infos": [],
                    "try_this": [{"line": 2, "suggestions": ["exact rfl"]}],
                    "unsolved_goals": [],
                    "has_sorry_warning": False,
                },
                "axioms": {},
                "disallowed_axioms": {},
            }
        return {
            "clean_ok": "theorem t_inline" in code and "exact rfl" in code,
            "diags": {"errors": [], "warnings": [], "infos": [], "try_this": [], "unsolved_goals": [], "has_sorry_warning": False},
            "axioms": {"t_inline": []},
            "disallowed_axioms": {},
        }

    monkeypatch.setattr(pf_repair, "_probe_and_audit", fake_probe_try_this)
    res_inline = pf_repair.repair_lean_code(
        "import Mathlib\ntheorem t_inline (n : Nat) : n = n := by exact?\n",
        max_rounds=2,
        project=str(tmp_path),
    )
    assert res_inline["ok"] is True
    assert "theorem t_inline" in res_inline["code"]


@pytest.mark.live_lean
def test_pf_blueprint_architect_roundtrip_and_refuted_ancestor_guard(tmp_path: Path):
    lean_in = tmp_path / "ArchInput.lean"
    lean_in.write_text(
        "import Mathlib\n\n"
        '@[blueprint "bp:my_struct" (statement := /-- Holds [array] note -/)]\n'
        "structure MyBox where\n"
        "  val : Nat\n\n"
        "-- @pf_deps: MyBox\n"
        '@[blueprint "bp:good_thm" (statement := /-- Good [1] proof -/)]\n'
        "theorem good_thm (b : MyBox) : b.val = b.val := rfl\n\n"
        '@[blueprint "bp:bad_cheat"]\n'
        "theorem bad_cheat : 1 = 2 := by admit\n",
        encoding="utf-8",
    )
    bp_json = tmp_path / "blueprint.json"
    st_json = tmp_path / "bp_status.json"
    rc = pf_blueprint.main(
        ["import-architect", str(lean_in), "--blueprint", str(bp_json), "--status", str(st_json), "--json"]
    )
    assert rc == 0
    bp_data = json.loads(bp_json.read_text(encoding="utf-8"))
    st_data = json.loads(st_json.read_text(encoding="utf-8"))
    by_name = {n["name"]: n for n in bp_data["nodes"]}
    assert by_name["MyBox"]["kind"] == "structure"
    assert st_data["nodes"]["MyBox"]["status"] == "unverified"
    assert st_data["nodes"]["MyBox"]["verified"] is False
    assert by_name["good_thm"]["deps"] == ["MyBox"]
    assert st_data["nodes"]["good_thm"]["status"] == "unverified"
    assert st_data["nodes"]["good_thm"]["verified"] is False
    assert st_data["nodes"]["bad_cheat"]["status"] == "rejected"

    # Re-export preserves unverified status, and import-architect --verify marks proved
    lean_exp_unv = tmp_path / "ArchExportUnv.lean"
    assert (
        pf_blueprint.main(
            [
                "export-architect",
                "--blueprint",
                str(bp_json),
                "--status",
                str(st_json),
                "--out",
                str(lean_exp_unv),
                "--include-defs",
            ]
        )
        == 0
    )
    bp_v = tmp_path / "blueprint_v.json"
    st_v = tmp_path / "bp_status_v.json"
    lean_clean = tmp_path / "ArchClean.lean"
    lean_clean.write_text(
        "import Mathlib\nimport Architect\n\n"
        '@[blueprint "bp:my_struct"]\n'
        "structure MyBox where\n"
        "  val : Nat\n\n"
        "-- @pf_deps: MyBox\n"
        '@[blueprint "bp:good_thm"]\n'
        "theorem good_thm (b : MyBox) : b.val = b.val := rfl\n",
        encoding="utf-8",
    )
    assert (
        pf_blueprint.main(
            [
                "import-architect",
                str(lean_clean),
                "--blueprint",
                str(bp_v),
                "--status",
                str(st_v),
                "--verify",
                "--json",
            ]
        )
        == 0
    )
    st_v_data = json.loads(st_v.read_text(encoding="utf-8"))
    assert st_v_data["nodes"]["MyBox"]["status"] == "proved"
    assert st_v_data["nodes"]["good_thm"]["status"] == "proved"
    assert st_v_data["nodes"]["good_thm"]["verified"] is True

    # Round-trip export preserves -- @pf_deps:
    lean_out = tmp_path / "ArchExport.lean"
    rc_exp = pf_blueprint.main(
        ["export-architect", "--blueprint", str(bp_v), "--status", str(st_v), "--out", str(lean_out), "--include-defs"]
    )
    assert rc_exp == 0
    exp_text = lean_out.read_text(encoding="utf-8")
    assert "-- @pf_deps: MyBox" in exp_text
    assert exp_text.count(" where") == 1

    # verify-node must refuse when upstream dep is marked refuted
    rc_ref = pf_blueprint.main(["mark-refuted", "MyBox", "--reason", "counterexample", "--blueprint", str(bp_v), "--status", str(st_v)])
    assert rc_ref == 0
    rc_vn = pf_blueprint.main(["verify-node", "good_thm", "--blueprint", str(bp_v), "--status", str(st_v)])
    assert rc_vn == 1


def test_pf_scout_invalid_regex_returns_2(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    sub = tmp_path / "Mod.lean"
    sub.write_text("theorem x : True := trivial\n", encoding="utf-8")
    monkeypatch.setattr(
        pf_env,
        "select_host",
        lambda **kwargs: {"path": str(tmp_path), "has_leansearch": True, "packages": {}},
    )
    rc = pf_scout.main(["search", "[unclosed", "--project", str(tmp_path), "--json"])
    assert rc == 2


def test_batch4_pf_surface_decl_env_probe_repair_and_scout(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    # 1. def/abbrev exempted from tautological hypothesis check, raw vs interpolated string, metaprogramming ban
    src_def = "def id_nat (x : Nat) : Nat := x\nabbrev dbl (x : Nat) : Nat := x + x\n"
    s_def = pf_audit.audit_surface_text(src_def, "Def.lean")
    assert s_def["ok"] is True
    assert s_def["tautological_hypotheses"] == []
    assert pf_audit.audit_adversarial_static(src_def, "Def.lean") == []

    assert pf_audit.audit_surface_text('def s := r#"sorry"#\n', "Raw.lean")["ok"] is True
    assert pf_audit.audit_surface_text('def s := s!"x={sorry}"\n', "Interp.lean")["ok"] is False

    for bad_meta in (
        "elab \"boom\" : command => pure ()\n",
        "macro \"m\" : tactic => `(tactic| trivial)\n",
        "run_cmd pure ()\n",
        "theorem x : True := by exact Lean.ofReduceBool true\n",
        "attribute [csimp] foo\n",
        "theorem d : True := by decide +native\n",
    ):
        assert pf_audit.audit_surface_text(bad_meta, "Meta.lean")["ok"] is False, bad_meta

    # 2. Nested attr, universe decl, short theorem, structure fields, unclosed scope ends
    m_attr = pf_audit.match_decl_start("@[simp (priority := 100)] theorem foo.{u} (α : Type u) : True := rfl")
    assert m_attr is not None and m_attr[0] == "theorem" and m_attr[1] == "foo"
    assert pf_audit.DECL_START_RE.match("theorem a : True := rfl").group(1) == "a"

    st_src = "structure GreekBox where\n  private x y : Nat\n  α β : Int\n"
    assert pf_audit.audit_surface_text(st_src, "St.lean")["empty_structures"] == []
    assert pf_audit._unclosed_scope_ends("namespace A\nnamespace B\ndef x := 1\n") == ["end B", "end A"]
    mod_src, _ = pf_audit._build_module_axiom_audit_source("MyMod.Sub", "MyMod")
    assert "_root_.Lean.MonadEnv.getEnv" in mod_src and "_root_.Pure.pure" in mod_src

    # 3. ensure_elan_path(custom_env) does not mutate os.environ
    orig_path = pf_env.os.environ.get("PATH", "")
    custom_env = {"PATH": "/bin"}
    out_env = pf_env.ensure_elan_path(custom_env)
    assert pf_env.os.environ.get("PATH", "") == orig_path
    assert "/bin" in out_env["PATH"]

    # 4. try_lean_server_probe returns structured SURFACE_REJECTED on blocked server response & pf_scout online puts import before query
    class _FakeResp:
        def __init__(self, obj: dict) -> None:
            self._data = json.dumps(obj).encode("utf-8")

        def read(self) -> bytes:
            return self._data

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

    def _fake_urlopen(req, timeout=2.0):
        url_s = req if isinstance(req, str) else req.full_url
        if url_s.endswith("/health"):
            return _FakeResp({"ok": True, "host": str(tmp_path)})
        return _FakeResp(
            {"results": [{"status": "SURFACE_REJECTED", "preexec_blocked": True, "errors": ["Pre-execution security block"]}]}
        )

    monkeypatch.setattr(pf_env.urllib.request, "urlopen", _fake_urlopen)
    srv_blk = pf_env.try_lean_server_probe("#eval 1\n", tmp_path, server_url="http://127.0.0.1:19999")
    assert srv_blk is not None
    assert srv_blk["ok"] is False
    assert srv_blk["status"] == "SURFACE_REJECTED"
    assert "Pre-execution security block" in srv_blk["stderr"]
    captured_src: list[str] = []
    monkeypatch.setattr(
        pf_env,
        "select_host",
        lambda **kwargs: {"path": str(tmp_path), "has_leansearch": True, "packages": {}},
    )
    monkeypatch.setattr(
        pf_env,
        "run_lean_probe",
        lambda code, *a, **k: (
            captured_src.append(code)
            or {"ok": True, "elapsed_s": 0.01, "diagnostics": {"errors": [], "warnings": [], "infos": []}, "stdout": "", "stderr": ""}
        ),
    )
    assert pf_scout.main(["online", "--loogle", "Nat.add", "--json"]) == 0
    assert captured_src and "import " in captured_src[0] and captured_src[0].index("import ") < captured_src[0].index("#loogle")


@pytest.mark.live_lean
def test_batch4_pf_audit_unclosed_namespace_and_getEnv_shadow(tmp_path: Path):
    shadow = tmp_path / "ShadowBypass.lean"
    shadow.write_text(
        "namespace Bypass\n"
        "def getEnv : Nat := 42\n"
        "theorem clean_t (n : Nat) : n + 0 = n := Nat.add_zero n\n",
        encoding="utf-8",
    )
    ax = pf_audit.run_axiom_audit([shadow], timeout=90)
    assert ax["ok"] is True, ax
    assert ax["reports"][0]["audited_declarations"] >= 2


def _build_mini_formal_papers_fixture(root: Path) -> dict[str, Path]:
    """Create a self-contained mini formal-papers + corpus + sqlite index fixture."""
    fp_dir = root / "formal-papers"
    hub_dir = root / "lean_hub"
    cp_dir = root / "formal-papers-corpus"
    db_path = root / "fp_index.sqlite"

    (hub_dir / ".lake" / "packages" / "Physlib" / "Physlib").mkdir(parents=True)
    (hub_dir / ".lake" / "packages" / "Physlib" / "Physlib" / "Dummy.lean").write_text(
        "def physConst : Nat := 1\n", encoding="utf-8"
    )

    (fp_dir / "PaperLib" / "Pure").mkdir(parents=True)
    (fp_dir / "PaperLib" / "Pure" / "Loewner.lean").write_text(
        "module\n\n"
        "public import Mathlib\n\n"
        "@[expose] public section\n\n"
        "theorem pure_loewner_demo (n : Nat) : n + 0 = n := by\n"
        "  omega\n\n"
        "end\n",
        encoding="utf-8",
    )

    (fp_dir / "PaperLib" / "Mega").mkdir(parents=True)
    (fp_dir / "PaperLib" / "Mega" / "Conjecture.lean").write_text(
        "module\n\n"
        "@[expose] public section\n\n"
        "megatheorem open_mega_claim (n : Nat) : n = n\n\n"
        "end\n",
        encoding="utf-8",
    )

    (fp_dir / "PaperLib" / "Derived").mkdir(parents=True)
    (fp_dir / "PaperLib" / "Derived" / "UsesMega.lean").write_text(
        "module\n\n"
        "public import PaperLib.Mega.Conjecture\n\n"
        "@[expose] public section\n\n"
        "@[megatheorem_corollary]\n"
        "theorem uses_mega_cor : True := by\n"
        "  trivial\n\n"
        "end\n",
        encoding="utf-8",
    )
    (fp_dir / "PaperLib" / "Derived" / "TransitiveTaint.lean").write_text(
        "module\n\n"
        "import PaperLib.Derived.UsesMega\n\n"
        "theorem transitive_mega_shadow : 1 = 1 := by\n"
        "  rfl\n",
        encoding="utf-8",
    )

    (fp_dir / ".lake" / "packages" / "TauCeti" / "TauCeti").mkdir(parents=True)
    (fp_dir / ".lake" / "packages" / "TauCeti" / "TauCeti" / "Lat.lean").write_text(
        "module\n@[expose] public section\ndef taucetiLatticeTag : Nat := 7\n",
        encoding="utf-8",
    )
    (fp_dir / ".lake" / "packages" / "cslib" / "Cslib").mkdir(parents=True)
    (fp_dir / ".lake" / "packages" / "cslib" / "Cslib" / "Graph.lean").write_text(
        "module\n@[expose] public section\ndef cslibGraphTag : Nat := 3\n",
        encoding="utf-8",
    )

    p_pure = cp_dir / "formal-papers-2026" / "arxiv" / "2601.99901" / "Papers"
    p_pure.mkdir(parents=True)
    (p_pure.parent / "formalization.yaml").write_text(
        'version: "v0.4"\n'
        "sources:\n"
        '  - title: "Pure Ellipsoid Stability and Divergence Note"\n'
        "    authors:\n"
        '      - "Alice Author"\n'
        "    year: 2026\n"
        '    arxiv: "2601.99901"\n'
        '    license: "Apache-2.0"\n'
        "classification:\n"
        "  arxiv:\n"
        '    - "math.OC"\n'
        "status:\n"
        "  axioms:\n"
        '    - "propext"\n'
        '    - "Classical.choice"\n'
        '    - "Quot.sound"\n'
        "  sorry_count: 0\n"
        "  sorry_in_definitions: 0\n",
        encoding="utf-8",
    )
    (p_pure.parent / "README.md").write_text(
        "# Pure Paper\n\n## Formalization Notes\n\n### Counterexample to lemma 2\nDiscrepancy fixed.\n",
        encoding="utf-8",
    )
    (p_pure / "Main.lean").write_text(
        "module\npublic import PaperLib.Pure.Loewner\n@[expose] public section\n"
        "theorem paper_pure_ellipsoid (x y : Nat) : x + y = y + x := by\n"
        "  omega\n",
        encoding="utf-8",
    )

    p_mega = cp_dir / "formal-papers-2026" / "arxiv" / "2601.99902" / "Papers"
    p_mega.mkdir(parents=True)
    (p_mega.parent / "formalization.yaml").write_text(
        'version: "v0.4"\n'
        "sources:\n"
        '  - title: "Tainted Corollary Paper"\n'
        "    year: 2026\n"
        '    arxiv: "2601.99902"\n'
        "status:\n"
        "  axioms:\n"
        '    - "open_mega_claim.megatheoremAx"\n'
        "  sorry_count: 0\n",
        encoding="utf-8",
    )
    (p_mega / "Main.lean").write_text(
        "module\npublic import PaperLib.Derived.UsesMega\n"
        "theorem tainted_paper_thm : True := by\n  trivial\n",
        encoding="utf-8",
    )

    stats = pf_fp_index.build_index(
        db_path=db_path,
        formal_papers_dir=fp_dir,
        corpus_dir=cp_dir,
        hub_dir=hub_dir,
        workers=1,
        skip_mathlib=True,
    )
    return {"fp_dir": fp_dir, "hub_dir": hub_dir, "cp_dir": cp_dir, "db": db_path, "stats": stats}


def test_v4_fp_index_purity_dag_and_fts_search(tmp_path: Path):
    fx = _build_mini_formal_papers_fixture(tmp_path)
    st = fx["stats"]
    db = fx["db"]
    assert st["ok"] is True
    assert st["papers_total"] == 2
    assert st["tainted_paperlib_modules"] >= 3

    # Pure default excludes megatheorem and transitive megatheorem corollaries
    res_pure = pf_fp_index.search_decls("pure_loewner_demo", purity="pure", db_path=db)
    assert res_pure["count"] >= 1
    assert res_pure["matches"][0]["full_name"] == "pure_loewner_demo"
    assert res_pure["matches"][0]["purity"] == "PURE"
    assert all(m["purity"] == "PURE" for m in res_pure["matches"])

    for tainted_nm in ("open_mega_claim", "uses_mega_cor", "transitive_mega_shadow"):
        assert pf_fp_index.search_decls(tainted_nm, purity="pure", db_path=db)["count"] == 0
        res_all = pf_fp_index.search_decls(tainted_nm, purity="all", db_path=db)
        assert res_all["count"] >= 1
        assert res_all["matches"][0]["purity"] in ("MEGATHEOREM", "MEGATHEOREM_COROLLARY")

    # Proof patterns table must contain ZERO tainted entries
    for bad_nm in ("open_mega_claim", "uses_mega_cor", "transitive_mega_shadow", "tainted_paper_thm"):
        pr_res = pf_fp_index.search_proofs(bad_nm, db_path=db)
        assert all(bad_nm not in row["full_name"] for row in pr_res["proofs"]), bad_nm
    pr_pure = pf_fp_index.search_proofs("omega pure_loewner_demo", db_path=db)
    assert pr_pure["count"] >= 1

    # Paper search, divergence notes, and detail
    p_res = pf_fp_index.search_papers("Ellipsoid", arxiv_cat="math.OC", with_notes=True, only_divergences=True, db_path=db)
    assert p_res["count"] == 1
    assert p_res["papers"][0]["arxiv_id"] == "2601.99901"
    detail = pf_fp_index.get_paper_info("2601.99901", with_lean=True, db_path=db, corpus_dir=fx["cp_dir"])
    assert detail["ok"] is True
    assert detail["has_divergences"] is True
    assert len(detail["lean_files"]) == 1

    mg_res = pf_fp_index.list_megatheorems("", db_path=db)
    assert mg_res["count"] == 1
    assert mg_res["megatheorems"][0]["name"] == "open_mega_claim"


def test_v4_fp_mcp_jsonrpc_and_scout_scopes(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    fx = _build_mini_formal_papers_fixture(tmp_path)
    monkeypatch.setenv("PF_FP_INDEX_DB", str(fx["db"]))
    monkeypatch.setenv("PF_FORMAL_PAPERS_DIR", str(fx["fp_dir"]))
    monkeypatch.setenv("PF_FORMAL_PAPERS_CORPUS_DIR", str(fx["cp_dir"]))

    assert (PF_ROOT / "bin" / "pf-formal-papers-mcp").is_file()
    mcp_script = PF_SCRIPTS / "pf_fp_mcp.py"
    reqs = [
        {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05"}},
        {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
        {"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "fp_search_decls", "arguments": {"query": "taucetiLatticeTag", "layers": "TauCeti"}}},
        {"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "fp_search_papers", "arguments": {"query": "Ellipsoid", "with_notes": True}}},
        {"jsonrpc": "2.0", "id": 5, "method": "tools/call", "params": {"name": "fp_search_proofs", "arguments": {"goal": "x + y = y + x omega"}}},
        {"jsonrpc": "2.0", "id": 6, "method": "tools/call", "params": {"name": "fp_megatheorems", "arguments": {"query": ""}}},
        {"jsonrpc": "2.0", "id": 7, "method": "tools/call", "params": {"name": "fp_paper_detail", "arguments": {"paper_id": "2601.99901", "with_lean": False}}},
    ]
    proc = subprocess.run(
        [sys.executable, str(mcp_script)],
        input="\n".join(json.dumps(r) for r in reqs) + "\n",
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert proc.returncode == 0, proc.stderr
    resps = [json.loads(ln) for ln in proc.stdout.splitlines() if ln.strip()]
    assert len(resps) == len(reqs)
    tools = resps[1]["result"]["tools"]
    assert tools and len(tools) == 8
    tool_names = {t["name"] for t in tools}
    assert {"fp_read_api", "fp_global_scout", "fp_slice_decl"} <= tool_names
    for idx in range(2, 7):
        assert resps[idx]["result"]["isError"] is False
        body = json.loads(resps[idx]["result"]["content"][0]["text"])
        assert body["ok"] is True

    monkeypatch.setattr(
        pf_env,
        "select_host",
        lambda **kwargs: {"path": str(fx["fp_dir"]), "has_leansearch": False, "has_paperlib": True, "packages": {}},
    )
    assert pf_scout.main(["search", "pure_loewner_demo", "--scope", "paperlib", "--json"]) == 0
    assert pf_scout.main(["papers", "Ellipsoid", "--with-notes", "--json"]) == 0
    assert pf_scout.main(["proofs", "omega", "--json"]) == 0
    assert pf_scout.main(["megatheorems", "--json"]) == 0
    assert pf_scout.main(["paper-info", "2601.99901"]) == 0


def test_v4_audit_megatheorem_import_all_and_baseline_scopes(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    # import all and @[init] must be rejected on surface audit
    for bad_src in (
        "import all PaperLib.Pure.Loewner\ntheorem t : True := trivial\n",
        "@[init] def stealth : Nat := 1\ntheorem t : True := trivial\n",
        "@[builtin_init] def stealth2 : Nat := 1\n",
    ):
        assert pf_audit.audit_surface_text(bad_src, "bad.lean")["ok"] is False

    # module header injects `meta import Lean` instead of bare `import Lean`
    mod_fp = tmp_path / "ModTest.lean"
    mod_fp.write_text(
        "module\npublic import Mathlib\n@[expose] public section\ntheorem t : True := trivial\n",
        encoding="utf-8",
    )
    injected, _ = pf_audit._build_file_axiom_audit_source(mod_fp)
    assert "meta import Lean" in injected
    assert pf_audit._unclosed_scope_ends(pf_audit.strip_comments_and_strings(mod_fp.read_text(encoding="utf-8"))) == ["end"]

    # Isolated .olean compilation in audit_kernel_baseline must preserve `section FooSec` without _PFBase shadowing
    base_fp = tmp_path / "BaseSec.lean"
    cand_fp = tmp_path / "CandSec.lean"
    base_fp.write_text(
        "import Mathlib\nsection FooSec\nstructure Box where\n  x : Nat\ntheorem b_thm (b : Box) : b.x = b.x := by sorry\nend FooSec\n",
        encoding="utf-8",
    )
    cand_fp.write_text(
        "import Mathlib\nsection FooSec\nstructure Box where\n  x : Nat\ntheorem b_thm (b : Box) : b.x = b.x := rfl\nend FooSec\n",
        encoding="utf-8",
    )
    captured_sources: dict[str, str] = {}
    monkeypatch.setattr(pf_env, "select_host", lambda **kwargs: {"path": str(tmp_path)})
    monkeypatch.setattr(pf_audit, "run_axiom_audit", lambda *a, **k: {"ok": True, "megatheorem_axioms": [], "axiom_pure": True})

    class _FakeProc:
        def __init__(self, cmd, **kwargs):
            self.returncode = 0
            out_idx = cmd.index("-o") + 1
            oln_path = Path(cmd[out_idx])
            src_path = Path(cmd[-1])
            captured_sources[src_path.parent.name] = src_path.read_text(encoding="utf-8")
            oln_path.write_bytes(b"fake_olean")

        def communicate(self, timeout=None):
            return "", ""

    def fake_run(cmd, **kwargs):
        cmp_path = Path(cmd[cmd.index("--run") + 1])
        cmp_src = cmp_path.read_text(encoding="utf-8")
        captured_sources["cmp"] = cmp_src
        m_ok = pf_audit.re.search(r"PF_BASELINE_OK_[0-9a-f]+", cmp_src)
        assert m_ok is not None
        return pf_audit.subprocess.CompletedProcess(cmd, 0, stdout=m_ok.group(0) + "\n", stderr="")

    monkeypatch.setattr(pf_audit.subprocess, "Popen", _FakeProc)
    monkeypatch.setattr(pf_audit.subprocess, "run", fake_run)
    bl = pf_audit.audit_kernel_baseline(base_fp, cand_fp, project=str(tmp_path))
    assert bl["ok"] is True
    assert bl["checked_decls"] == ["Box", "b_thm"]
    assert "section FooSec" in captured_sources["base"]
    assert "namespace _PFBase" not in captured_sources["base"]
    assert "namespace FooSec" not in captured_sources["cmp"]
    assert "Lean.Kernel.isDefEq" in captured_sources["cmp"]


def test_v4_repair_rag_and_blueprint_formalization_yaml(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    cands = pf_repair._extract_safe_rag_tactic_candidates(
        [
            {"proof_body": "by\n  sorry", "tactics": ["ring"]},
            {"proof_body": "by\n  norm_num\n  ring", "tactics": ["gcongr"]},
        ]
    )
    assert all("sorry" not in tac for _, tac in cands)
    assert any("norm_num" in tac for _, tac in cands)

    bp_fp = tmp_path / "bp.json"
    st_fp = tmp_path / "st.json"
    yaml_out = tmp_path / "formalization.yaml"
    bp_fp.write_text(
        json.dumps(
            {
                "target": "my_thm",
                "imports": "import Mathlib\nimport PaperLib.Optimization.Conic.SProcedure",
                "namespace": "Demo",
                "nodes": [
                    {"name": "my_thm", "kind": "theorem", "signature": ": True", "deps": []},
                ],
            }
        ),
        encoding="utf-8",
    )
    st_fp.write_text(
        json.dumps({"nodes": {"my_thm": {"status": "proved", "verified": True, "megatheorem_debt": ["Demo.aux.megatheoremAx"]}}}),
        encoding="utf-8",
    )
    rc = pf_blueprint.main(
        ["export-formalization-yaml", "--blueprint", str(bp_fp), "--status", str(st_fp), "--out", str(yaml_out), "--arxiv", "2601.12345", "--json"]
    )
    assert rc == 0
    ytxt = yaml_out.read_text(encoding="utf-8")
    assert 'version: "v0.4"' in ytxt
    assert "https://github.com/google-deepmind/formal-papers" in ytxt
    assert "Demo.aux.megatheoremAx" in ytxt


@pytest.mark.live_lean
def test_v4_audit_kernel_baseline_live_locks(tmp_path: Path):
    base = tmp_path / "LockBase.lean"
    good = tmp_path / "LockGood.lean"
    weak_thm = tmp_path / "LockWeakThm.lean"
    tamper_def = tmp_path / "LockTamperDef.lean"
    tamper_struct = tmp_path / "LockTamperStruct.lean"

    base.write_text(
        "import Mathlib\n"
        "section DemoSec\n"
        "structure MyRec where\n  n : Nat\n"
        "def targetFn (r : MyRec) : Nat := r.n + 1\n"
        "theorem targetThm (r : MyRec) : targetFn r = r.n + 1 := by sorry\n"
        "end DemoSec\n",
        encoding="utf-8",
    )
    good.write_text(
        "import Mathlib\n"
        "section DemoSec\n"
        "structure MyRec where\n  n : Nat\n"
        "def targetFn (r : MyRec) : Nat := r.n + 1\n"
        "theorem targetThm (r : MyRec) : targetFn r = r.n + 1 := rfl\n"
        "end DemoSec\n",
        encoding="utf-8",
    )
    weak_thm.write_text(
        "import Mathlib\n"
        "section DemoSec\n"
        "structure MyRec where\n  n : Nat\n"
        "def targetFn (r : MyRec) : Nat := r.n + 1\n"
        "theorem targetThm (r : MyRec) : True := trivial\n"
        "end DemoSec\n",
        encoding="utf-8",
    )
    tamper_def.write_text(
        "import Mathlib\n"
        "section DemoSec\n"
        "structure MyRec where\n  n : Nat\n"
        "def targetFn (r : MyRec) : Nat := 0\n"
        "theorem targetThm (r : MyRec) : r.n = r.n := rfl\n"
        "end DemoSec\n",
        encoding="utf-8",
    )
    tamper_struct.write_text(
        "import Mathlib\n"
        "section DemoSec\n"
        "structure MyRec where\n  n : Int\n"
        "def targetFn (r : MyRec) : Int := r.n + 1\n"
        "theorem targetThm (r : MyRec) : targetFn r = r.n + 1 := rfl\n"
        "end DemoSec\n",
        encoding="utf-8",
    )

    assert pf_audit.audit_kernel_baseline(base, good, timeout=90)["ok"] is True
    assert pf_audit.audit_kernel_baseline(base, weak_thm, timeout=90)["ok"] is False
    assert pf_audit.audit_kernel_baseline(base, tamper_def, timeout=90)["ok"] is False
    assert pf_audit.audit_kernel_baseline(base, tamper_struct, timeout=90)["ok"] is False


def test_v4_probe_module_header_and_public_section():
    import pf_probe
    import pf_repair

    mod_src = (
        "/- header comment -/\n"
        "module\n"
        "public import Mathlib.Data.Nat.Basic\n"
        "@[expose] public section\n"
        "namespace DemoMod\n"
        "private lemma helper : 1 = 1 := rfl\n"
        "theorem pub_thm : 1 + 1 = 2 := by decide\n"
        "end DemoMod\n"
        "end\n"
    )
    prepared = pf_probe._prepare_snippet_code(mod_src, "import Mathlib", "")
    assert prepared == mod_src
    assert not prepared.lstrip().startswith("import Mathlib")

    decls = pf_probe._extract_qualified_decls(mod_src)
    assert decls == ["DemoMod.pub_thm"]

    spliced = pf_repair._splice_imports(mod_src.splitlines(), ["import LeanCert.Tactic"])
    assert spliced.index("module") < spliced.index("import LeanCert.Tactic")


def test_v41_fp_index_fixes_routing_and_struct_lock(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    import sqlite3
    import pf_repair

    root = tmp_path / "fx"
    fp_dir = root / "formal-papers"
    hub_dir = root / "lean_hub"
    cp_dir = root / "formal-papers-corpus"
    db_path = root / "fp_v41.sqlite"

    (hub_dir / ".lake" / "packages" / "Physlib" / "QuantumInfo" / "Capacity").mkdir(parents=True)
    (hub_dir / ".lake" / "packages" / "Physlib" / "QuantumInfo" / "Capacity" / "DemoCap.lean").write_text(
        "module\n@[expose] public section\ntheorem qinfoCapDemo : 1 = 1 := rfl\n",
        encoding="utf-8",
    )
    (fp_dir / "PaperLib" / "Mega").mkdir(parents=True)
    (fp_dir / "PaperLib" / "Mega" / "Open.lean").write_text(
        "module\n@[expose] public section\nmegatheorem open_mega_v41 (n : Nat) : n = n\nend\n",
        encoding="utf-8",
    )

    # 1. Megatheorem-dependent paper: ordinary decls become MEGATHEOREM_COROLLARY, NOT MEGATHEOREM
    p1 = cp_dir / "formal-papers-2026" / "arxiv" / "2601.10001" / "Papers"
    p1.mkdir(parents=True)
    (p1.parent / "formalization.yaml").write_text(
        'version: "v0.4"\nsources:\n  - title: "Mega Dep Paper"\n    authors:\n      - "A"\n    year: 2026\n    arxiv: "2601.10001"\n'
        'status:\n  axioms:\n    - "open_mega_v41.megatheoremAx"\n  sorry_count: 0\n',
        encoding="utf-8",
    )
    (p1 / "Main.lean").write_text(
        "module\npublic import PaperLib.Mega.Open\n@[expose] public section\ntheorem tainted_cor_thm : 1 = 1 := by rfl\n",
        encoding="utf-8",
    )

    # 2. Custom axiom paper -> AXIOM purity and zero proof patterns
    p2 = cp_dir / "formal-papers-2026" / "arxiv" / "2601.10002" / "Papers"
    p2.mkdir(parents=True)
    (p2.parent / "formalization.yaml").write_text(
        'version: "v0.4"\nsources:\n  - title: "Custom Axiom Paper"\n    authors:\n      - "B"\n    year: 2026\n    arxiv: "2601.10002"\n'
        'status:\n  axioms:\n    - "propext"\n  sorry_count: 0\n',
        encoding="utf-8",
    )
    (p2 / "Main.lean").write_text(
        "axiom my_custom_ax : True\ntheorem uses_custom_ax : True := by\n  exact my_custom_ax\n",
        encoding="utf-8",
    )

    # 3. Boilerplate divergences + inline backtick `## Formalization Notes` + None body -> has_divergences=False
    p3 = cp_dir / "formal-papers-2026" / "arxiv" / "2601.10003" / "Papers"
    p3.mkdir(parents=True)
    (p3.parent / "formalization.yaml").write_text(
        'version: "v0.4"\nsources:\n  - title: "Clean Paper"\n    authors:\n      - "C"\n    year: 2026\n    arxiv: "2601.10003"\n'
        'fidelity:\n  divergences: "See README.md#formalization-notes"\nstatus:\n  axioms:\n    - "propext"\n  sorry_count: 0\n',
        encoding="utf-8",
    )
    (p3.parent / "README.md").write_text(
        "# Clean\n\nSee (`## Formalization Notes`).\n\n## Formalization Notes\n\nNone. No mathematical discrepancies found.\n",
        encoding="utf-8",
    )
    (p3 / "Main.lean").write_text("theorem clean_thm : 1 = 1 := by rfl\n", encoding="utf-8")

    # 4. Real divergence + inline backtick mention -> has_divergences=True + full notes excerpt
    p4 = cp_dir / "formal-papers-2026" / "arxiv" / "2601.10004" / "Papers"
    p4.mkdir(parents=True)
    (p4.parent / "formalization.yaml").write_text(
        'version: "v0.4"\nsources:\n  - title: "Divergence Paper"\n    authors:\n      - "D"\n    year: 2026\n    arxiv: "2601.10004"\n'
        'fidelity:\n  divergences: "See README.md#formalization-notes"\nstatus:\n  axioms:\n    - "propext"\n  sorry_count: 0\n',
        encoding="utf-8",
    )
    (p4.parent / "README.md").write_text(
        "# Div\n\nIntro (`## Formalization Notes`).\n\n## Formalization Notes\n\n### 1. Sign error fixed\nCounterexample at x = 0.\n",
        encoding="utf-8",
    )
    (p4 / "Main.lean").write_text("theorem div_thm : 2 = 2 := by rfl\n", encoding="utf-8")

    # 5 & 6. Title match must outrank author match in search_papers
    for aid, title, author in (
        ("2601.10005", "Zebra Polynomial Decomposition", "Alice Smith"),
        ("2601.10006", "General Algebra Survey", "Zebra Researcher"),
    ):
        px = cp_dir / "formal-papers-2026" / "arxiv" / aid / "Papers"
        px.mkdir(parents=True)
        (px.parent / "formalization.yaml").write_text(
            f'version: "v0.4"\nsources:\n  - title: "{title}"\n    authors:\n      - "{author}"\n    year: 2026\n    arxiv: "{aid}"\n'
            'status:\n  axioms:\n    - "propext"\n  sorry_count: 0\n',
            encoding="utf-8",
        )
        (px / "Main.lean").write_text("theorem t_rank : 1 = 1 := by rfl\n", encoding="utf-8")

    st = pf_fp_index.build_index(
        db_path=db_path,
        formal_papers_dir=fp_dir,
        corpus_dir=cp_dir,
        hub_dir=hub_dir,
        workers=1,
        skip_mathlib=True,
    )
    assert st["ok"] is True

    # QuantumInfo module naming
    qi_res = pf_fp_index.search_decls("qinfoCapDemo", layers=["Physlib"], db_path=db_path)
    assert qi_res["count"] == 1
    assert qi_res["matches"][0]["module"] == "QuantumInfo.Capacity.DemoCap"

    # Paper MEGATHEOREM_COROLLARY vs MEGATHEOREM
    cor_res = pf_fp_index.search_decls("tainted_cor_thm", purity="all", db_path=db_path)
    assert cor_res["count"] == 1
    assert cor_res["matches"][0]["purity"] == "MEGATHEOREM_COROLLARY"
    assert [m["name"] for m in pf_fp_index.list_megatheorems("", layer="all", db_path=db_path)["megatheorems"]] == ["open_mega_v41"]

    # Custom AXIOM paper
    conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    p2_purity = conn.execute("SELECT purity FROM papers WHERE arxiv_id='2601.10002'").fetchone()[0]
    p2_proofs = conn.execute("SELECT COUNT(*) FROM proof_patterns WHERE full_name LIKE '%uses_custom_ax%'").fetchone()[0]
    p3_row = conn.execute("SELECT has_divergences, notes_excerpt FROM papers WHERE arxiv_id='2601.10003'").fetchone()
    p4_row = conn.execute("SELECT has_divergences, notes_excerpt FROM papers WHERE arxiv_id='2601.10004'").fetchone()
    conn.close()
    assert p2_purity == "AXIOM"
    assert p2_proofs == 0
    assert p3_row[0] == 0 and p3_row[1].startswith("None.")
    assert p4_row[0] == 1 and "Sign error fixed" in p4_row[1]

    # BM25 title > author
    sp_zebra = pf_fp_index.search_papers("Zebra", db_path=db_path)
    assert [p["arxiv_id"] for p in sp_zebra["papers"][:2]] == ["2601.10005", "2601.10006"]

    # Unified requirement inference & dual-host auto-routing
    reqs = pf_env.infer_requirements_from_source(
        "import QuantumInfo.Capacity\npublic import PaperLib.Pure\nimport CslibFrontier.Core\nimport PremiseSelection\n"
    )
    assert reqs == ["physlib", "hammer", "paperlib", "cslib_frontier"]

    seen_reqs: list[list[str] | None] = []

    def fake_select_host(project=None, cwd=None, require=None):
        seen_reqs.append(require)
        return {"path": str(tmp_path), "has_leansearch": False, "packages": {}}

    monkeypatch.setattr(pf_env, "select_host", fake_select_host)
    monkeypatch.setattr(
        pf_env,
        "run_lean_probe",
        lambda *a, **k: {
            "ok": True,
            "elapsed_s": 0.01,
            "diagnostics": {"infos": [], "errors": [], "warnings": [], "try_this": [], "unsolved_goals": [], "has_sorry_warning": False},
        },
    )
    assert pf_scout.main(["check", "Matrix.dot", "--imports", "import PaperLib.Optimization.Conic.SProcedure", "--json"]) == 0
    assert seen_reqs[-1] == ["paperlib"]

    bp_fp = tmp_path / "bp_route.json"
    st_fp = tmp_path / "st_route.json"
    bp_fp.write_text(
        json.dumps(
            {
                "target": "t_node",
                "imports": "import CslibFrontier.Core",
                "nodes": [{"name": "t_node", "kind": "theorem", "signature": ": True", "deps": [], "monograph_proof": "by trivial"}],
            }
        ),
        encoding="utf-8",
    )
    st_fp.write_text(json.dumps({"nodes": {}}), encoding="utf-8")
    pf_blueprint.main(["skeleton", "--blueprint", str(bp_fp), "--status", str(st_fp), "--compile", "--json"])
    assert seen_reqs[-1] == ["cslib_frontier"]

    # Also check pf_blueprint verify-node and pf_repair auto-routing
    pf_blueprint.main(["verify-node", "t_node", "--blueprint", str(bp_fp), "--status", str(st_fp), "--json"])
    assert seen_reqs[-1] == ["cslib_frontier"]

    pf_repair.repair_lean_code(
        "import PaperLib.Pure.Loewner\ntheorem r_ok : 1 + 1 = 2 := by decide\n",
        imports="",
        max_rounds=0,
    )
    assert seen_reqs[-1] == ["paperlib"]

    # audit_kernel_baseline checks post-theorem structure constructors
    base_s = tmp_path / "BasePostStruct.lean"
    cand_s = tmp_path / "CandPostStruct.lean"
    base_s.write_text("theorem t0 : 1 + 1 = 2 := by decide\nstructure PostBox where\n  x : Nat\n", encoding="utf-8")
    cand_s.write_text("theorem t0 : 1 + 1 = 2 := by decide\nstructure PostBox where\n  x : Int\n", encoding="utf-8")
    monkeypatch.setattr(pf_audit, "run_axiom_audit", lambda *a, **k: {"ok": True, "megatheorem_axioms": [], "axiom_pure": True})

    class _FakeProc2:
        def __init__(self, cmd, **kwargs):
            self.returncode = 0
            Path(cmd[cmd.index("-o") + 1]).write_bytes(b"oln")

        def communicate(self, timeout=None):
            return "", ""

    cmp_captured: list[str] = []

    def fake_run2(cmd, **kwargs):
        cmp_src = Path(cmd[cmd.index("--run") + 1]).read_text(encoding="utf-8")
        cmp_captured.append(cmp_src)
        m_ok = pf_audit.re.search(r"PF_BASELINE_OK_[0-9a-f]+", cmp_src)
        assert m_ok is not None
        return pf_audit.subprocess.CompletedProcess(cmd, 0, stdout=m_ok.group(0) + "\n", stderr="")

    monkeypatch.setattr(pf_audit.subprocess, "Popen", _FakeProc2)
    monkeypatch.setattr(pf_audit.subprocess, "run", fake_run2)
    bl2 = pf_audit.audit_kernel_baseline(base_s, cand_s)
    assert bl2["ok"] is True
    assert cmp_captured and "PF_CTOR_TYPE_MISMATCH" in cmp_captured[0] and "PF_INDUCT_MISMATCH" in cmp_captured[0]


def test_v42_openai_math_oai_layer_isolation_and_3host_routing(tmp_path: Path, monkeypatch: pytest.MonkeyPatch):
    import sqlite3

    oai_root = tmp_path / "openai-math"
    oai_lean = oai_root / "lean"
    (oai_lean / "OAI" / "Demo").mkdir(parents=True)
    (oai_lean / "docs").mkdir(parents=True)
    (oai_lean / "ComparatorChallenges").mkdir(parents=True)
    (oai_root / "preprints" / "Demo-OAI-Paper-October-7-2026").mkdir(parents=True)

    (oai_lean / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n", encoding="utf-8")
    (oai_lean / "lakefile.toml").write_text('name = "oai"\n', encoding="utf-8")
    (oai_lean / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n', encoding="utf-8")
    (oai_lean / "OAI.lean").write_text("import OAI.Demo.Main\n", encoding="utf-8")
    (oai_lean / "OAI" / "Demo" / "Main.lean").write_text(
        "namespace OAI.Demo\ntheorem demo_oai_thm : True := trivial\nend OAI.Demo\n",
        encoding="utf-8",
    )
    (oai_lean / "ComparatorChallenges" / "Demo.json").write_text(
        json.dumps(
            {
                "challenge_module": "ComparatorChallenges.Demo",
                "solution_module": "OAI.Demo.Main",
                "theorem_names": ["OAI.Demo.demo_oai_thm"],
            }
        ),
        encoding="utf-8",
    )
    (oai_lean / "docs" / "091.md").write_text(
        "See [Demo](../../preprints/Demo-OAI-Paper-October-7-2026/paper.pdf) and ComparatorChallenges/Demo.lean.\n",
        encoding="utf-8",
    )
    (oai_lean / "formalization.yaml").write_text(
        'version: "v0.4"\n'
        "sources:\n"
        '  - title: "Demo OAI Manuscript"\n'
        "    id: ../preprints/Demo-OAI-Paper-October-7-2026/paper.pdf\n"
        "status:\n"
        "  - comparator_config: ComparatorChallenges/Demo.json\n"
        "    declaration: OAI.Demo.demo_oai_thm\n"
        "    file: OAI/Demo/Main.lean\n",
        encoding="utf-8",
    )
    (oai_root / "CONTENTS.md").write_text(
        "<table>\n"
        "<tbody><tr><td>**091. Demo family.** Overview. ([notes](lean/docs/091.md))</td></tr></tbody>\n"
        "<tbody><tr><td>&emsp;[Demo OAI Manuscript](preprints/Demo-OAI-Paper-October-7-2026/paper.pdf) Demo abstract about Hilbert polynomial.</td></tr></tbody>\n"
        "</table>\n",
        encoding="utf-8",
    )

    fp_dir = tmp_path / "formal-papers"
    (fp_dir / "PaperLib").mkdir(parents=True)
    (fp_dir / "PaperLib" / "Pure.lean").write_text(
        "theorem pure_conic_sprocedure : True := trivial\n",
        encoding="utf-8",
    )
    cp_dir = tmp_path / "corpus"
    cp_dir.mkdir(parents=True)
    hub_dir = tmp_path / "hub"
    hub_dir.mkdir(parents=True)

    assert pf_env.infer_requirements_from_source("import OAI.Demo.Main\n") == ["oai"]
    monkeypatch.setenv("PF_OPENAI_MATH_DIR", str(oai_root))
    assert pf_env.get_formal_papers_paths()["openai_math_lean"] == oai_lean

    h_info = pf_env.inspect_host(oai_lean, cwd=tmp_path)
    assert h_info["has_oai"] is True
    assert h_info["score"] <= 105

    db_p = tmp_path / "fp_oai_test.sqlite"
    res = pf_fp_index.build_index(
        db_path=db_p,
        formal_papers_dir=fp_dir,
        corpus_dir=cp_dir,
        hub_dir=hub_dir,
        oai_math_dir=oai_root,
        workers=1,
        skip_mathlib=True,
        skip_papers=True,
    )
    assert res["ok"] is True

    conn = sqlite3.connect(str(db_p))
    oai_proof_rows = conn.execute("SELECT COUNT(*) FROM proof_patterns WHERE layer = 'OAI'").fetchone()[0]
    oai_decl_purity = [
        r[0] for r in conn.execute("SELECT DISTINCT purity FROM decls WHERE layer = 'OAI'").fetchall()
    ]
    oai_paper_purity = [
        r[0] for r in conn.execute("SELECT DISTINCT purity FROM papers WHERE repo = 'openai-math'").fetchall()
    ]
    conn.close()
    assert oai_proof_rows == 0
    assert oai_decl_purity == ["UNREVIEWED_OAI"]
    assert oai_paper_purity == ["UNREVIEWED_OAI"]

    pure_decls = pf_fp_index.search_decls("demo_oai_thm", purity="pure", db_path=db_p)
    assert pure_decls["count"] == 0
    assert pf_fp_index.search_decls("pure_conic_sprocedure", purity="pure", db_path=db_p)["count"] == 1

    oai_decls = pf_fp_index.search_decls("demo_oai_thm", layers="OAI", db_path=db_p)
    assert oai_decls["purity"] == "oai"
    assert oai_decls["count"] == 1
    assert oai_decls["matches"][0]["full_name"] == "OAI.Demo.demo_oai_thm"

    pure_papers = pf_fp_index.search_papers("Demo OAI", purity="pure", db_path=db_p)
    assert pure_papers["count"] == 0
    oai_papers = pf_fp_index.search_papers("Demo OAI", purity="oai", db_path=db_p)
    assert oai_papers["count"] == 1
    pid = oai_papers["papers"][0]["paper_id"]

    pinfo = pf_fp_index.get_paper_info(
        pid, with_lean=True, db_path=db_p, corpus_dir=cp_dir, oai_math_dir=oai_root
    )
    assert pinfo["ok"] is True
    assert pinfo["repo"] == "openai-math"
    assert pinfo["purity"] == "UNREVIEWED_OAI"
    assert pinfo["preprint_dir"] == str(oai_root / "preprints" / "Demo-OAI-Paper-October-7-2026")
    assert pinfo["lean_modules"] == ["OAI.Demo.Main"]
    assert "OAI.Demo.demo_oai_thm" not in pinfo["lean_modules"]
    assert pinfo["lean_files"] and str(oai_lean / "OAI" / "Demo" / "Main.lean") == pinfo["lean_files"][0]["file"]

    assert len(pf_fp_mcp.TOOL_SPECS) == 8
    spec_map = {s["name"]: s["inputSchema"]["properties"] for s in pf_fp_mcp.TOOL_SPECS}
    assert {"fp_read_api", "fp_global_scout", "fp_slice_decl"} <= set(spec_map)
    assert "oai" in spec_map["fp_search_decls"]["purity"]["enum"]
    assert "oai" in spec_map["fp_search_papers"]["purity"]["enum"]


def test_fp_read_api_and_tiered_structural_scout(tmp_path: Path):
    # Word-boundary disambiguation: IntegralLattice must not trigger 'integral'
    assert pf_fp_index._expand_math_query("IntegralLattice") == []
    assert "Integrable" in pf_fp_index._expand_math_query("integral inequality")

    assert pf_fp_index._tier_for_layer("PaperLib")[0] == "L1_DIRECT_IMPORT"
    assert pf_fp_index._tier_for_layer("Paper")[0] == "L2_SLICE_SAME_TOOLCHAIN"
    assert pf_fp_index._tier_for_layer("OAI")[0] == "L3_PORT_CROSS_TOOLCHAIN"

    q_c, q_wl = pf_fp_index._parse_sig_structure("forall x y : Real, x <= y -> x + 1 <= y + 1")
    sim_alpha = pf_fp_index._structural_similarity(
        q_c, q_wl, "forall a b : Real, a <= b -> a + 1 <= b + 1", "add_le_add_right"
    )
    sim_diff = pf_fp_index._structural_similarity(
        q_c, q_wl, "IsCompact (Set.Icc (0 : Nat) 1)", "isCompact_Icc"
    )
    assert sim_alpha > 0.8 and sim_alpha > sim_diff

    # Proof-stripped API reader on multi-decl synthetic Lean file
    lean_fp = tmp_path / "SampleApi.lean"
    body = "\n".join(["  simp", "  omega"] * 40)
    lean_fp.write_text(
        f"import Mathlib\n\ntheorem big_thm (n : Nat) : n + 0 = n := by\n{body}\n",
        encoding="utf-8",
    )
    api = pf_fp_index.read_lean_api(str(lean_fp), with_proofs=False)
    assert api["ok"] is True
    assert "theorem big_thm" in api["content"]
    assert api["emitted_bytes"] < api["raw_bytes"]

    # Test global_premise_scout deterministically on a compact local SQLite FTS5 DB
    mini_root = tmp_path / "mini_fp"
    mod_fp = mini_root / "PaperLib" / "Analysis" / "InnerProduct.lean"
    mod_fp.parent.mkdir(parents=True, exist_ok=True)
    mod_fp.write_text(
        "import Mathlib\n\n"
        "/-- Cauchy-Schwarz inner product norm inequality. -/\n"
        "theorem real_inner_le_norm (x y : Real) : x * y <= |x| * |y| := by\n"
        "  exact le_abs_self _\n",
        encoding="utf-8",
    )
    mini_db = tmp_path / "mini_scout.sqlite"
    pf_fp_index.build_index(
        db_path=mini_db,
        formal_papers_dir=mini_root,
        corpus_dir=tmp_path / "empty_corpus",
        hub_dir=tmp_path / "empty_hub",
        oai_math_dir=tmp_path / "empty_oai",
    )
    gs = pf_fp_index.global_premise_scout(
        ["cauchy schwarz inner product norm"],
        target_goal="forall x y : Real, x * y <= |x| * |y|",
        db_path=mini_db,
    )
    assert gs["ok"] is True
    combined_cands = list(gs.get("l1_direct_imports", [])) + list(gs.get("l2_slice_candidates", []))
    assert len(combined_cands) > 0
    assert gs["per_step_hits"] and len(gs["per_step_hits"][0]["top_decls"]) > 0
    assert combined_cands[0]["reuse_tier"] in {
        "L1_DIRECT_IMPORT",
        "L2_SLICE_SAME_TOOLCHAIN",
        "L3_PORT_CROSS_TOOLCHAIN",
    }


@pytest.mark.live_lean
def test_fp_global_scout_live_corpus_db():
    db_file = Path(os.environ.get("PF_FP_INDEX_DB") or pf_fp_index.DEFAULT_INDEX_DB)
    if not db_file.is_file():
        pytest.skip("Local fp_unified.sqlite not present")
    gs = pf_fp_index.global_premise_scout(
        ["cauchy schwarz inner product norm"],
        db_path=db_file,
    )
    assert gs["ok"] is True
    combined_cands = list(gs.get("l1_direct_imports", [])) + list(gs.get("l2_slice_candidates", []))
    assert len(combined_cands) > 0


def test_pf_slice_offline_and_cross_version_port(tmp_path: Path):
    src = tmp_path / "ChainSlice.lean"
    src.write_text(
        "import Mathlib\n\n"
        "namespace DemoSlice\n\n"
        "def unusedHelper (n : Nat) : Nat := n + 99\n\n"
        "def baseStep (n : Nat) : Nat := n + 1\n\n"
        "lemma stepPos (n : Nat) : baseStep n >= 1 := by omega\n\n"
        "theorem targetThm (n : Nat) : baseStep (baseStep n) >= 2 := by\n"
        "  have h := stepPos (baseStep n)\n"
        "  omega\n\n"
        "end DemoSlice\n",
        encoding="utf-8",
    )
    sl = pf_slice.slice_declaration(str(src), decl_name="targetThm", backend="local")
    assert sl["ok"] is True
    assert "DemoSlice.targetThm" in sl["sliced_decls"]
    assert "DemoSlice.stepPos" in sl["sliced_decls"]
    assert "DemoSlice.baseStep" in sl["sliced_decls"]
    assert all("unusedHelper" not in d for d in sl["sliced_decls"])

    cli_proc = subprocess.run(
        [sys.executable, str(PF_SCRIPTS / "pf_slice.py"), "slice", str(src), "--decl", "targetThm", "--backend", "local", "--json"],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert cli_proc.returncode == 0, cli_proc.stderr
    cli_doc = json.loads(cli_proc.stdout)
    assert cli_doc["ok"] is True and "targetThm" in cli_doc["code"]


@pytest.mark.live_lean
def test_pf_slice_live_cross_version_port():
    oai_dir = Path(os.environ.get("PF_OPENAI_MATH_DIR") or (Path.home() / "work" / "lean4" / "openai-math"))
    hub_dir = Path(os.environ.get("PF_LEAN_HUB_DIR") or pf_fp_index._default_hub_dir())
    if not (oai_dir.is_dir() and hub_dir.is_dir()):
        pytest.skip("Local openai-math / primary Lean hub workspaces not present")
    ported = pf_slice.port_sliced_declaration(
        "OAI.ComplexCancellation.BezoutFrame.exists_frame",
        target_host=str(hub_dir),
        backend="local",
        timeout=90,
    )
    assert ported["ok"] is True
    assert ported["compiled"] is True
    assert ported["axiom_pure"] is True


def test_blueprint_and_or_routes_and_lemma_cache(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]):
    bp_doc = {
        "target": "goal_thm",
        "imports": "import Mathlib",
        "open": "",
        "namespace": "DemoBP",
        "nodes": [
            {
                "name": "lem_a",
                "kind": "lemma",
                "signature": "(n : Nat) : n + 0 = n",
                "deps": [],
                "routes": ["route_a"],
                "proof_sketch": "Route A lemma",
                "monograph_proof": "simp",
            },
            {
                "name": "lem_b",
                "kind": "lemma",
                "signature": "(n : Nat) : 0 + n = n",
                "deps": [],
                "routes": ["route_b"],
                "proof_sketch": "Route B lemma",
                "monograph_proof": "omega",
            },
            {
                "name": "goal_thm",
                "kind": "theorem",
                "signature": "(n : Nat) : n = n",
                "deps": ["lem_a", "lem_b"],
                "or_deps": [["lem_a"], ["lem_b"]],
                "routes": ["default"],
                "proof_sketch": "Target via either route",
                "monograph_proof": "rfl",
            },
        ],
    }
    bp_path = tmp_path / "blueprint.json"
    st_path = tmp_path / "bp_status.json"
    bp_path.write_text(json.dumps(bp_doc, indent=2), encoding="utf-8")
    st_path.write_text(json.dumps({"nodes": {}}, indent=2), encoding="utf-8")

    # Initial validate should succeed even with multi-route or_deps
    assert pf_blueprint.main(["validate", "--blueprint", str(bp_path), "--json"]) == 0
    val_out = json.loads(capsys.readouterr().out)
    assert val_out["valid"] is True
    assert len(val_out["routes"]) == 2

    # Mark route_a refuted -> validate & frontier recommend route_b, goal_thm stays unblocked via or_deps
    assert pf_blueprint.main(["mark-refuted", "lem_a", "--reason", "dead end", "--blueprint", str(bp_path), "--status", str(st_path)]) == 0
    capsys.readouterr()
    assert pf_blueprint.main(["validate", "--blueprint", str(bp_path), "--status", str(st_path), "--json"]) == 0
    val2 = json.loads(capsys.readouterr().out)
    assert val2["recommended_route"] == "route_b"

    assert pf_blueprint.main(["frontier", "--blueprint", str(bp_path), "--status", str(st_path), "--json"]) == 0
    fr_out = json.loads(capsys.readouterr().out)
    assert fr_out["recommended_route"] == "route_b"
    assert any(r["name"] == "lem_b" and r["on_recommended_route"] is True for r in fr_out["ready"])

    # Verify lemma cache hit, empty-proof hydration, and cache miss on changed proof
    lean_calls = {"count": 0}
    monkeypatch.setattr(pf_env, "select_host", lambda **kwargs: {"path": str(tmp_path)})

    def fake_probe(src, cwd, timeout=180, use_json_flag=False):
        lean_calls["count"] += 1
        out_txt = "Probe.lean:1:0: info: 'DemoBP.lem_b' depends on axioms: [propext]\n"
        return {
            "ok": True,
            "returncode": 0,
            "elapsed_s": 0.12,
            "stdout": out_txt,
            "stderr": "",
            "diagnostics": pf_env.parse_lean_diagnostics(out_txt),
        }

    monkeypatch.setattr(pf_env, "run_lean_probe", fake_probe)
    assert pf_blueprint.main(["verify-node", "lem_b", "--blueprint", str(bp_path), "--status", str(st_path), "--json"]) == 0
    capsys.readouterr()
    assert lean_calls["count"] == 1
    cache_file = tmp_path / ".pf_lemma_cache.json"
    assert cache_file.is_file()

    # Re-run with --use-cache: should skip Lean call cleanly
    assert pf_blueprint.main(["verify-node", "lem_b", "--blueprint", str(bp_path), "--status", str(st_path), "--use-cache", "--json"]) == 0
    hit_out = json.loads(capsys.readouterr().out)
    assert hit_out["ok"] is True and hit_out["cache_hit"] is True
    assert lean_calls["count"] == 1

    # Clear proof body -> --use-cache hydrates stored proof
    bp_doc["nodes"][1]["monograph_proof"] = ""
    bp_path.write_text(json.dumps(bp_doc, indent=2), encoding="utf-8")
    assert pf_blueprint.main(["verify-node", "lem_b", "--blueprint", str(bp_path), "--status", str(st_path), "--use-cache", "--json"]) == 0
    hyd_out = json.loads(capsys.readouterr().out)
    assert hyd_out["cache_hit"] is True and hyd_out["hydrated_proof"] == "omega"
    assert lean_calls["count"] == 1

    # Change proof to a different one -> must miss cache and call Lean again
    bp_doc["nodes"][1]["monograph_proof"] = "simp [Nat.zero_add]"
    bp_path.write_text(json.dumps(bp_doc, indent=2), encoding="utf-8")
    assert pf_blueprint.main(["verify-node", "lem_b", "--blueprint", str(bp_path), "--status", str(st_path), "--use-cache", "--json"]) == 0
    miss_out = json.loads(capsys.readouterr().out)
    assert miss_out["cache_hit"] is False
    assert lean_calls["count"] == 2


def test_audit_fresh_review_packet(tmp_path: Path):
    clean_fp = tmp_path / "CleanCand.lean"
    clean_fp.write_text(
        "import Mathlib\n\n"
        "theorem add_comm_demo (a b : Nat) : a + b = b + a := by\n"
        "  exact Nat.add_comm a b\n",
        encoding="utf-8",
    )
    pkt_clean = pf_audit.build_fresh_review_packet(clean_fp, run_live_axioms=False)
    assert pkt_clean["ok"] is True
    assert len(pkt_clean["checklist"]) == 5
    assert "Fresh Reviewer Audit Task" in pkt_clean["fresh_reviewer_prompt"]
    assert "add_comm_demo" in pkt_clean["api_view"]

    bad_fp = tmp_path / "BadCand.lean"
    bad_fp.write_text(
        "import Mathlib\n\n"
        "theorem fake_vacuous (h : False) : True := by\n"
        "  trivial\n",
        encoding="utf-8",
    )
    pkt_bad = pf_audit.build_fresh_review_packet(bad_fp, run_live_axioms=False)
    assert pkt_bad["ok"] is False
    assert len(pkt_bad["adversarial_static"]) >= 1

    proc = subprocess.run(
        [sys.executable, str(PF_SCRIPTS / "pf_audit.py"), "review-packet", str(clean_fp), "--no-live-axioms", "--json"],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert proc.returncode == 0, proc.stderr
    cli_pkt = json.loads(proc.stdout)
    assert cli_pkt["ok"] is True


def test_cold_laptop_builtin_read_api_scout_and_adversarial(tmp_path: Path):
    """Verify bundled examples, builtin read-api fallback, --no-live-axioms adversarial audit, and olean-free scout."""
    fake_home = tmp_path / "cold_home"
    fake_home.mkdir(parents=True, exist_ok=True)
    demo_db = fake_home / "demo.sqlite"
    env = dict(os.environ)
    env["HOME"] = str(fake_home)
    env["USERPROFILE"] = str(fake_home)
    env["PF_FP_INDEX_DB"] = str(demo_db)
    env["PF_FORMAL_PAPERS_DIR"] = str(fake_home / "no_formal_papers")

    vac_fp = PF_ROOT / "examples" / "vacuous_ai_proof.lean"
    p_adv = subprocess.run(
        [sys.executable, str(PF_SCRIPTS / "pf_audit.py"), "adversarial", str(vac_fp), "--no-live-axioms", "--json"],
        cwd=str(PF_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=20,
    )
    assert p_adv.returncode == 1
    adv_doc = json.loads(p_adv.stdout)
    assert adv_doc["ok"] is False and len(adv_doc["adversarial_flags"]) >= 2

    cas_fp = PF_ROOT / "examples" / "cas2lean_certificate_demo.lean"
    p_cas = subprocess.run(
        [sys.executable, str(PF_SCRIPTS / "pf_audit.py"), "adversarial", str(cas_fp), "--no-live-axioms", "--json"],
        cwd=str(PF_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=20,
    )
    assert p_cas.returncode == 0, p_cas.stderr
    cas_doc = json.loads(p_cas.stdout)
    assert cas_doc["ok"] is True and cas_doc["surface_ok"] is True and cas_doc["adversarial_flags"] == []

    pure_fp = PF_ROOT / "examples" / "sample_corpus" / "PaperLib" / "Analysis" / "DemoPureBounds.lean"
    p_api = subprocess.run(
        [sys.executable, str(PF_SCRIPTS / "pf_fp_index.py"), "read-api", str(pure_fp), "--json"],
        cwd=str(PF_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=20,
    )
    assert p_api.returncode == 0, p_api.stderr
    api_doc = json.loads(p_api.stdout)
    assert api_doc["ok"] is True and api_doc.get("backend") == "builtin" and api_doc["savings_pct"] > 20

    p_bld = subprocess.run(
        [
            sys.executable,
            str(PF_SCRIPTS / "pf_fp_index.py"),
            "build",
            "--formal-papers",
            str(PF_ROOT / "examples" / "sample_corpus"),
            "--skip-mathlib",
            "--skip-papers",
            "--skip-oai",
            "--json",
        ],
        cwd=str(PF_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=20,
    )
    assert p_bld.returncode == 0, p_bld.stderr

    p_sc = subprocess.run(
        [sys.executable, str(PF_SCRIPTS / "pf_scout.py"), "search", "lower_bound", "--purity", "pure", "--json"],
        cwd=str(PF_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=20,
    )
    assert p_sc.returncode == 0, p_sc.stderr
    sc_doc = json.loads(p_sc.stdout)
    assert sc_doc["ok"] is True
    assert all(m["purity"] == "PURE" for m in sc_doc["matches"])
    assert all("tainted_strip_lower_bound" not in m["full_name"] for m in sc_doc["matches"])




