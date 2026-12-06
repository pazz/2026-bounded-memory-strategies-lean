"""Run the gate's regression fixtures in a fresh directory (no network required)."""
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

scripts = Path(__file__).resolve().parent


def run(*args, error=None, stdin=None):
    result = subprocess.run(args, input=stdin, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if (result.returncode == 0) != (error is None) or (error and error not in result.stdout):
        raise AssertionError(f"{args} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def gate(*args, **kwargs):
    return run("scripts/check.sh", *args, **kwargs)


def attacks(stmt, src, extra, hyps, hyps_src, allow, frozen):
    """Known ways to bypass the gate; each must fail it."""
    clean = extra.read_text()
    use = "import FMS.Statements.Check\n"
    # sorryAx with an explicit argument: no `sorry` token; the Lean audit must catch it.
    extra.write_text(use + "theorem cheat : FMS.Statements.positive_stmt := sorryAx _ false\n")
    gate(error="cheat depends on sorryAx and its module")
    # A `/-` inside a line comment or a string must not open a comment for the scan.
    extra.write_text("-- /-\ntheorem hidden : True := sorry\n-- -/\n")
    gate(error="sorry at FMS/Extra.lean:2")
    extra.write_text('def a := "/-"\ntheorem hidden : True := sorry\ndef b := "-/"\n')
    gate(error="sorry at FMS/Extra.lean:2")
    extra.write_text("def x := 1 noncomputable axiom bad : False\n")
    gate(error="axiom at FMS/Extra.lean:1")
    # An initializer printing a forged audit record.
    extra.write_text('initialize IO.println "AUDIT FMS.forged FMS.Statements.positive_stmt '
                     'sorry=false axioms=[] assumes=[]"\n')
    gate(error="build-time code `initialize`")
    # A command elaborator adding a declaration with the kernel check switched off.
    extra.write_text("""import Lean
open Lean Elab Command
elab "#forge" : command => liftCoreM do
  addDecl (.thmDecl { name := `forged, levelParams := [], type := mkConst ``False,
                      value := mkConst ``True.intro })
set_option debug.skipKernelTC true in
#forge
""")
    out = gate(error="build-time code `elab`")
    assert "build-time code `set_option_debug.`" in out, out
    # An allow-listed token is accepted with its exact count only.
    extra.write_text('macro "triv" : tactic => `(tactic| trivial)\n')
    gate(error="build-time code `macro`")
    allow.write_text("token FMS/Extra.lean macro 1  fixture\n")
    gate()
    allow.write_text("token FMS/Extra.lean macro 2  fixture\n")
    gate(error="allows 2 `macro` in FMS/Extra.lean, found 1")
    allow.write_text("# fixture: no exceptions\n")
    extra.write_text(clean)
    # A symlinked directory under FMS (Lake follows it, `find` does not).
    Path("elsewhere").mkdir()
    Path("elsewhere/Ghost.lean").write_text("theorem ghost : True := sorry\n")
    link = Path("FMS/Ghost")
    link.symlink_to("../elsewhere", target_is_directory=True)
    gate(error="FMS/Ghost is a symlink")
    gate("--no-build", error="FMS/Ghost is a symlink")
    link.unlink()
    Path("FMS/notes.txt").write_text("x\n")
    gate("--no-build", error="FMS/notes.txt is not a regular .lean file")
    Path("FMS/notes.txt").unlink()
    # Hypotheses: a docstring edit passes, a `False` field fails.
    hyps.write_text(hyps_src.replace("The claim.", "The cited claim."))
    gate()
    hyps.write_text(hyps_src.replace("  claim", "  bad : False\n  claim"))
    gate(error="hypotheses drift")
    hyps.write_text(hyps_src)
    # A frozen statement that no theorem proves, and a definition of a statement type.
    saved = frozen.read_bytes()
    stmt.write_text(src + "namespace FMS.Statements\ndef orphan_stmt : Prop := True\n"
                    "end FMS.Statements\n")
    gate("--freeze", "orphan_stmt")
    gate(error="frozen statement FMS.Statements.orphan_stmt has no AUDIT record")
    frozen.write_bytes(saved)
    stmt.write_text(src)
    extra.write_text(use + "def fake : FMS.Statements.positive_stmt := ⟨1, by decide⟩\n")
    gate(error="fake is a definition, not a theorem")
    extra.write_text(clean)
    gate()


def sorry_list(extra):
    """The optional sorry-allowed list of check.sh: absent (as in the public release) it
    allows no `sorry` and the gate still passes; a file it lists may contain `sorry`."""
    import re
    name = re.search(r"^SORRY_LIST=(\S+)$", Path("scripts/check.sh").read_text(), re.M)
    assert name, "check.sh defines no SORRY_LIST"
    listfile = Path(name.group(1))
    assert not listfile.exists() and not listfile.is_symlink()
    clean = extra.read_text()
    gate()
    gate("--no-build")
    extra.write_text(clean + "theorem pending : True := sorry\n")
    gate(error="sorry at FMS/Extra.lean:2 (file not in the sorry-allowed list)")
    listfile.write_text("<!-- sorry-allowed:begin -->\n- `FMS/Extra.lean`\n"
                        "<!-- sorry-allowed:end -->\n")
    assert "sorries in in-progress files: 1" in gate()
    listfile.unlink()
    listfile.symlink_to("absent")
    gate("--no-build", error="cannot read sorry allowances")
    listfile.unlink()
    extra.write_text(clean)
    gate()


def rename(stmt, src, frozen):
    """--rename: a pure renaming of statements and helpers passes; any other change is refused."""
    import re
    base = src + """namespace FMS.Statements
def helperBound : Nat := 2
/-- Above the helper bound. -/
def above_stmt : Prop := ∀ u : Nat, helperBound ≤ u → True
theorem above : above_stmt := fun _ _ => True.intro
end FMS.Statements
"""
    stmt.write_text(base)
    gate("--freeze", "above_stmt")
    gate()
    names = {"positive_stmt": "strict_stmt", "positive": "strict", "helperBound": "helperLimit",
             "above_stmt": "over_stmt", "above": "over"}
    renamed = re.sub(r"\b(%s)\b" % "|".join(names), lambda m: names[m.group(1)], base)
    assert "positive" not in renamed and "helperLimit" in renamed
    mapfile = Path("rename.tsv")
    mapfile.write_text("# fixture\npositive_stmt\tstrict_stmt\n"
                       "FMS.Statements.helperBound FMS.Statements.helperLimit\n"
                       "above_stmt over_stmt\n")
    before = frozen.read_bytes()
    # Invalid maps.
    for text, msg in [("a_stmt b\n", "adds or removes the `_stmt` suffix"),
                      ("x y\ny x\n", "both an old and a new name"),
                      ("x y\nz y\n", "is the new name of both"),
                      ("A.x B.y\n", "differ before the last component")]:
        Path("bad.tsv").write_text(text)
        gate("--rename", "bad.tsv", error=msg)
    # A renaming combined with a semantic change (the helper's value), a code change, or
    # a constant that keeps an old name is refused, and FROZEN is left unchanged.
    stmt.write_text(renamed.replace("helperLimit : Nat := 2", "helperLimit : Nat := 3"))
    gate("--rename", str(mapfile), error="above_stmt -> over_stmt (semantic drift")
    stmt.write_text(renamed.replace("0 < C", "0 ≤ C"))
    gate("--rename", str(mapfile), error="positive_stmt -> strict_stmt (code drift")
    stmt.write_text(renamed.replace("end FMS.Statements\n",
                                    "def helperBound : Nat := 3\nend FMS.Statements\n", 1))
    gate("--rename", str(mapfile), error="renaming not injective")
    # A bound variable with an old name: the inverse renaming of the code is not injective.
    stmt.write_text(renamed.replace("∀ u : Nat, helperLimit ≤ u",
                                    "∀ helperBound : Nat, helperLimit ≤ helperBound"))
    gate("--rename", str(mapfile), error="over_stmt (code drift: the code of over_stmt still")
    stmt.write_text(renamed)
    gate("--rename", "bad.tsv", error="differ before the last component")
    assert frozen.read_bytes() == before
    gate(error="positive_stmt")
    # The pure renaming passes and the gate then accepts the renamed tree.
    out = gate("--rename", str(mapfile))
    assert "renamed: positive_stmt -> strict_stmt" in out and "renamed: 2," in out, out
    gate()
    text = frozen.read_text()
    assert "strict_stmt@deps" in text and "positive_stmt" not in text and "above" not in text
    # A further renaming of a statement that is not frozen is a no-op for FROZEN.
    after = frozen.read_bytes()
    Path("noop.tsv").write_text("unrelated_stmt other_stmt\n")
    assert "renamed: 0," in gate("--rename", "noop.tsv")
    assert frozen.read_bytes() == after


def test():
    shutil.copytree(scripts, "scripts")
    shutil.copy(scripts.parent / "lean-toolchain", ".")
    config = Path("lakefile.toml")
    config.write_text('name = "FMS"\ndefaultTargets = ["FMS"]\n[[lean_lib]]\nname = "FMS"\n')
    Path("lake-manifest.json").write_text(
        '{"version":"1.1.0","packagesDir":".lake/packages","packages":[],'
        '"name":"FMS","lakeDir":".lake"}\n')
    root = Path("FMS.lean")
    imports = "import FMS.Statements.Check\nimport FMS.Extra\nimport FMS.Hypotheses\n"
    root.write_text(imports)
    stmt = Path("FMS/Statements/Check.lean")
    stmt.parent.mkdir(parents=True)
    src = """namespace FMS.Statements
local notation "bound" => (2 : Nat)
/-- Strictly positive. -/
def positive_stmt : Prop := ∃ C : Nat, 0 < C
theorem positive : positive_stmt := ⟨1, by decide⟩
def lower_stmt : Prop := ∀ u : Nat, bound ≤ u → True
theorem lower : lower_stmt := fun _ _ => True.intro
end FMS.Statements
"""
    stmt.write_text(src)
    extra = Path("FMS/Extra.lean")
    extra.write_text("def extra := 1\n")
    hyps = Path("FMS/Hypotheses.lean")
    hyps_src = """/-- A cited external result. -/
structure Cited where
  /-- The claim. -/
  claim : 1 + 1 = 2
"""
    hyps.write_text(hyps_src)
    allow = Path("scripts/gate-allow.txt")
    allow.write_text("# fixture: no exceptions\n")
    frozen = Path("FMS/Statements/FROZEN")
    frozen.touch()
    gate("--freeze-toolchain")
    gate(error="FROZEN has no @hypotheses entry")
    gate("--freeze-hypotheses")
    gate("--freeze", "positive_stmt", "lower_stmt")
    gate()
    sorry_list(extra)
    attacks(stmt, src, extra, hyps, hyps_src, allow, frozen)
    src = src.replace("Strictly positive.", "A positive witness exists.")
    stmt.write_text(src)
    assert "refrozen (docs only): positive_stmt" in gate("--refreeze-docs")
    saved = frozen.read_bytes()
    stmt.write_text(src.replace("0 < C", "0 ≤ C"))
    gate("--refreeze-docs", error="positive_stmt (code drift")
    stmt.write_text(src.replace("(2 : Nat)", "(18446744073709551618 : Nat)"))
    gate("--refreeze-docs", error="lower_stmt (semantic drift")
    assert frozen.read_bytes() == saved
    stmt.write_text(src)
    rename(stmt, src, frozen)
    frozen.write_bytes(saved)
    stmt.write_text(src)
    gate()

    stmt.write_text(src + "def Weak.positive_stmt := True\n"
                    "theorem decoy : Weak.positive_stmt := True.intro\n")
    gate(error="decoy concludes Weak.positive_stmt")
    stmt.write_text(src + """namespace FMS.Statements
def probe_stmt := True
theorem «review probe» : probe_stmt := True.intro
theorem fromProbe (_ : probe_stmt) : positive_stmt := positive
theorem toProbe (_ : positive_stmt) : probe_stmt := True.intro
end FMS.Statements
""")
    out = gate(error="which is not frozen")
    for name in ["review probe", "fromProbe", "toProbe"]:
        assert any(name in line and "which is not frozen" in line for line in out.splitlines())
    stmt.write_text(src)
    root.write_text(imports.replace("import FMS.Extra", "/-\nimport FMS.Extra\n-/"))
    gate(error="missing imported module for FMS/Extra.lean")
    root.write_text(imports)
    original = config.read_text()
    for entry, name in [("lean_lib", "Shared"), ("require", "other")]:
        config.write_text(original + f'[[{entry}]]\nname = "{name}"\n')
        gate("--freeze-toolchain", error=f"unexpected {entry} {name}")
    config.write_text(original + "# simulated pin drift\n")
    for args in [("--refreeze-docs",), ("--freeze", "positive_stmt")]:
        gate(*args, error="toolchain/Mathlib changed")
    assert frozen.read_bytes() == saved
    config.write_text(original)
    audit = Path(".lake/AxiomAudit.lean")
    audit.unlink()
    audit.symlink_to("/dev/null")
    gate(error="incomplete axiom audit")
    audit.unlink()
    Path("scripts/scan.pl").unlink()
    for args in [(), ("--no-build",)]:
        gate(*args, error="scripts/scan.pl failed")

    stmt.write_text('def literal_stmt := "a  \n  b"\n')
    assert run("perl", "scripts/stmt-hashes.pl", str(stmt)).rstrip().endswith(" ERR")
    for data, msg in [("DONE 0\nDONE 0\n", "record after DONE"),
                      ("DONE 0\nCONST x 1\nv\n", "record after DONE"),
                      ("CONST x 1\nv\nSTMT y x\nDONE 1\n", "missing from its own closure")]:
        run("perl", "scripts/stmt-deps.pl", stdin=data, error=msg)
    producer = Path("scripts/StmtDeps.lean").read_text()
    Path("NamePair.lean").write_text(producer.split("end FMSStmtDeps")[0] + """
#guard serName (.str .anonymous "?tag.a") != serName (.str (.str .anonymous "?tag") "a")
#guard serName (.str .anonymous "3") != serName (.num .anonymous 3)
end FMSStmtDeps
""")
    run("lake", "env", "lean", "NamePair.lean")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as fixture:
        os.chdir(fixture)
        test()
    print("All gate regressions passed.")
