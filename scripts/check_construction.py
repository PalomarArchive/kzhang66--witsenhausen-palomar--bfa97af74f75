"""Local replay of the published v14 construction and all-pairs supplement.

Run in a freshly prepared construction directory with Lean 4.36.0 and the
pinned Mathlib on LEAN_PATH, as for lean_queue.py. This checks the existing
proofs locally. Add --paired to check the joint theorem with all optimal pairs
and its explicit comparison lemmas. Both kernels read the same export.
Palomar's protected statement comparison and preflight are separate.
"""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

def main():
    if sys.argv[1:] not in ([], ["--paired"]):
        raise SystemExit("Usage: check_construction.py [--paired]")
    scripts = Path(__file__).resolve().parent
    sources = {p.stem for p in Path.cwd().glob("*.lean")} - {"RegistrationChecks"}
    if len(sources) != 202 or not {"V14Theorem31", "V14AllOptimalPairs"} <= sources:
        raise SystemExit("Expected the construction scope including the all-pairs supplement")
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.36.0," not in version:
        raise SystemExit("Use the pinned Lean 4.36.0 toolchain")
    binary = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    os.environ["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + os.environ["LEAN_PATH"]
    rows = [r.split("\t") for r in (scripts / "results.tsv").read_text().splitlines()]
    selected = [(m, "Wits.Gaussian." + name) for _, m, name in rows if m in sources]
    modules = sorted({m for m, _ in selected})
    names = [name for _, name in selected]
    if len(names) != 13 or len(set(names)) != 13:
        raise SystemExit("Unexpected construction index")
    subprocess.run([sys.executable, str(scripts / "lean_queue.py")], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        if "--paired" in sys.argv:
            os.environ["LEAN_PATH"] = tmp + os.pathsep + os.environ["LEAN_PATH"]
            for module in ("ConstructionPair", "PairStatement", "PairBridge",
                           "OutputStatement", "OutputBridge", "ProgramStatement",
                           "ProgramBridge", "JointResult"):
                source = Path(tmp) / (module + ".lean")
                source.write_bytes((scripts.parent / "Construction" / source.name).read_bytes())
                subprocess.run(["lean", "-R", tmp, "-o", str(source.with_suffix(".olean")),
                                str(source)], check=True)
            modules.append("JointResult")
            names.extend("Wits.Gaussian.V14.Registration." + suffix for suffix in (
                "construction_and_pairs",
                "positive_parameters_and_pairs",
                "rational_construction",
                "classes_eq",
                "tests_eq",
                "joint_explicit",
                "feasible_compare",
                "value_compare",
                "grid_compare",
                "before_compare",
                "action_compare",
                "conclusion_compare",
                "selection_compare",
                "display_iff",
                "joint_displayed",
                "run_eq",
                "gate_eq",
                "scan_eq",
                "output_iff",
                "joint_iff",
                "construction_with_all_pairs",
                "representative_iff",
                "joint_representatives",
                "all_positive_joint",
            ))
            if len(names) != 37 or len(set(names)) != len(names):
                raise SystemExit("Unexpected joint declaration list")
        queries = Path(tmp) / "ConstructionChecks.lean"
        queries.write_text("module\n" + "".join(f"import {m}\n" for m in modules)
                           + "".join(f"#check {n}\n#print axioms {n}\n" for n in names))
        result = subprocess.check_output(["lean", str(queries)], text=True)
        print(result, flush=True)
        permitted = {"propext", "Classical.choice", "Quot.sound"}
        for name in names:
            match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", result)
            if f"'{name}' does not depend on any axioms" in result:
                continue
            if not match or not {s.strip() for s in match[1].split(",")} <= permitted:
                raise SystemExit(f"Unconfirmed axiom dependencies for {name}")
        stream = Path(tmp) / "construction.ndjson"
        with stream.open("wb") as out:
            subprocess.run([binary / "leanexport", *modules, "--", *names], stdout=out, check=True)
        def digest():
            with stream.open("rb") as src:
                sha = hashlib.sha256()
                for block in iter(lambda: src.read(1024 * 1024), b""):
                    sha.update(block)
                return sha.hexdigest()

        expected = digest()
        subprocess.run([binary / "leanchecker", "--from-export", stream], check=True)
        subprocess.run([binary / "con-ron", "--verified", "--jobs=2", "--progress=5000",
                        stream], check=True)
        if digest() != expected:
            raise SystemExit("The declaration export changed during replay")
        print(f"Local kernel checks passed for {len(names)} roots. SHA-256 {expected}")

if __name__ == "__main__":
    main()
