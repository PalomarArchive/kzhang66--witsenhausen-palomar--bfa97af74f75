"""Local replay of the published v14 construction and all-pairs supplement.

Run in a freshly prepared construction directory with Lean 4.36.0 and the
pinned Mathlib on LEAN_PATH, as for lean_queue.py. This checks the existing
proofs locally. Palomar's statement comparison and preflight are separate.
"""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

def main():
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
        queries = Path(tmp) / "ConstructionChecks.lean"
        queries.write_text("module\n" + "".join(f"import {m}\n" for m in modules)
                           + "".join(f"#check {n}\n#print axioms {n}\n" for n in names))
        result = subprocess.check_output(["lean", str(queries)], text=True)
        print(result, flush=True)
        permitted = {"propext", "Classical.choice", "Quot.sound"}
        for name in names:
            match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", result)
            if not match or not {s.strip() for s in match[1].split(",")} <= permitted:
                raise SystemExit(f"Unconfirmed axiom dependencies for {name}")
        stream = Path(tmp) / "construction.ndjson"
        with stream.open("wb") as out:
            subprocess.run([binary / "leanexport", *modules, "--", *names], stdout=out, check=True)
        subprocess.run([binary / "con-ron", "--verified", "--jobs=2", "--progress=5000",
                        stream], check=True)

if __name__ == "__main__":
    main()
