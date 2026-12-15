"""Compile the standalone certificate with the pinned Lean and no cached local objects."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = """Tester Space Counting Profiles Morph Exponential Arithmetic
             Curried Logic Rules Modal Atomless Verdicts Certificate""".split()
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (HERE / "lean-toolchain").read_text().strip()
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, env=env, text=True)
    expected = env["ELAN_TOOLCHAIN"].split(":v")[-1]
    if f"version {expected}," not in version:
        raise SystemExit(f"Expected Lean {expected}, got {version.strip()}")
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory() as out:
        env["LEAN_PATH"] = out
        checked = set()
        for name in MODULES:
            src = HERE / (name + ".lean")
            code = "\n".join(line.split("--", 1)[0] for line in src.read_text().splitlines())
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code):
                raise SystemExit(f"Unexpected declaration or placeholder in {src.name}")
            cmd = ["lean", "-DwarningAsError=true", "-o", str(Path(out) / (name + ".olean")), src.name]
            result = subprocess.run(cmd, cwd=HERE, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            print(name, result.stdout.strip(), flush=True)
            result.check_returncode()
            for thm, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout):
                extra = set(axioms.split(", ")) - EXPECTED
                if extra:
                    raise SystemExit(f"{thm} uses unexpected axioms {extra}")
                checked.add(thm)
        for thm in ["certificate", "refutes_sequent", "atomless", "Valid.subst", "beta", "eta",
                    "logical_equivalence", "defeat", "Curried.finiteRel_iff"]:
            if "Priority." + thm not in checked:
                raise SystemExit(f"Missing axiom audit for {thm}")
    print("All modules compiled. Axiom checks passed.")


if __name__ == "__main__":
    main()
