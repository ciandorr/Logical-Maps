#!/usr/bin/env python3
"""Check the RC/TC research modules against the map's Classicism library."""
import argparse
import csv
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "lean"
LIBRARY = ROOT.parent.parent / "lean"


def fail(reason):
    raise SystemExit(reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", help="Module names, e.g. LocalShift. Default is every module.")
    parser.add_argument("--hashes-only", action="store_true", help="Check the source snapshot without compiling.")
    args = parser.parse_args()
    modules = {}
    with (ROOT / "checks.tsv").open(encoding="utf-8") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            path = ROOT / row["source"]
            if hashlib.sha256(path.read_bytes()).hexdigest() != row["sha256"]:
                fail(f"Source changed in {path}")
            name = ".".join(path.relative_to(SRC).with_suffix("").parts)
            modules[name] = path, row
    if {p for p, row in modules.values()} != set(SRC.rglob("*.lean")):
        fail("The inventory and the Lean files differ")
    print(f"Verified {len(modules)} source hashes")
    if args.hashes_only:
        return
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    if "version 4.33.1," not in version:
        fail(f"Expected Lean 4.33.1, found {version.strip()}")
    graph = TopologicalSorter()
    needed = set()
    todo = list(args.targets or modules)
    while todo:
        name = todo.pop()
        if name in needed:
            continue
        if name.startswith("Classicism."):
            source = LIBRARY.joinpath(*name.split(".")).with_suffix(".lean")
            if not source.is_file():
                fail(f"Missing map dependency {source}")
            modules[name] = source, {"classicism": "-"}
        if name not in modules:
            fail(f"Missing module {name}")
        needed.add(name)
        contents = modules[name][0].read_text(encoding="utf-8")
        deps = [d for d in re.findall(r"^import\s+([\w.]+)", contents, re.M) if d != "Lean"]
        graph.add(name, *deps)
        todo.extend(deps)
    total = checked = 0
    with TemporaryDirectory(prefix="rc-tc-lean-") as out:
        env = dict(os.environ, LEAN_PATH=out)
        for number, name in enumerate(graph.static_order(), 1):
            source, row = modules[name]
            src = LIBRARY if name.startswith("Classicism.") else SRC
            rel = source.relative_to(src)
            dest = Path(out) / rel.with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            print(f"[{number}/{len(needed)}] {name}", flush=True)
            job = subprocess.run(["lean", "-o", str(dest), str(rel)], cwd=src, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 encoding="utf-8")
            log = job.stdout
            if job.returncode or "error:" in log or ("warning:" in log and row["classicism"] != "-"):
                print(log, file=sys.stderr)
                fail(f"Compilation or diagnostic in {name}")
            if row["classicism"] == "-":
                if "warning:" in log:
                    print(f"  {log.count('warning:')} warnings in the Logical Maps library")
                continue
            proofs = re.findall(r"^(.+): Classicism ✓ ", log, re.M)
            types = re.findall(r"^(.+): type system ✓", log, re.M)
            if (sorted(proofs) != sorted(types) or len(proofs) != int(row["classicism"])
                    or len(types) != int(row["types"])):
                print(log, file=sys.stderr)
                fail(f"Unexpected check results in {name}")
            total += len(proofs)
            checked += 1
    print(f"{checked} research modules, {total} declarations passed both checks")


if __name__ == "__main__":
    main()
