#!/usr/bin/env python3
"""Build the framework, the results, the tests, and the circuits with Lake, audit their axioms, and optionally replay
them.

The framework is the library OpenTanuki in lean/, the results are the library Results in results/,
the tests, which apply the framework's certificates to concrete tensors, are the library Tests
in tests/, and the circuits, which prove that each circuit of the database computes its map, are the
library Circuits in circuits/, written by code/circuit_to_lean.py. Each result lives in
results/<Object>/<Result>/ with a result.yml that names the catalogue result and the theorems that
state it. This script requires that the four root modules import every module and that every result
directory has a valid result.yml. It then builds the
libraries and writes an audit to .lake/audit/Audit.lean. The audit checks the axioms of every
declaration in every module, and in the catalogue modules that prove statements of their own (the
tensor rank helpers and the character data), and prints a report for each theorem named in a
result.yml, and every report must list only propext, Classical.choice, and Quot.sound. With --replay the script also
runs Lean's leanchecker on every library, starting from an empty environment.

    python3 code/check_lean.py --jobs 1 --memory 14
    python3 code/check_lean.py --jobs 1 --memory 14 --replay
"""

import argparse
import os
import re
import resource
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = {"OpenTanuki": ROOT / "lean", "Results": ROOT / "results", "Tests": ROOT / "tests",
             "Circuits": ROOT / "circuits"}
# catalogue modules that prove statements of their own, audited with the libraries; the Catalogue library has no
# root module that imports them, so they are listed by directory
CATALOGUE = ROOT / "definitions"
AUDITED_CATALOGUE = ("Catalogue/RankHelpers", "Catalogue/Properties/Characters")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
RESULT_ID = re.compile(r"^result:\s*(R\d{6})\s*$", re.M)
OBJECT_ID = re.compile(r"^object:\s*(O\d{6})\s*$", re.M)
# a result about a map that belongs to no object, such as a matrix product, names the map instead
MAP_ID = re.compile(r"^map:\s*(M\d{6})\s*$", re.M)
THEOREM = re.compile(r"^\s+-\s+([\w.']+)\s*$", re.M)


def module_name(src, path):
    return ".".join(path.relative_to(src).with_suffix("").parts)


def library_modules(name, src):
    """Every Lean file of a library, as module names."""
    if name == "OpenTanuki":
        files = [src / "OpenTanuki.lean", *sorted((src / "OpenTanuki").rglob("*.lean"))]
    else:
        files = sorted(src.rglob("*.lean"))
    return {module_name(src, path) for path in files}


def imported_modules(name, src, modules):
    """Every module of the library reachable from its root module."""
    seen, stack = set(), [name]
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        text = (src / (current.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
        stack.extend(m for m in re.findall(r"^import\s+([\w.]+)\s*$", text, re.M) if m in modules)
    return seen


def result_theorems():
    """The theorems named by every result.yml, checked for the required fields."""
    names = []
    for directory in sorted(p for p in (ROOT / "results").glob("*/*") if p.is_dir()):
        record = directory / "result.yml"
        if not record.exists():
            raise ValueError(f"{directory.relative_to(ROOT)} has no result.yml")
        text = record.read_text(encoding="utf-8")
        if not RESULT_ID.search(text) or not (OBJECT_ID.search(text) or MAP_ID.search(text)):
            raise ValueError(f"{record.relative_to(ROOT)} needs a result and an object or map identifier")
        found = THEOREM.findall(text.split("theorems:", 1)[1]) if "theorems:" in text else []
        if not found:
            raise ValueError(f"{record.relative_to(ROOT)} names no theorems")
        names.extend(found)
    if len(names) != len(set(names)):
        raise ValueError("Two result.yml files name the same theorem")
    return names


def catalogue_modules():
    """The catalogue modules in the audited directories, as module names."""
    return {module_name(CATALOGUE, path) for d in AUDITED_CATALOGUE for path in sorted((CATALOGUE / d).rglob("*.lean"))}


def audit_source(modules, theorems, extra=()):
    # one string split at run time: an array literal of thousands of names overflows the code generator
    listed = " ".join(sorted(modules))
    reports = "\n".join(f"#print axioms {name}" for name in theorems)
    imports = "\n".join(f"import {name}" for name in [*LIBRARIES, *sorted(extra)])
    return f"""{imports}
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let ours : Std.HashSet Name := ("{listed}".splitOn " ").foldl (fun s m => s.insert m.toName) {{}}
  let h := (← getEnv).header
  let mut total : Nat := 0
  let mut modules : Nat := 0
  for modName in h.moduleNames, data in h.moduleData do
    if ours.contains modName then
      modules := modules + 1
      for info in data.constants do
        total := total + 1
        for ax in (← collectAxioms info.name) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "{{info.name}} in {{modName}} depends on unexpected axiom {{ax}}"
  logInfo m!"Verified axiom dependencies of {{total}} declarations in {{modules}} modules."

{reports}
"""


def run(command, jobs, memory, deep=False, **kwargs):
    env = dict(os.environ)
    if jobs:
        env["LEAN_NUM_THREADS"] = str(jobs)
        env["LEAN_IMPORT_WORKERS"] = str(jobs)
    if memory:
        env.setdefault("LEAN_STACK_SIZE_KB", "65536")

    def limit():
        if deep:
            # the kernel replay recurses deeply on large certificate proofs
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            stack = 64 * 1024**2
            if soft != resource.RLIM_INFINITY and (hard == resource.RLIM_INFINITY or hard >= stack) and soft < stack:
                resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))
        if memory:
            size = int(memory * 1024**3)
            resource.setrlimit(resource.RLIMIT_AS, (size, size))

    return subprocess.run(command, cwd=ROOT, env=env, preexec_fn=limit, **kwargs)


def check_log(log, expected, theorems):
    report = re.search(r"Verified axiom dependencies of (\d+) declarations in (\d+) modules\.", log)
    if not report or int(report[2]) != expected:
        raise ValueError(f"The audit did not cover all {expected} modules")
    print(report[0])
    for name in theorems:
        found = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
        if found:
            extra = {a.strip() for a in found[1].split(",")} - STANDARD
            if extra:
                raise ValueError(f"{name} depends on {', '.join(sorted(extra))}")
        elif f"'{name}' does not depend on any axioms" not in log:
            raise ValueError(f"No audit report for {name}")
    print(f"All {len(theorems)} result theorems use only standard axioms.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, help="Lean worker threads, set through LEAN_NUM_THREADS")
    parser.add_argument("--memory", type=float, metavar="GIB", help="address-space limit for Lake and each Lean process")
    parser.add_argument("--replay", action="store_true", help="also replay every library with leanchecker --fresh")
    args = parser.parse_args()
    try:
        modules = set()
        for name, src in LIBRARIES.items():
            found = library_modules(name, src)
            missing = found - imported_modules(name, src, found)
            if missing:
                raise ValueError(f"{name} does not import {', '.join(sorted(missing))}")
            modules |= found
        extra = catalogue_modules()
        modules |= extra
        theorems = result_theorems()
        run(["lake", "build", *LIBRARIES, *sorted(extra)], args.jobs, args.memory, check=True)
        audit = ROOT / ".lake" / "audit" / "Audit.lean"
        audit.parent.mkdir(parents=True, exist_ok=True)
        audit.write_text(audit_source(modules, theorems, extra), encoding="utf-8")
        threads = [f"-j{args.jobs}"] if args.jobs else []
        result = run(["lake", "env", "lean", *threads, "-DwarningAsError=true", "-DElab.async=false", "-s", "65536",
                      str(audit)], args.jobs, args.memory, capture_output=True, text=True)
        log = result.stdout + result.stderr
        (audit.parent / "audit.log").write_text(log, encoding="utf-8")
        if result.returncode:
            print(log)
            raise ValueError("The audit failed")
        check_log(log, len(modules), theorems)
        if args.replay:
            for name in LIBRARIES:
                run(["lake", "env", "leanchecker", "--fresh", name], args.jobs, args.memory, deep=True, check=True)
            print("leanchecker replayed every library and its imports in a fresh environment.")
    except (ValueError, subprocess.CalledProcessError) as error:
        print(f"check_lean: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
