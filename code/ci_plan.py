#!/usr/bin/env python3
"""Plan, run and record the Lean checks of continuous integration, so that no module is built again on content that
already passed.

Every module of the libraries in lakefile.toml has a fingerprint: the SHA-256 of the toolchain, the dependency pins
(lake-manifest.json), the requirements and Lean options of lakefile.toml, the module's name and text, and the
fingerprints of the project modules it imports. A ledger kept in the GitHub Actions cache records the fingerprints
of the modules that built, with the options of lakefile.toml (warnings are errors, so `sorry` fails), and passed the
static check below. A module whose fingerprint is in the ledger is not built again; a lost ledger costs a rebuild,
never a skipped check.

Modules are grouped in units that are built together: the files of one result folder results/<Family>/<Rid>/, one
circuit with its accuracy module (Circuits.<C> and Accuracy.<C>), and every other module on its own. A module
imported from another unit is a base module. The base job builds the base modules that the selected units need, and
then the shard jobs build the units, each on a copy of the base build, so that no shared module is compiled twice in
one run. The aggregating roots (OpenTanuki, Catalogue, Results, Circuits, Accuracy, Tests) import thousands of
modules and are not built; the static check instead requires every import of every module to name a module of the
repository or of a dependency.

A run checks at most --base-modules pending base modules and --shards shards of at most --shard-modules modules,
modules affected by the pushed commits first; the rest stays pending for the next run, which the schedule starts.

    python3 code/ci_plan.py plan --ledger ledger --output plan.json [--changed-since REV]
    python3 code/ci_plan.py static plan.json
    python3 code/ci_plan.py build plan.json --part base --output results/base.json [--minutes 300]
    python3 code/ci_plan.py build plan.json --part 3 --output results/shard-3.json [--minutes 150]
    python3 code/ci_plan.py record plan.json --results results --ledger ledger

LAKE (default "lake") is the command that runs Lake, for example a wrapper that caps memory.
"""

import argparse
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parents[1]
FORMAT = 1
LEDGER_FILE = "passed.json"
# at most this many fingerprints stay in the ledger, newest last
LEDGER_LIMIT = 200_000
FORBIDDEN = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bdecide\s*\+\s*native\b", "decide +native"),
    (r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?axiom\b", "axiom declaration"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"@\[\s*extern\b", "extern"),
    (r"(?m)^\s*(?:@\[[^\]]*\]\s*)?unsafe\b", "unsafe declaration"),
    (r"\bofReduceBool\b", "Lean.ofReduceBool"),
    (r"\bmaxHeartbeats\s+0\b", "maxHeartbeats 0"),
    (r"\bmaxRecDepth\s+0\b", "maxRecDepth 0"),
]
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][\w.'«»]*)", re.M)
UNIT_RESULT = re.compile(r"^results/([^/]+)/([^/]+)/")
UNIT_CIRCUIT = re.compile(r"^(?:circuits/Circuits|accuracy/Accuracy)/(C\d+)\.lean$")
BUILT = re.compile(r"^[✔⚠✖]\s*\[\d+/\d+\]\s+(Built|Replayed|Building)\s+([^\s:]+)")


# ---------------------------------------------------------------- the modules of the repository

def lean_libs(config):
    libs = []
    for lib in config.get("lean_lib", []):
        name = lib["name"]
        roots = lib.get("roots", [name])
        globs = lib.get("globs", [])
        libs.append({"name": name, "src": lib.get("srcDir", "."), "roots": roots, "globs": globs})
    return libs


def glob_matches(glob, module):
    if glob.endswith(".+"):
        return module.startswith(glob[:-2] + ".")
    if glob.endswith(".*"):
        return module == glob[:-2] or module.startswith(glob[:-2] + ".")
    return module == glob


def is_local(lib, module):
    # Lake counts a module as part of a library when a root is a prefix of it or a glob matches it
    return (any(module == r or module.startswith(r + ".") for r in lib["roots"])
            or any(glob_matches(g, module) for g in lib["globs"]))


def tracked_lean_files(root):
    out = subprocess.run(["git", "-C", str(root), "ls-files", "-z", "--", "*.lean"], check=True,
                         capture_output=True).stdout.decode()
    return [p for p in out.split("\0") if p]


def strip_comments(text):
    """The text without Lean comments (nested block comments, docstrings, and line comments) or string literals."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""')
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def unit_of(path, module):
    m = UNIT_RESULT.match(path)
    if m:
        return f"results/{m[1]}/{m[2]}"
    m = UNIT_CIRCUIT.match(path)
    if m:
        return f"circuit/{m[1]}"
    return module


class Repository:
    def __init__(self, root=ROOT):
        self.root = Path(root)
        config = tomllib.loads((self.root / "lakefile.toml").read_text(encoding="utf-8"))
        self.libs = lean_libs(config)
        self.roots = {r for lib in self.libs for r in lib["roots"]}
        settings = {"require": config.get("require", []),
                    "options": [(lib["name"], lib.get("moreLeanArgs", []), lib.get("leanOptions", {}))
                                for lib in config.get("lean_lib", [])]}
        h = hashlib.sha256()
        for part in ((self.root / "lean-toolchain").read_bytes(), (self.root / "lake-manifest.json").read_bytes(),
                     json.dumps(settings, sort_keys=True).encode()):
            h.update(hashlib.sha256(part).digest())
        self.settings = h.hexdigest()
        self.path, self.text, self.unlisted = {}, {}, []
        for path in tracked_lean_files(self.root):
            top, _, rest = path.partition("/")
            lib = next((l for l in self.libs if l["src"] == top), None)
            if lib is None or not rest:
                continue
            module = rest[:-len(".lean")].replace("/", ".")
            if not is_local(lib, module):
                self.unlisted.append(path)
                continue
            self.path[module] = path
            self.text[module] = (self.root / path).read_bytes()
        self.imports = {m: IMPORT.findall(t.decode("utf-8", "replace")) for m, t in self.text.items()}
        self.deps = {m: sorted({d for d in imps if d in self.path}) for m, imps in self.imports.items()}
        self.unit = {m: unit_of(p, m) for m, p in self.path.items()}
        importers = defaultdict(set)
        for m, ds in self.deps.items():
            if m in self.roots:
                continue
            for d in ds:
                importers[d].add(m)
        self.importers = importers
        self._fp = {}
        self._closure = {}
        self._base = {}

    def fingerprint(self, module):
        if module in self._fp:
            return self._fp[module]
        stack, order = [module], []
        while stack:
            m = stack.pop()
            if m in self._fp or m in order:
                continue
            order.append(m)
            stack.extend(d for d in self.deps[m] if d not in self._fp)
        for m in reversed(order):
            if m in self._fp:
                continue
            missing = [d for d in self.deps[m] if d not in self._fp]
            if missing:
                # a dependency later in the order; compute it first
                for d in missing:
                    self.fingerprint(d)
            h = hashlib.sha256()
            h.update(self.settings.encode())
            h.update(m.encode() + b"\0")
            h.update(hashlib.sha256(self.text[m]).digest())
            for d in self.deps[m]:
                h.update(self._fp[d].encode())
            self._fp[m] = h.hexdigest()
        return self._fp[module]

    def is_base(self, module):
        if module not in self._base:
            self._base[module] = any(self.unit[i] != self.unit[module] for i in self.importers.get(module, ()))
        return self._base[module]

    def closure_of(self, module):
        """The module and every project module it imports, directly or not."""
        if module not in self._closure:
            order, stack = [], [module]
            while stack:
                m = stack.pop()
                if m in self._closure or m in order:
                    continue
                order.append(m)
                stack.extend(d for d in self.deps[m] if d not in self._closure)
            # dependencies come after their importers in this order, so build the sets from the end
            for m in reversed(order):
                if m not in self._closure:
                    s = {m}
                    for d in self.deps[m]:
                        s |= self.closure_of(d) if d not in self._closure else self._closure[d]
                    self._closure[m] = frozenset(s)
        return self._closure[module]

    def closure(self, modules):
        out = set()
        for m in modules:
            out |= self.closure_of(m)
        return out

    def dependents(self, modules):
        """The given modules and every module that imports one of them, directly or not."""
        reverse = defaultdict(set)
        for m, ds in self.deps.items():
            for d in ds:
                reverse[d].add(m)
        seen, stack = set(), list(modules)
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            seen.add(m)
            stack.extend(reverse[m])
        return seen

    def static_problems(self, modules):
        """Forbidden constructs in the given modules, and imports of any module that name no module."""
        problems = []
        for path in self.unlisted:
            problems.append(f"{path}: no library of lakefile.toml includes this module (add its family to the globs)")
        prefixes = {r.split(".")[0] for r in self.roots} | {m.split(".")[0] for m in self.path}
        for m, imps in self.imports.items():
            for d in imps:
                if d not in self.path and d.split(".")[0] in prefixes and not d.startswith("Mathlib"):
                    problems.append(f"{self.path[m]}: imports {d}, which is not a module of the repository")
        for m in modules:
            code = strip_comments(self.text[m].decode("utf-8", "replace"))
            for pattern, name in FORBIDDEN:
                if re.search(pattern, code):
                    problems.append(f"{self.path[m]}: uses {name}")
        return problems


# ---------------------------------------------------------------- the ledger

def read_ledger(directory):
    path = Path(directory) / LEDGER_FILE
    if not path.is_file():
        return []
    data = json.loads(path.read_text())
    return data.get("passed", []) if data.get("format") == FORMAT else []


def write_ledger(directory, passed):
    Path(directory).mkdir(parents=True, exist_ok=True)
    seen, out = set(), []
    for fp in reversed(passed):
        if fp not in seen:
            seen.add(fp)
            out.append(fp)
    out = list(reversed(out))[-LEDGER_LIMIT:]
    (Path(directory) / LEDGER_FILE).write_text(json.dumps({"format": FORMAT, "passed": out}) + "\n")


# ---------------------------------------------------------------- plan

def changed_files(since):
    if not since or set(since) == {"0"}:
        return set()
    run = subprocess.run(["git", "-C", str(ROOT), "diff", "--name-only", since, "HEAD"], capture_output=True,
                         text=True)
    return set(run.stdout.split()) if run.returncode == 0 else set()


def plan(args):
    repo = Repository()
    passed = set(read_ledger(args.ledger))
    modules = sorted(m for m in repo.path if m not in repo.roots)
    fp = {m: repo.fingerprint(m) for m in modules}
    pending = {m for m in modules if fp[m] not in passed}
    files = changed_files(args.changed_since)
    changed = {m for m in modules if repo.path[m] in files}
    affected = pending & repo.dependents(changed)

    def priority(m):
        return (m not in affected, repo.path[m])

    base_pending = sorted((m for m in pending if repo.is_base(m)), key=priority)
    # the base modules checked in this run: within the budget, and every pending base module they import
    chosen_base = set()
    for m in base_pending:
        need = {d for d in repo.closure([m]) if d in pending and repo.is_base(d)} - chosen_base
        if len(chosen_base) + len(need) > args.base_modules and chosen_base:
            continue
        chosen_base |= need
    blocked_base = set(base_pending) - chosen_base
    units = defaultdict(list)
    for m in pending:
        if not repo.is_base(m):
            units[repo.unit[m]].append(m)
    ready = []
    for unit, members in units.items():
        bases = {d for d in repo.closure(members) if repo.is_base(d)}
        if bases & blocked_base:
            continue
        cost = sum(len(repo.text[m]) for m in members)
        ready.append((min(priority(m) for m in members), unit, sorted(members), cost))
    ready.sort()
    shards, loads = [], []
    taken = 0
    for _, unit, members, cost in ready:
        if taken + len(members) > args.shards * args.shard_modules:
            break
        # the shard with the smallest load that still has room
        open_shards = [k for k in range(len(shards)) if len(shards[k]) + len(members) <= args.shard_modules]
        if len(shards) < args.shards:
            open_shards.append(len(shards))
        if not open_shards:
            break
        k = min(open_shards, key=lambda j: loads[j] if j < len(loads) else 0)
        if k == len(shards):
            shards.append([])
            loads.append(0)
        shards[k].extend(members)
        loads[k] += cost
        taken += len(members)
    shard_modules = [m for s in shards for m in s]
    base_targets = sorted({d for d in repo.closure(shard_modules + sorted(chosen_base)) if repo.is_base(d)}
                          | chosen_base)
    key = hashlib.sha256(json.dumps([fp[m] for m in base_targets]).encode()).hexdigest()[:32]
    result = {
        "format": FORMAT,
        "settings": repo.settings,
        "fingerprints": {m: fp[m] for m in set(base_targets) | set(shard_modules)},
        "pending_base": sorted(chosen_base),
        "base": base_targets,
        "base_key": key,
        "shards": [sorted(s) for s in shards],
        "remaining": len(pending) - len(chosen_base) - len(shard_modules),
        "static": sorted(chosen_base) + shard_modules,
    }
    Path(args.output).write_text(json.dumps(result, indent=1) + "\n")
    summary = (f"{len(modules)} modules, {len(pending)} pending ({len(affected)} affected by the pushed commits); "
               f"this run: {len(chosen_base)} base modules to check among {len(base_targets)} base targets, "
               f"{len(shard_modules)} modules in {len(shards)} shards; {result['remaining']} left for later runs")
    print(summary)
    out = os.environ.get("GITHUB_OUTPUT")
    if out:
        with open(out, "a") as f:
            f.write(f"base={'true' if base_targets else 'false'}\n")
            f.write(f"base_key={key}\n")
            f.write(f"shards={json.dumps(list(range(len(shards))))}\n")
            f.write(f"any={'true' if base_targets or shards else 'false'}\n")
    step = os.environ.get("GITHUB_STEP_SUMMARY")
    if step:
        with open(step, "a") as f:
            f.write(summary + "\n")


def static(args):
    repo = Repository()
    data = json.loads(Path(args.plan).read_text())
    problems = repo.static_problems(data["static"])
    for p in problems:
        print(f"::error::{p}")
    print(f"static check of {len(data['static'])} modules: {len(problems)} problems")
    return 1 if problems else 0


# ---------------------------------------------------------------- build

def build(args):
    data = json.loads(Path(args.plan).read_text())
    targets = data["base"] if args.part == "base" else data["shards"][int(args.part)]
    check = set(data["pending_base"]) if args.part == "base" else set(targets)
    lake = shlex.split(os.environ.get("LAKE", "lake"))
    seen, failed = set(), set()
    started = time.time()
    status, timed_out = 0, False
    # one Lake run builds all targets in parallel; a run cut off by the time limit loses nothing that it finished,
    # because the next run finds those modules built
    for k in range(0, len(targets), 400):
        batch = targets[k:k + 400]
        left = args.minutes * 60 - (time.time() - started)
        if left <= 60:
            timed_out = True
            break
        proc = subprocess.Popen([*lake, "build", *batch], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, bufsize=1)
        deadline = time.time() + left
        try:
            for line in proc.stdout:
                sys.stdout.write(line)
                m = BUILT.match(line.strip())
                if m:
                    (failed if m[1] == "Building" else seen).add(m[2])
                if time.time() > deadline:
                    timed_out = True
                    proc.kill()
                    break
        finally:
            code = proc.wait()
        if timed_out:
            break
        if code != 0:
            status = code
    if status == 0 and not timed_out:
        ok = sorted(check)
    else:
        # only the modules that this run built count; others are checked again later
        ok = sorted(m for m in check if m in seen and m not in failed)
    bad = sorted(m for m in check if m in failed)
    result = {"part": args.part, "passed": [data["fingerprints"][m] for m in ok], "failed": bad,
              "timed_out": timed_out, "status": status}
    Path(args.output).parent.mkdir(parents=True, exist_ok=True)
    Path(args.output).write_text(json.dumps(result) + "\n")
    print(f"{args.part}: {len(ok)} modules passed, {len(bad)} failed{', cut off by the time limit' if timed_out else ''}")
    for m in bad:
        print(f"::error::{m} failed to build")
    out = os.environ.get("GITHUB_OUTPUT")
    if out:
        with open(out, "a") as f:
            f.write(f"complete={'false' if timed_out else 'true'}\n")
    if bad or (status and not timed_out):
        return 1
    return 0


def record(args):
    passed = read_ledger(args.ledger)
    added = 0
    for path in sorted(Path(args.results).glob("**/*.json")):
        data = json.loads(path.read_text())
        added += len(data.get("passed", []))
        passed.extend(data.get("passed", []))
    write_ledger(args.ledger, passed)
    print(f"ledger: {added} fingerprints recorded, {len(set(passed))} in all")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    p = sub.add_parser("plan")
    p.add_argument("--ledger", required=True)
    p.add_argument("--output", required=True)
    p.add_argument("--changed-since")
    p.add_argument("--base-modules", type=int, default=1500)
    p.add_argument("--shards", type=int, default=24)
    p.add_argument("--shard-modules", type=int, default=150)
    s = sub.add_parser("static")
    s.add_argument("plan")
    b = sub.add_parser("build")
    b.add_argument("plan")
    b.add_argument("--part", required=True)
    b.add_argument("--output", required=True)
    b.add_argument("--minutes", type=float, default=300)
    r = sub.add_parser("record")
    r.add_argument("plan")
    r.add_argument("--results", required=True)
    r.add_argument("--ledger", required=True)
    args = ap.parse_args(argv)
    return {"plan": plan, "static": static, "build": build, "record": record}[args.command](args) or 0


if __name__ == "__main__":
    sys.exit(main())
