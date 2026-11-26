# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/sealcheck.py: who can see the adaptive lock's real bodies.

A check of the Lean import graph, run by every `make` (PLAN.md,
"x-seal-lock"). The adaptive lock's real bodies, its program and the
proofs about them are concurrency/adaptive.lean; its clients are
proved against the abstract bodies and the contract
(concurrency/adaptive_spec.lean, adaptive_outlive.lean,
adaptive_contract.lean; model/Call.lean), which import nothing of
the real lock. A module that does not import concurrency.adaptive,
directly or through another module, cannot name a declaration of it:
no proof in it mentions an instruction of the lock, and lake does
not rebuild it when a body changes.

What it checks.

  - The contract's modules (SEALED below) do not reach the real
    bodies. No entry of the allow file excuses one.
  - Every other module that reaches them is in tools/sealcheck.allow
    with its kind and its reason. The kinds divide the list by what
    a change of the bodies behind the contract costs a module, as
    MEASURED (PLAN.md, "x-seal-lock": the real acquire given one
    more instruction, the contract's check passing again, and every
    module on the list built):
      family   the lock's own modules, proved of its real bodies,
               and the lending family, which imports them for its
               vocabulary (PEB-1098);
      carry    ROBUST, built again unchanged: it reads the program
               with the real bodies only through the contract and
               the constructed pc map;
      pc       FRAGILE, failed: it names a pc or a length of the
               inlined listing by its number, or holds the listing
               or the map written out;
      below    not measured: it imports a module of kind pc, which
               did not build; its reason says what it reads.
  - An entry of the allow file that names no module, or a module
    that does not reach the real bodies, fails the check, as the
    census's and the stub check's stale entries do.

The graph is read from the `import` lines at the head of every .lean
file of the tree (not from lake: no Lean process runs, so the check
runs beside a build and under NOCHECK=1). A module is its file's
path with dots.

--list prints the modules that reach the real bodies, each with its
kind: what a change to a real body rebuilds.

Usage: python3 -I tools/sealcheck.py [--list]
"""

import collections
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOW = os.path.join(ROOT, "tools", "sealcheck.allow")

# The module with the real bodies.
REAL = "concurrency.adaptive"

# The contract: the abstract bodies, the lock's words, the two sides'
# statements, the composition theorem and the flag's vocabulary.
# None may reach REAL.
SEALED = [
    "model.Call",
    "model.Flag",
    "concurrency.adaptive_words",
    "concurrency.adaptive_spec",
    "concurrency.adaptive_outlive",
    "concurrency.adaptive_contract",
]

KINDS = ["family", "carry", "pc", "below"]

SKIP_DIRS = {".lake", "build", ".git"}


def fail(msgs):
    for m in msgs:
        print("sealcheck: FAIL: " + m)
    sys.exit(1)


def imports_of(path):
    """The modules a file's head imports."""
    out = []
    in_comment = False
    for line in open(path, encoding="utf-8"):
        s = line.strip()
        if in_comment:
            if "-/" in s:
                in_comment = False
            continue
        if not s or s.startswith("--"):
            continue
        if s.startswith("/-"):
            if "-/" not in s[2:]:
                in_comment = True
            continue
        m = re.match(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)", s)
        if m:
            out.append(m.group(1))
            continue
        if s.startswith("module") or s.startswith("prelude"):
            continue
        break
    return out


def graph():
    mods = {}
    for d, ds, fs in os.walk(ROOT):
        ds[:] = [x for x in ds if x not in SKIP_DIRS]
        for f in fs:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(d, f), ROOT)
                mods[rel[:-5].replace(os.sep, ".")] = imports_of(os.path.join(d, f))
    return mods


def reaches(mods, target):
    """The modules that import `target`, directly or through others."""
    rev = collections.defaultdict(set)
    for m, imps in mods.items():
        for i in imps:
            rev[i].add(m)
    seen, todo = set(), [target]
    while todo:
        for y in rev[todo.pop()]:
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def read_allow():
    allow = {}
    bad = []
    for n, line in enumerate(open(ALLOW, encoding="utf-8"), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 2)
        if len(parts) < 3 or parts[0] not in KINDS:
            bad.append(f"tools/sealcheck.allow:{n}: want `KIND MODULE reason`, KIND one of {' '.join(KINDS)}")
            continue
        if parts[1] in allow:
            bad.append(f"tools/sealcheck.allow:{n}: {parts[1]} is named twice")
        allow[parts[1]] = (parts[0], parts[2])
    return allow, bad


def main():
    mods = graph()
    allow, bad = read_allow()
    if REAL not in mods:
        bad.append(f"no module {REAL}")
    for m in SEALED:
        if m not in mods:
            bad.append(f"the contract's module {m} is not in the tree")
    if bad:
        fail(bad)
    seen = reaches(mods, REAL)
    for m in SEALED:
        if m in seen or m == REAL:
            bad.append(f"{m} is the contract's and imports the real bodies ({REAL}); "
                       "no entry of the allow file excuses it")
        if m in allow:
            bad.append(f"tools/sealcheck.allow names {m}, which is the contract's")
    for m in sorted(seen):
        if m not in allow and m not in SEALED:
            bad.append(f"{m} imports the real bodies ({REAL}), directly or through another module, "
                       "and tools/sealcheck.allow does not name it")
    for m in sorted(allow):
        if m not in mods:
            bad.append(f"tools/sealcheck.allow names {m}, which is no module of the tree (stale)")
        elif m not in seen:
            bad.append(f"tools/sealcheck.allow names {m}, which does not import the real bodies (stale)")
    if "--list" in sys.argv:
        for m in sorted(seen):
            print(f"{allow.get(m, ('?', ''))[0]:8} {m}")
    if bad:
        fail(bad)
    kinds = collections.Counter(allow[m][0] for m in seen)
    print(f"sealcheck: of {len(mods)} modules {len(seen)} import the adaptive lock's real bodies, each "
          f"named in tools/sealcheck.allow: {kinds['family']} of the lock's and the lending family, "
          f"{kinds['carry']} that read them through the contract alone, {kinds['pc']} that name a pc of "
          f"the inlined listing and {kinds['below']} that import one of those; the contract's "
          f"{len(SEALED)} modules import none")

if __name__ == "__main__":
    main()
