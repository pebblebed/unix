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
    MEASURED (PLAN.md, "x-seal-lock-2, piece 1": three changes, each
    with the contract's check passing again and every module on the
    list built: one instruction more at the head of the real
    acquire, one in the real release after its exchange, one in the
    middle of the acquire's loop):
      family   the lock's own modules, proved of its real bodies,
               and three of the lending family that are of them by
               what they say: lendlock_abs and lendlock_abs_step
               (the first lending listing over the present lock's
               abstract turnstile) and lendlock_text (the lending
               locks print as adaptive.c);
      carry    ROBUST, built again unchanged under all three: it
               reads the program with the real bodies only through
               the contract and the constructed pc map, and names
               no pc and no length of the inlined listing by its
               number (a pc is said by its image under the map, or,
               where a CPU is said to be AT it, by the forward map,
               model/CallAt.lean);
      table    GENERATED, AWAITS PIECE 2: it holds the inlined
               listing or the map written out, or a check cut in
               chunks by the listing's length, for the kernel's
               evaluation of an x86-TSO footprint. It fails under
               each change as it stands and is written again by one
               command, `python3 -I tools/ctab.py`, after which it
               and everything below it build. It is deleted when
               that footprint is taken from the abstract listing
               and the lock's own check (PLAN.md, "x-seal-lock",
               THE LIMIT (2); PEB-1125 piece 2);
      below    it imports a module of kind table and names no pc
               and no length itself: built as it stands under each
               change once the tables were written again.
    No module names a pc of the inlined listing by its number in a
    statement any more (the kind `pc` of x-seal-lock is empty and
    gone).
  - The lending bodies' side (LENDING below: lendlock2.lean, its
    bodies renamed apart, and the leaf that puts them behind the
    contract, adaptive_lending.lean) does not reach the real bodies
    either (Linear PEB-1098, stage one): it is the other pair of
    bodies behind the same contract, and at the switch
    concurrency/adaptive.lean's acquire and release ARE lendlock2's,
    so lendlock2 cannot stand on that module. No entry of the allow
    file excuses one.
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
# statements, the composition theorem with the forward map beside it,
# and the flag's vocabulary.
# None may reach REAL.
SEALED = [
    "model.Call",
    "model.CallAt",
    "model.Flag",
    "concurrency.adaptive_words",
    "concurrency.adaptive_spec",
    "concurrency.adaptive_outlive",
    "concurrency.adaptive_contract",
]

# The lending bodies and their leaf: the other bodies behind the
# contract. None may reach REAL.
LENDING = [
    "concurrency.lendlock2",
    "concurrency.lendlock2_apart",
    "concurrency.adaptive_lending",
]
KINDS = ["family", "carry", "table", "below"]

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
    for m in LENDING:
        if m not in mods:
            bad.append(f"the lending side's module {m} is not in the tree")
        if m in seen:
            bad.append(f"{m} is of the lending bodies and imports the present real ones ({REAL}); "
                       "no entry of the allow file excuses it")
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
          f"{kinds['carry']} that read them through the contract and its pc map alone and name no pc "
          f"of the inlined listing, {kinds['table']} of the generated tables of the listing and the map "
          f"(four modules and their printer; tools/ctab.py writes them again; x86-TSO, awaiting its statement on the lock's side) "
          f"and {kinds['below']} that import one of those; the contract's {len(SEALED)} modules import none, "
          f"nor do the {len(LENDING)} of the lending bodies behind it")

if __name__ == "__main__":
    main()
