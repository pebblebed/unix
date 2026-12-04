# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/sealcheck.py: who can see the adaptive lock's real bodies.

A check of the Lean import graph, run by every `make` (PLAN.md,
"x-seal-lock"). The adaptive lock's clients are proved against the
abstract bodies and the contract (concurrency/adaptive_spec.lean,
adaptive_outlive.lean, adaptive_contract.lean; model/Call.lean),
which import nothing of any real lock. A module that does not import
a module, directly or through another, cannot name a declaration of
it: no proof in it mentions an instruction of that lock, and lake
does not rebuild it when a body changes.

TWO PAIRS OF REAL BODIES stand behind the contract, and since the
lending switch (Linear PEB-1099, S5) the rule is turned round:

  the kernel's   concurrency/lendlock2.lean, the lending lock: what
                 concurrency/lendlock2.c is printed from and the
                 kernel links. Before the switch these were the
                 side that had to stay clear of the lock's bodies;
                 now they ARE the lock's bodies, and it is who
                 reaches THEM that is listed.
  the previous   concurrency/adaptive.lean, the lock the kernel
                 linked until the switch, with the first-in-first-
                 out turnstile. It emits nothing since. It stays as
                 a model, because the clients' x86-TSO theorems and
                 the lock's own bounds under x86-TSO are of the
                 program with THESE bodies and are not carried to
                 the lending ones (PEB-1125, part 2; PEB-1140). A
                 module on this list says nothing of the kernel's
                 lock.

What it checks.

  - The contract's modules (SEALED below) reach neither pair. No
    entry of the allow file excuses one.
  - The kernel's bodies and their leaf (LENDING below: lendlock2,
    its bodies renamed apart, adaptive_lending) do not reach the
    previous bodies. No entry excuses one.
  - Every module that reaches the KERNEL'S bodies is either of the
    lock's own family, by its name (FAMILY below: a module of
    concurrency/ whose name begins lendlock2, gatelock,
    adaptive_lending or adaptive_gate, or is lendlock_text), or is
    named in the allow file's `[kernel]` part with its kind and
    reason:
      carry    a client's theorems at the lending bodies (the
               `*_lend` modules, PEB-1099, S4b): it reads the
               program with the kernel's bodies only through the
               lending contract (lending_client, lending_frame) and
               the constructed pc map, and names no pc and no
               length of the inlined listing by its number. BY
               READING, not measured: the previous list's carries
               were built again under three changes of their
               bodies; no change of the lending bodies has been
               made to build these under;
      below    it imports a carry and restates or composes its
               theorems; names no pc itself.
  - Every module that reaches the PREVIOUS bodies is named in the
    allow file's `[previous]` part with its kind and reason. The
    kinds divide that list by what a change of those bodies behind
    the contract cost a module, as MEASURED while they were the
    kernel's (PLAN.md, "x-seal-lock-2, piece 1": three changes,
    each with the contract's check passing again and every module
    on the list built: one instruction more at the head of the
    acquire, one in the release after its exchange, one in the
    middle of the acquire's loop):
      family   that lock's own modules, proved of its bodies, and
               three of the lending family that are of them by
               what they say: lendlock_abs and lendlock_abs_step
               (the first lending listing over that lock's abstract
               turnstile) and lendlock_text (the lending locks'
               acquire and release print the C that lock's did);
      carry    ROBUST, built again unchanged under all three: it
               reads the program with those bodies only through
               the contract and the constructed pc map, and names
               no pc and no length of the inlined listing by its
               number (a pc is said by its image under the map, or,
               where a CPU is said to be AT it, by the forward map,
               model/CallAt.lean);
      table    GENERATED: it holds the inlined listing or the map
               written out, or a check cut in chunks by the
               listing's length, for the kernel's evaluation of an
               x86-TSO footprint. It failed under each change as it
               stood and is written again by one command,
               `python3 -I tools/ctab.py`. It is deleted when that
               footprint is taken from the abstract listing and the
               lock's own check (PLAN.md, "x-seal-lock", THE LIMIT
               (2); PEB-1125 piece 2), which is also what would
               carry the x86-TSO theorems to the lending bodies;
      below    it imports a module of kind table and names no pc
               and no length itself.
    Three carries of the `[kernel]` part are on this list too
    (files.calls_fdg_inv_lend, vm.cow_tlb_lend,
    memory_management.slab_alloc.slab_lend): each reaches the
    previous bodies only because a lemma of the abstract program
    it uses sits in a module that imports them, and its entry says
    which.
  - An entry of the allow file that names no module, or a module
    that does not reach the bodies its part is of, fails the check,
    as the census's and the stub check's stale entries do.

The graph is read from the `import` lines at the head of every .lean
file of the tree (not from lake: no Lean process runs, so the check
runs beside a build and under NOCHECK=1). A module is its file's
path with dots.

--list prints the modules that reach each pair of bodies, each with
its kind: what a change to a real body rebuilds.

Usage: python3 -I tools/sealcheck.py [--list]
"""

import collections
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOW = os.path.join(ROOT, "tools", "sealcheck.allow")

# The kernel's real bodies (the lending lock) and the previous ones.
KERNEL = "concurrency.lendlock2"
PREVIOUS = "concurrency.adaptive"

# The contract: the abstract bodies, the lock's words, the two sides'
# statements, the composition theorem with the forward map beside it,
# and the flag's vocabulary.
# None may reach either pair of real bodies.
SEALED = [
    "model.Call",
    "model.CallAt",
    "model.Flag",
    "concurrency.adaptive_words",
    "concurrency.adaptive_spec",
    "concurrency.adaptive_outlive",
    "concurrency.adaptive_contract",
]

# The kernel's bodies and their leaf. None may reach PREVIOUS.
LENDING = [
    "concurrency.lendlock2",
    "concurrency.lendlock2_apart",
    "concurrency.adaptive_lending",
]

# The lending lock's own family, by name: proved of its bodies, or
# built on them (the gate-word models, PEB-1144).
FAMILY = ("concurrency.lendlock2_", "concurrency.gatelock", "concurrency.adaptive_lending",
          "concurrency.adaptive_gate")
FAMILY_EXACT = ("concurrency.lendlock_text",)

KINDS = {"previous": ["family", "carry", "table", "below"], "kernel": ["carry", "below"]}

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
    """The allow file's two parts, each {module: (kind, reason)}."""
    allow = {"previous": {}, "kernel": {}}
    bad = []
    part = None
    for n, line in enumerate(open(ALLOW, encoding="utf-8"), 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line in ("[previous]", "[kernel]"):
            part = line[1:-1]
            continue
        if part is None:
            bad.append(f"tools/sealcheck.allow:{n}: an entry before `[kernel]` or `[previous]`")
            continue
        parts = line.split(None, 2)
        if len(parts) < 3 or parts[0] not in KINDS[part]:
            bad.append(f"tools/sealcheck.allow:{n}: want `KIND MODULE reason`, KIND one of "
                       f"{' '.join(KINDS[part])} in [{part}]")
            continue
        if parts[1] in allow[part]:
            bad.append(f"tools/sealcheck.allow:{n}: {parts[1]} is named twice in [{part}]")
        allow[part][parts[1]] = (parts[0], parts[2])
    return allow, bad


def family(m):
    return m.startswith(FAMILY) or m in FAMILY_EXACT


def main():
    mods = graph()
    allow, bad = read_allow()
    for root in (KERNEL, PREVIOUS):
        if root not in mods:
            bad.append(f"no module {root}")
    for m in SEALED:
        if m not in mods:
            bad.append(f"the contract's module {m} is not in the tree")
    if bad:
        fail(bad)
    seen = {"kernel": reaches(mods, KERNEL), "previous": reaches(mods, PREVIOUS)}
    what = {"kernel": f"the kernel's real bodies ({KERNEL})", "previous": f"the previous real bodies ({PREVIOUS})"}
    for part in ("kernel", "previous"):
        root = KERNEL if part == "kernel" else PREVIOUS
        for m in SEALED:
            if m in seen[part] or m == root:
                bad.append(f"{m} is the contract's and imports {what[part]}; no entry of the allow file excuses it")
            if m in allow[part]:
                bad.append(f"tools/sealcheck.allow names {m}, which is the contract's")
    for m in LENDING:
        if m not in mods:
            bad.append(f"the kernel's bodies' module {m} is not in the tree")
        if m in seen["previous"]:
            bad.append(f"{m} is of the kernel's bodies and imports the previous ones ({PREVIOUS}); "
                       "no entry of the allow file excuses it")
    for m in sorted(seen["kernel"]):
        if family(m):
            if m in allow["kernel"]:
                bad.append(f"tools/sealcheck.allow names {m} in [kernel], which is of the lock's family by its name")
        elif m not in allow["kernel"] and m not in SEALED:
            bad.append(f"{m} imports {what['kernel']}, directly or through another module; it is not of the "
                       "lock's family by its name and tools/sealcheck.allow's [kernel] part does not name it")
    for m in sorted(seen["previous"]):
        if m not in allow["previous"] and m not in SEALED:
            bad.append(f"{m} imports {what['previous']}, directly or through another module, "
                       "and tools/sealcheck.allow's [previous] part does not name it")
    for part in ("kernel", "previous"):
        for m in sorted(allow[part]):
            if m not in mods:
                bad.append(f"tools/sealcheck.allow names {m} in [{part}], which is no module of the tree (stale)")
            elif m not in seen[part]:
                bad.append(f"tools/sealcheck.allow names {m} in [{part}], which does not import {what[part]} (stale)")
    if "--list" in sys.argv:
        for part in ("kernel", "previous"):
            for m in sorted(seen[part]):
                kind = "family" if part == "kernel" and family(m) else allow[part].get(m, ("?", ""))[0]
                print(f"{part:8} {kind:8} {m}")
    if bad:
        fail(bad)
    fam = sum(1 for m in seen["kernel"] if family(m))
    kk = collections.Counter(allow["kernel"][m][0] for m in seen["kernel"] if not family(m))
    kp = collections.Counter(allow["previous"][m][0] for m in seen["previous"])
    both = sorted(m for m in seen["kernel"] & seen["previous"])
    print(f"sealcheck: of {len(mods)} modules {len(seen['kernel'])} import the kernel's real bodies (the lending "
          f"lock): {fam} of its own family, {kk['carry']} clients' carries through the lending contract and "
          f"{kk['below']} above them, each named in tools/sealcheck.allow; {len(seen['previous'])} import the "
          f"previous bodies, a model since the lending switch, each named: {kp['family']} of that lock's "
          f"family, {kp['carry']} carries, {kp['table']} generated tables and {kp['below']} above those; "
          f"{len(both)} are on both lists; the contract's {len(SEALED)} modules import neither, and the "
          f"kernel's bodies and their leaf do not import the previous ones")

if __name__ == "__main__":
    main()
