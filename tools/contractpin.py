# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/contractpin.py: the adaptive lock's contract is what is recorded.

A check run by every `make` after the proofs (PLAN.md, "x-seal-lock").
The lock's clients are proved against a contract and not against the
lock's bodies, so that the bodies can change behind it with no client
proved again. That holds while the contract's statements stand; this
check fails the build when one of them is not what
concurrency/adaptive_contract.pin records.

What is pinned (WHAT below), as it elaborated and not as it was
typed, printed by tools/contractpin/Print.lean from the built .olean
files:

  - the abstract bodies and the lock's own names
    (concurrency/adaptive_spec.lean: absAcquire, absRelease,
    privateWords, privateLocals, lockKeep);
  - every declaration of concurrency/adaptive_outlive.lean and
    concurrency/adaptive_contract.lean: the structures (Sites,
    Callee, Caller, Section, Sections, Behind, Lending,
    LendingOwes), the definitions they are stated with, and each
    theorem's statement (acquire_step, release_step, owner_step,
    Sections.owns, Sections.mutex, Behind.client, ...);
  - model/Call.lean's definitions (Spec, Contract, inline, phi, ok,
    respects' map) and the statements of its composition theorem in
    its three forms (simOK_inline, refines, simOK_inline_of) and of
    the tabulated map's equation (phiT_eq);
  - model/CallAt.lean's forward map (psi), by which a statement
    says the one pc of the inlined program a client's own
    instruction stands at (PLAN.md, "x-seal-lock-2, piece 1").

A theorem is pinned by its statement and the axioms its proof rests
on, never the proof itself (the composition theorem's are propext
and Quot.sound, and a client's carry takes no more from it); a
definition by its type and value; each with a hash of the terms, and the file
ends with one hash of every declaration of the tree those are stated
with (model/Lang.lean's statements and their compilation,
model/Sem.lean's steps, model/Refine.lean's simOK), so a change
beneath the contract's words is a change of the pin too. Nothing of
concurrency/adaptive.lean is read: the real bodies, their maps and
the proof that they meet the contract (adaptive_call.lean's
lockContract_ok) may change freely.

Why a printed file compared, as the emitted C is: the diff a change
makes is the statement that changed, read by whoever decides it; and
the recorded file changes only by an edit in the same commit.

To change the contract on purpose: python3 -I tools/contractpin.py
--write, read the diff of concurrency/adaptive_contract.pin, and
commit it with the change and the PLAN.md entry that decides it.

It needs the build's .olean files and runs `lean` with LEAN_PATH
set, not lake, as the census does. A new toolchain may print a term
differently; the hashes then say whether a statement moved or only
its printing.

Usage: python3 -I tools/contractpin.py [--check | --write]
"""

import difflib
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PRINT = os.path.join(ROOT, "tools", "contractpin", "Print.lean")
OLEAN = os.path.join(ROOT, ".lake", "build", "lib", "lean")
PIN = os.path.join(ROOT, "concurrency", "adaptive_contract.pin")

S = "Concurrency.Adaptive.Spec."
C = "Model.Call.Contract."
WHAT = [
    "concurrency.adaptive_spec=" + ",".join(S + n for n in
                                            ["absAcquire", "absRelease", "privateWords", "privateLocals",
                                             "lockKeep"]),
    "concurrency.adaptive_outlive",
    "concurrency.adaptive_contract",
    "model.Call+" + ",".join(C + n for n in ["simOK_inline", "refines", "simOK_inline_of", "phiT_eq"]),
    "model.CallAt",
]

HEAD = """\
# concurrency/adaptive_contract.pin: the adaptive lock's contract, as
# it elaborated. Written by `python3 -I tools/contractpin.py --write`
# and compared by every `make`; do not edit by hand. A change here is
# a change of what every client of the lock is proved against: it is
# made on purpose, with its PLAN.md entry, in one commit.
"""


def fail(msg):
    print("contractpin: FAIL: " + msg)
    sys.exit(1)


def printed():
    env = dict(os.environ)
    env["LEAN_PATH"] = OLEAN
    env["LEAN_NUM_THREADS"] = "1"
    r = subprocess.run(["lean", "--run", PRINT] + WHAT, capture_output=True, text=True, env=env, cwd=ROOT)
    if r.returncode != 0 or not r.stdout.strip():
        fail("tools/contractpin/Print.lean did not run (is the tree built?):\n" + r.stdout + r.stderr)
    return HEAD + "\n" + r.stdout


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
    if mode not in ("--check", "--write"):
        fail("usage: tools/contractpin.py [--check | --write]")
    now = printed()
    n = now.count("\n  -- ")
    if mode == "--write":
        with open(PIN, "w", encoding="utf-8") as f:
            f.write(now)
        print(f"contractpin: wrote {os.path.relpath(PIN, ROOT)}: {n} declarations")
        return
    if not os.path.exists(PIN):
        fail(f"no {os.path.relpath(PIN, ROOT)}")
    old = open(PIN, encoding="utf-8").read()
    if old != now:
        rel = os.path.relpath(PIN, ROOT)
        sys.stdout.writelines(difflib.unified_diff(old.splitlines(True), now.splitlines(True),
                                                   rel, "the contract as built"))
        fail(f"the adaptive lock's contract is not what {rel} records. If the change is meant, it is a "
             "decision: tools/contractpin.py --write, and commit the file with its PLAN.md entry")
    tail = now.strip().splitlines()[-1]
    rest = tail.split("stated with ")[1].split(" declarations")[0]
    print(f"contractpin: the adaptive lock's contract is as recorded: {n} declarations of "
          f"concurrency/adaptive_contract.pin, stated with {rest} more of the tree, by statement and hash")


if __name__ == "__main__":
    main()
