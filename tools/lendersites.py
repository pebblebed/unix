# Copyright 2026 Pebblebed Management Company, LLC.
"""tools/lendersites.py: the lender's bracket is the only way in.

A lender's requeue takes a run-queue lock masked, with its CPU's
word ccb.lender set, by three lines of trusted C
(scheduler/lender_prims.h, lender_requeue: lender_enter, the emitted
sched_requeue_lent, lender_leave; Linear PEB-1099, S6; PEB-1165).
The bracket is in no listing and no theorem. This check, a step of
every `make`, reads the kernel's C for what would otherwise be read
by eye: that nothing goes round it.

What it reads: every .c and .h file of the tree outside user/,
test/, tools/ and build/, comments and string literals blanked.

What it checks.

  - sched_requeue_lent( appears four times and no more: its
    prototype in scheduler/runqueue.h, its prototype and its
    definition in scheduler/runqueue3.c, and ONE call, in
    scheduler/lender_prims.h.
  - lender_requeue( appears three times: its definition in
    lender_prims.h, one call in scheduler/runqueue3.c (the emitted
    relevel) and one in arch/x86_64/boot/start.c (the boot's
    requeue exercise).
  - lender_enter( and lender_leave( appear in lender_prims.h alone,
    each defined once and called once.
  - A member named `lender` is named in lender_prims.h (the three
    reads and the two stores), declared in scheduler/ccb.h, read
    once in concurrency/lockorder.c, and nowhere else. No text but
    lender_prims.h has `lender =`.

  - Since the requeue counts the loans it takes back (Linear
    PEB-1099, S6) and marks a runner it cannot requeue (PEB-1169):
    sched_mark_runner( and lend_back_panic( are each defined in
    lender_prims.h and called once, in scheduler/runqueue3.c (the
    emitted relevel and requeue); a member `qback` is named once in
    runqueue3.c (the requeue's add under the queue's lock) and
    twice in scheduler/sched.c (sched_enqueue_home's read and its
    clear); `qback_hw` three times, in sched.c alone. The look's
    count `look_sends` is added to in lender_prims.h alone and read
    in sched.c; its off-switch `sched_look_off` is read in
    lender_prims.h, defined in sched.c, and named in
    arch/x86_64/boot/start.c twice (the boot word "nolook" that
    sets it, and the judge's line that prints it), nowhere else.
  - Since the limit on loans taken back is a figure (LEND_BACK_MAX,
    1 since 2026-12-09): the word that sets a boot apart from it,
    `sched_loans_by_hand`, is read once in lender_prims.h (the
    panic's test), defined in sched.c, declared in sched.h, and
    named once in start.c (the boot word "requeue" that sets it),
    nowhere else.
  - Since the pick limited by level (Linear PEB-726): the word that
    sets a boot apart from "a pinned thread is of level 0",
    `sched_pins_below_top`, is read once in sched.c
    (thread_create_pinned's panic) and defined there, declared in
    sched.h, and stored at the four boot
    words of the exercises that pin below level 0 in start.c,
    nowhere else.

What a passing run does NOT show: that the bracket masks (the two
functions' own text, read; the lock-order checker panics on a
lender's run-queue acquire with interrupts on, at a hop); that a
function pointer or a macro does not reach one of these names (the
tree has neither for them, by this same reading of names); and
anything of the object code.

Its one line when it passes:

  lendersites: sched_requeue_lent is called by lender_requeue alone,
  lender_requeue by the emitted relevel and the boot's exercise, and
  ccb.lender is written by the bracket alone

Usage: python3 -I tools/lendersites.py
"""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP = {"user", "test", "tools", "build", ".lake", ".git"}
PRIMS = "scheduler/lender_prims.h"


def blank(text):
    """Comments and string literals replaced by spaces, newlines kept."""
    out = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            out.append(re.sub(r"[^\n]", " ", text[i:j]))
            i = j
        elif text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"' or c == "'":
            j = i + 1
            while j < n and text[j] != c:
                j += 2 if text[j] == "\\" else 1
            out.append(c + " " * (j - i - 1) + c)
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def sources():
    files = {}
    for d, ds, fs in os.walk(ROOT):
        ds[:] = sorted(x for x in ds if not (d == ROOT and x in SKIP) and x not in (".lake", ".git"))
        for f in sorted(fs):
            if f.endswith((".c", ".h")):
                rel = os.path.relpath(os.path.join(d, f), ROOT)
                files[rel] = blank(open(os.path.join(d, f), encoding="utf-8").read())
    return files


def count(files, pattern):
    """{file: occurrences} of a regular expression."""
    got = {}
    for f, t in files.items():
        n = len(re.findall(pattern, t))
        if n:
            got[f] = n
    return got


def main():
    files = sources()
    bad = []
    if PRIMS not in files:
        print(f"lendersites: FAIL: no {PRIMS}: nothing was read")
        sys.exit(1)

    def want(what, pattern, expected):
        got = count(files, pattern)
        if got != expected:
            bad.append(f"{what}: found {got or 'nowhere'}, want {expected}")

    want("sched_requeue_lent(", r"\bsched_requeue_lent\s*\(",
         {"scheduler/runqueue.h": 1, "scheduler/runqueue3.c": 2, PRIMS: 1})
    want("lender_requeue(", r"\blender_requeue\s*\(",
         {PRIMS: 1, "scheduler/runqueue3.c": 1, "arch/x86_64/boot/start.c": 1})
    want("lender_enter(", r"\blender_enter\s*\(", {PRIMS: 2})
    want("lender_leave(", r"\blender_leave\s*\(", {PRIMS: 2})
    want("a member `lender`", r"(->|\.)\s*lender\b", {PRIMS: 4, "concurrency/lockorder.c": 1})
    want("a store `lender =`", r"\blender\s*=(?!=)", {PRIMS: 2})
    want("the declaration `uint64_t lender;`", r"\buint64_t\s+lender\s*;", {"scheduler/ccb.h": 1})
    # The count of loans taken back and the mark (PEB-1099, S6;
    # PEB-1169): one writer of each word, one caller of each helper.
    want("sched_mark_runner(", r"\bsched_mark_runner\s*\(", {PRIMS: 1, "scheduler/runqueue3.c": 1})
    want("lend_back_panic(", r"\blend_back_panic\s*\(", {PRIMS: 1, "scheduler/runqueue3.c": 1})
    want("a member `qback`", r"(->|\.)\s*qback\b", {"scheduler/runqueue3.c": 1, "scheduler/sched.c": 2})
    want("a member `qback_hw`", r"(->|\.)\s*qback_hw\b", {"scheduler/sched.c": 3})
    want("a member `look_sends`", r"(->|\.)\s*look_sends\b", {PRIMS: 1, "scheduler/sched.c": 1})
    want("the word `sched_look_off`", r"\bsched_look_off\b",
         {PRIMS: 1, "scheduler/sched.c": 1, "scheduler/sched.h": 1, "arch/x86_64/boot/start.c": 2})
    # The word that sets the by-hand exercise's boot apart from the
    # limit on loans taken back: one reader, one writer.
    want("the word `sched_loans_by_hand`", r"\bsched_loans_by_hand\b",
         {PRIMS: 1, "scheduler/sched.c": 1, "scheduler/sched.h": 1, "arch/x86_64/boot/start.c": 1})
    # The word that sets the exercise boots apart from "a pinned thread
    # is of level 0" (Linear PEB-726): one reader, thread_create_pinned,
    # and the four boot words' stores.
    want("the word `sched_pins_below_top`", r"\bsched_pins_below_top\b",
         {"scheduler/sched.c": 2, "scheduler/sched.h": 1, "arch/x86_64/boot/start.c": 4})
    # The definition in runqueue3.c is a definition, and the call in
    # the prims is inside lender_requeue.
    t = files.get("scheduler/runqueue3.c", "")
    if not re.search(r"^uint64_t sched_requeue_lent\(struct thread \*t\)\s*\{", t, re.M):
        bad.append("scheduler/runqueue3.c does not define sched_requeue_lent")
    p = files[PRIMS]
    m = re.search(r"static inline uint64_t lender_requeue\(struct thread \*t\)\s*\{(.*?)^\}", p, re.M | re.S)
    if not m or not re.search(r"lender_enter\(\).*sched_requeue_lent\(t\).*lender_leave\(", m.group(1), re.S):
        bad.append(f"{PRIMS}: lender_requeue is not lender_enter, sched_requeue_lent(t), lender_leave in that order")
    if bad:
        for b in bad:
            print("lendersites: FAIL: " + b)
        sys.exit(1)
    print("lendersites: sched_requeue_lent is called by lender_requeue alone, lender_requeue by the "
          "emitted relevel and the boot's exercise, and ccb.lender is written by the bracket alone")


if __name__ == "__main__":
    main()
