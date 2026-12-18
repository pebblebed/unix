#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/rw_sim.py: the staged write on executions (PLAN.md, the pipe's
row, g7a).

Reads the program literal of files/rw.lean (`prog_eq`) and runs its
write loop (vfs_write_user) alone, on one CPU: the program has no
shared memory, so another CPU's steps change nothing it reads. Every
`choose` is drawn at random (the file's answer, a fault, the frame
allocator's none), with `n` drawn around the edges that matter
(SYS_WRITE_MAX, PIPE_BUF, their multiples).

What is counted, on every way out of the loop (the exit's kind is read
off the locals at the result's branch): the frames taken (the take's
`choose` returning one) and the frames given back (the ghost decrement
of the free's call). Checked:

  * at the result's branch, as many given back as taken, and the
    ghost `held` back to what it was at the call's start;
  * inside the loop, a staged write holds exactly one frame and any
    other none; a write of at most SYS_WRITE_MAX never takes one;
  * at the stage's copy, `k <= PIPE_BUF` and `i + k <= n`; at the
    chunk's, `k <= SYS_WRITE_MAX` and `i + k <= n` (rw.lean's
    copy_within, and its new site);
  * the result: ENOMEM only with nothing written, and then with the
    frame not taken.

Every kind of exit (done, short, fault, error, no frame), on both
paths where it can happen, must be seen, or the run fails: a check on
exits that never happen is no check.

With --mutant NAME the program is changed first and the run must
fail: `skipfree` (the free's test jumps past it), `faultleak` (the
stage's fault leaves past the free), `errleak` (the stage's error the
same), `takeall` (a write of at most SYS_WRITE_MAX asks for the
stage). `--all-mutants` runs each and fails unless every one fails.

    python3 files/rw_sim.py              # last line: "... 0 failed ..."
    python3 files/rw_sim.py --all-mutants
"""
import random
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE / "rw.lean"

M64 = 2 ** 64


# --- parsing the program literal -------------------------------------

TOK = re.compile(r'\s*(\(|\)|\.[A-Za-z_«»]+|"[^"]*"|\d+)')


def tokens(text):
    out, pos = [], 0
    text = text.strip()
    while pos < len(text):
        m = TOK.match(text, pos)
        if not m:
            raise ValueError(f"cannot read {text[pos:]!r}")
        out.append(m.group(1))
        pos = m.end()
    return out


def parse_term(ts, i):
    t = ts[i]
    if t == "(":
        v, i = parse_term(ts, i + 1)
        assert ts[i] == ")", ts[i:]
        return v, i + 1
    if t.startswith("."):
        op = t[1:]
        args, i = [], i + 1
        arity = {"tt": 0, "lit": 1, "var": 1, "sym": 2, "add": 2, "sub": 2, "lt": 2,
                 "eq": 2, "ne": 2, "and": 2, "or": 2, "not": 1,
                 "br": 2, "jmp": 1, "assign": 2, "choose": 2, "prim": 1}[op]
        for _ in range(arity):
            a, i = parse_term(ts, i)
            args.append(a)
        return (op, *args), i
    if t.startswith('"'):
        return t[1:-1], i + 1
    return int(t), i + 1


def read_prog():
    text = LEAN.read_text()
    body = text[text.index("theorem prog_eq : prog ="):]
    body = body[body.index("[") + 1:body.index("] := by")]
    prog = []
    for line in body.splitlines():
        line = line.strip()
        if not line:
            continue
        m = re.match(r"(.*?),?\s*--\s*(\d+)$", line)
        ins, pc = m.group(1).rstrip(","), int(m.group(2))
        assert pc == len(prog), (pc, len(prog))
        v, j = parse_term(tokens(ins), 0)
        prog.append(v)
    return prog


# --- the machine ------------------------------------------------------

def ev(e, l):
    op = e[0]
    if op == "lit":
        return e[1]
    if op == "var":
        return l.get(e[1], 0)
    if op == "sym":
        return e[2]
    if op == "add":
        return (ev(e[1], l) + ev(e[2], l))
    if op == "sub":
        return max(0, ev(e[1], l) - ev(e[2], l))
    raise ValueError(e)


def cond(c, l):
    op = c[0]
    if op == "tt":
        return True
    if op == "lt":
        return ev(c[1], l) < ev(c[2], l)
    if op == "eq":
        return ev(c[1], l) == ev(c[2], l)
    if op == "ne":
        return ev(c[1], l) != ev(c[2], l)
    if op == "and":
        return cond(c[1], l) and cond(c[2], l)
    if op == "or":
        return cond(c[1], l) or cond(c[2], l)
    if op == "not":
        return not cond(c[1], l)
    raise ValueError(c)


# --- the write loop's landmarks, found in the text --------------------

def landmarks(prog):
    """The write loop's pcs, located by their instructions (so a
    renumbering of rw.lean moves them with it)."""
    def find(pred, lo=0):
        for pc in range(lo, len(prog)):
            if pred(prog[pc]):
                return pc
        raise ValueError("landmark not found")
    lm = {}
    lm["start"] = find(lambda x: x == ("assign", "fr", ("sym", "FRAME_NONE", 0)))
    lm["start"] -= 3                     # i = 0; more = 1; ret = 0 before it
    lm["take"] = find(lambda x: x == ("choose", "fr", ("lit", 2)))
    lm["ispipe"] = find(lambda x: x == ("choose", "st", ("lit", 2)))
    lm["free"] = find(lambda x: x == ("assign", "held", ("sub", ("var", "held"), ("lit", 1))))
    lm["freetest"] = lm["free"] - 1
    lm["result"] = lm["free"] + 2        # the result's branch
    lm["end"] = find(lambda x: x == ("jmp", 0), lm["result"])
    lm["loop"] = find(lambda x: x[0] == "br" and x[1][0] == "and", lm["take"])
    lm["stagecut"] = find(lambda x: x[0] == "br" and x[1] == ("lt", ("sym", "PIPE_BUF", 4096), ("var", "k")),
                          lm["loop"])
    lm["stagecopy"] = find(lambda x: x == ("choose", "left", ("add", ("var", "k"), ("lit", 1))), lm["stagecut"])
    lm["chunkcut"] = find(lambda x: x[0] == "br" and x[1] == ("lt", ("sym", "SYS_WRITE_MAX", 256), ("var", "k")),
                          lm["stagecopy"])
    lm["chunkcopy"] = find(lambda x: x == ("choose", "left", ("add", ("var", "k"), ("lit", 1))), lm["chunkcut"])
    lm["chunkstart"] = lm["chunkcut"] - 1
    # the stage's fault exit and error exit: the jumps out of the stage
    # step after `ret = file_write_fault(...)` and after `ret = err`
    lm["stagefaultjmp"] = lm["stagecopy"] + 4
    lm["stageerrjmp"] = lm["stagecopy"] + 10
    assert prog[lm["stagefaultjmp"]][0] == "jmp" and prog[lm["stageerrjmp"]][0] == "jmp", lm
    assert prog[lm["start"]] == ("assign", "i", ("lit", 0)), prog[lm["start"]]
    return lm


def mutate(prog, lm, name):
    """A `br c t` falls through when c holds and jumps to t when not."""
    prog = list(prog)
    if name == "skipfree":
        prog[lm["freetest"]] = ("br", ("eq", ("lit", 0), ("lit", 1)), lm["result"])
    elif name == "faultleak":
        prog[lm["stagefaultjmp"]] = ("jmp", lm["result"])
    elif name == "errleak":
        prog[lm["stageerrjmp"]] = ("jmp", lm["result"])
    elif name == "takeall":
        br = prog[lm["ispipe"] - 1]
        assert br[0] == "br"
        prog[lm["ispipe"] - 1] = ("br", ("tt",), br[2])
    else:
        raise SystemExit(f"no mutant {name}")
    return prog


MUTANTS = ["skipfree", "faultleak", "errleak", "takeall"]

SYS_WRITE_MAX, PIPE_BUF = 256, 4096
EFAULT, ENOMEM = M64 - 14, M64 - 12


class Fail(Exception):
    pass


def pick_n(rng):
    edges = [0, 1, 255, 256, 257, 511, 512, 4095, 4096, 4097, 8191, 8192, 8193, 12288, 20000]
    if rng.random() < 0.7:
        return rng.choice(edges)
    return rng.randrange(0, 3 * PIPE_BUF)


def draw(rng, x, bound, l, pipe):
    """A choose's value: the file's answer leaning to the full count, a
    fault or an error now and then, a frame mostly there."""
    if x == "n":
        return pick_n(rng)
    if x == "st":
        return 1 if pipe else 0
    if x == "fr":
        return 0 if rng.random() < 0.15 else 1
    if x == "left":
        return rng.randrange(1, bound) if rng.random() < 0.06 else 0
    if x == "err":
        return 1 if rng.random() < 0.06 else 0
    if x == "ret":
        # a copy in's fault answered by the file (file_write_fault): EFAULT,
        # as every file but a pipe answers and a pipe with room does
        return EFAULT
    if x == "got":
        k = bound - 1
        r = rng.random()
        if r < 0.85:
            return k
        return rng.randrange(0, k + 1)
    return rng.randrange(0, bound)


def run_write(prog, lm, rng, n, pipe, stats):
    """One call of the write loop, from its first instruction to the
    result's end; raises Fail on a broken check."""
    l = {"n": n, "held": rng.randrange(0, 3), "p": rng.randrange(0, 2 ** 47)}
    held0 = l["held"]
    taken = freed = 0
    pc = lm["start"]
    steps = 0
    path = None
    while pc != lm["end"]:
        steps += 1
        if steps > 100000:
            raise Fail("the loop does not end")
        if lm["loop"] < pc < lm["freetest"]:
            if l["st"] != 0:
                if l["held"] != held0 + 1 or l["fr"] == 0:
                    raise Fail(f"pc {pc}: a staged write without its one frame")
            elif l["held"] != held0 or l["fr"] != 0:
                raise Fail(f"pc {pc}: a chunked write holding a frame")
        if pc == lm["stagecopy"]:
            path = "stage"
            if not (l["k"] <= PIPE_BUF and l["i"] + l["k"] <= l["n"]):
                raise Fail(f"stage copy out of range: i {l['i']} k {l['k']} n {l['n']}")
        if pc == lm["chunkcopy"]:
            path = "chunk"
            if not (l["k"] <= SYS_WRITE_MAX and l["i"] + l["k"] <= l["n"]):
                raise Fail(f"chunk copy out of range: i {l['i']} k {l['k']} n {l['n']}")
        if pc == lm["result"]:
            if taken != freed or l["held"] != held0:
                raise Fail(f"exit with {taken} taken, {freed} given back (n {n}, ret {l['ret']:#x})")
            if n <= SYS_WRITE_MAX and taken:
                raise Fail(f"a write of {n} took a frame")
            kind = exit_kind(l)
            if kind == "nomem" and (l["i"] != 0 or taken):
                raise Fail("ENOMEM with bytes written or a frame taken")
            stats[(path or "none", kind)] = stats.get((path or "none", kind), 0) + 1
        ins = prog[pc]
        op = ins[0]
        if op == "br":
            pc = pc + 1 if cond(ins[1], l) else ins[2]
        elif op == "jmp":
            pc = ins[1]
        elif op == "assign":
            l[ins[1]] = ev(ins[2], l)
            pc += 1
        elif op == "choose":
            bound = ev(ins[2], l)
            v = draw(rng, ins[1], bound, l, pipe)
            assert 0 <= v < bound
            l[ins[1]] = v
            if pc == lm["take"] and v != 0:
                taken += 1
            pc += 1
        elif op == "prim":
            pc += 1
        else:
            raise ValueError(ins)
        if pc - 1 == lm["free"] and op == "assign":
            freed += 1
    return l


def exit_kind(l):
    ret, i, n = l["ret"], l["i"], l["n"]
    if ret == ENOMEM:
        return "nomem"
    if ret == EFAULT:
        return "fault"
    if ret != 0:
        return "error"
    if i >= n:
        return "done"
    return "short"


NEEDED = [(p, k) for p in ("stage", "chunk") for k in ("done", "short", "fault", "error")] + \
         [("none", "nomem"), ("none", "done")]


def simulate(prog, lm, runs, calls, seed):
    rng = random.Random(seed)
    stats = {}
    failed = 0
    first = None
    for r in range(runs):
        try:
            for _ in range(calls):
                n = pick_n(rng)
                run_write(prog, lm, rng, n, rng.random() < 0.6, stats)
        except Fail as e:
            failed += 1
            first = first or f"run {r}: {e}"
    missing = [k for k in NEEDED if stats.get(k, 0) == 0]
    return failed, first, stats, missing


def main(argv):
    prog = read_prog()
    lm = landmarks(prog)
    runs, calls, seed = 200, 200, 7
    if "--all-mutants" in argv:
        bad = []
        for name in MUTANTS:
            failed, first, _, _ = simulate(mutate(prog, lm, name), lm, runs, calls, seed)
            print(f"mutant {name}: {failed} runs failed; {first}")
            if failed == 0:
                bad.append(name)
        if bad:
            print(f"FAIL: mutants survived: {bad}")
            return 1
        print(f"{len(MUTANTS)} mutants: every one failed")
        return 0
    if "--mutant" in argv:
        name = argv[argv.index("--mutant") + 1]
        prog = mutate(prog, lm, name)
    failed, first, stats, missing = simulate(prog, lm, runs, calls, seed)
    if first:
        print(first)
    if missing:
        print(f"never seen: {missing}")
    counts = {f"{p}/{k}": v for (p, k), v in sorted(stats.items())}
    print(f"{runs} runs of {calls} writes: {failed} failed; exits {counts}")
    return 1 if failed or missing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
