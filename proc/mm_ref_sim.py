#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""proc/mm_ref_sim.py

The mm's reference count on executions (PLAN.md, m6 and p7;
proc/INVARIANTS.md, "One mm a space"): proc/mm.lean's program, the
one proc/mm.c is emitted from, run on random interleavings with the
invariant of proc/mm_inv.lean checked after every step.

Nothing here is a second writing of the program. The instructions
are read from the `prog_eq` literal of proc/mm.lean. The roles
(heldM, fillM, alM, tdA, tdB, ffM, heldS, thrT, gW, exT, rsvW,
holdsL, usesP) and the per-CPU clauses (LocOK, GlobOK) are read from the
text of proc/mm_inv.lean, a term or a clause a line, and turned
into Python a token at a time. The clauses of `Inv` over the sums
are below by hand, with its names: count, alive, mlive1, mliveB,
nosp, sp, td, space, slive1, thr, grp, box, boxB, ex, ex1.

Beside the invariant, by the state alone and reading no role:
  lock    a CPU inside a call of an mm's lock (an instruction of an
          acquire, a release's exchange, the pc after it, where the
          real release's other instructions stand) is at the lock
          of a record that is allocated: `lock_outlives`
  get     mm_get counts up a count that is not zero
  put     a count is never counted down from zero
  space   space_put is of a space that has its reference; a space
          is stored into a record that has none
  alloc   the allocator's free is of an allocated record
  fork    mm_fork's copy runs under the source's lock: no CPU is in
          a memory call's section of that mm then
  end     every thread out and every put made: no record
          allocated, no space with a reference, no group with an mm.
          A state in which nothing can move is a failure, and one of
          them has a name: two threads of one group each in exec's
          wait for the other to leave, which the callers reached
          until a group's exec had a mark (PLAN.md, p7's finding and
          x-exec-two-threads; 32 of 300 runs then). The last line
          counts it: zero.

    python3 -B proc/mm_ref_sim.py [runs] [steps] [seed]
    python3 -B proc/mm_ref_sim.py mutant

`mutant` changes one instruction of the program and expects a
failure from each:
  noget     CLONE_VM shares the mm and takes no reference
  noput     exec does not put the group's old mm
  failput   a clone that failed keeps the reference it took
  early     any thread's exit takes the mm off its group
  nosole    exec does not wait for the group's other threads
  uncounted a thread of the group is made and not counted
  freeany   mm_put frees whenever it counts down
  keepspace the last put frees the record and keeps its space
  nospace   mm_new makes an mm over no space
  forklock  mm_fork does not take the source's lock
  forkleak  mm_fork with no space had keeps the record
  nolast    the last thread's exit leaves the mm on its group
  nomark    exec takes no mark: every exec'er waits. Run with the
            clauses `ex` and `ex1` not checked, so that what fails
            is the end: two execs of one group wait for ever
  keepmark  exec's switch leaves the mark set
m6's `threadget` (a thread of the group takes a reference nobody
puts) has no instruction to change here: the thread's path names no
mm. `uncounted` is the fault next to it.
"""
import os
import random
import re
import sys

NM, NS, NG = 3, 3, 3
HERE = os.path.dirname(os.path.abspath(__file__))
TOK = re.compile(r'\s*(\(|\)|"[^"]*"|[A-Za-z_.][A-Za-z_.0-9]*|[0-9]+)')


class Bad(Exception):
    pass


# --- the program, from proc/mm.lean -----------------------------------

def tokens(s):
    out, i = [], 0
    while i < len(s):
        m = TOK.match(s, i)
        if not m:
            break
        out.append(m.group(1))
        i = m.end()
    return out


def parse(ts):
    def atom(i):
        t = ts[i]
        if t == "(":
            j, items = i + 1, []
            while ts[j] != ")":
                x, j = atom(j)
                items.append(x)
            return items, j + 1
        if t.startswith('"'):
            return t[1:-1], i + 1
        if t.isdigit():
            return int(t), i + 1
        return t, i + 1
    items, i = [], 0
    while i < len(ts):
        x, i = atom(i)
        items.append(x)
    return items


def read_prog():
    text = open(os.path.join(HERE, "mm.lean")).read()
    body = text[text.index("theorem prog_eq"):]
    prog = []
    for line in body.splitlines():
        m = re.match(r"\s*(\..*?),?\s*-- (\d+)\s*$", line)
        if m:
            assert int(m.group(2)) == len(prog)
            prog.append(parse(tokens(m.group(1))))
    return prog


def ev(e, c):
    if e == ".cpu":
        return c["id"]
    h = e[0]
    if h == ".var":
        return c["l"].get(e[1], 0)
    if h == ".lit":
        return e[1]
    if h == ".sym":
        return e[2]
    if h == ".add":
        return ev(e[1], c) + ev(e[2], c)
    if h == ".sub":
        return max(0, ev(e[1], c) - ev(e[2], c))
    raise ValueError(e)


def cond(e, c):
    if e == ".tt":
        return True
    h = e[0]
    if h == ".eq":
        return ev(e[1], c) == ev(e[2], c)
    if h == ".ne":
        return ev(e[1], c) != ev(e[2], c)
    if h == ".and":
        return cond(e[1], c) and cond(e[2], c)
    raise ValueError(e)


def ref(r, c):
    if r[0] == "Ref.scalar":
        return (r[1], 0)
    return (r[1], ev(r[2], c))


# --- the roles and the clauses, from proc/mm_inv.lean ------------------

def to_py(e):
    e = re.sub(r'g "(\w+)" c\.id', r'G("\1", cid)', e)
    e = re.sub(r'g "(\w+)" \(([^()]*)\)', r'G("\1", \2)', e)
    e = re.sub(r'c\.l "(\w+)"', r'L("\1")', e)
    e = e.replace("c.pc", "pc").replace("c.id", "cid")
    e = e.replace("holdsL c", "holdsL").replace("usesP pc", "usesP")
    e = e.replace("≤", "<=").replace("≠", "!=").replace("∧", " and ").replace("∨", " or ")
    e = re.sub(r"(?<![<!=])=(?!=)", "==", e)
    return e


def imp(e):
    parts = [to_py(p) for p in e.split("→")]
    out = parts[-1]
    for p in reversed(parts[:-1]):
        out = f"(not ({p}) or ({out}))"
    return out


def read_inv():
    text = open(os.path.join(HERE, "mm_inv.lean")).read()
    roles, preds, clauses = {}, {}, {"LocOK": [], "GlobOK": []}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        ln = lines[i]
        m = re.match(r"def (\w+) \(c : Cpu\)(?: \(x : Nat\))? : Nat :=", ln)
        if m:
            terms = []
            i += 1
            while lines[i].startswith("  (if "):
                t = re.match(r"  \(if (.*) then 1 else 0\)(?: \+)?$", lines[i])
                terms.append(to_py(t.group(1)))
                i += 1
            roles[m.group(1)] = compile(" + ".join(f"(1 if ({t}) else 0)" for t in terms), m.group(1), "eval")
            continue
        m = re.match(r"def (\w+) \(c : Cpu\) : Prop :=", ln)
        if m:
            preds[m.group(1)] = compile(to_py(lines[i + 1]).strip(), m.group(1), "eval")
        m = re.match(r"abbrev (\w+) \(p : Nat\) : Prop := (.*)", ln)
        if m:
            preds[m.group(1)] = compile(re.sub(r"\bp\b", "pc", to_py(m.group(2))), m.group(1), "eval")
        m = re.match(r"structure (LocOK|GlobOK) ", ln)
        if m:
            i += 1
            while i < len(lines) and lines[i].strip():
                c = re.match(r"  (\w+) : (.*)$", lines[i])
                if c:
                    clauses[m.group(1)].append((c.group(1), compile(imp(c.group(2)), c.group(1), "eval")))
                i += 1
            continue
        i += 1
    assert set(roles) == {"heldM", "fillM", "alM", "tdA", "tdB", "ffM", "heldS", "thrT", "gW", "exT", "rsvW"}, roles
    assert set(preds) == {"holdsL", "usesP"}, preds
    assert len(clauses["LocOK"]) == 26 and len(clauses["GlobOK"]) == 4, clauses
    return roles, preds, clauses


ROLES, PREDS, CLAUSES = read_inv()


def env(g, c, x=0):
    e = {"L": lambda k: c["l"].get(k, 0), "pc": c["pc"], "cid": c["id"], "x": x,
         "G": lambda w, i: g.get((w, i), 0), "NM": NM, "NS": NS, "NG": NG}
    e["holdsL"] = eval(PREDS["holdsL"], e)
    e["usesP"] = eval(PREDS["usesP"], e)
    return e


MARK = True             # the clauses of the mark are checked (not under the mutant `nomark`)


def check(g, cpus):
    G = lambda w, i: g.get((w, i), 0)
    for c in cpus:
        e = env(g, c)
        for kind in ("LocOK", "GlobOK"):
            for name, code in CLAUSES[kind]:
                if not eval(code, e):
                    raise Bad(f"{kind}.{name} fails at pc {c['pc']} of CPU {c['id']}: {c['l']}")

    envs = [env(g, c) for c in cpus]
    memo = {}

    def S(role, x):
        if (role, x) not in memo:
            tot = 0
            for e in envs:
                e["x"] = x
                tot += eval(ROLES[role], e)
            memo[(role, x)] = tot
        return memo[(role, x)]
    grp = lambda x: sum(1 for j in range(NG + 1) if G("gmm", j) == x)
    mms = lambda x: sum(1 for j in range(NM + 1) if G("mspace", j) == x)
    for x in range(1, NM + 2):
        if G("refs", x) != grp(x) + S("heldM", x) + S("fillM", x):
            raise Bad(f"count: mm {x}'s count is {G('refs', x)} with {grp(x)} groups, "
                      f"{S('heldM', x)} held, {S('fillM', x)} filling")
        w = S("alM", x) + S("tdA", x) + S("tdB", x) + S("ffM", x)
        if G("mlive", x) != (0 if G("refs", x) == 0 else 1) + w:
            raise Bad(f"alive: mm {x}: mlive {G('mlive', x)}, refs {G('refs', x)}, windows {w}")
        if G("mlive", x) > 1:
            raise Bad(f"mlive1: mm {x}")
        if x > NM and G("mlive", x) != 0:
            raise Bad(f"mliveB: mm {x}")
        if G("mspace", x) == 0 and not (grp(x) == 0 and S("heldM", x) == 0 and S("fillM", x) <= 1):
            raise Bad(f"nosp: mm {x} has no space and is a group's or in a hand")
        if G("mspace", x) != 0 and not (G("mlive", x) == 1 and
                                        S("fillM", x) + S("alM", x) + S("tdB", x) + S("ffM", x) == 0):
            raise Bad(f"sp: mm {x} has a space and is not allocated, or is in a window without one")
        if S("tdA", x) >= 1 and G("mspace", x) == 0:
            raise Bad(f"td: the last put of mm {x} finds no space")
        if G("slive", x) != mms(x) + S("heldS", x):
            raise Bad(f"space: space {x}: slive {G('slive', x)}, {mms(x)} mms, {S('heldS', x)} held")
        if G("slive", x) > 1:
            raise Bad(f"slive1: space {x}")
        if x <= NG:
            if G("gnt", x) != S("thrT", x) + (1 if G("tbox", 0) == x else 0):
                raise Bad(f"thr: group {x}'s count is {G('gnt', x)} with {S('thrT', x)} threads")
            if (0 if G("gmm", x) == 0 else 1) != (0 if G("gnt", x) == 0 else 1) + S("gW", x):
                raise Bad(f"grp: group {x}: gmm {G('gmm', x)}, gnt {G('gnt', x)}, windows {S('gW', x)}")
        if MARK and G("gex", x) != S("exT", x):
            raise Bad(f"ex: group {x}'s mark is {G('gex', x)} with {S('exT', x)} threads past it")
        if MARK and G("gex", x) > 1:
            raise Bad(f"ex1: group {x}'s mark")
    if (1 if G("tbox", 0) == NG + 1 else 0) != sum(eval(ROLES["rsvW"], e) for e in envs):
        raise Bad("box: the thread record's reservation")
    if G("tbox", 0) > NG + 1:
        raise Bad("boxB")
    # lock_outlives, by the state alone
    for c in cpus:
        if any(b <= c["pc"] < b + 8 for b in ACQ) or any(c["pc"] in (r, r + 1) for r in REL):
            if G("mlive", c["l"].get("l", 0)) != 1:
                raise Bad(f"lock: CPU {c['id']} at pc {c['pc']} is inside a call of the lock of "
                          f"mm {c['l'].get('l', 0)}, which is not allocated")
    # mm_fork's copy under the source's lock
    for c in cpus:
        if c["pc"] == COPY:
            for d in cpus:
                if d is not c and d["pc"] == CALL and d["l"].get("mm", 0) == c["l"].get("mm", 0):
                    raise Bad(f"fork: mm_fork copies mm {c['l'].get('mm', 0)} while a memory call is in its section")


def step(prog, g, c, rng, evs, weights):
    ins = prog[c["pc"]]
    op, l, pc = ins[0], c["l"], c["pc"]
    nxt = pc + 1
    G = lambda k: g.get(k, 0)
    if op == ".br":
        if not cond(ins[1], c):
            nxt = ins[2]
    elif op == ".jmp":
        nxt = ins[1]
    elif op == ".choose":
        if ins[1] == "op":
            l["op"] = rng.choices(range(6), weights)[0]
        elif ins[1] == "fl":
            l["fl"] = 1 if rng.random() < 0.2 else 0
        elif ins[1] == "cg":
            l["cg"] = rng.randrange(ev(ins[2], c))
        else:
            b = ev(ins[2], c)
            l[ins[1]] = 0 if rng.random() < 0.08 else rng.randrange(1, b)
    elif op == ".assign":
        l[ins[1]] = ev(ins[2], c)
    elif op == ".load":
        l[ins[1]] = G(ref(ins[2], c))
    elif op == ".xchg":
        k = ref(ins[2], c)
        new = ev(ins[3], c)
        if k[0] == "slive" and new == 0:
            if k[1] == 0 or G(k) != 1:
                raise Bad(f"space: pc {pc}: space_put of space {k[1]}, which has no reference")
            evs["space put"] = evs.get("space put", 0) + 1
        if k[0] == "mspace" and new != 0 and G(k) != 0:
            raise Bad(f"space: pc {pc}: a space stored into mm {k[1]}, which has one")
        if k[0] == "mlive" and new == 0:
            if k[1] == 0 or G(k) != 1:
                raise Bad(f"alloc: pc {pc}: the free of mm {k[1]}, which is not allocated")
            evs["mm freed"] = evs.get("mm freed", 0) + 1
        l[ins[1]], g[k] = G(k), new
    elif op == ".fetchAdd":
        k = ref(ins[2], c)
        if k[0] == "refs":
            if G(k) == 0:
                raise Bad(f"get: pc {pc}: mm_get of mm {k[1]}, whose count is zero")
            evs["mm_get"] = evs.get("mm_get", 0) + 1
        l[ins[1]], g[k] = G(k), G(k) + ev(ins[3], c)
    elif op == ".cas":
        k = ref(ins[2], c)
        old = G(k)
        if old == ev(ins[3], c):
            if k[0] in ("refs", "gnt") and old == 0:
                raise Bad(f"put: pc {pc}: {k[0]} of {k[1]} counted down from zero")
            g[k] = ev(ins[4], c)
            if k[0] == "refs" and old == 1:
                evs["last put"] = evs.get("last put", 0) + 1
            if k[0] == "refs" and old > 1:
                evs["put, not last"] = evs.get("put, not last", 0) + 1
            if k[0] == "gmm":
                evs["group made"] = evs.get("group made", 0) + 1
            if k[0] == "tbox" and old != 0:
                evs["thread taken up"] = evs.get("thread taken up", 0) + 1
        elif k[0] == "gmm":
            evs["clone failed, no record"] = evs.get("clone failed, no record", 0) + 1
        l[ins[1]] = old
    elif op in (".label", ".prim"):
        pass
    else:
        raise ValueError(ins)
    for name, at in EVENTS:
        if pc == at[0] and nxt == at[1]:
            evs[name] = evs.get(name, 0) + 1
    c["pc"] = nxt


ACQ = (56, 140)         # each acquire's first instruction (adaptive_outlive.lean's sites)
REL = (65, 160)         # each release
CALL, COPY = 64, 158    # a memory call's section; mm_fork's copy of the bookkeeping
EVENTS = (("init", (41, 42)), ("memory call", (64, 65)), ("exec's switch", (100, 101)),
          ("exec took the mark", (94, 95)), ("exec found the mark", (94, 102)),
          ("exec waited", (96, 97)), ("last exit", (113, 114)), ("exit, not last", (112, 115)),
          ("thread counted", (121, 122)), ("fork", (158, 159)), ("fork, no space", (162, 163)),
          ("clone failed", (170, 171)), ("group entered", (176, 177)))
OPW = (5, 2, 1.5, 1.5, 1, 1.2)       # a memory call, clone thread, clone vm, fork, exec, exit
OPW_END = (0, 0, 0, 0, 0, 1)


def run(prog, seed, ncpu, steps, evs):
    rng = random.Random(seed)
    g = {}
    cpus = [{"pc": 0, "id": i, "l": {}} for i in range(ncpu)]
    stall, until = None, 0
    for t in range(steps):
        if t >= until:
            stall = rng.choice(cpus) if rng.random() < 0.5 else None
            until = t + rng.randrange(50, 400)
        c = rng.choice(cpus)
        if c is stall:
            continue
        step(prog, g, c, rng, evs, OPW)
        check(g, cpus)
    # the end: every thread out, every put made
    for t in range(4000 * ncpu):
        out = [c["l"].get("g", 0) == 0 and c["pc"] in (2, 3, 4, 5, 45, 46, 52, 183, 200) and
               c["l"].get("pt", 0) == 0 and (c["id"] != 0 or c["l"].get("bt", 0) == 1) for c in cpus]
        if all(out) and g.get(("tbox", 0), 0) == 0:
            break
        waits = [95 <= c["pc"] <= 98 and g.get(("gnt", c["l"].get("g", 0)), 0) != 1 for c in cpus]
        if all(o or w for o, w in zip(out, waits)) and (g.get(("tbox", 0), 0) == 0 or not any(out)):
            # Nothing can move but the waits. Before the mark: two threads of
            # one group in exec at once, each waiting for the other to leave
            # (a third thread of the group may be in the thread record with
            # no CPU left to take it up).
            gs = [c["l"].get("g", 0) for c, w in zip(cpus, waits) if w]
            if len(gs) == len(set(gs)):
                raise Bad("end: an exec waits for a thread that is not another exec's")
            raise Bad("end: two execs of one group wait for ever")
        step(prog, g, rng.choice(cpus), rng, evs, OPW_END)
        check(g, cpus)
    else:
        raise Bad("end: the threads do not end")
    left = [k for k, val in g.items() if val != 0 and k[0] in ("mlive", "slive", "gmm", "refs", "gnt", "mspace")]
    if left:
        raise Bad(f"end: every thread is out and these are left: {sorted(left)}")
    evs["ended clean"] = evs.get("ended clean", 0) + 1


def setins(prog, p, ins):
    q = list(prog)
    q[p] = ins
    return q


NOP = [".label", "mutant"]
MUTANTS = {
    "noget": lambda p: setins(p, 125, NOP),
    "noput": lambda p: setins(p, 100, [".xchg", "_", ["Ref.at", "gmm", [".var", "g"]], [".var", "n"]]),
    "failput": lambda p: setins(p, 170, NOP),
    "early": lambda p: setins(p, 112, NOP),
    "nosole": lambda p: setins(p, 96, [".jmp", 99]),
    "uncounted": lambda p: setins(p, 121, NOP),
    "freeany": lambda p: setins(p, 191, [".jmp", 194]),
    "keepspace": lambda p: setins(p, 195, NOP),
    "nospace": lambda p: setins(p, 23, NOP),
    "forklock": lambda p: setins(setins(p, 143, [".assign", "old", [".lit", 0]]), 160, NOP),
    "forkleak": lambda p: setins(p, 161, [".jmp", 166]),
    "nolast": lambda p: setins(p, 113, NOP),
    "nomark": lambda p: setins(p, 93, [".assign", "ok", [".lit", 0]]),
    "keepmark": lambda p: setins(p, 99, NOP),
}


def main():
    prog = read_prog()
    assert len(prog) == 201, len(prog)
    if sys.argv[1:] == ["mutant"]:
        global MARK
        for name, f in MUTANTS.items():
            q = f(prog)
            failed = None
            MARK = name != "nomark"
            for seed in range(1, 41):
                try:
                    run(q, seed, 2 + seed % 4, 6000, {})
                except Bad as e:
                    failed = str(e)
                    break
            if failed is None or (name == "nomark" and "two execs" not in failed):
                print(f"mm_ref_sim: the mutant '{name}' passed, or failed otherwise: {failed}")
                sys.exit(1)
            print(f"mutant {name:9} fails: {failed[:110]}")
        print(f"mm_ref_sim: {len(MUTANTS)} mutants, each fails")
        return
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 6000
    seed0 = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    evs = {}
    for seed in range(seed0, seed0 + runs):
        try:
            run(prog, seed, 2 + seed % 5, steps, evs)
        except Bad as e:
            print(f"mm_ref_sim: seed {seed}: {e}")
            sys.exit(1)
    need = ["init", "memory call", "thread counted", "thread taken up", "mm_get", "fork", "fork, no space",
            "clone failed", "clone failed, no record", "group made", "group entered", "exec took the mark",
            "exec found the mark", "exec's switch", "exec waited", "exit, not last", "last exit", "put, not last", "last put", "space put",
            "mm freed", "ended clean"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("mm_ref_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"mm_ref_sim: PASS {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need) +
          "; two execs of one group waiting for ever 0")


if __name__ == "__main__":
    main()
