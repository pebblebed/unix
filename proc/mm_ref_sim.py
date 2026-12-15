#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""proc/mm_ref_sim.py

The mm's reference count on executions (PLAN.md, m6, p7 and PEB-1121;
proc/INVARIANTS.md, "One mm a space"): proc/mm.lean's program, the
one proc/mm.c is emitted from, run on random interleavings with the
invariant of proc/mm_inv.lean checked after every step.

The simulator also takes mm_thm.exec_abort's caller edge from 125
to 134 for an image that fails after mm_new. The instructions
are read from the `prog_eq` literal of proc/mm.lean. The roles
(heldM, fillM, alM, tdA, tdB, ffM, heldS, heldV, thrT, gW, exT, rsvW,
holdsL, exZeroP, usesP, forkUsesE, putAfterEx) and the per-CPU clauses
(LocOK, GlobOK) are read from the text of proc/mm_inv.lean, a term or a
clause a line, and turned into Python a token at a time. The clauses of
`Inv` over the sums are below by hand, with its names: count, alive,
mlive1, mliveB, nosp, sp, td, exClean, space, slive1, vnode, thr, grp,
box, boxB, ex, ex1.

Beside the invariant, by the state alone and reading no role:
  lock    a CPU inside a call of an mm's lock (an instruction of an
          acquire, a release's exchange, the pc after it, where the
          real release's other instructions stand) is at the lock
          of a record that is allocated: `lock_outlives`
  get     mm_get counts up a count that is not zero
  put     a count (`refs`, `gnt`, `vcnt`) is never counted down from zero
  exeget  mm_fork's vnode_get is of a vnode whose count is at least 1
  space   space_put is of a space that has its reference; a space
          is stored into a record that has none
  alloc   the allocator's free is of an allocated record
  fork    mm_fork's copy runs under the source's lock: no CPU is in
          a memory call's section of that mm then
  end     every thread out and every put made: no record
          allocated, no space with a reference, no group with an mm,
          no mm with an exe, and every vnode's count equals its
          external holders' count (`vext`).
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
  noget        CLONE_VM shares the mm and takes no reference
  noput        exec does not put the group's old mm
  failput      a clone that failed keeps the reference it took
  early        any thread's exit takes the mm off its group
  nosole       exec does not wait for the group's other threads
  uncounted    a thread of the group is made and not counted
  freeany      mm_put frees whenever it counts down
  keepspace    the last put frees the record and keeps its space
  nospace      mm_new makes an mm over no space
  forklock     mm_fork does not take the source's lock
  forkleak     mm_fork with no space had keeps the record
  nolast       the last thread's exit leaves the mm on its group
  nomark       exec takes no mark: every exec'er waits. Run with the
               clauses `ex` and `ex1` not checked, so that what fails
               is the end: two execs of one group wait for ever
  keepmark     exec's switch leaves the mark set
  noexefork    mm_fork copies mm->exe without vnode_get
  noexeput     mm_put skips vnode_put(ex) on teardown
  noexeearly   exec's early failure forgets vnode_put(E)
  doubleexeput exec puts E even when mm_new took ownership (puts twice)
  keepexe      mm_put frees the record without clearing mexe
m6's `threadget` (a thread of the group takes a reference nobody
puts) has no instruction to change here: the thread's path names no
mm. `uncounted` is the fault next to it.
"""
import os
import random
import re
import sys

NM, NS, NG, NV = 3, 3, 3, 2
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
    e = e.replace("holdsL c", "holdsL").replace("exZeroP c", "exZeroP")
    e = e.replace("usesP pc", "usesP").replace("forkUsesE pc", "forkUsesE").replace("putAfterEx pc", "putAfterEx")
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
    assert set(roles) == {"heldM", "fillM", "alM", "tdA", "tdB", "ffM", "heldS", "heldV", "thrT", "gW", "exT", "rsvW"}, roles
    assert set(preds) == {"holdsL", "exZeroP", "usesP", "forkUsesE", "putAfterEx"}, preds
    assert len(clauses["LocOK"]) == 30 and len(clauses["GlobOK"]) == 7, clauses
    return roles, preds, clauses


ROLES, PREDS, CLAUSES = read_inv()


def env(g, c, x=0):
    e = {"L": lambda k: c["l"].get(k, 0), "pc": c["pc"], "cid": c["id"], "x": x,
         "G": lambda w, i: g.get((w, i), 0), "NM": NM, "NS": NS, "NG": NG, "NV": NV}
    for name in ("holdsL", "exZeroP", "usesP", "forkUsesE", "putAfterEx"):
        e[name] = eval(PREDS[name], e)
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
    exs = lambda x: sum(1 for j in range(NM + 1) if G("mexe", j) == x)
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
        if G("mexe", x) != 0 and not (G("mlive", x) == 1 and
                                      S("alM", x) + S("tdB", x) + S("ffM", x) == 0):
            raise Bad(f"exClean: mm {x} has an exe and is not allocated, or is in a window without one")
        if G("slive", x) != mms(x) + S("heldS", x):
            raise Bad(f"space: space {x}: slive {G('slive', x)}, {mms(x)} mms, {S('heldS', x)} held")
        if G("slive", x) > 1:
            raise Bad(f"slive1: space {x}")
        if G("vcnt", x) != exs(x) + S("heldV", x) + G("vext", x):
            raise Bad(f"vnode: vnode {x}: vcnt {G('vcnt', x)}, {exs(x)} mms, {S('heldV', x)} held, {G('vext', x)} ext")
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
    # Shadow the trusted mm_alloc helpers. Pins are external holders
    # in the count proof. Give a memory call two file records (one
    # with a handle) or unmap them, and vary the failed fork prefix
    # without changing the instruction stream's random choices.
    if pc in (CALL, 125, 212, 224, 257):
        m = l["n" if pc in (125, 212, 224) else "mm"]
        pins = G(("pins", m))
        if pc == CALL:
            newpins = 0 if pins else 2
        elif pc == 125:
            if pins:
                raise Bad("exec mm already owns mapping pins")
            newpins = 2 if l["E"] else 0
            if rng.random() < 0.2:
                ins = [".jmp", 134]
                op = ins[0]
                newpins = rng.randrange(newpins + 1)
                if newpins:
                    evs["exec rollback"] = evs.get("exec rollback", 0) + 1
        elif pc == 212:
            if pins:
                raise Bad("new mm already owns mapping pins")
            newpins = G(("pins", l["mm"]))
            if not l["ns"] and newpins:
                newpins = evs.get("failed prefix", 0) % (newpins + 1)
                evs["failed prefix"] = evs.get("failed prefix", 0) + 1
        else:
            if pc == 224 and G(("owner", l["l"])) == l["self"]:
                raise Bad("failed fork draining under the source lock")
            newpins = 0
        for key, count in (("vnode", int), ("handle", bool)):
            g[key, 0] = G((key, 0)) + count(newpins) - count(pins)
        g["pins", m] = newpins
    if op == ".br":
        if not cond(ins[1], c):
            nxt = ins[2]
    elif op == ".jmp":
        nxt = ins[1]
    elif op == ".choose":
        if ins[1] == "op":
            l["op"] = rng.choices(range(8), weights)[0]
        elif ins[1] == "fl":
            l["fl"] = 1 if rng.random() < 0.2 else 0
        elif ins[1] == "ef":
            l["ef"] = 1 if rng.random() < 0.15 else 0
        elif ins[1] == "cg":
            l["cg"] = rng.randrange(ev(ins[2], c))
        elif ins[1] == "E":
            b = ev(ins[2], c)
            l["E"] = 0 if rng.random() < 0.2 else rng.randrange(1, b)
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
        if k[0] == "mexe" and new != 0 and G(k) != 0:
            raise Bad(f"vnode: pc {pc}: an exe stored into mm {k[1]}, which has one")
        if k[0] == "mlive" and new == 0:
            if G(("pins", k[1])):
                raise Bad("mm freed with live mapping pins")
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
        if k[0] == "vcnt" and pc == EXEGET:
            if k[1] == 0 or G(k) == 0:
                raise Bad(f"exeget: pc {pc}: mm_fork vnode_get of vnode {k[1]}, whose count is zero")
            evs["exe fork get"] = evs.get("exe fork get", 0) + 1
        l[ins[1]], g[k] = G(k), G(k) + ev(ins[3], c)
    elif op == ".cas":
        k = ref(ins[2], c)
        old = G(k)
        if old == ev(ins[3], c):
            if k[0] in ("refs", "gnt", "vcnt") and old == 0:
                raise Bad(f"put: pc {pc}: {k[0]} of {k[1]} counted down from zero")
            g[k] = ev(ins[4], c)
            if k[0] == "refs" and old == 1:
                evs["last put"] = evs.get("last put", 0) + 1
            if k[0] == "refs" and old > 1:
                evs["put, not last"] = evs.get("put, not last", 0) + 1
            if k[0] == "vcnt" and pc in EXEPUTS:
                evs["exe put"] = evs.get("exe put", 0) + 1
            if k[0] == "vcnt" and pc in EARLYPUTS:
                evs["early exe put"] = evs.get("early exe put", 0) + 1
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


ACQ = (72, 196)         # each acquire's first instruction (adaptive_outlive.lean's sites)
REL = (81, 221)         # each release
CALL, COPY = 80, 219    # a memory call's section; mm_fork's copy of the bookkeeping
EXEGET = 215            # mm_fork's vnode_get(ex)
EXEPUTS = (260, 263)    # mm_put's vnode_put(ex) CAS sites
EARLYPUTS = (40, 43, 118, 121)  # newImage's early-failure vnode_put(E) CAS sites
EVENTS = (("init", (57, 58)), ("memory call", (80, 81)), ("exec's switch", (132, 133)),
          ("exec took the mark", (126, 127)), ("exec found the mark", (126, 134)),
          ("exec waited", (128, 129)), ("last exit", (145, 146)), ("exit, not last", (144, 147)),
          ("ext get", (153, 154)), ("ext put", (162, 163)),
          ("thread counted", (177, 178)), ("fork", (219, 220)), ("fork, no space", (223, 224)),
          ("clone failed", (231, 232)), ("group entered", (237, 238)))
# a memory call, clone thread, clone vm, fork, exec, exit, extGet, extPut
OPW = (5, 2, 1.5, 1.5, 1.2, 1.2, 1, 1)
OPW_END = (0, 0, 0, 0, 0, 1, 0, 0)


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
        out = [c["l"].get("g", 0) == 0 and c["pc"] in (2, 3, 4, 5, 61, 62, 68, 244, 270) and
               c["l"].get("pt", 0) == 0 and (c["id"] != 0 or c["l"].get("bt", 0) == 1) for c in cpus]
        if all(out) and g.get(("tbox", 0), 0) == 0:
            break
        waits = [127 <= c["pc"] <= 130 and g.get(("gnt", c["l"].get("g", 0)), 0) != 1 for c in cpus]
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
    left = [k for k, val in g.items() if val != 0 and k[0] in ("mlive", "slive", "gmm", "refs", "gnt", "mspace", "mexe",
                                                    "pins", "vnode", "handle")]
    if left:
        raise Bad(f"end: every thread is out and these are left: {sorted(left)}")
    for x in range(1, NV + 1):
        if g.get(("vcnt", x), 0) != g.get(("vext", x), 0):
            raise Bad(f"end: vnode {x}: vcnt {g.get(('vcnt', x), 0)} != vext {g.get(('vext', x), 0)}")
    evs["ended clean"] = evs.get("ended clean", 0) + 1


def setins(prog, p, ins):
    q = list(prog)
    q[p] = ins
    return q


NOP = [".label", "mutant"]
MUTANTS = {
    "noget": lambda p: setins(p, 181, NOP),
    "noput": lambda p: setins(p, 132, [".xchg", "_", ["Ref.at", "gmm", [".var", "g"]], [".var", "n"]]),
    "failput": lambda p: setins(p, 231, NOP),
    "early": lambda p: setins(p, 144, NOP),
    "nosole": lambda p: setins(p, 128, [".jmp", 131]),
    "uncounted": lambda p: setins(p, 177, NOP),
    "freeany": lambda p: setins(p, 252, [".jmp", 255]),
    "keepspace": lambda p: setins(p, 257, NOP),
    "nospace": lambda p: setins(p, 31, NOP),
    "forklock": lambda p: setins(setins(p, 199, [".assign", "old", [".lit", 0]]), 221, NOP),
    "forkleak": lambda p: setins(p, 222, [".jmp", 227]),
    "nolast": lambda p: setins(p, 145, NOP),
    "nomark": lambda p: setins(p, 125, [".assign", "ok", [".lit", 0]]),
    "keepmark": lambda p: setins(p, 131, NOP),
    "noexefork": lambda p: setins(p, 215, NOP),
    "noexeput": lambda p: setins(p, 258, [".jmp", 266]),
    "noexeearly": lambda p: setins(p, 116, [".jmp", 124]),
    "doubleexeput": lambda p: setins(p, 116, [".br", [".ne", [".var", "E"], [".sym", "NULL", 0]], 124]),
    "keepexe": lambda p: setins(p, 255, [".assign", "ex", [".sym", "NULL", 0]]),
}


def main():
    prog = read_prog()
    assert len(prog) == 271, len(prog)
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
            print(f"mutant {name:12} fails: {failed[:110]}")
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
            "exec found the mark", "exec's switch", "exec waited", "exit, not last", "last exit",
            "ext get", "ext put", "exe fork get", "exe put", "early exe put",
            "put, not last", "last put", "space put", "mm freed", "failed prefix", "exec rollback", "ended clean"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("mm_ref_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"mm_ref_sim: PASS {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need) +
          "; two execs of one group waiting for ever 0")


if __name__ == "__main__":
    main()
