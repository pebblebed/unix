#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/tmpfs_held_sim.py

The lifetime of the vnode a tmpfs hands to the rest of the kernel, on
executions (PLAN.md, x-tmpfs-busy and x-tmpfs-held-emit;
files/INVARIANTS.md, "A tmpfs's busy answer is a count"):
files/tmpfs_held.lean's program, the one files/tmpfs_held.c is
emitted from, run on random interleavings with the invariant of
files/tmpfs_held_inv.lean checked after every step.

Nothing here is a second writing of the program. The instructions
are read from the `prog_eq` literal of files/tmpfs_held.lean. The
roles (heldV, ownH, win, rel, mid, spec, holdsN, holdsM) and the
per-CPU clauses (LocPc, LinkOK, GlobPc, AloneOK) are read from the text of
files/tmpfs_held_inv.lean, a term or a clause a line, and turned
into Python a token at a time; the teardown's two clauses with a
quantifier (tdDone) and the clauses of `Inv` over the sums are below
by hand, with its names: vref, unit, live, nl1, count, sole, mstB,
none.

Beside the invariant, by the state alone and reading no role (these
are what a mutant whose instructions have moved is judged by):
  alive   an instruction that reads or writes a vnode's count or a
          storage node's is of a node that is allocated; one that
          reads or writes `held` or takes the name lock is of a
          mount that is there
  put     no count is counted down from zero; a vnode's count is
          added to by a get only where it is not zero
  zero    a vnode's count leaves zero only by an instruction of a
          CPU that holds the name lock, or of the mount's maker
  free    a storage node is freed once, allocated, with both its
          counts at zero (tmpfs_release's panic, and the teardown's)
  quiet   from a not-busy answer (the record's unpublishing) to the
          end of the teardown no other CPU holds a reference to a
          vnode or a storage node of the mount or is inside one of
          its operations; the teardown reads `held` as zero, and of
          each node a count that is its names' references
  rest    at the end of a run every reference is put and every name
          removed by one CPU alone: then no node but the root is
          allocated, `held` is 1 and the unmount answers not busy,
          tears the mount down and leaves every word zero

    python3 -B files/tmpfs_held_sim.py [runs] [steps] [seed]
    python3 -B files/tmpfs_held_sim.py mutant
    python3 -B files/tmpfs_held_sim.py directed

`mutant` changes the listing and expects a failure from each:
  nocount   a hand-out from zero does not add to held
  twice     a release takes two from held
  nolock    a hand-out from zero does not take the name lock
  early     a release counts down before it puts its unit (the two
            halves of tmpfs_held_release exchanged: judged by the
            state alone, its instructions having moved)
  noroot    busy does not read the root vnode's count
  plain     a hand-out adds one to a vnode's count that is zero,
            with no use counted and no unit
  nounit    a hand-out that found the vnode in use keeps its
            storage reference
  nobusy    busy answers "not busy" always (the judge's judge)
  noreread  a hand-out does not read the count again under the lock
  nolook    a lookup takes no reference inside its section
Each is run twice: with every clause of the invariant checked (where
its instructions have not moved), and by the state alone.

`directed` makes by hand the schedules the random runs find rarely:
a hand-out from zero run between busy's two loads, the holder then
putting the root (as written it cannot be made: the hand-out waits
for the lock; under nolock the mount is torn down beside a holder);
and a release that has counted the vnode down to zero overtaken by
an unmount (as written busy answers "busy" until the release has
ended; under early the node is freed beside the release).
"""
import os
import random
import re
import sys

NV = 3
HERE = os.path.dirname(os.path.abspath(__file__))
TOK = re.compile(r'\s*(\(|\)|"[^"]*"|[A-Za-z_.][A-Za-z_.0-9>\-]*|[0-9]+)')


class Bad(Exception):
    pass


# --- the program, from files/tmpfs_held.lean ----------------------------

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
    text = open(os.path.join(HERE, "tmpfs_held.lean")).read()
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
    if h == ".lt":
        return ev(e[1], c) < ev(e[2], c)
    if h == ".and":
        return cond(e[1], c) and cond(e[2], c)
    if h == ".or":
        return cond(e[1], c) or cond(e[2], c)
    raise ValueError(e)


def ref(r, c):
    if r[0] == "Ref.scalar":
        return (r[1], 0)
    return (r[1], ev(r[2], c))


# --- the roles and the clauses, from files/tmpfs_held_inv.lean ----------

def to_py(e):
    e = re.sub(r'g "(\w+)" c\.id', r'G("\1", cid)', e)
    e = re.sub(r'g "(\w+)" \(c\.l "(\w+)"\)', r'G("\1", L("\2"))', e)
    e = re.sub(r'g "(\w+)" (\d+)', r'G("\1", \2)', e)
    e = re.sub(r'c\.l "(\w+)"', r'L("\1")', e)
    e = e.replace("c.pc", "pc").replace("c.id", "cid")
    e = e.replace("holdsN c", "holdsN").replace("holdsM c", "holdsM")
    e = re.sub(r"\b(heldV) c (\d+)", r"R('\1', \2)", e)
    e = re.sub(r"\b(rel|mid|spec) c\b", r"R('\1', 0)", e)
    e = e.replace("¬", " not ")
    e = e.replace("≤", "<=").replace("≠", "!=").replace("∧", " and ").replace("∨", " or ")
    e = re.sub(r"(?<![<!=])=(?!=)", "==", e)
    return e


def imp(e):
    parts = [to_py(p) for p in e.split("→")]
    out = parts[-1]
    for p in reversed(parts[:-1]):
        out = f"(not ({p}) or ({out}))"
    return out


BY_HAND = ("tdDone",)


def read_inv():
    text = open(os.path.join(HERE, "tmpfs_held_inv.lean")).read()
    roles, preds, clauses = {}, {}, {"LocPc": [], "LinkOK": [], "GlobPc": [], "AloneOK": []}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        ln = lines[i]
        m = re.match(r"def (\w+) \(c : Cpu\)(?: \(x : Nat\))? : Nat :=", ln)
        if m:
            terms = []
            i += 1
            while lines[i].startswith("  (if "):
                t = re.match(r"  \(if (.*) then (.*) else 0\)(?: \+)?$", lines[i])
                terms.append((to_py(t.group(1)), to_py(t.group(2))))
                i += 1
            roles[m.group(1)] = compile(" + ".join(f"(({v}) if ({t}) else 0)" for t, v in terms),
                                        m.group(1), "eval")
            continue
        m = re.match(r"def (\w+) \(c : Cpu\) : Prop :=", ln)
        if m:
            preds[m.group(1)] = compile(to_py(lines[i + 1]).strip(), m.group(1), "eval")
        m = re.match(r"structure (LocPc|LinkOK|GlobPc|AloneOK) \(.*where$", ln)
        if m:
            i += 1
            while i < len(lines) and lines[i].strip():
                c = re.match(r"  (\w+) : (.*)$", lines[i])
                if c and c.group(1) not in BY_HAND:
                    clauses[m.group(1)].append((c.group(1), compile(imp(c.group(2)), c.group(1), "eval")))
                i += 1
            continue
        i += 1
    assert set(roles) == {"heldV", "ownH", "win", "rel", "mid", "spec"}, roles
    assert set(preds) == {"holdsN", "holdsM"}, preds
    return roles, preds, clauses


ROLES, PREDS, CLAUSES = read_inv()


def env(g, c, x=0):
    e = {"L": lambda k: c["l"].get(k, 0), "pc": c["pc"], "cid": c["id"], "x": x,
         "G": lambda w, i: g.get((w, i), 0), "NV": NV}

    def R(role, y):
        old = e["x"]
        e["x"] = y
        v = eval(ROLES[role], e)
        e["x"] = old
        return v
    e["R"] = R
    e["holdsN"] = eval(PREDS["holdsN"], e)
    e["holdsM"] = eval(PREDS["holdsM"], e)
    return e


def dump(cpus):
    keys = HANDS + ("x", "n", "got", "lk", "c", "sn", "ov", "oo", "so", "ok")
    return "; ".join(f"CPU {c['id']} pc {c['pc']} " + " ".join(f"{k}={c['l'][k]}" for k in keys if c['l'].get(k))
                     for c in cpus)


def check(g, cpus):
    try:
        check1(g, cpus)
    except Bad as e:
        if DEBUG:
            raise Bad(str(e) + " [" + dump(cpus) + "]")
        raise


DEBUG = bool(os.environ.get("SIM_DEBUG"))


def check1(g, cpus):
    G = lambda w, i: g.get((w, i), 0)
    envs = [env(g, c) for c in cpus]
    for c, e in zip(cpus, envs):
        for kind in ("LocPc", "LinkOK", "GlobPc", "AloneOK"):
            for name, code in CLAUSES[kind]:
                if not eval(code, e):
                    raise Bad(f"{kind}.{name} fails at pc {c['pc']} of CPU {c['id']}: {c['l']}")
        if 15 <= c["pc"] <= 26:
            for y in range(1, c["l"].get("x", 0)):
                if G("nlive", y) != 0:
                    raise Bad(f"GlobPc.tdDone fails at pc {c['pc']} of CPU {c['id']}: node {y}")

    def S(role, x=0):
        return sum(e["R"](role, x) for e in envs)
    mst = G("mst", 0)
    for x in range(1, NV + 2):
        rec = 1 if (x == 1 and mst == 1) else 0
        if G("vcnt", x) != S("heldV", x) + rec:
            raise Bad(f"vref: node {x}'s vnode count is {G('vcnt', x)} with {S('heldV', x)} in hands "
                      f"and {rec} the record's")
        unit = 1 if G("vcnt", x) != 0 else 0
        if G("ocnt", x) != G("names", x) + S("ownH", x) + unit:
            raise Bad(f"unit: storage node {x}'s count is {G('ocnt', x)} with {G('names', x)} names, "
                      f"{S('ownH', x)} in hands, {unit} unit")
        if G("nlive", x) != (0 if G("ocnt", x) == 0 else 1) + S("win", x):
            raise Bad(f"live: node {x}: nlive {G('nlive', x)}, ocnt {G('ocnt', x)}, windows {S('win', x)}")
        if G("nlive", x) > 1:
            raise Bad(f"nl1: node {x}")
    used = sum(1 for x in range(1, NV + 1) if G("vcnt", x) != 0)
    if G("held", 0) != used + S("rel") + S("mid"):
        raise Bad(f"count: held {G('held', 0)}, {used} in use, {S('rel')} releases, {S('mid')} midway")
    if S("spec") != (1 if mst in (2, 3) else 0):
        raise Bad(f"sole: mst {mst} and {S('spec')} CPUs with the mount to themselves")
    if mst > 3:
        raise Bad("mstB")
    if mst == 0 and (G("held", 0) != 0 or any(G("nlive", x) for x in range(1, NV + 1))):
        raise Bad("none: no mount, and held or an allocated node")


# --- the checks by the state alone --------------------------------------

HANDS = ("hd", "hv", "pv", "ho", "po", "ins", "um")


def quiet_check(g, cpus, QUIET, OUT):
    for u in cpus:
        if QUIET(u):
            for c in cpus:
                if c is u:
                    continue
                if not OUT(c):
                    raise Bad(f"quiet: CPU {u['id']} has unmounted (pc {u['pc']}) and CPU {c['id']} is at "
                              f"pc {c['pc']} with {dict((h, c['l'].get(h, 0)) for h in HANDS)}")


class Machine:
    """The program and what the checks by the state alone need of its
    places: `names` maps a place's name to its pc, so that a mutant
    that moves instructions carries them along."""

    def __init__(self, prog, at, lock_in, moved=False, zero=True):
        self.prog, self.at, self.lock_in, self.moved, self.zero = prog, at, lock_in, moved, zero

    def holds_name_lock(self, g, c):
        return g.get(("owner", 0), 0) == c["id"] + 1

    def step(self, g, c, rng, evs, pick):
        prog, at = self.prog, self.at
        ins = prog[c["pc"]]
        op, l, pc = ins[0], c["l"], c["pc"]
        nxt = pc + 1
        G = lambda k: g.get(k, 0)

        def touch(k):
            w, i = k
            if w in ("vcnt", "ocnt") and pc not in at["make"] and G(("nlive", i)) != 1:
                raise Bad(f"alive: pc {pc} of CPU {c['id']} touches {w} of node {i}, which is not allocated")
            if (w == "held" or (w == "owner" and i == 0)) and G(("mst", 0)) == 0:
                raise Bad(f"alive: pc {pc} of CPU {c['id']} touches {w} of a mount that is not there")

        def leaves_zero(k):
            if self.zero and k[0] == "vcnt" and pc not in at["make"] and not self.holds_name_lock(g, c):
                raise Bad(f"zero: pc {pc} of CPU {c['id']} takes node {k[1]}'s vnode count from zero "
                          f"and does not hold the name lock")
        if op == ".br":
            if not cond(ins[1], c):
                nxt = ins[2]
        elif op == ".jmp":
            nxt = ins[1]
        elif op == ".choose":
            l[ins[1]] = pick(ins[1], ev(ins[2], c), c, g, rng)
        elif op == ".assign":
            l[ins[1]] = ev(ins[2], c)
        elif op == ".load":
            k = ref(ins[2], c)
            touch(k)
            l[ins[1]] = G(k)
            if pc == at["td_held"] and G(k) != 0:
                raise Bad(f"quiet: the teardown reads held {G(k)}")
            if pc == at["td_ocnt"] and G(k) != l.get("tn", 0):
                raise Bad(f"quiet: the teardown finds node {k[1]} with a count of {G(k)} and {l.get('tn', 0)} names")
            if pc == at["td_vcnt"] and G(k) != 0:
                raise Bad(f"quiet: the teardown finds node {k[1]}'s vnode with a count of {G(k)}")
            if pc in at["rel_vcnt"] and G(k) != 0:
                raise Bad(f"free: pc {pc}: storage node {k[1]} released with {G(k)} references to its vnode")
        elif op == ".xchg":
            k = ref(ins[2], c)
            new = ev(ins[3], c)
            touch(k)
            if k[0] == "nlive" and new == 0:
                if G(k) != 1:
                    raise Bad(f"free: pc {pc}: node {k[1]} freed and not allocated")
                if G(("ocnt", k[1])) != 0 or G(("vcnt", k[1])) != 0:
                    raise Bad(f"free: pc {pc}: node {k[1]} freed with counts {G(('ocnt', k[1]))} and "
                              f"{G(('vcnt', k[1]))}")
                evs["node freed"] = evs.get("node freed", 0) + 1
            if k[0] == "vcnt" and G(k) == 0 and new != 0:
                leaves_zero(k)
                if pc == at["zero_store"]:
                    evs["hand-out from zero"] = evs.get("hand-out from zero", 0) + 1
                    if any(d is not c and d["pc"] in self.lock_in["release"] and
                           d["l"].get("pv", 0) == k[1] for d in self.cpus):
                        evs["hand-out from zero, a release in flight"] = \
                            evs.get("hand-out from zero, a release in flight", 0) + 1
            if self.zero and k[0] == "vcnt" and G(k) != 0 and pc == at["zero_store"]:
                raise Bad(f"zero: pc {pc}: a hand-out stores 1 over node {k[1]}'s vnode count of {G(k)}")
            if k[0] == "mst" and new == 0:
                evs["torn down"] = evs.get("torn down", 0) + 1
            if k[0] == "mst" and new == 2 and pc == at["unpublish"]:
                evs["not busy"] = evs.get("not busy", 0) + 1
                if any(d is not c and 49 <= d["pc"] <= 56 for d in self.cpus):
                    evs["not busy, a crossing waiting"] = evs.get("not busy, a crossing waiting", 0) + 1
            l[ins[1]], g[k] = G(k), new
        elif op == ".fetchAdd":
            k = ref(ins[2], c)
            touch(k)
            if k[0] == "vcnt":
                if G(k) == 0:
                    raise Bad(f"put: pc {pc}: a get of node {k[1]}'s vnode, whose count is zero")
                evs["vnode_get"] = evs.get("vnode_get", 0) + 1
            if k[0] == "ocnt" and G(k) == 0:
                raise Bad(f"put: pc {pc}: a get of storage node {k[1]}, whose count is zero")
            l[ins[1]], g[k] = G(k), G(k) + ev(ins[3], c)
        elif op == ".cas":
            k = ref(ins[2], c)
            old = G(k)
            touch(k)
            if old == ev(ins[3], c):
                new = ev(ins[4], c)
                if k[0] in ("vcnt", "ocnt", "held") and old == 0 and new <= old and pc not in at["plain_ok"]:
                    raise Bad(f"put: pc {pc}: {k[0]} of {k[1]} counted down from zero")
                if k[0] == "vcnt" and old == 0 and new != 0:
                    leaves_zero(k)
                if k[0] == "vcnt" and new == old + 1:
                    evs["hand-out, in use"] = evs.get("hand-out, in use", 0) + 1
                if k[0] == "vcnt" and old == 1 and new == 0:
                    evs["release"] = evs.get("release", 0) + 1
                if k[0] == "mst":
                    evs["mount"] = evs.get("mount", 0) + 1
                g[k] = new
            l[ins[1]] = old
        elif op in (".label", ".prim"):
            pass
        else:
            raise ValueError(ins)
        for name, ed in EVENTS:
            if pc == ed[0] and nxt == ed[1]:
                evs[name] = evs.get(name, 0) + 1
        c["pc"] = nxt


EVENTS = (("busy", (155, 156)), ("mount refused", (44, 45)), ("crossed in", (59, 60)),
          ("lookup", (104, 105)), ("node made", (114, 115)), ("made and not named", (124, 125)),
          ("name made", (185, 186)), ("unlink", (79, 80)), ("duplicate", (128, 129)),
          ("storage put, last", (272, 273)), ("unit put, last", (251, 252)))

AT = {
    "make": (33, 34, 35, 36, 37, 38),      # tmpfs_mount, nothing reaching the mount
    "td_held": 13, "td_ocnt": 19, "td_vcnt": 20,
    "rel_vcnt": (229, 252, 273),
    "zero_store": 216,
    "unpublish": 160,
    "plain_ok": (),
}
LOCK_IN = {"release": tuple(range(243, 261))}
# A CPU that holds nothing of the mount is at one of these with every
# hand empty, or past a put's count down that was not the last (its
# `pv` names a vnode it has no reference to any more).
OUTSIDE = set([0, 1, 2, 3, 4, 29, 30, 31, 32, 46, 47, 64, 174, 189, 236, 264, 278]) | set(range(48, 59)) | {62, 63}


def outside(c):
    l, pc = c["l"], c["pc"]
    if any(l.get(h, 0) for h in HANDS if h != "pv"):
        return False
    done = l.get("sn", 0) == l.get("ov", 0) and l.get("ov", 0) != 1
    if pc in (262, 263) or (pc == 243 and l.get("ov", 0) != 1) or (pc in (239, 242) and done):
        return True
    return pc in OUTSIDE and l.get("pv", 0) == 0


def quiet(c):
    return (c["l"].get("um", 0) != 0 and c["pc"] != 27) or c["pc"] in (161, 162)


def pick_random(name, bound, c, g, rng):
    if name == "op":
        return rng.choices(range(6), OPW)[0]
    if name == "fl":
        return 1 if rng.random() < 0.15 else 0
    return rng.randrange(bound)


OPW = (4, 3, 1.5, 3, 2.5, 3)     # lookup/mount/link, create, duplicate, unlink, unmount, put


def pick_drain(cleaner):
    """Every CPU but the cleaner puts what it holds and stays out; the
    cleaner crosses in, unlinks every name and unmounts."""
    def pick(name, bound, c, g, rng):
        l = c["l"]
        if name == "fl":
            return 0
        if name == "x":
            return rng.randrange(bound)
        if c["id"] != cleaner["id"]:
            return 5 if l.get("hd", 0) else 0     # put; outside, a mount's attempt, refused
        if not l.get("hd", 0):
            return 1                              # cross in
        if l.get("hv", 0):
            return 5 if l.get("hd", 0) != 1 else 1
        if l.get("hd", 0) != 1:
            return 5
        if any(g.get(("names", x), 0) for x in range(2, NV + 1)):
            return 3
        return 4
    return pick


def run(mach, seed, ncpu, steps, evs, roles=True):
    rng = random.Random(seed)
    g = {}
    cpus = [{"pc": 0, "id": i, "l": {}} for i in range(ncpu)]
    mach.cpus = cpus
    out = outside

    def one(c, pick):
        mach.step(g, c, rng, evs, pick)
        if roles and not mach.moved:
            check(g, cpus)
        quiet_check(g, cpus, quiet, out)
    stall, until = None, 0
    for t in range(steps):
        if t >= until:
            stall = rng.choice(cpus) if rng.random() < 0.5 else None
            until = t + rng.randrange(20, 200)
        c = rng.choice(cpus)
        if c is stall:
            continue
        one(c, pick_random)
    # The rest: every reference put, every name removed, by one CPU; the unmount.
    cleaner = cpus[0]
    pick = pick_drain(cleaner)
    for t in range(3000 * ncpu):
        others = [c for c in cpus if c is not cleaner]
        busy = [c for c in others if not (c["pc"] in (2, 3) and not any(c["l"].get(h, 0) for h in HANDS))]
        if busy:
            one(rng.choice(busy + [cleaner]), pick)
            continue
        if g.get(("mst", 0), 0) == 0 and cleaner["pc"] in (2, 3) and not any(cleaner["l"].get(h, 0) for h in HANDS):
            break
        if g.get(("mst", 0), 0) == 0 and cleaner["pc"] == 3:
            break
        if (cleaner["pc"] == 3 and cleaner["l"].get("hd", 0) == 1 and not cleaner["l"].get("hv", 0)
                and not cleaner["l"].get("um", 0)
                and not any(g.get(("names", x), 0) for x in range(2, NV + 1))):
            # At rest: one reference to the root beside the record's, no name.
            left = [x for x in range(2, NV + 1) if g.get(("nlive", x), 0)]
            if left:
                raise Bad(f"rest: every reference is put and every name removed, and nodes {left} are allocated")
            if g.get(("held", 0), 0) != 1 or g.get(("vcnt", 1), 0) != 2:
                raise Bad(f"rest: held {g.get(('held', 0), 0)} and the root's count {g.get(('vcnt', 1), 0)}, "
                          f"not 1 and 2")
            evs["at rest"] = evs.get("at rest", 0) + 1
            before = evs.get("not busy", 0)
            one(cleaner, pick)
            while cleaner["pc"] != 3:
                one(cleaner, pick)
            if evs.get("not busy", 0) == before:
                raise Bad("rest: the unmount answers busy")
            continue
        one(cleaner, pick)
    else:
        raise Bad("rest: the run does not come to rest")
    left = sorted(k for k, val in g.items() if val != 0 and k[0] in ("vcnt", "ocnt", "nlive", "names", "held", "mst"))
    if left:
        raise Bad(f"rest: the mount is torn down and these are left: {left}")
    evs["ended clean"] = evs.get("ended clean", 0) + 1


# --- mutants ------------------------------------------------------------

def setins(prog, p, ins):
    q = list(prog)
    q[p] = ins
    return q


NOP = [".label", "mutant"]


def swap_release(prog):
    """tmpfs_held_release with its halves exchanged: `held` counted
    down first (pcs 255..260), then the unit put (245..254)."""
    a, b = prog[245:255], prog[255:261]

    def move(block, src, dst, exit_from, exit_to):
        out = []
        for ins in block:
            ins = list(ins)
            for j, t in ((2, ".br"), (1, ".jmp")):
                if ins[0] == t:
                    tgt = ins[j]
                    ins[j] = exit_to if tgt == exit_from else tgt - src + dst
            out.append(ins)
        return out
    nb = move(b, 255, 245, 261, 251)     # the count down, then on to the put
    na = move(a, 245, 251, 255, 261)     # the put, then out
    return prog[:245] + nb + na + prog[261:]


def mutants(prog):
    held = ["Ref.scalar", "held"]
    two = [".sub", [".var", "oh"], [".lit", 2]]
    m = {
        "nocount": setins(prog, 215, NOP),
        "twice": setins(setins(prog, 256, [".cas", "sh", held, [".var", "oh"], two]),
                        259, [".cas", "sh", held, [".var", "oh"], two]),
        "nolock": setins(setins(prog, 206, [".assign", "old", [".lit", 0]]), 219, NOP),
        "early": swap_release(prog),
        "noroot": setins(prog, 153, [".assign", "r", [".lit", 2]]),
        "plain": setins(prog, 195, [".br", ".tt", 202]),
        "nounit": setins(prog, 221, [".jmp", 233]),
        "nobusy": setins(prog, 155, [".jmp", 158]),
        "noreread": setins(prog, 212, NOP),
        "nolook": setins(prog, 104, NOP),
    }
    return m


def machine(prog, name=None):
    at = dict(AT)
    if name == "early":
        at["rel_vcnt"] = (229, 258, 273)
        return Machine(prog, at, LOCK_IN, moved=True)
    if name == "nolock":
        # Judged by what follows from it, not by the lock's absence: neither
        # the roles (the lock's clause fails at once) nor `zero`.
        return Machine(prog, at, LOCK_IN, moved=True, zero=False)
    return Machine(prog, at, LOCK_IN)


# --- the schedules by hand ----------------------------------------------

def directed(prog, name=None):
    """Two schedules. (1) A holds the root and has looked a name up
    whose vnode is not in use; B, holding the root too, asks busy:
    A's hand-out from zero is run wherever it can go beside B's two
    loads, and A then puts everything. (2) A's put takes a vnode's
    count to zero and stops; B unmounts beside it."""
    out = []
    for which in (1, 2):
        try:
            out.append(directed_one(prog, name, which))
        except Bad as e:
            out.append(str(e))
    return out


def directed_one(prog, name, which):
    mach = machine(prog, name)
    rng = random.Random(1)
    g = {}
    cpus = [{"pc": 0, "id": i, "l": {}} for i in range(2)]
    mach.cpus = cpus
    a, b = cpus
    evs = {}
    script = {}

    def pick(nm, bound, c, g_, rng_):
        return script[c["id"]].pop(0) if script.get(c["id"]) else 0

    def one(c):
        mach.step(g, c, rng, evs, pick)
        if not mach.moved:
            check(g, cpus)
        quiet_check(g, cpus, quiet, outside)

    def until(c, f, limit=4000):
        for _ in range(limit):
            if f():
                return
            one(c)
        raise Bad("directed: a CPU does not get there")

    def round_of(c, *choices):
        script[c["id"]] = list(choices)
        until(c, lambda: c["pc"] == 3)
        one(c)
        until(c, lambda: c["pc"] == 3)

    def want(cond_, what):
        if not cond_:
            raise Bad("directed: the schedule was not made: " + what)

    until(a, lambda: a["pc"] == 3)
    until(b, lambda: b["pc"] == 3)
    round_of(a, 0, 0)                   # the mount, published
    round_of(a, 1)                      # A crosses in
    round_of(a, 1, 2, 0)                # A makes node 2 with a name; its vnode in A's other hand
    round_of(a, 1)                      # A puts that vnode: named, not in use
    want(g.get(("names", 2), 0) == 1 and g.get(("vcnt", 2), 0) == 0 and a["l"].get("hd", 0) == 1, "node 2")
    round_of(b, 1)                      # B crosses in
    want(g.get(("vcnt", 1), 0) == 3 and g.get(("held", 0), 0) == 1, "three references to the root")
    if which == 1:
        script[a["id"]] = [0, 1]        # A looks node 2 up
        one(a)
        until(a, lambda: a["pc"] == 193)            # in the hand-out, before its first load
        script[b["id"]] = [4]
        one(b)
        until(b, lambda: b["pc"] == 153)            # B: both locks, held read as 1
        want(b["l"].get("h", 0) == 1, "busy's first load")
        for _ in range(80):                         # A runs as far as it can beside B's section
            if a["pc"] == 3:
                break
            one(a)
        if a["pc"] == 3:                            # the hand-out was made: A puts the root
            want(a["l"].get("hv", 0) == 2, "the hand-out")
            round_of(a, 5)
        until(b, lambda: b["pc"] == 3)              # B's second load and its answer
        if b["l"].get("um", 0):
            until(b, lambda: g.get(("mst", 0), 0) == 0)
        until(a, lambda: a["pc"] == 3)
        want(a["l"].get("hv", 0) == 2 or a["l"].get("hd", 0) == 2, "A holds node 2's vnode at the end")
    else:
        round_of(a, 0, 1)               # A looks node 2 up: its vnode in use, in A's other hand
        round_of(a, 5)                  # A puts the root: it holds node 2's vnode alone
        want(a["l"].get("hd", 0) == 2 and g.get(("vcnt", 1), 0) == 2, "A holds node 2 alone")
        script[a["id"]] = [5]           # A puts it: to just after the count down to zero
        one(a)
        until(a, lambda: g.get(("vcnt", 2), 0) == 0)
        if name == "early":
            until(a, lambda: g.get(("held", 0), 0) == 1)    # its count down made, its unit not yet put
            want(g.get(("ocnt", 2), 0) == 2, "the unit is not put")
        script[b["id"]] = [4]           # B unmounts beside the release
        one(b)
        until(b, lambda: b["pc"] == 3)
        if b["l"].get("um", 0):
            until(b, lambda: g.get(("mst", 0), 0) == 0)
        until(a, lambda: a["pc"] == 3)
    return None


def main():
    prog = read_prog()
    assert len(prog) == 279, len(prog)
    if sys.argv[1:] == ["mutant"]:
        bad = 0
        for name, q in mutants(prog).items():
            got = []
            for roles in (True, False):
                failed = None
                mach = machine(q, name)
                if roles and mach.moved:
                    got.append("(its instructions moved)")
                    continue
                for seed in range(1, 1201 if not roles else 401):
                    try:
                        run(machine(q, name), seed, 2 + seed % 3, 3000, {}, roles)
                    except Bad as e:
                        failed = f"seed {seed}: {e}"
                        break
                got.append(failed)
            if got[1] is None or got[0] is None:
                bad += 1
            print(f"mutant {name:9} by the clauses: {str(got[0])[:90]}")
            print(f"       {'':9} by the state:   {str(got[1])[:90]}")
        if bad:
            print(f"tmpfs_held_sim: {bad} mutants passed")
            sys.exit(1)
        print(f"tmpfs_held_sim: {len(mutants(prog))} mutants, each fails by the state alone, and by the clauses where its instructions have not moved")
        return
    if sys.argv[1:] == ["directed"]:
        bad = 0
        for name in (None, "nolock", "early"):
            q = mutants(prog)[name] if name else prog
            got = directed(q, name)
            for i, r in enumerate(got):
                print(f"directed {i + 1}, {name or 'as written'}: {r if r else 'holds'}")
            if name is None:
                bad += any(got)
            elif name == "nolock":
                bad += got[0] is None
            else:
                bad += got[1] is None
        sys.exit(1 if bad else 0)
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 6000
    seed0 = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    evs = {}
    for seed in range(seed0, seed0 + runs):
        try:
            run(machine(prog), seed, 2 + seed % 4, steps, evs)
        except Bad as e:
            print(f"tmpfs_held_sim: seed {seed}: {e}")
            sys.exit(1)
    need = ["mount", "mount refused", "crossed in", "lookup", "node made", "made and not named", "name made",
            "unlink", "duplicate", "vnode_get", "hand-out, in use", "hand-out from zero",
            "hand-out from zero, a release in flight", "release", "unit put, last", "storage put, last",
            "node freed", "busy", "not busy", "not busy, a crossing waiting", "torn down", "at rest", "ended clean"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("tmpfs_held_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"tmpfs_held_sim: PASS {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need))


if __name__ == "__main__":
    main()
