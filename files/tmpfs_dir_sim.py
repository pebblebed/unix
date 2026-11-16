#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/tmpfs_dir.lean's program on executions, with the invariant of
files/tmpfs_dir_inv.lean (PLAN.md, w2b).

The program is read from the `prog_eq` literal of files/tmpfs_dir.lean;
the clauses below are files/tmpfs_dir_inv.lean's, by hand (the same
names). Random interleavings, one CPU now and then stalled for
hundreds of steps. After every step: every clause of CpuOK, the list's
structure (LOK) and each CPU's place in it (CurOK), the two counts'
equations, a record in one hand; at every vnode_get inside a section
that the count is not zero; and, beside the invariant, what is not
proved: a cookie is drawn once, the list's cookies descend from its
head, and tmpfs_dir_next answers the listed record of the greatest
cookie below `pos`.

    python3 files/tmpfs_dir_sim.py            # about a minute
    python3 files/tmpfs_dir_sim.py mutants    # each change fails

Last line "tmpfs_dir_sim: R runs of S steps on the 218 instructions,
every clause held; ...", the counts of what happened; it fails if a
kind of event never did.
"""
import random
import re
import sys

NV, NE, NN = 3, 3, 2
TOK = re.compile(r'\s*(\(|\)|"[^"]*"|[A-Za-z_.][A-Za-z_.0-9]*|[0-9]+)')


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
    """One application: head and arguments, nested in parentheses."""
    def atom(i):
        t = ts[i]
        if t == "(":
            j = i + 1
            items = []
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


def read_prog(path):
    text = open(path).read()
    body = text[text.index("theorem prog_eq"):]
    prog = []
    for line in body.splitlines():
        m = re.match(r"\s*(\..*?),?\s*-- (\d+)\s*$", line)
        if m:
            assert int(m.group(2)) == len(prog)
            prog.append(parse(tokens(m.group(1))))
    return prog


def ev(e, c):
    if isinstance(e, int):
        return e
    if e == ".cpu":
        return c["id"]
    if isinstance(e, list):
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
    assert r[0] == "Ref.at"
    return (r[1], ev(r[2], c))


class Bad(Exception):
    pass


GETS = (72, 108, 117, 18)       # the vnode_gets: a lookup's, an insert's two, the test's


def step(prog, g, c, rng, evs, ghost):
    ins = prog[c["pc"]]
    op, l, pc = ins[0], c["l"], c["pc"]
    nxt = pc + 1
    if op == ".br":
        if not cond(ins[1], c):
            nxt = ins[2]
    elif op == ".jmp":
        nxt = ins[1]
    elif op == ".choose":
        l[ins[1]] = rng.randrange(ev(ins[2], c))
    elif op == ".assign":
        l[ins[1]] = ev(ins[2], c)
    elif op == ".load":
        l[ins[1]] = g.get(ref(ins[2], c), 0)
    elif op == ".xchg":
        k = ref(ins[2], c)
        if k[0] == "ecookie":
            if ev(ins[3], c) in ghost["cookies"]:
                raise Bad(f"pc {pc}: cookie {ev(ins[3], c)} drawn twice")
            ghost["cookies"].add(ev(ins[3], c))
        l[ins[1]], g[k] = g.get(k, 0), ev(ins[3], c)
    elif op == ".fetchAdd":
        k = ref(ins[2], c)
        if k[0] == "vcnt" and pc in GETS and g.get(k, 0) == 0:
            raise Bad(f"pc {pc}: a reference taken to vnode {k[1]}, whose count is zero")
        l[ins[1]], g[k] = g.get(k, 0), g.get(k, 0) + ev(ins[3], c)
    elif op == ".cas":
        k = ref(ins[2], c)
        old = g.get(k, 0)
        if old == ev(ins[3], c):
            g[k] = ev(ins[4], c)
        l[ins[1]] = old
    elif op == ".prim":
        pass
    else:
        raise ValueError(ins)
    for name, at in (("found", 73), ("missed", 76), ("exists", 109), ("inserted", 124), ("removed", 169),
                     ("release", 45), ("release", 135), ("release", 184), ("free", 128), ("free", 189),
                     ("listed", 215)):
        if nxt == at:
            evs[name] = evs.get(name, 0) + 1
    c["pc"] = nxt


# --- the invariant, as files/tmpfs_dir_inv.lean has it --------------------

def testP(p):
    return p in (58, 94, 149, 198)


def heldP(p):
    return p in (59, 95, 150, 199) or 62 <= p <= 76 or 98 <= p <= 125 or 153 <= p <= 175 or 202 <= p <= 216


def meP(p):
    return 55 <= p <= 61 or 91 <= p <= 97 or 146 <= p <= 152 or 195 <= p <= 201


def selfP(p):
    return 56 <= p <= 61 or 92 <= p <= 97 or 147 <= p <= 152 or 196 <= p <= 201


def lpP(p):
    return 54 <= p <= 61 or 90 <= p <= 97 or 145 <= p <= 152 or 194 <= p <= 201


def put_held(p, l, a):
    return p in (a, a + 1, a + 3, a + 4) or (p in (a + 2, a + 5) and l.get("sn", 0) != l.get("ov", 0))


def has(c):
    """The record this CPU has to itself (0: none): claimed and not
    yet in the list, or taken out of it and not yet freed."""
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    if (p == 85 and L("ok") == 0) or 86 <= p <= 123 or (p in (125, 126) and L("x2") != 0) or p == 127:
        return L("e")
    if p in (166, 168, 169, 170, 171) or (p in (174, 156) and L("nd") != 0) or \
            (175 <= p <= 187 and L("nd") != 0) or p == 188:
        return L("cur")
    return 0


def blank(c):
    """Where the record a CPU has names no node."""
    p = c["pc"]
    return has(c) != 0 and not 121 <= p <= 123 and p not in (166, 168)


def heldV(c):
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    out = [L("hv")]
    if (p == 9 and L("ok") == 0) or p == 10:
        out.append(L("x"))
    if p == 19:
        out.append(L("x"))
    if (p == 28 and L("ok") == L("k")) or p == 29:
        out.append(L("x"))
    if put_held(p, l, 38):
        out.append(L("x"))
    if p in (64, 73, 75, 76, 77):
        out.append(L("x"))
    if (99 <= p <= 127 and p != 108) or put_held(p, l, 128):
        out.append(L("x2"))
    if 118 <= p <= 120:
        out.append(L("x"))
    if 154 <= p <= 176 or put_held(p, l, 177):
        out.append(L("nd"))
    return out


def heldN(c):
    """A link counted and its record's word not yet stored, or the
    word cleared and the link not yet counted down."""
    p, l = c["pc"], c["l"]
    if p == 120:
        return [l.get("x", 0)]
    if p in (169, 170):
        return [l.get("nd", 0)]
    return []


def chain(g):
    """The list from the directory's head; None if it does not end."""
    out, a = [], g.get(("dhead", 0), 0)
    while a != 0:
        if a in out or len(out) > NE:
            return None
        out.append(a)
        a = g.get(("enext", a), 0)
    return out


def cpu_ok(g, c, lst):
    p, l, i = c["pc"], c["l"], c["id"]
    L = lambda x: l.get(x, 0)
    G = lambda w, j: g.get((w, j), 0)
    nm_free = lambda: all(G("ename", a) != L("nm") for a in lst)

    def scan(prev=False):
        """The cursor's place: what is before it has another name."""
        cur = L("cur")
        if cur != 0 and cur not in lst:
            return False
        pre = lst[:lst.index(cur)] if cur != 0 else lst
        if any(G("ename", a) == L("nm") for a in pre):
            return False
        if prev:
            return L("prev") == (pre[-1] if pre else 0)
        return True

    def found(x):
        cur = L("cur")
        return cur in lst and G("ename", cur) == L("nm") and G("enode", cur) == L(x) and L(x) != 0

    cl = {
        "cur": (p >= 1, lambda: G("current", i) == i + 1),
        "me": (meP(p), lambda: L("me") == i),
        "self": (selfP(p), lambda: L("self") == i + 1),
        "lp": (lpP(p) or heldP(p), lambda: L("l") == 0),
        "holdsH": (heldP(p), lambda: G("owner", L("l")) == i + 1),
        "holdsT": (testP(p) and L("old") == 0, lambda: G("owner", L("l")) == i + 1),
        "d0": (53 <= p <= 76 or 88 <= p <= 125 or 144 <= p <= 175 or 193 <= p <= 216, lambda: L("d") == 0),
        "h0": (6 <= p <= 10 or 24 <= p <= 29 or 51 <= p <= 77, lambda: L("hv") == 0),
        "hvnz": (p == 36 or 82 <= p <= 127, lambda: L("hv") != 0),
        "k2": (p == 27, lambda: L("k") != 0),
        "x3": (p == 37, lambda: L("x") == L("hv")),
        "xnz": (37 <= p <= 43, lambda: L("x") != 0),
        "xv": (89 <= p <= 125, lambda: L("x") == L("hv")),
        "e83": (p == 83, lambda: L("e") < NE),
        "eb": (84 <= p <= 127, lambda: 1 <= L("e") <= NE),
        "hasW": (has(c) != 0, lambda: G("estate", has(c)) != 0 and has(c) not in lst and 1 <= has(c) <= NE),
        "blankW": (blank(c), lambda: G("enode", has(c)) == 0),
        # the lookup
        "lk0": (p == 63, lambda: L("x") == 0),
        "lkS": (p in (64, 75), lambda: (L("x") == 0 and scan()) or found("x")),
        "lkC": (65 <= p <= 70 or p == 74, lambda: L("x") == 0 and scan() and L("cur") != 0),
        "lkK": (p == 66, lambda: L("k") == G("ename", L("cur"))),
        "lkY": (p in (67, 68, 71), lambda: G("ename", L("cur")) == L("nm")),
        "lkN": (p in (69, 74), lambda: G("ename", L("cur")) != L("nm")),
        "lkO": (p in (68, 70), lambda: (L("ok") != 0) == (G("ename", L("cur")) == L("nm"))),
        "lkX": (p == 71, lambda: L("x") == 0 and L("cur") in lst),
        "lkF": (p in (72, 73), lambda: found("x")),
        "lkR": (p == 76, lambda: found("x") or (L("x") == 0 and nm_free())),
        # the insert
        "in0": (p == 99, lambda: L("x2") == 0),
        "inS": (p in (100, 111), lambda: (L("x2") == 0 and scan()) or found("x2")),
        "inC": (101 <= p <= 106 or p == 110, lambda: L("x2") == 0 and scan() and L("cur") != 0),
        "inK": (p == 102, lambda: L("k") == G("ename", L("cur"))),
        "inY": (p in (103, 104, 107), lambda: G("ename", L("cur")) == L("nm")),
        "inN": (p in (105, 110), lambda: G("ename", L("cur")) != L("nm")),
        "inO": (p in (104, 106), lambda: (L("ok") != 0) == (G("ename", L("cur")) == L("nm"))),
        "inX": (p == 107, lambda: L("x2") == 0 and L("cur") in lst),
        "inF": (p in (108, 109), lambda: found("x2")),
        "inR": (p == 112, lambda: found("x2") or (L("x2") == 0 and nm_free())),
        "inA": (113 <= p <= 123, lambda: L("x2") == 0 and nm_free()),
        "inM": (114 <= p <= 123, lambda: G("ename", L("e")) == L("nm")),
        "inE": (121 <= p <= 123, lambda: G("enode", L("e")) == L("x")),
        "inH": (p == 122, lambda: L("nx") == G("dhead", 0)),
        "inL": (p == 123, lambda: G("enext", L("e")) == G("dhead", 0)),
        "inD": (p in (124, 125) and L("x2") == 0,
                lambda: L("e") in lst and G("ename", L("e")) == L("nm") and G("enode", L("e")) == L("x")),
        "inB": (p == 125 and L("x2") != 0, lambda: found("x2")),
        # the remove
        "rm0": (p in (154, 155), lambda: L("nd") == 0),
        "rmP": (p == 155, lambda: L("prev") == 0),
        "rmS": (p in (156, 174) and L("nd") == 0, lambda: scan(prev=True)),
        "rmC": (157 <= p <= 165 or p in (167, 172), lambda: L("nd") == 0 and scan(prev=True) and L("cur") != 0),
        "rmT": (p == 173, lambda: L("nd") == 0 and scan() and L("cur") != 0 and L("prev") == L("cur")),
        "rmK": (p == 158, lambda: L("k") == G("ename", L("cur"))),
        "rmY": (p in (159, 160) or 163 <= p <= 165 or p == 167, lambda: G("ename", L("cur")) == L("nm")),
        "rmN": (p in (161, 172, 173), lambda: G("ename", L("cur")) != L("nm")),
        "rmO": (p in (160, 162), lambda: (L("ok") != 0) == (G("ename", L("cur")) == L("nm"))),
        "rmX": (p in (164, 165, 167), lambda: L("nx") == G("enext", L("cur"))),
        "rmV": (p == 165, lambda: L("prev") == 0),
        "rmW": (p == 167, lambda: L("prev") != 0),
        "rmU": (p in (166, 168), lambda: L("nd") == 0 and G("enode", L("cur")) != 0),
        "rmG": (p in (166, 168, 169, 170, 171) or (p in (174, 156, 175) and L("nd") != 0), lambda: nm_free()),
        "rmR": (p == 175, lambda: nm_free()),
        "rmZ": (175 <= p <= 187 and L("nd") == 0, lambda: L("cur") == 0),
        "rmL": (p == 170, lambda: L("c") == G("nlink", L("nd"))),
        "ndnz": (169 <= p <= 171, lambda: L("nd") != 0),
        # the next
        "nxC": (205 <= p <= 212, lambda: L("cur") == 0 or L("cur") in lst),
        "nxN": (206 <= p <= 211, lambda: L("cur") != 0),
        "nxB": (204 <= p <= 216, lambda: L("best") == 0 or L("best") in lst),
        "nxU": (p == 214, lambda: L("best") in lst),
        "x2nz": (127 <= p <= 133, lambda: L("x2") != 0),
        "ndp": (177 <= p <= 182, lambda: L("nd") != 0),
        "nx0": (p == 203, lambda: L("best") == 0),
        "cnz": (157 <= p <= 173 or p == 188, lambda: L("cur") != 0),
        "inL2": (p == 119, lambda: L("c") == G("nlink", L("x"))),
    }
    for name, (guard, fact) in cl.items():
        if guard and not fact():
            raise Bad(f"cpu {i} at pc {p}: clause {name}; locals {l}; list {lst}")


def check(g, cpus, ghost):
    G = lambda w, j: g.get((w, j), 0)
    lst = chain(g)
    if lst is None:
        raise Bad("the list does not end")
    for a in lst:
        if not 1 <= a <= NE:
            raise Bad(f"LOK.rng {a}")
        if G("enode", a) == 0:
            raise Bad(f"LOK.live: record {a} is listed and names nothing")
        if G("estate", a) == 0:
            raise Bad(f"LOK.st: record {a} is listed and free")
    names = [G("ename", a) for a in lst]
    if len(set(names)) != len(names):
        raise Bad(f"LOK.uq: a name twice in {lst}: {names}")
    for a in range(1, NE + 1):
        if G("estate", a) == 0 and G("enode", a) != 0:
            raise Bad(f"dead: record {a} is free and names a node")
    for c in cpus:
        cpu_ok(g, c, lst)
    hold = [c for c in cpus if heldP(c["pc"]) or (testP(c["pc"]) and c["l"].get("old", 0) == 0)]
    if len(hold) > 1:
        raise Bad("two holders")
    for a in range(1, NE + 1):
        if sum(1 for c in cpus if has(c) == a) > 1:
            raise Bad(f"ox: record {a} in two hands")
        if G("estate", a) != 0 and a not in lst and not any(has(c) == a for c in cpus):
            raise Bad(f"leak: record {a} is claimed, not listed and nobody's")
    for x in range(1, NV + 1):
        names = sum(1 for a in range(NE + 1) if G("enode", a) == x)
        held = sum(heldV(c).count(x) for c in cpus)
        if G("vcnt", x) != G("ext", x) + names + held:
            raise Bad(f"eq: vnode {x}: count {G('vcnt', x)}, elsewhere {G('ext', x)}, names {names}, "
                      f"held {held}: {[(c['pc'], heldV(c)) for c in cpus]}")
        if G("nlink", x) != names + sum(heldN(c).count(x) for c in cpus):
            raise Bad(f"nl: vnode {x}: nlink {G('nlink', x)}, names {names}")
    # beside the invariant: cookies descend, and the next's answer
    cks = [G("ecookie", a) for a in lst]
    if not holding_insert(cpus) and cks != sorted(cks, reverse=True):
        raise Bad(f"cookies do not descend: {cks}")
    for c in cpus:
        if c["pc"] == 216:
            below = [k for k in cks if k < c["l"].get("pos", 0)]
            want = max(below) if below else 0
            if c["l"].get("bc", 0) != want:
                raise Bad(f"next: answered {c['l'].get('bc', 0)}, the greatest cookie below is {want}")


def holding_insert(cpus):
    return False


def run(prog, seed, ncpu, steps, evs):
    rng = random.Random(seed)
    g = {("dnextc", 0): 2}
    cpus = [{"pc": 0, "id": i, "l": {}} for i in range(ncpu)]
    stalled = {}
    ghost = {"cookies": set()}
    for t in range(steps):
        k = rng.randrange(ncpu)
        if stalled.get(k, 0) > t:
            continue
        if rng.random() < 0.002:
            stalled[k] = t + rng.randrange(100, 600)
        step(prog, g, cpus[k], rng, evs, ghost)
        check(g, cpus, ghost)


MUTANTS = {
    # a lookup's reference taken after the release
    "get after release": lambda prog: swap(prog, 72, 76),
    # the record linked before its node word is stored
    "linked blank": lambda prog: rot(prog, 120, 123),
    # the remove's put inside the scan's found arm, before the word is cleared
    "no unlink": lambda prog: nop(prog, 165, 167),
    # the insert does not look for the name
    "no scan": lambda prog: setins(prog, 99, [".assign", "cur", [".lit", 0]]),
}


def swap(prog, a, b):
    q = list(prog)
    q[a], q[b] = q[b], q[a]
    return q


def rot(prog, a, b):
    q = list(prog)
    q[a:b + 1] = q[a + 1:b + 1] + [q[a]]
    return q


def nop(prog, *pcs):
    q = list(prog)
    for p in pcs:
        q[p] = [".prim", "nothing"]
    return q


def setins(prog, p, ins):
    q = list(prog)
    q[p] = ins
    return q


def main():
    prog = read_prog(__file__.replace("tmpfs_dir_sim.py", "tmpfs_dir.lean"))
    assert len(prog) == 218, len(prog)
    if sys.argv[1:] == ["mutants"]:
        for name, f in MUTANTS.items():
            q = f(prog)
            failed = None
            for seed in range(1, 9):
                try:
                    run(q, seed, 2 + seed % 3, 30000, {})
                except Bad as e:
                    failed = str(e)
                    break
            if failed is None:
                print(f"tmpfs_dir_sim: the mutant '{name}' passed")
                sys.exit(1)
            print(f"mutant '{name}' fails: {failed[:100]}")
        print(f"tmpfs_dir_sim: {len(MUTANTS)} mutants, each fails")
        return
    runs, steps = 20, 60000
    evs = {}
    for seed in range(1, runs + 1):
        try:
            run(prog, seed, 2 + seed % 3, steps, evs)
        except Bad as e:
            print(f"tmpfs_dir_sim: seed {seed}: {e}")
            sys.exit(1)
    need = ["found", "missed", "exists", "inserted", "removed", "release", "free", "listed"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("tmpfs_dir_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"tmpfs_dir_sim: {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need))


if __name__ == "__main__":
    main()
