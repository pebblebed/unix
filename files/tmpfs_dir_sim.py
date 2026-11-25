#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/tmpfs_dir.lean's program on executions, with the invariant of
files/tmpfs_dir_inv.lean (PLAN.md, w2b and w2d).

The program is read from the `prog_eq` literal of files/tmpfs_dir.lean;
the clauses below are files/tmpfs_dir_inv.lean's, by hand (the same
names). Random interleavings, one CPU now and then stalled for
hundreds of steps. After every step: every clause of CpuOK, each
directory's list (LOK), the lists together (TOK: no record in two,
none in a node that is not a live directory) and each CPU's place in
its directory's (CurOK), the two counts' equations (a vnode's count
with the parent words naming it, a link count with a live
directory's own link and its live children's), a record in one hand,
a node that is no directory without a parent word or a child (K0),
the parent words without a cycle (Rank); at every vnode_get inside a
section that the count is not zero; and, beside the invariant, what
is not proved: a cookie is drawn once in a directory, a list's
cookies descend from its head, tmpfs_dir_next answers the listed
record of the greatest cookie below `pos`, and, with no CPU inside a
section, a live directory has a parent word and, unless it is a
root, exactly one record, in its parent's list, and a dead one has
none.

    python3 files/tmpfs_dir_sim.py            # a few minutes
    python3 files/tmpfs_dir_sim.py mutants    # each change fails

Last line "tmpfs_dir_sim: R runs of S steps on the 377 instructions,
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


# How often the test takes each of its thirteen operations here: any
# choice is a run of the program. Two mixes, a run each by turns: the
# first keeps a directory in the second hand long enough for names to
# be made and removed in it; the second lets the hands go often, so
# that a removed directory comes to be referenced by nobody and its
# parent word is taken (the orphan), which the first hardly reaches.
OPW_NAMES = (3, 1, 1, 1, 3, 5, 4, 1, 3, 0.3, 2, 1, 2)
OPW_DROPS = (3, 1, 1, 3, 3, 5, 4, 1, 3, 1.5, 2, 1, 3)
OPW = OPW_NAMES

GETS = (72, 110, 121, 18, 134, 307, 329)   # the vnode_gets: a lookup's, an insert's two, the test's,
                                             # a parent word's (mkdir's, a root's), a parent's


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
        if ins[1] == "op":
            l["op"] = rng.choices(range(len(OPW)), OPW)[0]
        else:
            l[ins[1]] = rng.randrange(ev(ins[2], c))
    elif op == ".assign":
        l[ins[1]] = ev(ins[2], c)
    elif op == ".load":
        l[ins[1]] = g.get(ref(ins[2], c), 0)
    elif op == ".xchg":
        k = ref(ins[2], c)
        if k[0] == "ecookie":
            key = (l.get("d", 0), ev(ins[3], c))
            if key in ghost["cookies"]:
                raise Bad(f"pc {pc}: cookie {key} drawn twice")
            ghost["cookies"].add(key)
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
        if ins[1] == "get_later":       # the mutant "get after release": the lookup's count, owed
            l["_late"] = l.get("x", 0)
    else:
        raise ValueError(ins)
    if pc == 76 and l.get("_late", 0):  # and taken once the lock is released
        k = ("vcnt", l["_late"])
        l["_late"] = 0
        if g.get(k, 0) == 0:
            raise Bad(f"pc {pc}: a reference taken to vnode {k[1]}, whose count is zero")
        g[k] = g.get(k, 0) + 1
    for name, at in (("found", 73), ("missed", 76), ("exists", 111), ("inserted", 128), ("removed", 207),
                     ("release", 45), ("release", 153), ("release", 233), ("free", 146), ("free", 239),
                     ("listed", 266), ("mkdir", 138), ("rmdir", 212), ("root", 311), ("parent", 330),
                     ("orphaned", 362), ("refused", 142), ("isdir", 191), ("notdir", 195), ("notempty", 199)):
        if nxt == at:
            evs[name] = evs.get(name, 0) + 1
    if nxt == 360 and g.get(("parent", l.get("x", 0)), 0) not in (0, l.get("x", 0)):
        evs["orphan of a child"] = evs.get("orphan of a child", 0) + 1
    c["pc"] = nxt


# --- the invariant, as files/tmpfs_dir_inv.lean has it --------------------

ACQ = (53, 91, 167, 244, 293, 318, 347)     # each acquire's first instruction
REL = (76, 143, 224, 267, 312, 331, 363)    # and its section's release


def testP(p):
    return any(p == a + 5 for a in ACQ)


def heldP(p):
    return any(p == a + 6 or a + 9 <= p <= r for a, r in zip(ACQ, REL))


def meP(p):
    return any(a + 2 <= p <= a + 8 for a in ACQ)


def selfP(p):
    return any(a + 3 <= p <= a + 8 for a in ACQ)


def lpP(p):
    return any(a + 1 <= p <= a + 8 for a in ACQ)


def put_held(p, l, a):
    return p in (a, a + 1, a + 3, a + 4) or (p in (a + 2, a + 5) and l.get("sn", 0) != l.get("ov", 0))


def has(c):
    """The record this CPU has to itself (0: none): claimed and not
    yet in a list, refused by the insert, or taken out of a list and
    not yet freed."""
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    if (p == 85 and L("ok") == 0) or 86 <= p <= 127 or p == 141 or \
            (p in (142, 143, 144) and (L("x2") != 0 or L("er") != 0)) or p == 145 or \
            (p == 156 and L("er") != 0) or p == 157:
        return L("e")
    if p == 204 or 206 <= p <= 219 or \
            ((p in (220, 223, 179, 237) or 224 <= p <= 235) and L("nd") != 0) or p == 238:
        return L("cur")
    return 0


def blank(c):
    """Where the record a CPU has names no node."""
    p = c["pc"]
    return has(c) != 0 and not 125 <= p <= 127 and p not in (204, 206)


def heldV(c):
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    out = [L("hv")]
    if p != 272:
        out.append(L("hd"))
    if (p == 9 and L("ok") == 0) or p == 10:
        out.append(L("x"))
    if p == 19:
        out.append(L("x"))
    if (p == 28 and L("ok") == L("k")) or p == 29:
        out.append(L("x"))
    if put_held(p, l, 38) or put_held(p, l, 279):
        out.append(L("x"))
    if p in (64, 73, 75, 76, 77):
        out.append(L("x"))
    if (101 <= p <= 145 and p != 110) or put_held(p, l, 146):
        out.append(L("x2"))
    if 122 <= p <= 124 or 308 <= p <= 310:
        out.append(L("x"))
    if 135 <= p <= 137:
        out.append(L("d"))
    if 177 <= p <= 225 or put_held(p, l, 226):
        out.append(L("nd"))
    if 330 <= p <= 332 or put_held(p, l, 333) or 361 <= p <= 364 or put_held(p, l, 365):
        out.append(L("p"))
    return out


def heldN(c):
    """A link counted and its word not yet stored, or a word cleared
    and its link not yet counted down."""
    p, l = c["pc"], c["l"]
    out = []
    if p in (124, 133, 306, 310):
        out.append(l.get("x", 0))
    if p == 137:
        out.append(l.get("d", 0))
    if p in (207, 208, 212, 213):
        out.append(l.get("nd", 0))
    if 212 <= p <= 216:
        out.append(l.get("p", 0))
    return out


def chain(g, d):
    """The list from directory d's head; None if it does not end."""
    out, a = [], g.get(("dhead", d), 0)
    while a != 0:
        if a in out or len(out) > NE:
            return None
        out.append(a)
        a = g.get(("enext", a), 0)
    return out


def cpu_ok(g, c, lists):
    p, l, i = c["pc"], c["l"], c["id"]
    L = lambda x: l.get(x, 0)
    G = lambda w, j: g.get((w, j), 0)
    lst = lists.get(L("d"), [])
    nm_free = lambda: all(G("ename", a) != L("nm") for a in lst)
    par0 = lambda x: G("parent", L(x)) == 0 and all(G("parent", y) != L(x) for y in range(NV + 1))
    childless = lambda x: all(G("parent", y) != L(x) for y in range(NV + 1))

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

    def chk():
        """rmChk and rmOk: what the remove's tests found of the node."""
        if L("wd") == 0:
            return G("dstate", L("vx")) == 0
        return G("dstate", L("vx")) == 1 and G("dhead", L("vx")) == 0

    cl = {
        "cur": (p >= 1, lambda: G("current", i) == i + 1),
        "me": (meP(p), lambda: L("me") == i),
        "self": (selfP(p), lambda: L("self") == i + 1),
        "lp": (lpP(p) or heldP(p), lambda: L("l") == 0),
        "holdsH": (heldP(p), lambda: G("owner", L("l")) == i + 1),
        "holdsT": (testP(p) and L("old") == 0, lambda: G("owner", L("l")) == i + 1),
        "dh": (88 <= p <= 143, lambda: L("d") == L("hd")),
        "h0": (6 <= p <= 10 or 24 <= p <= 29 or 51 <= p <= 77, lambda: L("hv") == 0),
        "hvnz": (p == 36 or 82 <= p <= 143 or p in (292, 317), lambda: L("hv") != 0),
        "hvb": (82 <= p <= 88 or p in (292, 317), lambda: L("hv") < NV + 1),
        "k2": (p == 27, lambda: L("k") != 0),
        "x3": (p == 37, lambda: L("x") == L("hv")),
        "x9": (p == 278, lambda: L("x") == L("hd")),
        "xnz": (37 <= p <= 43 or 278 <= p <= 284, lambda: L("x") != 0),
        "hd8": (p == 271, lambda: L("hd") == 0),
        "hd7": (p == 277, lambda: L("hd") != 0),
        "hd9": (p == 272, lambda: L("hd") == L("hv")),
        "xv": (89 <= p <= 143 or 293 <= p <= 312 or 318 <= p <= 332, lambda: L("x") == L("hv")),
        "xb": (89 <= p <= 143 or 293 <= p <= 312 or 318 <= p <= 332 or 347 <= p <= 363, lambda: 1 <= L("x") <= NV),
        "xc": (p == 346, lambda: L("x") < NV + 1),
        "e83": (p == 83, lambda: L("e") < NE),
        "eb": (84 <= p <= 157, lambda: 1 <= L("e") <= NE),
        "hasS": (has(c) != 0, lambda: G("estate", has(c)) != 0 and 1 <= has(c) <= NE),
        "hasL": (has(c) != 0, lambda: all(has(c) not in m for m in lists.values())),
        "blankW": (blank(c), lambda: G("enode", has(c)) == 0),
        "er0": (91 <= p <= 141, lambda: L("er") == 0),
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
        "lkZ": (65 <= p <= 71 or p == 74, lambda: L("x") == 0),
        # the insert
        "in0": (p == 101, lambda: L("x2") == 0),
        "inS": (p in (102, 113), lambda: (L("x2") == 0 and scan()) or found("x2")),
        "inC": (103 <= p <= 108 or p == 112, lambda: L("x2") == 0 and scan() and L("cur") != 0),
        "inK": (p == 104, lambda: L("k") == G("ename", L("cur"))),
        "inY": (p in (105, 106, 109), lambda: G("ename", L("cur")) == L("nm")),
        "inN": (p in (107, 112), lambda: G("ename", L("cur")) != L("nm")),
        "inO": (p in (106, 108), lambda: (L("ok") != 0) == (G("ename", L("cur")) == L("nm"))),
        "inX": (p == 109, lambda: L("x2") == 0 and L("cur") in lst),
        "inF": (p in (110, 111), lambda: found("x2")),
        "inR": (p == 114, lambda: found("x2") or (L("x2") == 0 and nm_free())),
        "inA": (115 <= p <= 127 or p == 141, lambda: L("x2") == 0 and nm_free()),
        "inDs": (p == 116, lambda: L("ds") == G("dstate", L("d"))),
        "inLv": (117 <= p <= 137, lambda: G("dstate", L("d")) == 1),
        "inDd": (p == 141, lambda: G("dstate", L("d")) != 1),
        "inRf": (p in (142, 143) and L("x2") == 0 and L("er") != 0, lambda: G("dstate", L("d")) != 1),
        "inM": (118 <= p <= 127, lambda: G("ename", L("e")) == L("nm")),
        "cx": (p in (123, 132, 305, 309), lambda: L("c") == G("nlink", L("x"))),
        "inE": (125 <= p <= 127, lambda: G("enode", L("e")) == L("x")),
        "inH": (p == 126, lambda: L("nx") == G("dhead", L("d"))),
        "inL": (p == 127, lambda: G("enext", L("e")) == G("dhead", L("d"))),
        "dsx": (p in (130, 303, 358, 359), lambda: L("ds") == G("dstate", L("x"))),
        "fr": (131 <= p <= 137 or 304 <= p <= 310, lambda: par0("x")),
        "s0": (131 <= p <= 133 or 304 <= p <= 306, lambda: G("dstate", L("x")) == 0),
        "s1": (134 <= p <= 137 or 307 <= p <= 310, lambda: G("dstate", L("x")) == 1),
        "inC3": (p == 136, lambda: L("c") == G("nlink", L("d"))),
        "inD": ((128 <= p <= 140 or p in (142, 143)) and L("x2") == 0 and L("er") == 0,
                lambda: L("e") in lst and G("ename", L("e")) == L("nm") and G("enode", L("e")) == L("x")),
        "inB": (p == 143 and L("x2") != 0, lambda: found("x2")),
        "inG": (p in (142, 143) and L("x2") == 0 and L("er") != 0, lambda: nm_free()),
        "inZ": (103 <= p <= 109 or p == 112 or 115 <= p <= 142 or p in (156, 157), lambda: L("x2") == 0),
        # the remove
        "rm0": (p in (177, 178, 221, 222, 236) or 180 <= p <= 206, lambda: L("nd") == 0),
        "rmP": (p == 178, lambda: L("prev") == 0),
        "rmS": (p in (179, 223) and L("nd") == 0 and L("er") == 0, lambda: scan(prev=True)),
        "rmC": (180 <= p <= 203 or p in (205, 221), lambda: scan(prev=True) and L("cur") != 0),
        "rmT": (p == 222, lambda: scan() and L("cur") != 0 and L("prev") == L("cur")),
        "rmK": (p == 181, lambda: L("k") == G("ename", L("cur"))),
        "rmY": (p in (182, 183, 205) or 186 <= p <= 203, lambda: G("ename", L("cur")) == L("nm")),
        "rmN": (p in (184, 221, 222), lambda: G("ename", L("cur")) != L("nm")),
        "rmO": (p in (183, 185), lambda: (L("ok") != 0) == (G("ename", L("cur")) == L("nm"))),
        "rmVx": (187 <= p <= 206, lambda: L("vx") == G("enode", L("cur"))),
        "rmDs": (188 <= p <= 193, lambda: L("ds") == G("dstate", L("vx"))),
        "rmA": (189 <= p <= 192, lambda: L("wd") == 0),
        "rmB": (193 <= p <= 199 or 210 <= p <= 218, lambda: L("wd") != 0),
        "rmF": (p == 191, lambda: L("er") != 0),
        "rmLv": (196 <= p <= 198, lambda: G("dstate", L("vx")) == 1),
        "rmNx": (p == 197, lambda: L("nx") == G("dhead", L("vx"))),
        "rmChk": (p in (192, 195, 199, 200) and L("er") == 0, chk),
        "rmOk": (201 <= p <= 206, chk),
        "rmX": (p in (202, 203, 205), lambda: L("nx") == G("enext", L("cur"))),
        "rmV": (p == 203, lambda: L("prev") == 0),
        "rmW": (p == 205, lambda: L("prev") != 0),
        "rmU": (p in (204, 206), lambda: G("enode", L("cur")) != 0),
        "rmG": (p == 204 or 206 <= p <= 219 or (p in (220, 223, 179, 224) and L("nd") != 0) or
                (p == 224 and L("er") == 0), lambda: nm_free()),
        "rmL": (p in (208, 213), lambda: L("c") == G("nlink", L("nd"))),
        "rmL3": (p == 216, lambda: L("c") == G("nlink", L("p"))),
        "ndnz": (207 <= p <= 219, lambda: L("nd") != 0),
        "ndb": (207 <= p <= 216, lambda: L("nd") <= NV),
        "rmNd": (207 <= p <= 211 and L("wd") != 0,
                 lambda: G("dstate", L("nd")) == 1 and G("dhead", L("nd")) == 0),
        "rmQ": ((207 <= p <= 209 or p in (219, 220, 223, 179, 224)) and L("nd") != 0 and L("wd") == 0,
                lambda: G("dstate", L("nd")) == 0),
        "rmR": ((212 <= p <= 220 or p in (223, 179, 224)) and L("nd") != 0 and L("wd") != 0,
                lambda: G("dstate", L("nd")) == 2),
        "rmPp": (p == 211, lambda: L("p") == G("parent", L("nd"))),
        "pnz": (p in (215, 216), lambda: L("p") != 0),
        "rmEn": (p == 220 and L("nd") == 0, lambda: L("er") != 0),
        "rmZ": (p == 237 and L("nd") == 0, lambda: L("cur") == 0),
        "cnz": (180 <= p <= 222 or p == 238, lambda: L("cur") != 0),
        "x2nz": (145 <= p <= 151, lambda: L("x2") != 0),
        "ndp": (226 <= p <= 235, lambda: L("nd") != 0),
        # the next
        "nxC": (256 <= p <= 263, lambda: L("cur") == 0 or L("cur") in lst),
        "nxN": (257 <= p <= 262, lambda: L("cur") != 0),
        "nxB": (255 <= p <= 267, lambda: L("best") == 0 or L("best") in lst),
        "nxU": (p == 265, lambda: L("best") in lst),
        "nx0": (p == 254, lambda: L("best") == 0),
        # the parent, the orphan
        "paP": (p in (328, 329), lambda: L("p") == G("parent", L("x"))),
        "ppz": (p == 329 or 333 <= p <= 338 or 365 <= p <= 370, lambda: L("p") != 0),
        "orZ": (357 <= p <= 360, lambda: L("p") == 0),
        "orK": (p == 359 and L("k") == 0, lambda: childless("x")),
        "orA": (p in (360, 361), lambda: G("dstate", L("x")) == 2 and childless("x")),
        "orB": (p == 361, lambda: G("parent", L("x")) == 0),
    }
    for name, (guard, fact) in cl.items():
        if guard and not fact():
            raise Bad(f"cpu {i} at pc {p}: clause {name}; locals {l}; list {lst}")


def check(g, cpus, ghost):
    G = lambda w, j: g.get((w, j), 0)
    lists = {}
    for d in range(NV + 1):
        lst = chain(g, d)
        if lst is None:
            raise Bad(f"the list of {d} does not end")
        lists[d] = lst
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
        if G("dstate", d) != 1 and lst:
            raise Bad(f"TOK.dd: node {d}, state {G('dstate', d)}, lists {lst}")
    every = [a for d in lists for a in lists[d]]
    if len(set(every)) != len(every):
        raise Bad(f"TOK.dj: a record in two lists: {lists}")
    for a in range(1, NE + 1):
        if G("estate", a) == 0 and G("enode", a) != 0:
            raise Bad(f"dead: record {a} is free and names a node")
        if G("enode", a) > NV:
            raise Bad(f"rng: record {a} names {G('enode', a)}")
    for c in cpus:
        cpu_ok(g, c, lists)
    hold = [c for c in cpus if heldP(c["pc"]) or (testP(c["pc"]) and c["l"].get("old", 0) == 0)]
    if len(hold) > 1:
        raise Bad("two holders")
    for a in range(1, NE + 1):
        if sum(1 for c in cpus if has(c) == a) > 1:
            raise Bad(f"ox: record {a} in two hands")
        if G("estate", a) != 0 and a not in every and not any(has(c) == a for c in cpus):
            raise Bad(f"leak: record {a} is claimed, not listed and nobody's")
    if G("dstate", 0) != 0:
        raise Bad("dz: NULL is a directory")
    for x in range(1, NV + 1):
        names = sum(1 for a in range(NE + 1) if G("enode", a) == x)
        pars = sum(1 for y in range(NV + 1) if G("parent", y) == x)
        held = sum(heldV(c).count(x) for c in cpus)
        if G("vcnt", x) != G("ext", x) + names + pars + held:
            raise Bad(f"eq: vnode {x}: count {G('vcnt', x)}, elsewhere {G('ext', x)}, names {names}, "
                      f"parent words {pars}, held {held}: {[(c['pc'], heldV(c)) for c in cpus]}")
        live = 1 if G("dstate", x) == 1 else 0
        subs = sum(1 for y in range(NV + 1) if G("parent", y) == x and G("dstate", y) == 1)
        if G("nlink", x) != names + live + subs + sum(heldN(c).count(x) for c in cpus):
            raise Bad(f"nl: vnode {x}: nlink {G('nlink', x)}, names {names}, live {live}, children {subs}")
        if G("dstate", x) == 0 and (G("parent", x) != 0 or any(G("parent", y) == x for y in range(NV + 1))):
            raise Bad(f"k0: node {x} is no directory, parent word {G('parent', x)}, "
                      f"children {[y for y in range(NV + 1) if G('parent', y) == x]}")
        # Rank: up the parent words from x, a root or the end, never x again
        seen, y = [x], G("parent", x)
        while y != 0 and y != seen[-1]:
            if y in seen:
                raise Bad(f"rk: the parent words from {x} come round: {seen + [y]}")
            seen.append(y)
            y = G("parent", y)
    # beside the invariant: cookies descend, the next's answer, and a
    # directory's one name in its parent
    for d, lst in lists.items():
        cks = [G("ecookie", a) for a in lst]
        if cks != sorted(cks, reverse=True):
            raise Bad(f"cookies do not descend in {d}: {cks}")
    for c in cpus:
        if c["pc"] == 267:
            cks = [G("ecookie", a) for a in lists.get(c["l"].get("d", 0), [])]
            below = [k for k in cks if k < c["l"].get("pos", 0)]
            want = max(below) if below else 0
            if c["l"].get("bc", 0) != want:
                raise Bad(f"next: answered {c['l'].get('bc', 0)}, the greatest cookie below is {want}")
    if not hold:
        for x in range(1, NV + 1):
            st, par = G("dstate", x), G("parent", x)
            recs = [(d, a) for d in lists for a in lists[d] if G("enode", a) == x]
            if st == 1 and par == 0:
                raise Bad(f"a live directory {x} with no parent word")
            if st == 1 and par != x and (len(recs) != 1 or recs[0][0] != par) and not ghost["linked"].get(x):
                raise Bad(f"live directory {x}, parent {par}: its records {recs}")
            if st == 2 and recs and not ghost["linked"].get(x):
                raise Bad(f"dead directory {x} has records {recs}")


def run(prog, seed, ncpu, steps, evs):
    rng = random.Random(seed)
    g = {}
    cpus = [{"pc": 0, "id": i, "l": {}} for i in range(ncpu)]
    stalled = {}
    # `linked`: nodes the test gave a name before it made them a
    # directory, or a second name after: what the C never does (a
    # directory is made with its one name, and link refuses one,
    # EPERM; a second name of a file is w2f's hard link, which no
    # clause exempts)
    ghost = {"cookies": set(), "linked": {}}
    for t in range(steps):
        k = rng.randrange(ncpu)
        if stalled.get(k, 0) > t:
            continue
        if rng.random() < 0.002:
            stalled[k] = t + rng.randrange(100, 600)
        c = cpus[k]
        if c["pc"] == 127:              # a push: a name for x
            x = c["l"].get("x", 0)
            names = sum(1 for a in range(NE + 1) if g.get(("enode", a), 0) == x)
            if names > 1 and g.get(("dstate", x), 0) == 0:
                evs["second name"] = evs.get("second name", 0) + 1     # w2f's hard link
            if names > 1 or g.get(("dstate", x), 0) != 0 or c["l"].get("kd", 0) == 0:
                ghost["linked"][x] = ghost["linked"].get(x, False) or names > 1 or g.get(("dstate", x), 0) != 0
        if c["pc"] == 206:              # a remove takes a record's node word
            x = g.get(("enode", c["l"].get("cur", 0)), 0)
            if x and sum(1 for a in range(NE + 1) if g.get(("enode", a), 0) == x) > 1:
                evs["one of two removed"] = evs.get("one of two removed", 0) + 1
        if c["pc"] == 310:              # a root made of a node that has names
            x = c["l"].get("x", 0)
            if any(g.get(("enode", a), 0) == x for a in range(NE + 1)):
                ghost["linked"][x] = True
        step(prog, g, c, rng, evs, ghost)
        check(g, cpus, ghost)


MUTANTS = {
    # a lookup's reference taken after the release: from the found
    # record to the release it holds a node it has no count for
    "get after release": lambda prog: setins(prog, 72, [".prim", "get_later"]),
    # the record linked before its node word is stored
    "linked blank": lambda prog: rot(prog, 124, 127),
    # the remove does not unlink
    "no unlink": lambda prog: nop(prog, 203, 205),
    # the insert does not look for the name
    "no scan": lambda prog: setins(prog, 101, [".assign", "cur", [".lit", 0]]),
    # w2d's three. An rmdir that does not look at the directory's
    # list: one a racing create filled is removed with its names
    "rmdir of a directory with names": lambda prog: setins(prog, 197, [".jmp", 200]),
    # a create that does not look at the directory's state: a name
    # made in a directory already removed
    "create in a removed directory": lambda prog: setins(prog, 116, [".prim", "nothing"]),
    # a parent word stored with no reference taken for it: the parent
    # freed under it
    "parent word without a reference": lambda prog: nop(prog, 134),
    # an rmdir that leaves the directory live: lookups in it go on
    "rmdir leaves the directory live": lambda prog: nop(prog, 211),
    # an orphan that does not read the count: a parent word taken
    # from a directory still held, and its children's from under them
    "orphan of a held directory": lambda prog: setins(prog, 358, [".assign", "k", [".lit", 0]]),
    # w2f's. The insert's link count stored as a first name's (1, not
    # one more): right for every create and mkdir the C makes, wrong
    # for a second name of a node, a hard link, whose nlink stays 1
    # (and for the test's names of a root, which the C never makes)
    "a hard link's count as a first name's":
        lambda prog: setins(prog, 123, [".xchg", "_", ["Ref.at", "nlink", [".var", "x"]], [".lit", 1]]),
}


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
    global OPW
    prog = read_prog(__file__.replace("tmpfs_dir_sim.py", "tmpfs_dir.lean"))
    assert len(prog) == 377, len(prog)
    if sys.argv[1:] == ["mutants"]:
        for name, f in MUTANTS.items():
            q = f(prog)
            failed = None
            for seed in range(1, 13):
                OPW = OPW_NAMES if seed % 2 else OPW_DROPS
                try:
                    run(q, seed, 2 + seed % 3, 40000, {})
                except Bad as e:
                    failed = str(e)
                    break
            if failed is None:
                print(f"tmpfs_dir_sim: the mutant '{name}' passed")
                sys.exit(1)
            print(f"mutant '{name}' fails: {failed[:100]}")
        print(f"tmpfs_dir_sim: {len(MUTANTS)} mutants, each fails")
        return
    runs, steps = 24, 60000
    evs = {}
    for seed in range(1, runs + 1):
        OPW = OPW_NAMES if seed % 2 else OPW_DROPS
        try:
            run(prog, seed, 2 + seed % 3, steps, evs)
        except Bad as e:
            print(f"tmpfs_dir_sim: seed {seed}: {e}")
            sys.exit(1)
    need = ["found", "missed", "exists", "inserted", "removed", "release", "free", "listed", "mkdir", "rmdir",
            "root", "parent", "orphaned", "refused", "isdir", "notdir", "notempty", "second name",
            "one of two removed"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("tmpfs_dir_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"tmpfs_dir_sim: {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need))


if __name__ == "__main__":
    main()
