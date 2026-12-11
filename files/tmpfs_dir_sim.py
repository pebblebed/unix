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
section that the count is not zero; at every insert's push, that an
insert of a node with no names and not new (`nw == 0`, or already
published/rooted in the same vnode lifetime on a program without
`nw`: PEB-1105) is refused; and, beside the invariant, what is not
proved: a cookie is drawn once in a directory, a list's cookies
descend from its head, tmpfs_dir_next answers the listed record of
the greatest cookie below `pos`, and, with no CPU inside a section,
a live directory has a parent word and, unless it is a root, exactly
one record, in its parent's list, and a dead one has none.

    python3 files/tmpfs_dir_sim.py            # directed + random runs
    python3 files/tmpfs_dir_sim.py directed   # PEB-1105 two-CPU link race
    python3 files/tmpfs_dir_sim.py mutants    # each change fails

Last line "tmpfs_dir_sim: R runs of S steps on the 381 instructions,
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
OPW_NAMES = (3, 1, 1, 1, 3, 7, 5, 1, 3, 0.3, 2, 1, 2)
OPW_DROPS = (2, 1, 2, 4, 3, 8, 5, 1, 3, 2, 2, 1, 5)
OPW = OPW_NAMES

GETS = (72, 111, 124, 18, 136, 311, 333)     # the vnode_gets: a lookup's, an insert's two, the test's,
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
        elif ins[1] == "nw" and isinstance(rng, random.Random):
            # Weight nw=1 at 2/3 in random runs so creates/mkdirs stay frequent
            # enough to exercise orphan while nw=0 exercises link refusals.
            l["nw"] = 1 if rng.randrange(3) else 0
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
    for name, at in (("found", 73), ("missed", 76), ("exists", 112), ("inserted", 130), ("removed", 211),
                     ("release", 45), ("release", 157), ("release", 237), ("free", 150), ("free", 243),
                     ("listed", 270), ("mkdir", 140), ("rmdir", 216), ("root", 315), ("parent", 334),
                     ("orphaned", 366), ("refused", 146), ("refused unnamed", 144),
                     ("isdir", 195), ("notdir", 199), ("notempty", 203)):
        if nxt == at:
            if name == "refused unnamed" and pc != 143:
                continue
            if name == "refused" and pc != 145:
                continue
            evs[name] = evs.get(name, 0) + 1
    if nxt == 364 and g.get(("parent", l.get("x", 0)), 0) not in (0, l.get("x", 0)):
        evs["orphan of a child"] = evs.get("orphan of a child", 0) + 1
    c["pc"] = nxt


# --- the invariant, as files/tmpfs_dir_inv.lean has it --------------------

ACQ = (53, 92, 171, 248, 297, 322, 351)     # each acquire's first instruction
REL = (76, 147, 228, 271, 316, 335, 367)    # and its section's release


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
    if (p == 85 and L("ok") == 0) or 86 <= p <= 129 or p in (143, 145) or \
            (p in (144, 146, 147, 148) and (L("x2") != 0 or L("er") != 0)) or p == 149 or \
            (p == 160 and L("er") != 0) or p == 161:
        return L("e")
    if p == 208 or 210 <= p <= 223 or \
            ((p in (224, 227, 183, 241) or 228 <= p <= 239) and L("nd") != 0) or p == 242:
        return L("cur")
    return 0


def blank(c):
    """Where the record a CPU has names no node."""
    p = c["pc"]
    return has(c) != 0 and not 127 <= p <= 129 and p not in (208, 210)


def heldV(c):
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    out = [L("hv")]
    if p != 276:
        out.append(L("hd"))
    if (p == 9 and L("ok") == 0) or p == 10:
        out.append(L("x"))
    if p == 19:
        out.append(L("x"))
    if (p == 28 and L("ok") == L("k")) or p == 29:
        out.append(L("x"))
    if put_held(p, l, 38) or put_held(p, l, 283):
        out.append(L("x"))
    if p in (64, 73, 75, 76, 77):
        out.append(L("x"))
    if (102 <= p <= 149 and p != 111) or put_held(p, l, 150):
        out.append(L("x2"))
    if 125 <= p <= 126 or 312 <= p <= 314:
        out.append(L("x"))
    if 137 <= p <= 139:
        out.append(L("d"))
    if 181 <= p <= 229 or put_held(p, l, 230):
        out.append(L("nd"))
    if 334 <= p <= 336 or put_held(p, l, 337) or 365 <= p <= 368 or put_held(p, l, 369):
        out.append(L("p"))
    return out


def heldN(c):
    """A link counted and its word not yet stored, or a word cleared
    and its link not yet counted down."""
    p, l = c["pc"], c["l"]
    out = []
    if p in (126, 135, 310, 314):
        out.append(l.get("x", 0))
    if p == 139:
        out.append(l.get("d", 0))
    if p in (211, 212, 216, 217):
        out.append(l.get("nd", 0))
    if 216 <= p <= 220:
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
        "dh": (88 <= p <= 147, lambda: L("d") == L("hd")),
        "h0": (6 <= p <= 10 or 24 <= p <= 29 or 51 <= p <= 77, lambda: L("hv") == 0),
        "hvnz": (p == 36 or 82 <= p <= 147 or p in (296, 321), lambda: L("hv") != 0),
        "hvb": (82 <= p <= 88 or p in (296, 321), lambda: L("hv") < NV + 1),
        "k2": (p == 27, lambda: L("k") != 0),
        "x3": (p == 37, lambda: L("x") == L("hv")),
        "x9": (p == 282, lambda: L("x") == L("hd")),
        "xnz": (37 <= p <= 43 or 282 <= p <= 288, lambda: L("x") != 0),
        "hd8": (p == 275, lambda: L("hd") == 0),
        "hd7": (p == 281, lambda: L("hd") != 0),
        "hd9": (p == 276, lambda: L("hd") == L("hv")),
        "xv": (89 <= p <= 147 or 297 <= p <= 316 or 322 <= p <= 336, lambda: L("x") == L("hv")),
        "xb": (89 <= p <= 147 or 297 <= p <= 316 or 322 <= p <= 336 or 351 <= p <= 367, lambda: 1 <= L("x") <= NV),
        "xc": (p == 350, lambda: L("x") < NV + 1),
        "e83": (p == 83, lambda: L("e") < NE),
        "eb": (84 <= p <= 161, lambda: 1 <= L("e") <= NE),
        "hasS": (has(c) != 0, lambda: G("estate", has(c)) != 0 and 1 <= has(c) <= NE),
        "hasL": (has(c) != 0, lambda: all(has(c) not in m for m in lists.values())),
        "blankW": (blank(c), lambda: G("enode", has(c)) == 0),
        "er0": (92 <= p <= 143 or p == 145, lambda: L("er") == 0),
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
        "in0": (p == 102, lambda: L("x2") == 0),
        "inS": (p in (103, 114), lambda: (L("x2") == 0 and scan()) or found("x2")),
        "inC": (104 <= p <= 109 or p == 113, lambda: L("x2") == 0 and scan() and L("cur") != 0),
        "inK": (p == 105, lambda: L("k") == G("ename", L("cur"))),
        "inY": (p in (106, 107, 110), lambda: G("ename", L("cur")) == L("nm")),
        "inN": (p in (108, 113), lambda: G("ename", L("cur")) != L("nm")),
        "inO": (p in (107, 109), lambda: (L("ok") != 0) == (G("ename", L("cur")) == L("nm"))),
        "inX": (p == 110, lambda: L("x2") == 0 and L("cur") in lst),
        "inF": (p in (111, 112), lambda: found("x2")),
        "inR": (p == 115, lambda: found("x2") or (L("x2") == 0 and nm_free())),
        "inA": (116 <= p <= 129 or p in (143, 145), lambda: L("x2") == 0 and nm_free()),
        "inDs": (p == 117, lambda: L("ds") == G("dstate", L("d"))),
        "inLv": (118 <= p <= 139, lambda: G("dstate", L("d")) == 1),
        "inNl": (119 <= p <= 125, lambda: L("nl") == G("nlink", L("x"))),
        "inOk": (120 <= p <= 125 and L("nw") == 0, lambda: G("nlink", L("x")) >= 1),
        "inGe2": ((126 <= p <= 142 or (p in (144, 146, 147) and L("x2") == 0 and L("er") == 0)) and L("nw") == 0,
                  lambda: G("nlink", L("x")) >= 2),
        "inUn": (p == 143, lambda: L("nw") == 0 and G("nlink", L("x")) == 0),
        "inDd": (p == 145, lambda: G("dstate", L("d")) != 1),
        "inRf": (p in (144, 146, 147) and L("x2") == 0 and L("er") != 0,
                 lambda: G("dstate", L("d")) != 1 or (L("nw") == 0 and G("nlink", L("x")) == 0)),
        "inM": (121 <= p <= 129, lambda: G("ename", L("e")) == L("nm")),
        "cx": (p in (134, 309, 313), lambda: L("c") == G("nlink", L("x"))),
        "inE": (127 <= p <= 129, lambda: G("enode", L("e")) == L("x")),
        "inH": (p == 128, lambda: L("nx") == G("dhead", L("d"))),
        "inL": (p == 129, lambda: G("enext", L("e")) == G("dhead", L("d"))),
        "dsx": (p in (132, 307, 362, 363), lambda: L("ds") == G("dstate", L("x"))),
        "fr": (133 <= p <= 139 or 308 <= p <= 314, lambda: par0("x")),
        "s0": (133 <= p <= 135 or 308 <= p <= 310, lambda: G("dstate", L("x")) == 0),
        "s1": (136 <= p <= 139 or 311 <= p <= 314, lambda: G("dstate", L("x")) == 1),
        "inC3": (p == 138, lambda: L("c") == G("nlink", L("d"))),
        "inD": ((130 <= p <= 142 or p in (144, 146, 147)) and L("x2") == 0 and L("er") == 0,
                lambda: L("e") in lst and G("ename", L("e")) == L("nm") and G("enode", L("e")) == L("x")),
        "inB": (p == 147 and L("x2") != 0, lambda: found("x2")),
        "inG": (p in (144, 146, 147) and L("x2") == 0 and L("er") != 0, lambda: nm_free()),
        "inZ": (104 <= p <= 110 or p == 113 or 116 <= p <= 146 or p in (160, 161), lambda: L("x2") == 0),
        # the remove
        "rm0": (p in (181, 182, 225, 226, 240) or 184 <= p <= 210, lambda: L("nd") == 0),
        "rmP": (p == 182, lambda: L("prev") == 0),
        "rmS": (p in (183, 227) and L("nd") == 0 and L("er") == 0, lambda: scan(prev=True)),
        "rmC": (184 <= p <= 207 or p in (209, 225), lambda: scan(prev=True) and L("cur") != 0),
        "rmT": (p == 226, lambda: scan() and L("cur") != 0 and L("prev") == L("cur")),
        "rmK": (p == 185, lambda: L("k") == G("ename", L("cur"))),
        "rmY": (p in (186, 187, 209) or 190 <= p <= 207, lambda: G("ename", L("cur")) == L("nm")),
        "rmN": (p in (188, 225, 226), lambda: G("ename", L("cur")) != L("nm")),
        "rmO": (p in (187, 189), lambda: (L("ok") != 0) == (G("ename", L("cur")) == L("nm"))),
        "rmVx": (191 <= p <= 210, lambda: L("vx") == G("enode", L("cur"))),
        "rmDs": (192 <= p <= 197, lambda: L("ds") == G("dstate", L("vx"))),
        "rmA": (193 <= p <= 196, lambda: L("wd") == 0),
        "rmB": (197 <= p <= 203 or 214 <= p <= 222, lambda: L("wd") != 0),
        "rmF": (p == 195, lambda: L("er") != 0),
        "rmLv": (200 <= p <= 202, lambda: G("dstate", L("vx")) == 1),
        "rmNx": (p == 201, lambda: L("nx") == G("dhead", L("vx"))),
        "rmChk": (p in (196, 199, 203, 204) and L("er") == 0, chk),
        "rmOk": (205 <= p <= 210, chk),
        "rmX": (p in (206, 207, 209), lambda: L("nx") == G("enext", L("cur"))),
        "rmV": (p == 207, lambda: L("prev") == 0),
        "rmW": (p == 209, lambda: L("prev") != 0),
        "rmU": (p in (208, 210), lambda: G("enode", L("cur")) != 0),
        "rmG": (p == 208 or 210 <= p <= 223 or (p in (224, 227, 183, 228) and L("nd") != 0) or
                (p == 228 and L("er") == 0), lambda: nm_free()),
        "rmL": (p in (212, 217), lambda: L("c") == G("nlink", L("nd"))),
        "rmL3": (p == 220, lambda: L("c") == G("nlink", L("p"))),
        "ndnz": (211 <= p <= 223, lambda: L("nd") != 0),
        "ndb": (211 <= p <= 220, lambda: L("nd") <= NV),
        "rmNd": (211 <= p <= 215 and L("wd") != 0,
                 lambda: G("dstate", L("nd")) == 1 and G("dhead", L("nd")) == 0),
        "rmQ": ((211 <= p <= 213 or p in (223, 224, 227, 183, 228)) and L("nd") != 0 and L("wd") == 0,
                lambda: G("dstate", L("nd")) == 0),
        "rmR": ((216 <= p <= 224 or p in (227, 183, 228)) and L("nd") != 0 and L("wd") != 0,
                lambda: G("dstate", L("nd")) == 2),
        "rmPp": (p == 215, lambda: L("p") == G("parent", L("nd"))),
        "pnz": (p in (219, 220), lambda: L("p") != 0),
        "rmEn": (p == 224 and L("nd") == 0, lambda: L("er") != 0),
        "rmZ": (p == 241 and L("nd") == 0, lambda: L("cur") == 0),
        "cnz": (184 <= p <= 226 or p == 242, lambda: L("cur") != 0),
        "x2nz": (149 <= p <= 155, lambda: L("x2") != 0),
        "ndp": (230 <= p <= 239, lambda: L("nd") != 0),
        # the next
        "nxC": (260 <= p <= 267, lambda: L("cur") == 0 or L("cur") in lst),
        "nxN": (261 <= p <= 266, lambda: L("cur") != 0),
        "nxB": (259 <= p <= 271, lambda: L("best") == 0 or L("best") in lst),
        "nxU": (p == 269, lambda: L("best") in lst),
        "nx0": (p == 258, lambda: L("best") == 0),
        # the parent, the orphan
        "paP": (p in (332, 333), lambda: L("p") == G("parent", L("x"))),
        "ppz": (p == 333 or 337 <= p <= 342 or 369 <= p <= 374, lambda: L("p") != 0),
        "orZ": (361 <= p <= 364, lambda: L("p") == 0),
        "orK": (p == 363 and L("k") == 0, lambda: childless("x")),
        "orA": (p in (364, 365), lambda: G("dstate", L("x")) == 2 and childless("x")),
        "orB": (p == 365, lambda: G("parent", L("x")) == 0),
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
        if c["pc"] == 271:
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
    # clause exempts).
    # `used` / `hist` (PEB-1105): nodes already published or rooted in
    # their current vnode lifetime (cleared whenever op 0 claims a
    # vnode from vcnt 0 -> 1, a new life as node_new makes one). On a
    # program without `nw` (main's), a node in `used` is not new; on
    # the fixed program, `nw == 0` says not new directly.
    has_nw = any(ins[0] == ".choose" and ins[1] == "nw" for ins in prog)
    ghost = {"cookies": set(), "linked": {}, "used": set(), "hist": {}}
    for t in range(steps):
        k = rng.randrange(ncpu)
        if stalled.get(k, 0) > t:
            continue
        if rng.random() < 0.002:
            stalled[k] = t + rng.randrange(100, 600)
        c = cpus[k]
        if c["pc"] == 8:                # op 0: cas vcnt[x] 0 -> 1 (a vnode's new life)
            x = c["l"].get("x", 0)
            if x and g.get(("vcnt", x), 0) == 0:
                ghost["used"].discard(x)
                ghost["hist"][x] = [f"t={t} cpu={k} op0 birth x={x} vcnt=0->1"]
        if c["pc"] == 129:              # a push: a name for x
            x = c["l"].get("x", 0)
            names = sum(1 for a in range(NE + 1) if g.get(("enode", a), 0) == x)
            if names > 1 and g.get(("dstate", x), 0) == 0:
                evs["second name"] = evs.get("second name", 0) + 1     # w2f's hard link
            if names > 1 or g.get(("dstate", x), 0) != 0 or c["l"].get("kd", 0) == 0:
                ghost["linked"][x] = ghost["linked"].get(x, False) or names > 1 or g.get(("dstate", x), 0) != 0
            # PEB-1105: an insert of a node with no names and not new must be refused.
            # At pc 129, nlink[x] was incremented by 1 at pc 125 in this same section,
            # so nlink_before is nlink[x] - 1.
            nlink_before = g.get(("nlink", x), 0) - 1
            not_new = (c["l"].get("nw", 0) == 0) if has_nw else (x in ghost["used"])
            if not_new and nlink_before == 0:
                trace = "; ".join(ghost["hist"].get(x, []))
                raise Bad(f"pc 129 (t={t} cpu={k}): insert of node {x} with no names (nlink_before=0) "
                          f"and not new was published (d={c['l'].get('d', 0)} nm={c['l'].get('nm', 0)} "
                          f"vcnt={g.get(('vcnt', x), 0)}); trace: [{trace}]")
            ghost["used"].add(x)
            ghost["hist"].setdefault(x, []).append(
                f"t={t} cpu={k} pc=129 push x={x} d={c['l'].get('d', 0)} nm={c['l'].get('nm', 0)} "
                f"kd={c['l'].get('kd', 0)} nlink={nlink_before}->{nlink_before + 1} vcnt={g.get(('vcnt', x), 0)}")
        if c["pc"] == 210:              # a remove takes a record's node word
            x = g.get(("enode", c["l"].get("cur", 0)), 0)
            if x and sum(1 for a in range(NE + 1) if g.get(("enode", a), 0) == x) > 1:
                evs["one of two removed"] = evs.get("one of two removed", 0) + 1
        if c["pc"] in (212, 217):       # a remove decrements nlink[nd]
            nd = c["l"].get("nd", 0)
            nl_now = g.get(("nlink", nd), 0)
            ghost["hist"].setdefault(nd, []).append(
                f"t={t} cpu={k} pc={c['pc']} unlink/rmdir x={nd} d={c['l'].get('d', 0)} nm={c['l'].get('nm', 0)} "
                f"nlink={nl_now}->{max(0, nl_now - 1)} vcnt={g.get(('vcnt', nd), 0)}")
        if c["pc"] == 310:              # rootS: node x made a live root directory
            x = c["l"].get("x", 0)
            ghost["used"].add(x)
            ghost["hist"].setdefault(x, []).append(
                f"t={t} cpu={k} pc=310 root x={x} nlink={g.get(('nlink', x), 0)} vcnt={g.get(('vcnt', x), 0)}")
        if c["pc"] == 314:              # a root made of a node that has names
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
    "linked blank": lambda prog: rot(prog, 126, 129),
    # the remove does not unlink
    "no unlink": lambda prog: nop(prog, 207, 209),
    # the insert does not look for the name
    "no scan": lambda prog: setins(prog, 102, [".assign", "cur", [".lit", 0]]),
    # w2d's three. An rmdir that does not look at the directory's
    # list: one a racing create filled is removed with its names
    "rmdir of a directory with names": lambda prog: setins(prog, 201, [".jmp", 204]),
    # a create that does not look at the directory's state: a name
    # made in a directory already removed
    "create in a removed directory": lambda prog: setins(prog, 117, [".prim", "nothing"]),
    # a parent word stored with no reference taken for it: the parent
    # freed under it
    "parent word without a reference": lambda prog: nop(prog, 136),
    # an rmdir that leaves the directory live: lookups in it go on
    "rmdir leaves the directory live": lambda prog: nop(prog, 215),
    # an orphan that does not read the count: a parent word taken
    # from a directory still held, and its children's from under them
    "orphan of a held directory": lambda prog: setins(prog, 362, [".assign", "k", [".lit", 0]]),
    # w2f's. The insert's link count stored as a first name's (1, not
    # one more): right for every create and mkdir the C makes, wrong
    # for a second name of a node, a hard link, whose nlink stays 1
    # (and for the test's names of a root, which the C never makes)
    "a hard link's count as a first name's":
        lambda prog: setins(prog, 125, [".xchg", "_", ["Ref.at", "nlink", [".var", "x"]], [".lit", 1]]),
    # PEB-1105 (main's pre-fix behaviour): the insert does not refuse
    # a non-new node whose link count is 0
    "link of an unnamed node": lambda prog: setins(prog, 119, [".prim", "nothing"]),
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


def directed_link_race(prog):
    """PEB-1105 directed two-CPU race on the actual compiled program:
    CPU 0 creates regular file x=2 under name 0 in live dir d=1;
    CPU 1 looks up name 0 (holding x=2, as linkat's walk does);
    CPU 0 unlinks name 0 (nlink[2] -> 0 while CPU 1 holds vcnt);
    CPU 1 inserts x=2 under name 1 as not-new (nw=0 when present).
    Must be refused (er != 0, nothing published, nlink[2] == 0).
    Fails on main's program and on the 'link of an unnamed node' mutant.
    """
    has_nw = any(ins[0] == ".choose" and ins[1] == "nw" for ins in prog)
    g = {}
    cpus = [{"pc": 0, "id": i, "l": {}} for i in range(2)]
    ghost = {"cookies": set(), "linked": {}, "used": set(), "hist": {}}
    evs = {}

    class ScriptedRng:
        def __init__(self, vals):
            self.vals = list(vals)
        def choices(self, pop, weights):
            return [self.vals.pop(0)]
        def randrange(self, bound):
            v = self.vals.pop(0)
            assert 0 <= v < bound, (v, bound)
            return v

    def run_op(k, vals):
        rng = ScriptedRng(vals)
        c = cpus[k]
        for _ in range(500):
            p, l = c["pc"], c["l"]
            if p == 8:
                x = l.get("x", 0)
                if x and g.get(("vcnt", x), 0) == 0:
                    ghost["used"].discard(x)
                    ghost["hist"][x] = [f"cpu={k} op0 birth x={x} vcnt=0->1"]
            if p == 129:
                x = l.get("x", 0)
                nb = g.get(("nlink", x), 0) - 1
                not_new = (l.get("nw", 0) == 0) if has_nw else (x in ghost["used"])
                if not_new and nb == 0:
                    trace = "; ".join(ghost["hist"].get(x, []))
                    raise Bad(f"pc 129 (directed cpu={k}): insert of node {x} with no names "
                              f"(nlink_before=0) and not new was published "
                              f"(d={l.get('d', 0)} nm={l.get('nm', 0)} vcnt={g.get(('vcnt', x), 0)}); "
                              f"trace: [{trace}]")
                ghost["used"].add(x)
                ghost["hist"].setdefault(x, []).append(
                    f"cpu={k} pc=129 push x={x} d={l.get('d', 0)} nm={l.get('nm', 0)} "
                    f"kd={l.get('kd', 0)} nlink={nb}->{nb + 1} vcnt={g.get(('vcnt', x), 0)}")
            if p in (212, 217):
                nd = l.get("nd", 0)
                nl = g.get(("nlink", nd), 0)
                ghost["hist"].setdefault(nd, []).append(
                    f"cpu={k} pc={p} unlink x={nd} d={l.get('d', 0)} nm={l.get('nm', 0)} "
                    f"nlink={nl}->{max(0, nl - 1)} vcnt={g.get(('vcnt', nd), 0)}")
            if p == 310:
                x = l.get("x", 0)
                ghost["used"].add(x)
                ghost["hist"].setdefault(x, []).append(
                    f"cpu={k} pc=310 root x={x} nlink={g.get(('nlink', x), 0)} vcnt={g.get(('vcnt', x), 0)}")
            step(prog, g, c, rng, evs, ghost)
            check(g, cpus, ghost)
            if c["pc"] == 3 and not rng.vals:
                return
        raise Bad(f"directed cpu={k} did not return to op loop (pc={c['pc']})")

    # Boot both CPUs to pc 3
    run_op(0, [])
    run_op(1, [])
    # CPU 0 creates live root dir 1, shares it to CPU 1 via ext, keeps it in hd
    run_op(0, [0, 1])                  # op 0: birth x=1
    run_op(0, [10])                    # op 10: root x=1 (live dir, nlink=2)
    run_op(0, [1])                     # op 1: ext[1] += 1
    run_op(0, [8])                     # op 8: hd=1, hv=0
    run_op(1, [2, 1])                  # op 2: take ext[1] -> hv=1
    run_op(1, [8])                     # op 8: hd=1, hv=0
    # CPU 0 creates regular file x=2 and publishes it under name 0 in dir 1
    run_op(0, [0, 2])                  # op 0: birth x=2 (regular file, nlink=0)
    run_op(0, [5, 0, 0, 0, 1] if has_nw else [5, 0, 0, 0])  # op 5: create name 0 -> x=2
    assert g.get(("nlink", 2), 0) == 1, g
    # CPU 1 looks up name 0 (as linkat's old-path walk) -> holds hv=2
    run_op(1, [4, 0])                  # op 4: lookup name 0 -> hv=2
    assert cpus[1]["l"].get("hv") == 2 and g.get(("vcnt", 2), 0) == 3
    # CPU 0 unlinks name 0 -> nlink[2] drops to 0 while CPU 1 still holds x=2
    run_op(0, [6, 0, 0])               # op 6: unlink name 0 (wd=0)
    assert g.get(("nlink", 2), 0) == 0 and g.get(("vcnt", 2), 0) == 2
    # CPU 1 tries to link x=2 under name 1 (not new: nw=0)
    run_op(1, [5, 0, 1, 0, 0] if has_nw else [5, 0, 1, 0])
    # Must have refused: nlink[2] still 0, dhead[1] still 0, er != 0
    if g.get(("nlink", 2), 0) != 0 or g.get(("dhead", 1), 0) != 0 or cpus[1]["l"].get("er", 0) == 0:
        raise Bad(f"directed link race: expected refusal, got nlink={g.get(('nlink', 2), 0)} "
                  f"dhead={g.get(('dhead', 1), 0)} er={cpus[1]['l'].get('er', 0)}")


def main():
    global OPW
    prog = read_prog(__file__.replace("tmpfs_dir_sim.py", "tmpfs_dir.lean"))
    assert len(prog) == 381, len(prog)
    if sys.argv[1:] == ["directed"]:
        directed_link_race(prog)
        print("tmpfs_dir_sim: directed link-after-last-unlink race refused as required")
        mname = "link of an unnamed node"
        try:
            directed_link_race(MUTANTS[mname](prog))
        except Bad as e:
            print(f"tmpfs_dir_sim: directed mutant '{mname}' fails as required: {str(e)[:120]}")
            return
        print(f"tmpfs_dir_sim: directed mutant '{mname}' passed (it must fail)")
        sys.exit(1)
    if len(sys.argv) == 3 and sys.argv[1] == "seed":
        seed = int(sys.argv[2])
        OPW = OPW_NAMES if seed % 2 else OPW_DROPS
        evs = {}
        try:
            run(prog, seed, 2 + seed % 3, 60000, evs)
        except Bad as e:
            print(f"tmpfs_dir_sim: seed {seed}: {e}")
            sys.exit(1)
        print(f"tmpfs_dir_sim: seed {seed} passed")
        return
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
    try:
        directed_link_race(prog)
    except Bad as e:
        print(f"tmpfs_dir_sim: directed: {e}")
        sys.exit(1)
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
            "root", "parent", "orphaned", "refused", "refused unnamed", "isdir", "notdir", "notempty",
            "second name", "one of two removed"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("tmpfs_dir_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"tmpfs_dir_sim: {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need))


if __name__ == "__main__":
    main()
