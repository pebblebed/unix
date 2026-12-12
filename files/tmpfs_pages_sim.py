#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/tmpfs_pages.lean's program on executions, with the invariant
of files/tmpfs_pages_inv.lean (PLAN.md, w2b and w2c).

The program is read from the `prog_eq` literal of
files/tmpfs_pages.lean; the clauses below are
files/tmpfs_pages_inv.lean's, by hand (the same names). TMPFS_SLOTS is
SL here (2, where the kernel's is 512: a tree of 512 by 512 slots is
not walked a million times), and the two choices of `hi` and `lo` are
below SL + 2. Random interleavings, one CPU now and then stalled.
After every step: every clause of CpuOK, a frame's one referrer (the
equation of `fown`), the kinds along an index, the mount's charge and
its limit; and, beside the invariant, that a frame freed is named by
no slot and no root, and that with every CPU at its loop's top and
every node's index detached no frame is taken and nothing is charged.
The bytes too (w2c): each frame's PGS bytes, zeroed when the frame is
taken, set by the test's write, zeroed from z by tmpfs_frame_zero,
and after every step no byte of a file at or past its size is set
and none past its frame's ghost bound; the mutant "stale tail" (the
zeroing left out) fails the ghost's clause, and by its bytes alone
(`stale`) a later extension reads the old bytes.

    python3 files/tmpfs_pages_sim.py            # about a minute
    python3 files/tmpfs_pages_sim.py mutants    # each change fails
    python3 files/tmpfs_pages_sim.py stale      # the stale tail by its bytes

Last line "tmpfs_pages_sim: R runs of S steps on the 314
instructions, every clause held; ...".
"""
import random
import re
import sys

NF, NN, SL, LIMIT, PGS = 4, 2, 2, 2, 4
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
            return SL if e[1] == "TMPFS_SLOTS" else PGS if e[1] == "FRAME_SIZE" else e[2]
        if h == ".mul":
            return ev(e[1], c) * ev(e[2], c)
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


def L(c, x):
    return c["l"].get(x, 0)


WRITE_AT, ZERO_AT = 129, 177


def step(prog, g, c, rng, evs):
    ins = prog[c["pc"]]
    op, l, pc = ins[0], c["l"], c["pc"]
    nxt = pc + 1
    if (pc == WRITE_AT and not cond(ins[1], c)) or pc == WRITE_AT + 1:
        for o in range(L(c, "in"), L(c, "in") + L(c, "k")):  # tmpfs.c's copy into the page, after the size
            g[("byte", L(c, "f") * PGS + o)] = 1
    if op == ".br":
        if not cond(ins[1], c):
            nxt = ins[2]
    elif op == ".jmp":
        nxt = ins[1]
    elif op == ".choose":
        b = ev(ins[2], c)
        l[ins[1]] = rng.randrange({514: SL + 2, 4096: PGS, 4097: PGS + 1, 2**64: NF + 2}.get(b, b))
    elif op == ".assign":
        l[ins[1]] = ev(ins[2], c)
    elif op == ".load":
        l[ins[1]] = g.get(ref(ins[2], c), 0)
    elif op == ".fetchAdd":
        k = ref(ins[2], c)
        old = g.get(k, 0)
        l[ins[1]], g[k] = old, old + ev(ins[3], c)
    elif op == ".xchg":
        k = ref(ins[2], c)
        if k[0] == "fdirty" and pc == ZERO_AT:        # tmpfs_frame_zero(f, z)
            for o in range(ev(ins[3], c), PGS):
                g[("byte", k[1] * PGS + o)] = 0
        if k[0] == "fown" and ev(ins[3], c) == 0:
            f = k[1]
            if any(v == f for (w, _), v in g.items() if w in ("slot", "proot")):
                raise Bad(f"pc {pc}: frame {f} freed while a slot or a root names it")
            if any(g.get(("slot", f * SL + i), 0) for i in range(SL)):
                raise Bad(f"pc {pc}: frame {f} freed with a slot of it set")
        l[ins[1]], g[k] = g.get(k, 0), ev(ins[3], c)
    elif op == ".cas":
        k = ref(ins[2], c)
        old = g.get(k, 0)
        if old == ev(ins[3], c):
            if k[0] == "limit" and ev(ins[4], c) < old:
                evs["lower"] = evs.get("lower", 0) + 1
            if k[0] == "used" and old == 0:
                raise Bad(f"pc {pc}: a charge given back from zero")
            g[k] = ev(ins[4], c)
            if k[0] == "fown" and old == 0:          # tmpfs_frame_new: every byte zero
                for o in range(PGS):
                    g[("byte", k[1] * PGS + o)] = 0
        l[ins[1]] = old
    elif op == ".prim":
        pass
    else:
        raise ValueError(ins)
    for name, at in (("hit", 26), ("root", 57), ("leaf", 73), ("page", 110), ("enospc", 89), ("enomem", 107),
                     ("enomem", 54), ("efbig", 116), ("wrote", 131), ("detach", 148), ("shrink", 162),
                     ("grow", 245), ("zeroed", 178), ("partial", 210), ("newroot", 235), ("moved", 238),
                     ("cut", 244), ("freed", 260), ("emptied", 279)):
        if nxt == at and (name != "grow" or pc == 161):
            evs[name] = evs.get(name, 0) + 1
    c["pc"] = nxt


# --- the invariant, as files/tmpfs_pages_inv.lean has it -------------------

def testP(p):
    return p in (15, 37, 140)


def heldP(p):
    return p in (16, 38, 141) or 19 <= p <= 29 or 41 <= p <= 133 or 144 <= p <= 247


def meP(p):
    return 12 <= p <= 18 or 34 <= p <= 40 or 137 <= p <= 143


def selfP(p):
    return 13 <= p <= 18 or 35 <= p <= 40 or 138 <= p <= 143


def lpP(p):
    return 11 <= p <= 18 or 33 <= p <= 40 or 136 <= p <= 143


def heldF(c):
    """The frames a CPU has in its hand: taken and not yet in a slot,
    or taken out of one and not yet freed."""
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    out = []
    if (p == 48 and L("ok") == 0) or p in (50, 51, 52, 55, 56, 148, 149) or 244 <= p <= 278:
        out.append(L("rt"))
    if (p == 64 and L("ok") == 0) or p in (66, 67, 68, 71, 72, 237) or 215 <= p <= 235 or 252 <= p <= 272:
        out.append(L("lf"))
    if (p == 94 and L("ok") == 0) or p in (96, 97, 98, 108, 109) or 196 <= p <= 199 or 220 <= p <= 223 or \
            256 <= p <= 259:
        out.append(L("f"))
    if 186 <= p <= 243:
        out.append(L("w"))
    return out


def dec_pending(p, l, a):
    return p in (a, a + 1, a + 3, a + 4) or (p in (a + 2, a + 5) and l.get("c", 0) != l.get("u", 0))


def chg(c):
    """A charge made for a page that is not yet a page, or kept for
    one that no longer is."""
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    return int(p in (84, 85) or (p in (87, 89, 79) and L("ok") != 0) or
               (p == 90 and L("r") == 0) or 91 <= p <= 98 or p == 108 or dec_pending(p, l, 99) or
               p in (198, 199) or dec_pending(p, l, 200) or p in (222, 223) or dec_pending(p, l, 224) or
               p in (258, 259) or dec_pending(p, l, 260))


def held_room(c):
    p = c["pc"]
    l = lambda x: L(c, x)
    if p == 83 or (p == 82 and l("c") == l("u")):
        return 1
    for a in (99, 200, 224, 260):
        if p == a + 6 or (p in (a + 2, a + 5) and l("c") == l("u")):
            return 1
    if p == 292 or (p == 291 and l("seen") == l("avail")):
        return l("need")
    if p == 305 or (p == 304 and l("seen") == l("prior")):
        return l("take") + l("goal") - l("prior")
    return l("take") if 285 <= p <= 310 else 0


def path(g, m, a, b):
    """The frame of page (a, b) of node m's index, or 0."""
    r = g.get(("proot", m), 0)
    if not r:
        return 0
    lf = g.get(("slot", r * SL + a), 0)
    if not lf:
        return 0
    return g.get(("slot", lf * SL + b), 0)


def zpat(g, m, sz):
    """Every byte of node m's file at or past sz is zero, by the ghost:
    a frame of its index has none set, or its last set byte is below sz."""
    for a in range(SL):
        for b in range(SL):
            f = path(g, m, a, b)
            if f and not (g.get(("fdirty", f), 0) == 0 or (a * SL + b) * PGS + g.get(("fdirty", f), 0) <= sz):
                return False
    return True


def pp(g, m, pg, z):
    """The page before pg, where it has a frame, has no byte set from z."""
    for a in range(SL):
        for b in range(SL):
            if a * SL + b + 1 == pg:
                f = path(g, m, a, b)
                if f and g.get(("fdirty", f), 0) > z:
                    return False
    return True


def cpu_ok(g, c):
    p, l, i = c["pc"], c["l"], c["id"]
    L = lambda x: l.get(x, 0)
    G = lambda w, j: g.get((w, j), 0)
    S = lambda f, j: G("slot", L(f) * SL + (L(j) if isinstance(j, str) else j))
    h0 = lambda: L("hi") + (1 if L("lo") != 0 else 0)
    cl = {
        "cur": (p >= 1, lambda: G("current", i) == i + 1),
        "me": (meP(p), lambda: L("me") == i),
        "self": (selfP(p), lambda: L("self") == i + 1),
        "lp": (lpP(p) or heldP(p), lambda: L("l") == L("n")),
        "holdsH": (heldP(p), lambda: G("owner", L("l")) == i + 1),
        "holdsT": (testP(p) and L("old") == 0, lambda: G("owner", L("l")) == i + 1),
        "nb": (6 <= p, lambda: 1 <= L("n") <= NN),
        "tf0": (9 <= p, lambda: L("tf") == 0),
        "hl": (21 <= p <= 28 or 42 <= p <= 114, lambda: L("hi") < SL and L("lo") < SL),
        "f1": (p == 22, lambda: L("rt") == G("proot", L("n"))),
        "f2": (23 <= p <= 25, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "f3": (p == 24, lambda: L("lf") == S("rt", "hi")),
        "f4": (p == 25, lambda: S("rt", "hi") == L("lf") and L("lf") != 0),
        "m1": (p == 44, lambda: L("rt") == G("proot", L("n"))),
        "m2": (45 <= p <= 56, lambda: G("proot", L("n")) == 0),
        "m3": (p in (55, 56), lambda: L("rt") != 0),
        "m3k": (p == 56, lambda: G("fkind", L("rt")) == 1),
        "m4": (p in (57, 58) and L("r") == 0, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "mE": (p in (54, 70, 107), lambda: L("r") != 0),
        "m5": (59 <= p <= 72 or 75 <= p <= 110, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "m6": (p == 60, lambda: L("lf") == S("rt", "hi")),
        "m7": (61 <= p <= 72, lambda: S("rt", "hi") == 0),
        "m8": (p in (71, 72), lambda: L("lf") != 0),
        "m8k": (p == 72, lambda: G("fkind", L("lf")) == 2),
        "m9": (p in (73, 74) and L("r") == 0,
               lambda: G("proot", L("n")) == L("rt") and L("rt") != 0 and S("rt", "hi") == L("lf") and L("lf") != 0),
        "m10": (75 <= p <= 110, lambda: S("rt", "hi") == L("lf") and L("lf") != 0),
        "m11": (p == 76, lambda: L("f") == S("lf", "lo")),
        "m12": (77 <= p <= 109, lambda: S("lf", "lo") == 0),
        "m13": (p in (108, 109), lambda: L("f") != 0),
        "m13k": (p == 109, lambda: G("fkind", L("f")) == 3),
        "reserve": (p == 290, lambda: L("take") == 0 and L("need") <= L("avail")),
        "drain": (p == 298, lambda: L("take") == 0),
        "publish": (p == 303, lambda: L("prior") <= L("take") + L("goal")),
        "rz": (75 <= p <= 78 or 80 <= p <= 87, lambda: L("r") == 0),
        "ul": (p == 81, lambda: L("u") > 0),
        "z1": (((p == 48 and L("ok") == 0) or p in (50, 51, 52, 55)) and L("rt") != 0, lambda: G("fkind", L("rt")) == 0),
        "z2": (((p == 64 and L("ok") == 0) or p in (66, 67, 68, 71)) and L("lf") != 0, lambda: G("fkind", L("lf")) == 0),
        "m3s": (p in (55, 56), lambda: all(S("rt", q) == 0 for q in range(SL))),
        "m8s": (p in (71, 72), lambda: all(S("lf", q) == 0 for q in range(SL))),
        "z3": (((p == 94 and L("ok") == 0) or p in (96, 97, 98, 108)) and L("f") != 0, lambda: G("fkind", L("f")) == 0),
        "zd": (((p == 94 and L("ok") == 0) or p in (96, 97, 98, 108, 109)) and L("f") != 0,
               lambda: G("fdirty", L("f")) == 0),
        "t6j": (p == 252 and L("lf") != 0, lambda: G("fkind", L("lf")) == 2),
        "t11j": (p == 256 and L("f") != 0, lambda: G("fkind", L("f")) == 3),
        "okz": (80 <= p <= 83 or p in (86, 88), lambda: L("ok") == 0),
        "ok1": (p == 85, lambda: L("ok") != 0),
        "okr": (p in (79, 87, 89) and L("ok") != 0, lambda: L("r") == 0),
        "hb": (True, lambda: all(f <= NF for f in heldF(c))),
        # the write: the page make found or made, its bytes, the size first
        "wa": ((110 <= p <= 114 or p == 116) and L("r") == 0,
               lambda: L("hi") < SL and L("lo") < SL and G("proot", L("n")) == L("rt") and L("rt") != 0 and
               S("rt", "hi") == L("lf") and L("lf") != 0 and S("lf", "lo") != 0),
        "w1": (117 <= p <= 132, lambda: L("hi") < SL and L("lo") < SL and G("proot", L("n")) == L("rt") and
               L("rt") != 0 and S("rt", "hi") == L("lf") and L("lf") != 0 and S("lf", "lo") != 0),
        "w2": (118 <= p <= 132, lambda: L("f") == S("lf", "lo")),
        "w3": (119 <= p <= 132, lambda: L("in") < PGS),
        "w4": (120 <= p <= 121, lambda: L("k") <= PGS),
        "w4b": (p == 121, lambda: PGS - L("in") < L("k")),
        "w4c": (p == 122, lambda: L("in") + L("k") == PGS),
        "w5": (123 <= p <= 132, lambda: L("in") + L("k") <= PGS),
        "w6": (124 <= p <= 132, lambda: L("e") == (L("hi") * SL + L("lo")) * PGS + L("in") + L("k")),
        "w7": (p == 125, lambda: L("sz") == G("psize", L("n"))),
        "w8": (p == 126, lambda: L("sz") == G("psize", L("n")) and L("sz") < L("e")),
        "w9": (127 <= p <= 132, lambda: L("e") <= G("psize", L("n"))),
        "w10": (p == 129, lambda: L("d") == G("fdirty", L("f"))),
        # the truncation
        "r0": (145 <= p <= 147 or 150 <= p <= 161, lambda: L("rt") == 0),
        "dz": (p in (148, 149), lambda: G("proot", L("n")) == 0),
        "tlo": (151 <= p <= 246, lambda: L("lo") < SL),
        "tz": (152 <= p <= 245, lambda: L("z") < PGS),
        "tpg": (153 <= p <= 165 or 184 <= p <= 245, lambda: L("pg") == L("hi") * SL + L("lo")),
        "tpz": (156 <= p <= 245 and L("pg") == 0, lambda: L("z") == 0),
        "t154": (p == 155, lambda: L("z") == 0),
        "tz0": (p in (157, 158), lambda: L("z") == 0),
        "tzn": (p == 159, lambda: L("z") != 0),
        "tns": (p == 158 or 160 <= p <= 245, lambda: L("ns") == (L("pg") * PGS if L("z") == 0 else (L("pg") - 1) * PGS + L("z"))),
        "tsz": (p == 161, lambda: L("sz") == G("psize", L("n"))),
        "tsh": (162 <= p <= 244, lambda: L("ns") < G("psize", L("n"))),
        "tzz": (163 <= p <= 183, lambda: L("z") != 0),
        "tph": (165 <= p <= 183, lambda: L("pg") == L("ph") * SL + L("pl") and L("pl") < SL),
        "t163": (p == 164, lambda: L("ph") == L("hi")),
        "t165": (p == 166, lambda: L("hi") == L("ph") and L("lo") == 0 and L("pl") == 0),
        "t166": (p == 167, lambda: L("hi") + 1 == L("ph") and L("pl") == 0),
        "t167": (p == 168, lambda: L("hi") + 1 == L("ph") and L("lo") == SL - 1 and L("pl") == 0),
        "t168": (p == 169, lambda: L("hi") == L("ph") and L("lo") == L("pl") and L("pl") != 0),
        "tpp": (170 <= p <= 181, lambda: L("hi") * SL + L("lo") + 1 == L("pg") and L("lo") < SL),
        "zb": (171 <= p <= 177, lambda: L("hi") < SL),
        "z171": (p == 172, lambda: L("rt") == G("proot", L("n"))),
        "z172": (173 <= p <= 177, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "z173": (p == 174, lambda: L("lf") == S("rt", "hi")),
        "z174": (175 <= p <= 177, lambda: S("rt", "hi") == L("lf") and L("lf") != 0),
        "z175": (p == 176, lambda: L("f") == S("lf", "lo")),
        "z176": (p == 177, lambda: S("lf", "lo") == L("f") and L("f") != 0),
        "t182": (p == 183, lambda: L("hi") == L("ph")),
        "zz": (178 <= p <= 244 and L("z") != 0, lambda: pp(g, L("n"), L("pg"), L("z"))),
        # the cut
        "cw0": (p == 186, lambda: L("w") == 0),
        "cb": (187 <= p <= 242, lambda: L("hi") < SL),
        "c1": (p == 188, lambda: L("rt") == G("proot", L("n"))),
        "c2": (189 <= p <= 241, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "c3": (190 <= p <= 210, lambda: L("h") == L("hi")),
        "cwz": (187 <= p <= 212, lambda: L("w") == 0),
        "pl1": (191 <= p <= 212, lambda: L("lo") != 0),
        "c3b": (p == 212, lambda: L("h") == L("hi") + 1),
        "pl1b": (p == 192, lambda: L("lf") == S("rt", "hi")),
        "pl1c": (193 <= p <= 209, lambda: S("rt", "hi") == L("lf") and L("lf") != 0),
        "pl2": (194 <= p <= 209, lambda: L("lo") <= L("j") <= SL and all(S("lf", q) == 0 for q in range(L("lo"), L("j")))),
        "pl3": (p == 195, lambda: L("j") < SL),
        "pl3b": (196 <= p <= 208, lambda: L("j") < SL and S("lf", "j") == 0),
        "pl4j": (p == 196 and L("f") != 0, lambda: G("fkind", L("f")) == 3),
        "pl4": (197 <= p <= 199, lambda: L("f") != 0),
        "pl4k": (p == 197, lambda: G("fkind", L("f")) == 3),
        "pl4z": (p in (198, 199), lambda: G("fkind", L("f")) == 0),
        "pl4d": (p == 199, lambda: G("fdirty", L("f")) == 0),
        "P1": (210 <= p <= 244 and L("lo") != 0 and L("hi") < SL,
               lambda: all(G("slot", G("slot", G("proot", L("n")) * SL + L("hi")) * SL + q) == 0 for q in range(L("lo"), SL))),
        "P2a": (213 <= p <= 241, lambda: h0() <= L("h") <= SL and all(S("rt", q) == 0 for q in range(h0(), L("h")))),
        "P2b": (241 <= p <= 244 and L("hi") < SL, lambda: all(G("slot", G("proot", L("n")) * SL + q) == 0 for q in range(h0(), SL))),
        "c4": (p == 214, lambda: L("h") < SL),
        "c5": (215 <= p <= 239, lambda: L("h") < SL and S("rt", "h") == 0),
        "c6j": (p == 215 and L("lf") != 0, lambda: G("fkind", L("lf")) == 2),
        "c6": (216 <= p <= 235 or p == 237, lambda: L("lf") != 0),
        "c6k": (216 <= p <= 234 or p == 237, lambda: G("fkind", L("lf")) == 2),
        "c6w": (217 <= p <= 235, lambda: L("w") == 0),
        "c7": (218 <= p <= 233, lambda: L("j") <= SL and all(S("lf", q) == 0 for q in range(L("j")))),
        "c7a": (p == 219, lambda: L("j") < SL),
        "c7b": (220 <= p <= 232, lambda: L("j") < SL and S("lf", "j") == 0),
        "c7j": (p == 220 and L("f") != 0, lambda: G("fkind", L("f")) == 3),
        "c7c": (221 <= p <= 223, lambda: L("f") != 0),
        "c7k": (p == 221, lambda: G("fkind", L("f")) == 3),
        "c7z": (p in (222, 223), lambda: G("fkind", L("f")) == 0),
        "c7d": (p == 223, lambda: G("fdirty", L("f")) == 0),
        "c8": (p in (234, 235), lambda: all(S("lf", q) == 0 for q in range(SL))),
        "c8k": (p == 235, lambda: G("fkind", L("lf")) == 1),
        "c9": (p == 237, lambda: L("w") != 0),
        "wk": (186 <= p <= 243 and L("w") != 0, lambda: G("fkind", L("w")) == 1),
        "ws": ((213 <= p <= 237 or p == 240) and L("w") != 0, lambda: all(S("w", q) == 0 for q in range(L("h"), SL))),
        "ws2": (p in (238, 239) and L("w") != 0, lambda: all(S("w", q) == 0 for q in range(L("h") + 1, SL))),
        "zpn": (p == 245, lambda: zpat(g, L("n"), L("ns"))),
        # the free of a detached index
        "t1": (249 <= p <= 278, lambda: L("rt") != 0),
        "t1k": ((p in (148, 149, 244, 245, 246, 247, 248) and L("rt") != 0) or 249 <= p <= 276,
                lambda: G("fkind", L("rt")) == 1),
        "t2": (250 <= p <= 275, lambda: L("hi") <= SL and all(S("rt", j) == 0 for j in range(L("hi")))),
        "t3": (p == 251, lambda: L("hi") < SL),
        "t4": (252 <= p <= 274, lambda: L("hi") < SL and S("rt", "hi") == 0),
        "t5": (276 <= p <= 278, lambda: all(S("rt", j) == 0 for j in range(SL))),
        "t6": (253 <= p <= 272, lambda: L("lf") != 0),
        "t6k": (253 <= p <= 270, lambda: G("fkind", L("lf")) == 2),
        "t7": (254 <= p <= 269, lambda: L("lo") <= SL and all(S("lf", j) == 0 for j in range(L("lo")))),
        "t8": (p == 255, lambda: L("lo") < SL),
        "t9": (256 <= p <= 268, lambda: L("lo") < SL and S("lf", "lo") == 0),
        "t10": (270 <= p <= 272, lambda: all(S("lf", j) == 0 for j in range(SL))),
        "t11": (257 <= p <= 259, lambda: L("f") != 0),
        "t11k": (p == 257, lambda: G("fkind", L("f")) == 3),
        "t12k": (p in (258, 259), lambda: G("fkind", L("f")) == 0),
        "t12d": (p == 259, lambda: G("fdirty", L("f")) == 0),
        "t13k": (p in (271, 272), lambda: G("fkind", L("lf")) == 0),
        "t13d": (p == 272, lambda: G("fdirty", L("lf")) == 0),
        "t14k": (p in (277, 278), lambda: G("fkind", L("rt")) == 0),
        "t14d": (p == 278, lambda: G("fdirty", L("rt")) == 0),
    }
    for name, (guard, fact) in cl.items():
        if guard and not fact():
            raise Bad(f"cpu {i} at pc {p}: clause {name}; locals {l}")


BYTES_ONLY = False


def check(g, cpus):
    G = lambda w, j: g.get((w, j), 0)
    for c in cpus:
        if not BYTES_ONLY:
            cpu_ok(g, c)
    for n in range(1, NN + 1):
        hold = [c for c in cpus if c["l"].get("l", 0) == n and
                (heldP(c["pc"]) or (testP(c["pc"]) and c["l"].get("old", 0) == 0))]
        if len(hold) > 1:
            raise Bad(f"two holders of node {n}'s lock")
        r = G("proot", n)
        if r and G("fkind", r) != 1:
            raise Bad(f"k1: node {n}'s root {r} is of kind {G('fkind', r)}")
    for f in range(0, NF + 1):
        for i in range(SL):
            x = G("slot", f * SL + i)
            if x and not ((G("fkind", f) == 1 and G("fkind", x) == 2) or (G("fkind", f) == 2 and G("fkind", x) == 3)):
                raise Bad(f"k2: slot {i} of frame {f} (kind {G('fkind', f)}) names {x} (kind {G('fkind', x)})")
    for (w, j), x in g.items():
        if w == "fkind" and x != 0 and not 1 <= j <= NF:
            raise Bad(f"kb: frame {j} has a kind")
        if w == "proot" and x != 0 and not j < NN + 1:
            raise Bad(f"rd: node {j} has a root")
    for f in range(1, NF + 1):
        if G("fown", f) > 1:
            raise Bad(f"fb: frame {f}")
        if G("fkind", f) != 0 and G("fown", f) != 1:
            raise Bad(f"kz: frame {f} has a kind and is free")
        roots = sum(1 for n in range(NN + 1) if G("proot", n) == f)
        slots = sum(1 for j in range((NF + 1) * SL) if G("slot", j) == f)
        held = sum(heldF(c).count(f) for c in cpus)
        if G("fown", f) != roots + slots + held:
            raise Bad(f"eq: frame {f}: taken {G('fown', f)}, roots {roots}, slots {slots}, held {held}: "
                      f"{[(c['pc'], heldF(c)) for c in cpus]}")
    pages = sum(1 for f in range(NF + 1) if G("fkind", f) == 3)
    pend = sum(chg(c) for c in cpus)
    if G("used", 0) != pages + pend:
        raise Bad(f"ch: used {G('used', 0)}, pages {pages}, pending {pend}: {[(c['pc'], chg(c)) for c in cpus]}")
    if G("used", 0) + G("room", 0) + sum(held_room(c) for c in cpus) != G("limit", 0):
        raise Bad(f"capacity lost at {[c['pc'] for c in cpus]}")
    if G("used", 0) > G("limit", 0):
        raise Bad("the limit is passed")
    for f in range(0, NF + 1):
        if G("fown", f) == 0 and G("fdirty", f) != 0:
            raise Bad(f"fd0: free frame {f} has bytes")
        if G("fdirty", f) > PGS:
            raise Bad(f"fdb: frame {f}")
    for m in range(NN + 1):
        if not BYTES_ONLY and not zpat(g, m, G("psize", m)):
            raise Bad(f"zp: node {m} has a byte set at or past its size {G('psize', m)}")
        # beside the invariant, the bytes themselves: at or past the size, zeros
        for a in range(SL):
            for b in range(SL):
                f = path(g, m, a, b)
                for o in range(PGS):
                    if f and (a * SL + b) * PGS + o >= G("psize", m) and G("byte", f * PGS + o):
                        raise Bad(f"node {m}: byte {(a * SL + b) * PGS + o} at or past the size "
                                  f"{G('psize', m)} reads {G('byte', f * PGS + o)}")
                    if not BYTES_ONLY and f and o >= G("fdirty", f) and G("byte", f * PGS + o):
                        raise Bad(f"frame {f}: byte {o} set at or past its ghost {G('fdirty', f)}")
    # beside the invariant: nothing is left when everything is detached
    if all(c["pc"] in (2, 3) for c in cpus) and all(G("proot", n) == 0 for n in range(NN + 1)):
        if any(G("fown", f) for f in range(1, NF + 1)) or G("used", 0) != 0:
            raise Bad("frames or a charge left with every index detached and freed")


def directed_cut(prog, evs, both=False):
    # Fill page zero, then cut it to one byte. Keep this rare case
    # independent of how many choices the random resizes consume.
    c = {"pc": 0, "id": 0, "l": {}}
    g = {("limit", 0): LIMIT, ("room", 0): LIMIT}

    # Also cut both leaves, the second installed just as frames
    # run out. Its move to the detached tree must preserve ownership.
    class Choices:
        def randrange(self, bound):
            v = {3: op, 6: hi, 7: int(op == 2 and not both), 45: 1,
                 61: 4 if hi else 2, 91: 0 if hi else 3, 119: PGS,
                 145: 1, 151: 1}.get(c["pc"], 0)
            assert v < bound
            return v

    for op, hi in ([(1, 0), (1, 1), (2, 0)] if both else [(1, 0), (2, 0)]):
        while c["pc"] != 313:
            step(prog, g, c, Choices(), evs)
            check(g, [c])
        step(prog, g, c, Choices(), evs)
    assert g["psize", 1] == int(not both)


def run(prog, seed, ncpu, steps, evs):
    rng = random.Random(seed)
    g = {("limit", 0): LIMIT, ("room", 0): LIMIT}
    cpus = [{"pc": 0, "id": i, "l": {}} for i in range(ncpu)]
    stalled = {}
    for t in range(steps):
        k = rng.randrange(ncpu)
        if stalled.get(k, 0) > t:
            continue
        if rng.random() < 0.2:
            stalled[k] = t + rng.randrange(100, 600)
        step(prog, g, cpus[k], rng, evs)
        check(g, cpus)


def nop(prog, *pcs):
    q = list(prog)
    for p in pcs:
        q[p] = [".prim", "nothing"]
    return q


def swap(prog, a, b):
    q = list(prog)
    q[a], q[b] = q[b], q[a]
    return q


MUTANTS = {
    # a page's frame freed without its slot cleared first
    "slot kept": lambda prog: swap(prog, 255, 259),
    # the charge never given back at a free
    "charge kept": lambda prog: nop(prog, 261, 264),
    # the charge not given back when no frame is to be had
    "charge leaked": lambda prog: nop(prog, 100, 103),
    "room leaked": lambda prog: nop(prog, 105, 206, 230, 266),
    "balance lost": lambda prog: nop(prog, 310),
    # the leaf freed before its pages
    "leaf first": lambda prog: swap(prog, 253, 272),
    # a truncation inside a page that leaves its tail: a later
    # extension would read the old bytes
    "stale tail": lambda prog: nop(prog, 177),
    # the cut leaves the partial leaf's pages
    "partial kept": lambda prog: nop(prog, 195),
    # the cut takes the leaves past out of the root and drops them
    "leaves lost": lambda prog: nop(prog, 237),
    # the size stored before the cut
    "size first": lambda prog: swap(prog, 160, 245),
}


def main():
    prog = read_prog(__file__.replace("tmpfs_pages_sim.py", "tmpfs_pages.lean"))
    assert len(prog) == 314, len(prog)
    if sys.argv[1:] == ["stale"]:
        # the stale tail's mutant against the bytes alone, no ghost and
        # no clause: a later extension reads the old bytes
        global BYTES_ONLY
        BYTES_ONLY = True
        q = MUTANTS["stale tail"](prog)
        for seed in range(1, 41):
            try:
                directed_cut(q, {})
                run(q, seed, 2 + seed % 3, 60000, {})
            except Bad as e:
                print(f"tmpfs_pages_sim: the stale tail, by its bytes alone: {str(e)[:121]}")
                return
        print("tmpfs_pages_sim: the stale tail was not seen by its bytes")
        sys.exit(1)
    if sys.argv[1:] == ["mutants"]:
        for name, f in MUTANTS.items():
            q = f(prog)
            failed = None
            for seed in range(1, 21):
                try:
                    directed_cut(q, {}, name == "leaves lost")
                    run(q, seed, 2 + seed % 3, 60000, {})
                except (Bad, KeyError, IndexError) as e:
                    failed = str(e)
                    break
            if failed is None:
                print(f"tmpfs_pages_sim: the mutant '{name}' passed")
                sys.exit(1)
            print(f"mutant '{name}' fails: {failed[:100]}")
        print(f"tmpfs_pages_sim: {len(MUTANTS)} mutants, each fails")
        return
    runs, steps = 20, 60000
    evs = {}
    directed_cut(prog, evs)
    directed_cut(prog, evs, True)
    for seed in range(1, runs + 1):
        try:
            run(prog, seed, 2 + seed % 3, steps, evs)
        except Bad as e:
            print(f"tmpfs_pages_sim: seed {seed}: {e}")
            sys.exit(1)
    need = ["hit", "root", "leaf", "page", "enospc", "enomem", "efbig", "wrote", "detach", "shrink", "grow",
            "zeroed", "partial", "newroot", "moved", "cut", "freed", "emptied", "lower"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("tmpfs_pages_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"tmpfs_pages_sim: two directed cuts and {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need))


if __name__ == "__main__":
    main()
