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

Last line "tmpfs_pages_sim: R runs of S steps on the 277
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


WRITE_AT, ZERO_AT = 128, 176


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
        l[ins[1]] = rng.randrange({514: SL + 2, 4096: PGS, 4097: PGS + 1}.get(b, b))
    elif op == ".assign":
        l[ins[1]] = ev(ins[2], c)
    elif op == ".load":
        l[ins[1]] = g.get(ref(ins[2], c), 0)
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
            if k[0] == "used" and ev(ins[4], c) < old and old == 0:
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
    for name, at in (("hit", 26), ("root", 57), ("leaf", 73), ("page", 109), ("enospc", 89), ("enomem", 106),
                     ("enomem", 54), ("efbig", 115), ("wrote", 130), ("detach", 147), ("shrink", 161),
                     ("grow", 242), ("zeroed", 177), ("partial", 208), ("newroot", 232), ("moved", 235),
                     ("cut", 241), ("freed", 257), ("emptied", 275)):
        if nxt == at and (name != "grow" or pc == 160):
            evs[name] = evs.get(name, 0) + 1
    c["pc"] = nxt


# --- the invariant, as files/tmpfs_pages_inv.lean has it -------------------

def testP(p):
    return p in (15, 37, 139)


def heldP(p):
    return p in (16, 38, 140) or 19 <= p <= 29 or 41 <= p <= 132 or 143 <= p <= 244


def meP(p):
    return 12 <= p <= 18 or 34 <= p <= 40 or 136 <= p <= 142


def selfP(p):
    return 13 <= p <= 18 or 35 <= p <= 40 or 137 <= p <= 142


def lpP(p):
    return 11 <= p <= 18 or 33 <= p <= 40 or 135 <= p <= 142


def heldF(c):
    """The frames a CPU has in its hand: taken and not yet in a slot,
    or taken out of one and not yet freed."""
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    out = []
    if (p == 48 and L("ok") == 0) or p in (50, 51, 52, 55, 56, 147, 148) or 241 <= p <= 274:
        out.append(L("rt"))
    if (p == 64 and L("ok") == 0) or p in (66, 67, 68, 71, 72, 234) or 213 <= p <= 232 or 249 <= p <= 268:
        out.append(L("lf"))
    if (p == 94 and L("ok") == 0) or p in (96, 97, 98, 107, 108) or 195 <= p <= 198 or 218 <= p <= 221 or \
            253 <= p <= 256:
        out.append(L("f"))
    if 185 <= p <= 240:
        out.append(L("w"))
    return out


def dec_pending(p, l, a):
    return p in (a, a + 1, a + 3, a + 4) or (p in (a + 2, a + 5) and l.get("c", 0) != l.get("u", 0))


def chg(c):
    """A charge made for a page that is not yet a page, or kept for
    one that no longer is."""
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    return int((p == 83 and L("c") == L("u")) or p in (84, 85) or (p in (87, 89, 80) and L("ok") != 0) or
               (p == 90 and L("r") == 0) or 91 <= p <= 98 or p == 107 or dec_pending(p, l, 99) or
               p in (197, 198) or dec_pending(p, l, 199) or p in (220, 221) or dec_pending(p, l, 222) or
               p in (255, 256) or dec_pending(p, l, 257))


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
        "hl": (21 <= p <= 28 or 42 <= p <= 113, lambda: L("hi") < SL and L("lo") < SL),
        "f1": (p == 22, lambda: L("rt") == G("proot", L("n"))),
        "f2": (23 <= p <= 25, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "f3": (p == 24, lambda: L("lf") == S("rt", "hi")),
        "f4": (p == 25, lambda: S("rt", "hi") == L("lf") and L("lf") != 0),
        "m1": (p == 44, lambda: L("rt") == G("proot", L("n"))),
        "m2": (45 <= p <= 56, lambda: G("proot", L("n")) == 0),
        "m3": (p in (55, 56), lambda: L("rt") != 0),
        "m3k": (p == 56, lambda: G("fkind", L("rt")) == 1),
        "m4": (p in (57, 58) and L("r") == 0, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "mE": (p in (54, 70, 106), lambda: L("r") != 0),
        "m5": (59 <= p <= 72 or 75 <= p <= 109, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "m6": (p == 60, lambda: L("lf") == S("rt", "hi")),
        "m7": (61 <= p <= 72, lambda: S("rt", "hi") == 0),
        "m8": (p in (71, 72), lambda: L("lf") != 0),
        "m8k": (p == 72, lambda: G("fkind", L("lf")) == 2),
        "m9": (p in (73, 74) and L("r") == 0,
               lambda: G("proot", L("n")) == L("rt") and L("rt") != 0 and S("rt", "hi") == L("lf") and L("lf") != 0),
        "m10": (75 <= p <= 109, lambda: S("rt", "hi") == L("lf") and L("lf") != 0),
        "m11": (p == 76, lambda: L("f") == S("lf", "lo")),
        "m12": (77 <= p <= 108, lambda: S("lf", "lo") == 0),
        "m13": (p in (107, 108), lambda: L("f") != 0),
        "m13k": (p == 108, lambda: G("fkind", L("f")) == 3),
        "lim": (79 <= p <= 89, lambda: L("lim") == G("limit", L("tf"))),
        "rz": (75 <= p <= 79 or 81 <= p <= 87, lambda: L("r") == 0),
        "ul": (p == 82, lambda: L("u") < L("lim")),
        "z1": (((p == 48 and L("ok") == 0) or p in (50, 51, 52, 55)) and L("rt") != 0, lambda: G("fkind", L("rt")) == 0),
        "z2": (((p == 64 and L("ok") == 0) or p in (66, 67, 68, 71)) and L("lf") != 0, lambda: G("fkind", L("lf")) == 0),
        "m3s": (p in (55, 56), lambda: all(S("rt", q) == 0 for q in range(SL))),
        "m8s": (p in (71, 72), lambda: all(S("lf", q) == 0 for q in range(SL))),
        "z3": (((p == 94 and L("ok") == 0) or p in (96, 97, 98, 107)) and L("f") != 0, lambda: G("fkind", L("f")) == 0),
        "zd": (((p == 94 and L("ok") == 0) or p in (96, 97, 98, 107, 108)) and L("f") != 0,
               lambda: G("fdirty", L("f")) == 0),
        "t6j": (p == 249 and L("lf") != 0, lambda: G("fkind", L("lf")) == 2),
        "t11j": (p == 253 and L("f") != 0, lambda: G("fkind", L("f")) == 3),
        "okz": (81 <= p <= 83 or p in (86, 88), lambda: L("ok") == 0),
        "ok1": (p == 85, lambda: L("ok") != 0),
        "okr": (p in (80, 87, 89) and L("ok") != 0, lambda: L("r") == 0),
        "hb": (True, lambda: all(f <= NF for f in heldF(c))),
        # the write: the page make found or made, its bytes, the size first
        "wa": ((109 <= p <= 113 or p == 115) and L("r") == 0,
               lambda: L("hi") < SL and L("lo") < SL and G("proot", L("n")) == L("rt") and L("rt") != 0 and
               S("rt", "hi") == L("lf") and L("lf") != 0 and S("lf", "lo") != 0),
        "w1": (116 <= p <= 131, lambda: L("hi") < SL and L("lo") < SL and G("proot", L("n")) == L("rt") and
               L("rt") != 0 and S("rt", "hi") == L("lf") and L("lf") != 0 and S("lf", "lo") != 0),
        "w2": (117 <= p <= 131, lambda: L("f") == S("lf", "lo")),
        "w3": (118 <= p <= 131, lambda: L("in") < PGS),
        "w4": (119 <= p <= 120, lambda: L("k") <= PGS),
        "w4b": (p == 120, lambda: PGS - L("in") < L("k")),
        "w4c": (p == 121, lambda: L("in") + L("k") == PGS),
        "w5": (122 <= p <= 131, lambda: L("in") + L("k") <= PGS),
        "w6": (123 <= p <= 131, lambda: L("e") == (L("hi") * SL + L("lo")) * PGS + L("in") + L("k")),
        "w7": (p == 124, lambda: L("sz") == G("psize", L("n"))),
        "w8": (p == 125, lambda: L("sz") == G("psize", L("n")) and L("sz") < L("e")),
        "w9": (126 <= p <= 131, lambda: L("e") <= G("psize", L("n"))),
        "w10": (p == 128, lambda: L("d") == G("fdirty", L("f"))),
        # the truncation
        "r0": (144 <= p <= 146 or 149 <= p <= 160, lambda: L("rt") == 0),
        "dz": (p in (147, 148), lambda: G("proot", L("n")) == 0),
        "tlo": (150 <= p <= 243, lambda: L("lo") < SL),
        "tz": (151 <= p <= 242, lambda: L("z") < PGS),
        "tpg": (152 <= p <= 164 or 183 <= p <= 242, lambda: L("pg") == L("hi") * SL + L("lo")),
        "tpz": (155 <= p <= 242 and L("pg") == 0, lambda: L("z") == 0),
        "t154": (p == 154, lambda: L("z") == 0),
        "tz0": (p in (156, 157), lambda: L("z") == 0),
        "tzn": (p == 158, lambda: L("z") != 0),
        "tns": (p == 157 or 159 <= p <= 242, lambda: L("ns") == (L("pg") * PGS if L("z") == 0 else (L("pg") - 1) * PGS + L("z"))),
        "tsz": (p == 160, lambda: L("sz") == G("psize", L("n"))),
        "tsh": (161 <= p <= 241, lambda: L("ns") < G("psize", L("n"))),
        "tzz": (162 <= p <= 182, lambda: L("z") != 0),
        "tph": (164 <= p <= 182, lambda: L("pg") == L("ph") * SL + L("pl") and L("pl") < SL),
        "t163": (p == 163, lambda: L("ph") == L("hi")),
        "t165": (p == 165, lambda: L("hi") == L("ph") and L("lo") == 0 and L("pl") == 0),
        "t166": (p == 166, lambda: L("hi") + 1 == L("ph") and L("pl") == 0),
        "t167": (p == 167, lambda: L("hi") + 1 == L("ph") and L("lo") == SL - 1 and L("pl") == 0),
        "t168": (p == 168, lambda: L("hi") == L("ph") and L("lo") == L("pl") and L("pl") != 0),
        "tpp": (169 <= p <= 180, lambda: L("hi") * SL + L("lo") + 1 == L("pg") and L("lo") < SL),
        "zb": (170 <= p <= 176, lambda: L("hi") < SL),
        "z171": (p == 171, lambda: L("rt") == G("proot", L("n"))),
        "z172": (172 <= p <= 176, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "z173": (p == 173, lambda: L("lf") == S("rt", "hi")),
        "z174": (174 <= p <= 176, lambda: S("rt", "hi") == L("lf") and L("lf") != 0),
        "z175": (p == 175, lambda: L("f") == S("lf", "lo")),
        "z176": (p == 176, lambda: S("lf", "lo") == L("f") and L("f") != 0),
        "t182": (p == 182, lambda: L("hi") == L("ph")),
        "zz": (177 <= p <= 241 and L("z") != 0, lambda: pp(g, L("n"), L("pg"), L("z"))),
        # the cut
        "cw0": (p == 185, lambda: L("w") == 0),
        "cb": (186 <= p <= 239, lambda: L("hi") < SL),
        "c1": (p == 187, lambda: L("rt") == G("proot", L("n"))),
        "c2": (188 <= p <= 238, lambda: G("proot", L("n")) == L("rt") and L("rt") != 0),
        "c3": (189 <= p <= 208, lambda: L("h") == L("hi")),
        "cwz": (186 <= p <= 210, lambda: L("w") == 0),
        "pl1": (190 <= p <= 210, lambda: L("lo") != 0),
        "c3b": (p == 210, lambda: L("h") == L("hi") + 1),
        "pl1b": (p == 191, lambda: L("lf") == S("rt", "hi")),
        "pl1c": (192 <= p <= 207, lambda: S("rt", "hi") == L("lf") and L("lf") != 0),
        "pl2": (193 <= p <= 207, lambda: L("lo") <= L("j") <= SL and all(S("lf", q) == 0 for q in range(L("lo"), L("j")))),
        "pl3": (p == 194, lambda: L("j") < SL),
        "pl3b": (195 <= p <= 206, lambda: L("j") < SL and S("lf", "j") == 0),
        "pl4j": (p == 195 and L("f") != 0, lambda: G("fkind", L("f")) == 3),
        "pl4": (196 <= p <= 198, lambda: L("f") != 0),
        "pl4k": (p == 196, lambda: G("fkind", L("f")) == 3),
        "pl4z": (p in (197, 198), lambda: G("fkind", L("f")) == 0),
        "pl4d": (p == 198, lambda: G("fdirty", L("f")) == 0),
        "P1": (208 <= p <= 241 and L("lo") != 0 and L("hi") < SL,
               lambda: all(G("slot", G("slot", G("proot", L("n")) * SL + L("hi")) * SL + q) == 0 for q in range(L("lo"), SL))),
        "P2a": (211 <= p <= 238, lambda: h0() <= L("h") <= SL and all(S("rt", q) == 0 for q in range(h0(), L("h")))),
        "P2b": (238 <= p <= 241 and L("hi") < SL, lambda: all(G("slot", G("proot", L("n")) * SL + q) == 0 for q in range(h0(), SL))),
        "c4": (p == 212, lambda: L("h") < SL),
        "c5": (213 <= p <= 236, lambda: L("h") < SL and S("rt", "h") == 0),
        "c6j": (p == 213 and L("lf") != 0, lambda: G("fkind", L("lf")) == 2),
        "c6": (214 <= p <= 232 or p == 234, lambda: L("lf") != 0),
        "c6k": (214 <= p <= 231 or p == 234, lambda: G("fkind", L("lf")) == 2),
        "c6w": (215 <= p <= 232, lambda: L("w") == 0),
        "c7": (216 <= p <= 230, lambda: L("j") <= SL and all(S("lf", q) == 0 for q in range(L("j")))),
        "c7a": (p == 217, lambda: L("j") < SL),
        "c7b": (218 <= p <= 229, lambda: L("j") < SL and S("lf", "j") == 0),
        "c7j": (p == 218 and L("f") != 0, lambda: G("fkind", L("f")) == 3),
        "c7c": (219 <= p <= 221, lambda: L("f") != 0),
        "c7k": (p == 219, lambda: G("fkind", L("f")) == 3),
        "c7z": (p in (220, 221), lambda: G("fkind", L("f")) == 0),
        "c7d": (p == 221, lambda: G("fdirty", L("f")) == 0),
        "c8": (p in (231, 232), lambda: all(S("lf", q) == 0 for q in range(SL))),
        "c8k": (p == 232, lambda: G("fkind", L("lf")) == 1),
        "c9": (p == 234, lambda: L("w") != 0),
        "wk": (185 <= p <= 240 and L("w") != 0, lambda: G("fkind", L("w")) == 1),
        "ws": ((211 <= p <= 234 or p == 237) and L("w") != 0, lambda: all(S("w", q) == 0 for q in range(L("h"), SL))),
        "ws2": (p in (235, 236) and L("w") != 0, lambda: all(S("w", q) == 0 for q in range(L("h") + 1, SL))),
        "zpn": (p == 242, lambda: zpat(g, L("n"), L("ns"))),
        # the free of a detached index
        "t1": (246 <= p <= 274, lambda: L("rt") != 0),
        "t1k": ((p in (147, 148, 241, 242, 243, 244, 245) and L("rt") != 0) or 246 <= p <= 272,
                lambda: G("fkind", L("rt")) == 1),
        "t2": (247 <= p <= 271, lambda: L("hi") <= SL and all(S("rt", j) == 0 for j in range(L("hi")))),
        "t3": (p == 248, lambda: L("hi") < SL),
        "t4": (249 <= p <= 270, lambda: L("hi") < SL and S("rt", "hi") == 0),
        "t5": (272 <= p <= 274, lambda: all(S("rt", j) == 0 for j in range(SL))),
        "t6": (250 <= p <= 268, lambda: L("lf") != 0),
        "t6k": (250 <= p <= 266, lambda: G("fkind", L("lf")) == 2),
        "t7": (251 <= p <= 265, lambda: L("lo") <= SL and all(S("lf", j) == 0 for j in range(L("lo")))),
        "t8": (p == 252, lambda: L("lo") < SL),
        "t9": (253 <= p <= 264, lambda: L("lo") < SL and S("lf", "lo") == 0),
        "t10": (266 <= p <= 268, lambda: all(S("lf", j) == 0 for j in range(SL))),
        "t11": (254 <= p <= 256, lambda: L("f") != 0),
        "t11k": (p == 254, lambda: G("fkind", L("f")) == 3),
        "t12k": (p in (255, 256), lambda: G("fkind", L("f")) == 0),
        "t12d": (p == 256, lambda: G("fdirty", L("f")) == 0),
        "t13k": (p in (267, 268), lambda: G("fkind", L("lf")) == 0),
        "t13d": (p == 268, lambda: G("fdirty", L("lf")) == 0),
        "t14k": (p in (273, 274), lambda: G("fkind", L("rt")) == 0),
        "t14d": (p == 274, lambda: G("fdirty", L("rt")) == 0),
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


def run(prog, seed, ncpu, steps, evs):
    rng = random.Random(seed)
    g = {("limit", 0): LIMIT}
    cpus = [{"pc": 0, "id": i, "l": {}} for i in range(ncpu)]
    stalled = {}
    for t in range(steps):
        k = rng.randrange(ncpu)
        if stalled.get(k, 0) > t:
            continue
        if rng.random() < 0.002:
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
    "slot kept": lambda prog: swap(prog, 252, 256),
    # the charge never given back at a free
    "charge kept": lambda prog: nop(prog, 258, 261),
    # the charge not given back when no frame is to be had
    "charge leaked": lambda prog: nop(prog, 100, 103),
    # the leaf freed before its pages
    "leaf first": lambda prog: swap(prog, 250, 268),
    # a truncation inside a page that leaves its tail: a later
    # extension would read the old bytes
    "stale tail": lambda prog: nop(prog, 176),
    # the cut leaves the partial leaf's pages
    "partial kept": lambda prog: nop(prog, 194),
    # the cut takes the leaves past out of the root and drops them
    "leaves lost": lambda prog: nop(prog, 234),
    # the size stored before the cut
    "size first": lambda prog: swap(prog, 159, 242),
}


def main():
    prog = read_prog(__file__.replace("tmpfs_pages_sim.py", "tmpfs_pages.lean"))
    assert len(prog) == 277, len(prog)
    if sys.argv[1:] == ["stale"]:
        # the stale tail's mutant against the bytes alone, no ghost and
        # no clause: a later extension reads the old bytes
        global BYTES_ONLY
        BYTES_ONLY = True
        q = MUTANTS["stale tail"](prog)
        for seed in range(1, 41):
            try:
                run(q, seed, 2 + seed % 3, 60000, {})
            except Bad as e:
                print(f"tmpfs_pages_sim: the stale tail, by its bytes alone: {str(e)[:120]}")
                return
        print("tmpfs_pages_sim: the stale tail was not seen by its bytes")
        sys.exit(1)
    if sys.argv[1:] == ["mutants"]:
        for name, f in MUTANTS.items():
            q = f(prog)
            failed = None
            for seed in range(1, 21):
                try:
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
    for seed in range(1, runs + 1):
        try:
            run(prog, seed, 2 + seed % 3, steps, evs)
        except Bad as e:
            print(f"tmpfs_pages_sim: seed {seed}: {e}")
            sys.exit(1)
    need = ["hit", "root", "leaf", "page", "enospc", "enomem", "efbig", "wrote", "detach", "shrink", "grow",
            "zeroed", "partial", "newroot", "moved", "cut", "freed", "emptied"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("tmpfs_pages_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"tmpfs_pages_sim: {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need))


if __name__ == "__main__":
    main()
