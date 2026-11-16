#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/mtabd.lean's program on executions, with the invariant of
files/mtabd_inv.lean (PLAN.md, u1b).

The program is read from the `prog_eq` literal of files/mtabd.lean;
the clauses below are files/mtabd_inv.lean's, by hand (the same
names). Random interleavings from a state with `vmnt` any function,
one CPU now and then stalled for hundreds of steps. After every step:
every clause of CpuOK, Tab, the count's equation, own's exclusion, no
leaked record; and at every vnode_get inside a crossing or the add,
that the count is not zero.

    python3 files/mtabd_sim.py            # about a minute

Last line "mtabd_sim: R runs of S steps on the 239 instructions,
every clause held; ...", the counts of what happened; it fails if a
kind of event never did.
"""
import random
import re
import sys

NV, NM, MB = 3, 2, 3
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


def step(prog, g, c, rng, evs):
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
        l[ins[1]], g[k] = g.get(k, 0), ev(ins[3], c)
    elif op == ".fetchAdd":
        k = ref(ins[2], c)
        if k[0] == "vcnt" and pc in (67, 103, 161, 18) and g.get(k, 0) == 0:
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
    for name, at in (("down", 68), ("up", 104), ("add", 164), ("remove", 212), ("refused", 147),
                     ("refused", 151), ("refused", 155), ("refused", 159), ("einval", 200), ("einval", 203),
                     ("ebusy", 207), ("release", 45), ("free", 176), ("free", 235)):
        if nxt == at:
            evs[name] = evs.get(name, 0) + 1
    c["pc"] = nxt


# --- the invariant, as files/mtabd_inv.lean has it ------------------------

def rng_(a, b):
    return lambda p: a <= p <= b


def testP(p):
    return p in (58, 94, 137, 193)


def heldP(p):
    return p in (59, 95, 138, 194) or 62 <= p <= 70 or 98 <= p <= 106 or 141 <= p <= 165 or 197 <= p <= 213


def meP(p):
    return 55 <= p <= 61 or 91 <= p <= 97 or 134 <= p <= 140 or 190 <= p <= 196


def selfP(p):
    return 56 <= p <= 61 or 92 <= p <= 97 or 135 <= p <= 140 or 191 <= p <= 196


def lpP(p):
    return 54 <= p <= 61 or 90 <= p <= 97 or 133 <= p <= 140 or 189 <= p <= 196


def own(c):
    p, l = c["pc"], c["l"]
    return ((p == 126 and l.get("ok", 0) == 0) or 127 <= p <= 162 or 167 <= p <= 176 or p in (179, 181) or
            (p in (165, 166) and l.get("r", 0) != 0) or p == 212 or 215 <= p <= 233 or p == 235 or
            (p in (213, 214, 234) and l.get("r", 0) == 0))


def put_held(p, l, a):
    return p in (a, a + 1, a + 3, a + 4) or (p in (a + 2, a + 5) and l.get("sn", 0) != l.get("ov", 0))


def heldV(c):
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    out = [L("hv")]
    if (p == 9 and L("ok") == 0) or p == 10:
        out.append(L("x"))
    if p == 19:
        out.append(L("x"))
    if (p == 28 and L("ok") == L("e")) or p == 29:
        out.append(L("x"))
    if put_held(p, l, 38):
        out.append(L("x"))
    if 68 <= p <= 72:
        out.append(L("x"))
    if put_held(p, l, 73):
        out.append(L("w"))
    if 104 <= p <= 108:
        out.append(L("x"))
    if put_held(p, l, 109):
        out.append(L("dir"))
    if (p == 130 and L("ok") == 0) or 131 <= p <= 162 or (p in (165, 166) and L("r") != 0) or put_held(p, l, 167):
        out.append(L("root"))
    if p in (162, 163):
        out.append(L("at"))
    if 210 <= p <= 212 or (p in (213, 214) and L("r") == 0) or put_held(p, l, 215):
        out.append(L("c"))
    if p == 212 or (p in (213, 214) and L("r") == 0) or 215 <= p <= 223 or put_held(p, l, 224):
        out.append(L("root"))
    return out


def cpu_ok(g, c):
    p, l, i = c["pc"], c["l"], c["id"]
    L = lambda x: l.get(x, 0)
    G = lambda w, j: g.get((w, j), 0)
    recs = range(0, MB + 2)
    cl = {
        "cur": (p >= 1, lambda: G("current", i) == i + 1),
        "me": (meP(p), lambda: L("me") == i),
        "self": (selfP(p), lambda: L("self") == i + 1),
        "lp": (lpP(p) or heldP(p), lambda: L("l") == 0),
        "holdsH": (heldP(p), lambda: G("owner", L("l")) == i + 1),
        "holdsT": (testP(p) and L("old") == 0, lambda: G("owner", L("l")) == i + 1),
        "h0": (6 <= p <= 10 or 24 <= p <= 29, lambda: L("hv") == 0),
        "e2": (p == 27, lambda: L("e") != 0),
        "x3": (p == 37, lambda: L("x") == L("hv")),
        "xnz": (37 <= p <= 43, lambda: L("x") != 0),
        "wv": (53 <= p <= 72, lambda: L("w") == L("hv")),
        "wnz": (53 <= p <= 78, lambda: L("w") != 0),
        "dv": (89 <= p <= 108, lambda: L("dir") == L("hv")),
        "dnz": (89 <= p <= 114, lambda: L("dir") != 0),
        "x0": (63 <= p <= 64 or 99 <= p <= 100, lambda: L("x") == 0),
        "mb": (52 <= p <= 70 or 88 <= p <= 106 or 187 <= p <= 235, lambda: L("m") < MB),
        "dnx": (66 <= p <= 69, lambda: G("mroot", L("m")) == L("x")),
        "upx": (102 <= p <= 105, lambda: G("mcov", L("m")) == L("x")),
        "xn": (p in (67, 103), lambda: L("x") != 0),
        "d1": (p == 64, lambda: L("c0") == G("mcov", L("m"))),
        "d2": (65 <= p <= 69, lambda: G("mcov", L("m")) == L("w")),
        "d3": (p == 70, lambda: (G("mcov", L("m")) == L("w") and G("mroot", L("m")) == L("x")) or
               (G("mcov", L("m")) != L("w") and L("x") == 0)),
        "u1": (p == 100, lambda: L("r0") == G("mroot", L("m"))),
        "u2": (101 <= p <= 105, lambda: G("mroot", L("m")) == L("dir")),
        "u3": (p == 106, lambda: (G("mroot", L("m")) == L("dir") and G("mcov", L("m")) == L("x")) or
               (G("mroot", L("m")) != L("dir") and L("x") == 0)),
        "atv": (132 <= p <= 161, lambda: L("at") == L("hv")),
        "m124": (p == 124, lambda: L("m") < NM),
        "m6": (125 <= p <= 182, lambda: 1 <= L("m") <= NM),
        "atnz": (132 <= p <= 164, lambda: L("at") != 0),
        "rnz": (129 <= p <= 176, lambda: L("root") != 0),
        "ownW": (own(c), lambda: G("mstate", L("m")) != 0 and G("mroot", L("m")) == 0 and G("mcov", L("m")) == 0),
        "aV": (142 <= p <= 144, lambda: L("mm") == G("vmnt", L("at"))),
        "aZ": (p == 143, lambda: L("r0") == 0),
        "aN": (p == 144, lambda: L("mm") != 0),
        "aR": (145 <= p <= 146, lambda: L("r0") == G("mroot", G("vmnt", L("at")))),
        "A1": (149 <= p <= 163, lambda: all(G("mroot", m) != L("at") for m in recs)),
        "A2m": (p == 150, lambda: L("mm") == G("vmnt", L("root"))),
        "A2": (153 <= p <= 163, lambda: G("vmnt", L("root")) == L("m") and L("at") != L("root")),
        "A3f": (p == 154, lambda: L("f") == G("vcovd", L("root"))),
        "A3": (157 <= p <= 162, lambda: G("vcovd", L("root")) == 0),
        "A4t": (p == 158 and L("f") == 0, lambda: all(G("mcov", m) != L("at") for m in recs)),
        "A4": (161 <= p <= 163, lambda: all(G("mcov", m) != L("at") for m in recs)),
        "A4f": (158 <= p <= 163, lambda: G("vcovd", L("at")) != 0),
        "A5": (p == 163, lambda: G("mroot", L("m")) == L("root") and G("mcov", L("m")) == 0),
        "rv": (188 <= p <= 229, lambda: L("root") != 0),
        "R1": (p == 199, lambda: L("r0") == G("mroot", L("m"))),
        "R2": (202 <= p <= 211, lambda: G("mroot", L("m")) == L("root")),
        "R3": (198 <= p <= 202, lambda: L("c") == G("mcov", L("m"))),
        "R4": (205 <= p <= 209, lambda: G("mcov", L("m")) == L("c")),
        "cnz": (205 <= p <= 212 or (p in (213, 214) and L("r") == 0) or 215 <= p <= 220, lambda: L("c") != 0),
        "R5": (p == 210, lambda: all(G("mcov", m) != L("c") for m in recs)),
        "R7": (210 <= p <= 211, lambda: G("mcov", L("m")) == 0),
        "rE": (p in (148, 152, 156, 160, 201, 204, 208), lambda: L("r") != 0),
        "rZ": (215 <= p <= 233, lambda: L("r") == 0),
        "hvnz": (p == 36 or 51 <= p <= 52 or 87 <= p <= 88 or 123 <= p <= 131 or 186 <= p <= 187,
                 lambda: L("hv") != 0),
    }
    for name, (guard, fact) in cl.items():
        if guard and not fact():
            raise Bad(f"cpu {i} at pc {p}: clause {name}; locals {l}")


def check(g, cpus):
    G = lambda w, j: g.get((w, j), 0)
    recs = range(0, MB + 2)
    for c in cpus:
        cpu_ok(g, c)
    hold = [c for c in cpus if heldP(c["pc"]) or (testP(c["pc"]) and c["l"].get("old", 0) == 0)]
    if len(hold) > 1:
        raise Bad("two holders")
    if G("mroot", 0) != 0:
        raise Bad("Tab.z")
    for m in recs:
        r, cv = G("mroot", m), G("mcov", m)
        if G("mstate", m) == 0 and (r or cv):
            raise Bad(f"Tab.dead {m}")
        if cv and not r:
            raise Bad(f"Tab.cr {m}")
        if r and G("vmnt", r) != m:
            raise Bad(f"Tab.rm {m}")
        if cv and not G("vcovd", cv):
            raise Bad(f"Tab.fl {m}")
        for m2 in recs:
            if cv and G("mcov", m2) == cv and m2 != m:
                raise Bad(f"Tab.uq {m} {m2}")
            if cv and G("mroot", m2) == cv:
                raise Bad(f"Tab.flat {m} {m2}")
        owners = [c for c in cpus if own(c) and c["l"].get("m", 0) == m]
        if len(owners) > 1:
            raise Bad(f"two owners of record {m}")
        if G("mstate", m) != 0 and not r and not owners:
            raise Bad(f"record {m} is claimed, unpublished and nobody's")
    for x in range(1, NV + 1):
        words = sum(1 for m in range(MB) if G("mroot", m) == x) + sum(1 for m in range(MB) if G("mcov", m) == x)
        held = sum(heldV(c).count(x) for c in cpus)
        if G("vcnt", x) != G("ext", x) + words + held:
            raise Bad(f"vnode {x}: count {G('vcnt', x)}, elsewhere {G('ext', x)}, words {words}, held {held}: "
                      f"{[(c['pc'], heldV(c)) for c in cpus]}")


def run(prog, seed, ncpu, steps, evs):
    rng = random.Random(seed)
    g = {("vmnt", x): rng.randrange(0, NM + 1) for x in range(1, NV + 1)}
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


def main():
    prog = read_prog(__file__.replace("mtabd_sim.py", "mtabd.lean"))
    assert len(prog) == 239, len(prog)
    runs, steps = 20, 60000
    evs = {}
    for seed in range(1, runs + 1):
        try:
            run(prog, seed, 2 + seed % 3, steps, evs)
        except Bad as e:
            print(f"mtabd_sim: seed {seed}: {e}")
            sys.exit(1)
    need = ["down", "up", "add", "remove", "refused", "einval", "ebusy", "release", "free"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("mtabd_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"mtabd_sim: {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need))


if __name__ == "__main__":
    main()
