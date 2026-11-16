#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/tmpfs_pages.lean's program on executions, with the invariant
of files/tmpfs_pages_inv.lean (PLAN.md, w2b).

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

    python3 files/tmpfs_pages_sim.py            # about a minute
    python3 files/tmpfs_pages_sim.py mutants    # each change fails

Last line "tmpfs_pages_sim: R runs of S steps on the 157
instructions, every clause held; ...".
"""
import random
import re
import sys

NF, NN, SL, LIMIT = 4, 2, 2, 2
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
            return SL if e[1] == "TMPFS_SLOTS" else e[2]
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
        b = ev(ins[2], c)
        l[ins[1]] = rng.randrange(SL + 2 if b == 514 else b)
    elif op == ".assign":
        l[ins[1]] = ev(ins[2], c)
    elif op == ".load":
        l[ins[1]] = g.get(ref(ins[2], c), 0)
    elif op == ".xchg":
        k = ref(ins[2], c)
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
        l[ins[1]] = old
    elif op == ".prim":
        pass
    else:
        raise ValueError(ins)
    for name, at in (("hit", 26), ("root", 57), ("leaf", 73), ("page", 109), ("enospc", 89), ("enomem", 106),
                     ("enomem", 54), ("efbig", 115), ("detach", 129), ("freed", 139), ("emptied", 155)):
        if nxt == at:
            evs[name] = evs.get(name, 0) + 1
    c["pc"] = nxt


# --- the invariant, as files/tmpfs_pages_inv.lean has it -------------------

def testP(p):
    return p in (15, 37, 122)


def heldP(p):
    return p in (16, 38, 123) or 19 <= p <= 29 or 41 <= p <= 115 or 126 <= p <= 127


def meP(p):
    return 12 <= p <= 18 or 34 <= p <= 40 or 119 <= p <= 125


def selfP(p):
    return 13 <= p <= 18 or 35 <= p <= 40 or 120 <= p <= 125


def lpP(p):
    return 11 <= p <= 18 or 33 <= p <= 40 or 118 <= p <= 125


def heldF(c):
    """The frames a CPU has in its hand: taken and not yet in a slot,
    or taken out of one and not yet freed."""
    p, l = c["pc"], c["l"]
    L = lambda x: l.get(x, 0)
    out = []
    if (p == 48 and L("ok") == 0) or p in (50, 51, 52, 55, 56) or 127 <= p <= 154:
        out.append(L("rt"))
    if (p == 64 and L("ok") == 0) or p in (66, 67, 68, 71, 72) or 132 <= p <= 149:
        out.append(L("lf"))
    if (p == 94 and L("ok") == 0) or p in (96, 97, 98, 107, 108) or 136 <= p <= 138:
        out.append(L("f"))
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
               p == 138 or dec_pending(p, l, 139))


def cpu_ok(g, c):
    p, l, i = c["pc"], c["l"], c["id"]
    L = lambda x: l.get(x, 0)
    G = lambda w, j: g.get((w, j), 0)
    S = lambda f, j: G("slot", L(f) * SL + (L(j) if isinstance(j, str) else j))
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
        "z3": (((p == 94 and L("ok") == 0) or p in (96, 97, 98, 107)) and L("f") != 0, lambda: G("fkind", L("f")) == 0),
        "t6j": (p == 132 and L("lf") != 0, lambda: G("fkind", L("lf")) == 2),
        "t11j": (p == 136 and L("f") != 0, lambda: G("fkind", L("f")) == 3),
        "okz": (81 <= p <= 83 or p in (86, 88), lambda: L("ok") == 0),
        "ok1": (p == 85, lambda: L("ok") != 0),
        "okr": (p in (80, 87, 89) and L("ok") != 0, lambda: L("r") == 0),
        "hb": (True, lambda: all(f <= NF for f in heldF(c))),
        "dz": (p == 127, lambda: G("proot", L("n")) == 0),
        "t1": (129 <= p <= 154, lambda: L("rt") != 0),
        "t1k": ((127 <= p <= 128 and L("rt") != 0) or 129 <= p <= 153, lambda: G("fkind", L("rt")) == 1),
        "t2": (130 <= p <= 152, lambda: L("hi") <= SL and all(S("rt", j) == 0 for j in range(L("hi")))),
        "t3": (p == 131, lambda: L("hi") < SL),
        "t4": (132 <= p <= 151, lambda: L("hi") < SL and S("rt", "hi") == 0),
        "t5": (p in (153, 154), lambda: all(S("rt", j) == 0 for j in range(SL))),
        "t6": (133 <= p <= 149, lambda: L("lf") != 0),
        "t6k": (133 <= p <= 148, lambda: G("fkind", L("lf")) == 2),
        "t7": (134 <= p <= 147, lambda: L("lo") <= SL and all(S("lf", j) == 0 for j in range(L("lo")))),
        "t8": (p == 135, lambda: L("lo") < SL),
        "t9": (136 <= p <= 146, lambda: L("lo") < SL and S("lf", "lo") == 0),
        "t10": (p in (148, 149), lambda: all(S("lf", j) == 0 for j in range(SL))),
        "t11": (p in (137, 138), lambda: L("f") != 0),
        "t11k": (p == 137, lambda: G("fkind", L("f")) == 3),
        "t12k": (p == 138, lambda: G("fkind", L("f")) == 0),
        "t13k": (p == 149, lambda: G("fkind", L("lf")) == 0),
        "t14k": (p == 154, lambda: G("fkind", L("rt")) == 0),
    }
    for name, (guard, fact) in cl.items():
        if guard and not fact():
            raise Bad(f"cpu {i} at pc {p}: clause {name}; locals {l}")


def check(g, cpus):
    G = lambda w, j: g.get((w, j), 0)
    for c in cpus:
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
    "slot kept": lambda prog: swap(prog, 135, 138),
    # the charge never given back at a free
    "charge kept": lambda prog: nop(prog, 140, 143),
    # the charge not given back when no frame is to be had
    "charge leaked": lambda prog: nop(prog, 100, 103),
    # the leaf freed before its pages
    "leaf first": lambda prog: swap(prog, 133, 149),
}


def main():
    prog = read_prog(__file__.replace("tmpfs_pages_sim.py", "tmpfs_pages.lean"))
    assert len(prog) == 157, len(prog)
    if sys.argv[1:] == ["mutants"]:
        for name, f in MUTANTS.items():
            q = f(prog)
            failed = None
            for seed in range(1, 9):
                try:
                    run(q, seed, 2 + seed % 3, 30000, {})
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
    need = ["hit", "root", "leaf", "page", "enospc", "enomem", "efbig", "detach", "freed", "emptied"]
    missing = [k for k in need if not evs.get(k)]
    if missing:
        print("tmpfs_pages_sim: never happened:", missing, evs)
        sys.exit(1)
    print(f"tmpfs_pages_sim: {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; " +
          ", ".join(f"{k} {evs[k]}" for k in need))


if __name__ == "__main__":
    main()
