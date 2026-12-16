#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/unixname.lean's program on executions, with the invariant of
files/unixname_inv.lean (PLAN.md, n2f.3).

The program is read from the `prog_eq` literal of files/unixname.lean,
with UNIX_NAMES_MAX and UNIX_BACKLOG_MAX read as NR and NB below (the
proof's are 64 and 32; a run of a few thousand steps reaches little
of that); the clauses are files/unixname_inv.lean's, by hand, under
the names there. Random interleavings, one CPU now and then stalled
for hundreds of steps. After every step: every clause of CpuOK, no
two published records of one key (`uq`), a free record has no name,
no backlog and no connection (`dead`), the count's equation (`eq`),
mutual exclusion; and of the run: an enqueue lands only in a record
published under the key asked for, a stamp is drawn once, an accept
takes the least stamp its record held when it began to look.

    python3 files/unixname_sim.py            # about a minute
    python3 files/unixname_sim.py MUTANT     # must fail

The mutants, each the program with one thing taken out:
    twobind   bind does not take the name lock (two binds of one
              name both publish)
    racyclose the close's unbind does not take the name lock (a
              connect that found the name queues after the drain)
              (these two are judged by the statements alone: uq,
              dead, eq and where an enqueue lands; the clauses that
              speak of the lock are not looked at)
    nodrain   the close does not drain its record
    nohold    a queued connection is not a counted holder: the
              connect that queued it puts its reference too (an
              accept racing the client's close finds a freed pair)

Last line "unixname_sim: R runs of S steps on the 245 instructions,
every clause held; ...", the counts of what happened; it fails if a
kind of event never did.
"""
import random
import re
import sys

NR, NB, NP = 3, 2, 2
TOT = (NR + 1) * NB
SYMS = {"UNIX_NAMES_MAX": NR, "UNIX_BACKLOG_MAX": NB}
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
            return SYMS.get(e[1], e[2])
        if h == ".add":
            return ev(e[1], c) + ev(e[2], c)
        if h == ".mul":
            return ev(e[1], c) * ev(e[2], c)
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


# The pcs the mutants and the run's checks name; asserted against the
# listing in main().
ACQ_BIND, REL_BIND = 23, 42
ACQ_UNBIND, REL_UNBIND = 68, 75
PC_PUBLISH, PC_ENQ, PC_STAMP, PC_TAKE = 40, 191, 189, 236
PC_AFTER_WAKE, PC_FREE2, PC_HANDOFF = 77, 104, 203
PC_ACC_FIRST = 218


def step(prog, g, c, rng, evs, mutant):
    ins = prog[c["pc"]]
    op, l, pc = ins[0], c["l"], c["pc"]
    nxt = pc + 1
    unlocked = (mutant == "twobind" and pc in (ACQ_BIND, REL_BIND)) or \
               (mutant == "racyclose" and pc in (ACQ_UNBIND, REL_UNBIND))
    if op == ".br":
        if not cond(ins[1], c):
            nxt = ins[2]
    elif op == ".jmp":
        nxt = ins[1]
    elif op == ".choose":
        # Sample one abstract and one path key so collisions are frequent.
        l[ins[1]] = rng.choice((0, 3)) if ins[1] == "key" else rng.randrange(ev(ins[2], c))
    elif op == ".assign":
        l[ins[1]] = ev(ins[2], c)
        if pc == PC_HANDOFF and mutant == "nohold":
            x = l["e"]
            g[("refs", x)] = g.get(("refs", x), 0) - 1
        if pc == PC_ACC_FIRST:
            r = l["r"]
            l["#least"] = min([g.get(("qs", r * NB + j), 0) for j in range(NB) if g.get(("q", r * NB + j), 0)],
                              default=None)
    elif op == ".load":
        l[ins[1]] = g.get(ref(ins[2], c), 0)
    elif op == ".xchg":
        k = ref(ins[2], c)
        if unlocked:
            l[ins[1]] = 0
        else:
            l[ins[1]], g[k] = g.get(k, 0), ev(ins[3], c)
        if pc == PC_PUBLISH:
            evs["publish"] += 1
        if pc == PC_TAKE and l["e"] != 0:
            evs["accept"] += 1
            if l["#least"] is not None and g.get(("qs", k[1]), 0) != l["#least"]:
                raise Bad(f"pc {pc}: accept took stamp {g.get(('qs', k[1]), 0)}, the least was {l['#least']}")
        if pc in (80, 97) and l["e"] != 0:
            evs["drained"] += 1
    elif op == ".fetchAdd":
        k = ref(ins[2], c)
        l[ins[1]], g[k] = g.get(k, 0), g.get(k, 0) + ev(ins[3], c)
    elif op == ".cas":
        k = ref(ins[2], c)
        old = g.get(k, 0)
        if unlocked:
            old = 0
        elif old == ev(ins[3], c):
            g[k] = ev(ins[4], c)
            if pc == PC_ENQ:
                evs["enqueue"] += 1
                r = k[1] // NB
                if g.get(("nkey", r), 0) != l["key"] or g.get(("nbl", r), 0) == 0:
                    raise Bad(f"pc {pc}: queued at record {r}, key {g.get(('nkey', r), 0)}, asked {l['key']}")
        l[ins[1]] = old
    else:
        raise ValueError(ins)
    if pc == PC_AFTER_WAKE - 1 and mutant == "nodrain":
        nxt = PC_FREE2
    if pc == 37 and nxt == 38:
        evs["inuse"] += 1
    if pc == 188 and nxt == 196:
        evs["full"] += 1
    if pc == 169 and nxt == 198:
        evs["refused"] += 1
    c["pc"] = nxt


def held_p(p):
    return p == 25 or 28 <= p <= 42 or p == 70 or 73 <= p <= 75 or p == 156 or 159 <= p <= 198 or \
        p == 215 or 218 <= p <= 238


def test_p(p):
    return p in (24, 69, 155, 214)


def holding(c):
    return held_p(c["pc"]) or (test_p(c["pc"]) and c["l"].get("old", 0) == 0)


def own_p(c):
    p, l = c["pc"], c["l"]
    return (p == 10 and l.get("ok", 0) == 0) or p == 11 or 16 <= p <= 44 or p == 46 or 64 <= p <= 104


def fresh_p(c):
    p, l = c["pc"], c["l"]
    return (p == 10 and l.get("ok", 0) == 0) or p == 11 or 16 <= p <= 40 or \
        (p in (42, 43) and l.get("x", 0) != 0) or p == 44


def gone(c):
    """The hand's reference is given away: queued, or put."""
    p, l = c["pc"], c["l"]
    return (p == 192 and l.get("ok", 0) == 0) or p in (193, 194, 203) or \
        (195 <= p <= 202 and l.get("x", 0) == 0) or \
        (p in (138, 141) and l.get("sn", 0) == l.get("ov", 0)) or p == 142


def holds(x, c):
    p, l = c["pc"], c["l"]
    n = 0
    if l.get("hp", 0) == x and not gone(c):
        n += 1
    if l.get("hp", 0) == x and p == 115:
        n += 1
    if l.get("p", 0) == x and ((p == 112 and l.get("ok", 0) == 0) or p == 113 or
                               (p == 127 and l.get("ok", 0) == l.get("ev", 0)) or p == 128):
        n += 1
    if l.get("e", 0) == x and (p in (81, 82, 86, 87, 98, 99, 103) or 237 <= p <= 242):
        n += 1
    if l.get("g", 0) == x and (p in (88, 89, 91, 92) or (p in (90, 93) and l.get("sn", 0) != l.get("ov", 0))):
        n += 1
    return n


def empty(g, r):
    return all(g.get(("q", i), 0) == 0 for i in range(TOT + NB) if i // NB == r)


def check(g, cpus, globals_only=False):
    G = lambda w, i: g.get((w, i), 0)
    N1 = NR + 1
    for c in ([] if globals_only else cpus):
        p, l, cid = c["pc"], c["l"], c["id"]
        L = lambda x: l.get(x, 0)

        def need(name, ok):
            if not ok:
                raise Bad(f"cpu {cid} pc {p}: clause {name}; locals {l}")
        if p >= 1:
            need("cur", G("current", cid) == cid + 1)
        if 21 <= p <= 27 or 66 <= p <= 72 or 152 <= p <= 158 or 211 <= p <= 217:
            need("me", L("me") == cid)
        if 22 <= p <= 27 or 67 <= p <= 72 or 153 <= p <= 158 or 212 <= p <= 217:
            need("self", L("self") == cid + 1)
        if 20 <= p <= 27 or 65 <= p <= 72 or 151 <= p <= 158 or 210 <= p <= 217 or held_p(p):
            need("lp", L("l") == 0)
        if holding(c):
            need("holds", G("owner", L("l")) == cid + 1)
        if 7 <= p <= 14:
            need("tokv", L("tok") == cid + 1)
        if 6 <= p <= 46 or 64 <= p <= 104:
            need("h0", L("hr") == 0)
        if 8 <= p <= 14:
            need("rge", 1 <= L("r"))
        if 9 <= p <= 13:
            need("rlt", L("r") < N1)
        if own_p(c) and L("r") != 0:
            need("own", G("nst", L("r")) == cid + 1 and L("r") <= NR)
        if L("hr") != 0:
            need("ownh", G("nst", L("hr")) == cid + 1 and L("hr") <= NR)
        if p in (52, 62):
            need("hnz", L("hr") != 0)
        if 53 <= p <= 57 or p == 63:
            need("rh", L("r") == L("hr") and L("hr") != 0)
        if fresh_p(c) and L("r") != 0:
            need("fresh", G("nkey", L("r")) == 0 and G("nbl", L("r")) == 0 and empty(g, L("r")))
        if p == 39:
            need("x39", L("x") != 0)
        if 19 <= p <= 41 or 150 <= p <= 191:
            need("knz", L("key") != 0)
        if 17 <= p <= 46:
            need("rnz0", L("r") != 0)
        if 30 <= p <= 36:
            need("jl", 1 <= L("j"))
        if p == 32:
            need("bk", L("k2") == G("nkey", L("j")))
        if p == 34:
            need("d34", L("dup") != 0)
        if p in (30, 31, 32, 36) and L("dup") == 0:
            need("bsl", all(G("nkey", j) != L("key") for j in range(1, L("j"))))
        if p == 35 and L("dup") == 0:
            need("bse", all(G("nkey", j) != L("key") for j in range(1, L("j") + 1)))
        if (p == 37 and L("dup") == 0) or p == 40:
            need("b37", all(G("nkey", j) != L("key") for j in range(1, N1)))
        if 64 <= p <= 104:
            need("crn", L("r") != 0)
        if 74 <= p <= 104:
            need("ck0", G("nkey", L("r")) == 0)
        if 75 <= p <= 104:
            need("cb0", G("nbl", L("r")) == 0)
        if p in (78, 79, 80, 83, 84, 85, 95, 96, 97, 100, 101, 102):
            need("e0", L("e") == 0)
        if p in (82, 99):
            need("e82", L("e") != 0)
        if p in (80, 97):
            need("dj", L("j") < NB)
        if p in (79, 80, 85, 96, 97, 102):
            need("dlt", all(G("q", i) == 0 for i in range(TOT + NB) if i // NB == L("r") and i % NB < L("j")))
        if p in (81, 83, 84, 98, 100, 101):
            need("dle", all(G("q", i) == 0 for i in range(TOT + NB) if i // NB == L("r") and i % NB <= L("j")))
        if (p in (86, 103) and L("e") == 0) or p == 104:
            need("dz", empty(g, L("r")))
        if 109 <= p <= 113 or 122 <= p <= 128 or 208 <= p <= 242:
            need("hp0", L("hp") == 0)
        if p == 126:
            need("ev2", L("ev") != 0)
        if 148 <= p <= 203:
            need("ehp", L("e") == L("hp"))
        if 161 <= p <= 191 and L("r") != 0:
            need("cf", G("nkey", L("r")) == L("key") and L("r") <= NR)
        if p == 163:
            need("ck", L("k2") == G("nkey", L("j")))
        if 162 <= p <= 164:
            need("cjb", L("j") < N1)
        if p == 164:
            need("c164", G("nkey", L("j")) == L("key"))
        if 169 <= p <= 192:
            need("xnz", L("x") != 0)
        if p == 194:
            need("x194", L("x") == 0)
        if 170 <= p <= 192:
            need("rnz", L("r") != 0)
        if 177 <= p <= 184:
            need("cjb2", L("j") < NB)
        if 174 <= p <= 188 and L("hf") != 0:
            need("cfj", L("fj") < NB)
        if p == 183 or 189 <= p <= 191:
            need("cfj2", L("fj") < NB)
        if 209 <= p <= 236:
            need("ar", L("r") <= NR)
        if 223 <= p <= 231:
            need("ajb", L("j") < NB)
        if 219 <= p <= 235 and L("hb") != 0:
            need("ab", L("bj") < NB)
        if 228 <= p <= 229 or p == 236:
            need("a228", L("bj") < NB)
        if 219 <= p <= 221:
            need("initB", L("hb") == 0)
        if 222 <= p <= 236:
            base = L("r") * NB
            end = NB if p >= 234 else L("j") + int(227 <= p <= 232)
            taking = 227 <= p <= 229
            stamp = L("s") if taking else L("bs")
            for j in range(end):
                if G("q", base + j):
                    need("best", (taking or L("hb")) and stamp <= G("qs", base + j))
            if p == 224 and not L("c"):
                need("readQ", G("q", base + L("j")) == 0)
            if 226 <= p <= 228:
                need("readS", L("s") == G("qs", base + L("j")))
            if p == 228:
                need("newJ", L("bj") == L("j"))
            if p == 229:
                need("newS", L("bs") == L("s") == G("qs", base + L("bj")))
            if (p <= 227 or p >= 230) and L("hb"):
                need("chosen", L("bs") == G("qs", base + L("bj")))
            if p == 236:
                need("picked", L("hb") != 0)
        if p == 235:
            need("e235", L("e") == 0)
    if not globals_only and sum(1 for c in cpus if holding(c)) > 1:
        raise Bad("two CPUs hold the name lock")
    for i in range(1, N1):
        for j in range(i + 1, N1):
            if G("nkey", i) != 0 and G("nkey", i) == G("nkey", j):
                raise Bad(f"uq: records {i} and {j} are both published under {G('nkey', i)}")
    for r in range(0, N1 + 1):
        if G("nst", r) == 0 and not (G("nkey", r) == 0 and G("nbl", r) == 0 and empty(g, r)):
            raise Bad(f"dead: record {r} is free with name {G('nkey', r)}, backlog {G('nbl', r)}, "
                      f"cells {[G('q', r * NB + j) for j in range(NB)]}")
    for x in range(1, NP + 1):
        cells = sum(1 for i in range(TOT) if G("q", i) == x)
        other = sum(1 for (w, i), val in g.items() if w == "q" and val == x and i >= TOT)
        if other:
            raise Bad(f"a cell past the table names pair {x}")
        if G("refs", x) != G("ext", x) + cells + sum(holds(x, c) for c in cpus):
            raise Bad(f"eq: pair {x}: refs {G('refs', x)}, ext {G('ext', x)}, cells {cells}, "
                      f"held {[holds(x, c) for c in cpus]} at pcs {[c['pc'] for c in cpus]}")
    stamps = [G("qs", i) for i in range(TOT) if G("q", i) != 0]
    by_rec = {}
    for i in range(TOT):
        if G("q", i) != 0:
            by_rec.setdefault(i // NB, []).append(G("qs", i))
    for r, ss in by_rec.items():
        if len(set(ss)) != len(ss):
            raise Bad(f"record {r}: two waiting connections with one stamp {ss}")
    del stamps


def run(prog, seed, ncpu, steps, mutant, evs):
    rng = random.Random(seed)
    g = {}
    cpus = [{"pc": 0, "id": i, "l": {}} for i in range(ncpu)]
    stall, until = None, 0
    for t in range(steps):
        if stall is None and rng.random() < 0.004:
            stall, until = rng.randrange(ncpu), t + rng.randrange(50, 400)
        if stall is not None and t >= until:
            stall = None
        k = rng.randrange(ncpu)
        if k == stall and ncpu > 1:
            continue
        step(prog, g, cpus[k], rng, evs, mutant)
        check(g, cpus, mutant in ("twobind", "racyclose"))


def main():
    mutant = sys.argv[1] if len(sys.argv) > 1 else None
    assert mutant in (None, "twobind", "racyclose", "nodrain", "nohold"), mutant
    here = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."
    prog = read_prog(here + "/unixname.lean")
    assert len(prog) == 245, len(prog)
    for pc, head in ((ACQ_BIND, '.cas'), (REL_BIND, '.xchg'), (ACQ_UNBIND, '.cas'), (REL_UNBIND, '.xchg'),
                     (PC_PUBLISH, '.xchg'), (PC_ENQ, '.cas'), (PC_STAMP, '.fetchAdd'), (PC_TAKE, '.xchg'),
                     (PC_FREE2, '.xchg'), (PC_HANDOFF, '.assign'), (PC_ACC_FIRST, '.assign')):
        assert prog[pc][0] == head, (pc, prog[pc])
    evs = {k: 0 for k in ("publish", "inuse", "enqueue", "full", "refused", "accept", "drained")}
    runs, steps = 240, 6000
    failed = 0
    first = None
    for seed in range(runs):
        try:
            run(prog, seed, 1 + seed % 5, steps, mutant, evs)
        except Bad as e:
            failed += 1
            first = first or f"seed {seed}: {e}"
    if mutant:
        print(f"unixname_sim: mutant {mutant}: {failed} of {runs} runs failed; first: {first}")
        sys.exit(0 if failed else 1)
    if failed:
        print(f"unixname_sim: FAILED in {failed} of {runs} runs; first: {first}")
        sys.exit(1)
    for k, n in evs.items():
        if n == 0:
            print(f"unixname_sim: no {k} in any run")
            sys.exit(1)
    print(f"unixname_sim: {runs} runs of {steps} steps on the {len(prog)} instructions, every clause held; "
          + ", ".join(f"{n} {k}" for k, n in evs.items()))


if __name__ == "__main__":
    main()
