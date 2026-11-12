#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""vm/cow.lean's program on executions.

Reads the program out of vm/cow.lean (the `progA_eq` literal: the
copy-on-write steps with the lock's specification and the share
count's bodies inlined), runs it for several CPUs on random
interleavings with stalls, and checks after every step what the
module is to prove:

  count_mappings   shared[f] + live[f] = dropped[f] + the entries
                   naming f + the boxes naming f + the references
                   CPUs hold in hand (tracked here as the program
                   takes and gives them: a frame allocated and not
                   yet mapped, shared and not yet boxed, taken from a
                   box, unmapped and not yet dropped, about to be
                   freed), which is also checked to be `hold_by_pc`,
                   the definition by pc the invariant will use
  writable_single  an entry that maps f writable is f's only
                   reference: shared[f] = dropped[f]
  mapped_live      a mapped frame is live; a free frame's words are
                   equal
  lock             the entries of a space are written by its lock's
                   holder

and fails if a run has no copy, no sole-holder widening, no free, no
share or no map from a box.
"""
import random
import re
import sys

TOK = re.compile(r'\(|\)|"[^"]*"|[A-Za-z_.][A-Za-z_.0-9]*|\d+')


def parse(tokens):
    t = tokens.pop(0)
    if t == '(':
        items = []
        while tokens[0] != ')':
            items.append(parse(tokens))
        tokens.pop(0)
        return items
    if t.startswith('"'):
        return ('str', t[1:-1])
    if t.isdigit():
        return int(t)
    return t


def read_prog(path):
    text = open(path).read()
    a = text.index('theorem progA_eq')
    a = text.index('[\n', a)
    b = text.index('] := by', a)
    prog = []
    for line in text[a + 1:b].split('\n'):
        line = line.split('--')[0].strip().rstrip(',')
        if not line:
            continue
        toks = TOK.findall('(' + line + ')')
        prog.append(parse(toks))
    return prog


def ev(e, c, k):
    if isinstance(e, int):
        return e
    if e == '.cpu':
        return k
    h = e[0]
    if h == '.lit':
        return e[1]
    if h == '.var':
        return c['l'].get(e[1][1], 0)
    if h == '.sym':
        return e[2]
    if h == '.add':
        return ev(e[1], c, k) + ev(e[2], c, k)
    if h == '.mul':
        return ev(e[1], c, k) * ev(e[2], c, k)
    if h == '.mod':
        return ev(e[1], c, k) % ev(e[2], c, k)
    if h == '.sub':
        return max(0, ev(e[1], c, k) - ev(e[2], c, k))
    raise ValueError(e)


def cond(e, c, k):
    if e == '.tt':
        return True
    h = e[0]
    if h == '.eq':
        return ev(e[1], c, k) == ev(e[2], c, k)
    if h == '.ne':
        return ev(e[1], c, k) != ev(e[2], c, k)
    if h == '.lt':
        return ev(e[1], c, k) < ev(e[2], c, k)
    if h == '.and':
        return cond(e[1], c, k) and cond(e[2], c, k)
    if h == '.or':
        return cond(e[1], c, k) or cond(e[2], c, k)
    raise ValueError(e)


def ref(r, c, k):
    if r[0] == 'Ref.at':
        return (r[1][1], ev(r[2], c, k))
    return (r[1][1], 0)


class Fail(Exception):
    pass


# The references a CPU holds in hand, by pc: the definition the Lean
# invariant is to use (`H`). `n` holds one from a won allocation or a
# box until it is mapped or handed to the drop; `f` from the share to
# the box and from the box to the drop, from an unmap to the drop, and
# at the drop's first instruction and its free; `g` carries a fault's
# old frame from the section to the drop.
NSET = set([12] + list(range(14, 31)) + [33, 34, 35] + list(range(86, 101)) + [103, 104, 105, 142] +
           list(range(144, 153)))
FSET = set([36, 40, 70, 71, 72, 73, 74, 78, 106, 110, 148, 149, 150, 151, 152, 153, 160, 164,
            182, 183, 184, 186, 187, 188, 192])
GSET = set(range(154, 160))


def hold_by_pc(c):
    pc = c['pc']
    L = c['l']
    out = []
    if (pc in NSET or (pc in (11, 141) and L.get('al', 0) == 0)) and L.get('n', 0):
        out.append(L['n'])
    if pc in FSET and L.get('f', 0):
        out.append(L['f'])
    if pc in GSET and L.get('g', 0):
        out.append(L['g'])
    return sorted(out)


def run(prog, seed, ncpu, steps, stats):
    R = random.Random(seed)
    g = {}
    cpus = [{'pc': 0, 'l': {}, 'hold': [], 'stall': 0} for _ in range(ncpu)]
    G = lambda w, i: g.get((w, i), 0)

    def check(t):
        frames = set()
        ents = {}
        for (w, i), v in g.items():
            if w == 'pte' and v:
                ents.setdefault(v, []).append(i)
            if w in ('live', 'shared', 'dropped'):
                frames.add(i)
        boxes = {}
        for kk in (0, 1):
            b = G('box', kk)
            if b:
                boxes[b] = boxes.get(b, 0) + 1
        holds = {}
        for c in cpus:
            if hold_by_pc(c) != sorted(c['hold']):
                raise Fail("H: at pc %d the definition gives %r, the program holds %r" %
                           (c['pc'], hold_by_pc(c), sorted(c['hold'])))
            for f in c['hold']:
                holds[f] = holds.get(f, 0) + 1
        for f in frames | set(ents) | set(boxes) | set(holds):
            if f == 0:
                continue
            refs = len(ents.get(f, [])) + boxes.get(f, 0) + holds.get(f, 0)
            if G('shared', f) + G('live', f) != G('dropped', f) + refs:
                raise Fail("count_mappings: step %d frame %d: shared %d live %d dropped %d refs %d" %
                           (t, f, G('shared', f), G('live', f), G('dropped', f), refs))
            if G('live', f) == 0 and G('shared', f) != G('dropped', f):
                raise Fail("free_equal: frame %d" % f)
            if refs and G('live', f) != 1:
                raise Fail("mapped_live: frame %d" % f)
            for e in ents.get(f, []):
                if G('prm', e) == 1 and G('shared', f) != G('dropped', f):
                    raise Fail("writable_single: step %d entry %d frame %d" % (t, e, f))

    for t in range(steps):
        k = R.randrange(ncpu)
        c = cpus[k]
        if c['stall'] > 0:
            c['stall'] -= 1
            continue
        if R.random() < 0.002:
            c['stall'] = R.randrange(400)
        pc = c['pc']
        ins = prog[pc]
        op = ins[0]
        nxt = pc + 1
        L = c['l']

        def setl(x, v):
            if x != '_':
                L[x] = v
        if op == '.assign':
            setl(ins[1][1], ev(ins[2], c, k))
        elif op == '.choose':
            setl(ins[1][1], R.randrange(ev(ins[2], c, k)))
        elif op == '.load':
            setl(ins[1][1], g.get(ref(ins[2], c, k), 0))
        elif op == '.store':
            r = ref(ins[1], c, k)
            v = ev(ins[2], c, k)
            if r[0] in ('pte', 'prm'):
                if G('owner', r[1] // 2) != k + 1:
                    raise Fail("lock: cpu %d writes entry %d at pc %d without its space's lock" % (k, r[1], pc))
            if r[0] == 'pte':
                old = g.get(r, 0)
                if v == 0:
                    c['hold'].append(old)
                else:
                    if old != 0:
                        raise Fail("map over a mapped entry at pc %d" % pc)
                    c['hold'].remove(v)
                    stats['copy' if pc >= 140 and pc <= 155 else ('boxmap' if 96 <= pc <= 103 else 'map')] += 1
            if r[0] == 'prm' and v == 1 and g.get(('pte', r[1]), 0) != 0:
                stats['sole'] += 1
            g[r] = v
        elif op == '.fetchAdd':
            r = ref(ins[2], c, k)
            old = g.get(r, 0)
            g[r] = old + ev(ins[3], c, k)
            setl(ins[1][1], old)
            if r[0] == 'dropped':
                c['hold'].remove(r[1])
            if r[0] == 'shared':
                c['hold'].append(r[1])
                stats['share'] += 1
        elif op == '.cas':
            r = ref(ins[2], c, k)
            old = g.get(r, 0)
            if old == ev(ins[3], c, k):
                g[r] = ev(ins[4], c, k)
                if r[0] == 'live':
                    c['hold'].append(r[1])
            setl(ins[1][1], old)
        elif op == '.xchg':
            r = ref(ins[2], c, k)
            old = g.get(r, 0)
            v = ev(ins[3], c, k)
            g[r] = v
            if r[0] == 'box':
                if v:
                    c['hold'].remove(v)
                if old:
                    c['hold'].append(old)
            if r[0] == 'live':
                c['hold'].remove(r[1])
                stats['free'] += 1
            setl(ins[1][1], old)
        elif op == '.br':
            nxt = pc + 1 if cond(ins[1], c, k) else ins[2]
        elif op == '.jmp':
            nxt = ins[1]
        elif op in ('.prim', '.fence'):
            pass
        else:
            raise ValueError(ins)
        c['pc'] = nxt
        try:
            check(t)
        except Fail as e:
            raise Fail("%s (cpu %d after pc %d)" % (e, k, pc))


def main():
    prog = read_prog(sys.argv[1] if len(sys.argv) > 1 else 'vm/cow.lean')
    stats = dict(copy=0, sole=0, free=0, share=0, boxmap=0, map=0)
    try:
        for seed in range(6):
            run(prog, seed, 2 + seed % 4, 150000, stats)
    except Fail as e:
        print("FAIL:", e)
        sys.exit(1)
    print("ok: %d instructions;" % len(prog), stats)
    for key, v in stats.items():
        if v == 0:
            print("no %s in the run: the checks are of nothing" % key)
            sys.exit(1)


if __name__ == '__main__':
    main()
