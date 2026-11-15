# Copyright 2026 Pebblebed Management Company, LLC.
# model/Erase.lean's statement, tried on executions before it was
# proved (PLAN.md, grain c23): small random programs for two CPUs,
# every state each reaches under x86-TSO (model/TSO.lean's machine:
# a store appends to its CPU's buffer, a load reads the buffer over
# memory, a read-modify-write and a fence drain it, any buffer's
# oldest entry may be flushed at any time) and under SC, by
# exhaustive search. A program's plain stores are all to the word
# "d"; nothing else names it. Checked of each program P, with E its
# stores made no-ops:
#   (1) every TSO state of P is, off "d", an SC state of P;
#   (2) the TSO states of P, off "d", are exactly the SC states of E;
#   (3) the buffers hold stores to "d" only.
# And the bite: with `--load`, a program may also load "d", and (2)
# must then fail for some program (a load sees the store the erased
# program does not make), which it does within the first twenty.
#
#   python3 model/erase_sim.py          # 3000 programs: every check held
#   python3 model/erase_sim.py --load   # refuted: prints the program
import random, sys

M = 3  # values are taken mod M, so the state space is finite

def rand_prog(rng, n, load_dead):
    """Loop-free: a branch or a jump goes forward only, so a buffer
    holds at most n stores and the search is exact."""
    P = []
    for p in range(n):
        k = rng.choice(['assign', 'load', 'store', 'store', 'cas', 'xchg', 'fadd', 'fence', 'br', 'jmp'])
        x, y = rng.choice('xy'), rng.choice('xy')
        c = rng.randrange(M)
        if k == 'assign': P.append(('assign', x, y, c))          # x = y + c
        elif k == 'load':
            w = rng.choice('ad') if load_dead else 'a'
            P.append(('load', x, w))
        elif k == 'store': P.append(('store', 'd', y, c))         # d = y + c
        elif k == 'cas': P.append(('cas', x, 'a', c, y))          # x = cas(a, c, y)
        elif k == 'xchg': P.append(('xchg', x, 'a', y))
        elif k == 'fadd': P.append(('fadd', x, 'a', c))
        elif k == 'fence': P.append(('fence',))
        elif k == 'br': P.append(('br', x, c, rng.randrange(p + 1, n + 1)))  # if x != c goto t
        else: P.append(('jmp', rng.randrange(p + 1, n + 1)))
    return P

def erase(P):
    return [('nop',) if i[0] == 'store' else i for i in P]

def read(buf, g, w):
    for (bw, bv) in reversed(buf):
        if bw == w: return bv
    return g[w]

def drain(g, buf):
    g = dict(g)
    for (w, v) in buf: g[w] = v
    return g

def exec_tso(P, g, buf, c):
    """c = (pc, x, y); returns (g, buf, c) or None when halted."""
    pc, l = c[0], {'x': c[1], 'y': c[2]}
    if pc >= len(P): return None
    i = P[pc]; k = i[0]; npc = pc + 1
    if k == 'assign': l[i[1]] = (l[i[2]] + i[3]) % M
    elif k == 'load': l[i[1]] = read(buf, g, i[2])
    elif k == 'store': buf = buf + ((i[1], (l[i[2]] + i[3]) % M),)
    elif k == 'cas':
        g = drain(g, buf); buf = (); old = g[i[2]]
        if old == i[3]: g[i[2]] = l[i[4]]
        l[i[1]] = old
    elif k == 'xchg':
        g = drain(g, buf); buf = (); old = g[i[2]]; g[i[2]] = l[i[3]]; l[i[1]] = old
    elif k == 'fadd':
        g = drain(g, buf); buf = (); old = g[i[2]]; g[i[2]] = (old + i[3]) % M; l[i[1]] = old
    elif k == 'fence': g = drain(g, buf); buf = ()
    elif k == 'br': npc = pc + 1 if l[i[1]] == i[2] else i[3]
    elif k == 'jmp': npc = i[1]
    return g, buf, (npc, l['x'], l['y'])

def key(g): return (g['a'], g['d'])

def reach_tso(P):
    s0 = ((0, 0), ((0, 0, 0), (0, 0, 0)), ((), ()))
    seen, work = {s0}, [s0]
    while work:
        gk, cpus, bufs = work.pop()
        g = {'a': gk[0], 'd': gk[1]}
        nxt = []
        for k in (0, 1):
            r = exec_tso(P, g, bufs[k], cpus[k])
            if r is not None:
                g2, b2, c2 = r
                nxt.append((key(g2), tuple(c2 if j == k else cpus[j] for j in (0, 1)),
                            tuple(b2 if j == k else bufs[j] for j in (0, 1))))
            if bufs[k]:
                (w, v) = bufs[k][0]
                g2 = dict(g); g2[w] = v
                nxt.append((key(g2), cpus, tuple(bufs[k][1:] if j == k else bufs[j] for j in (0, 1))))
        for s in nxt:
            if s not in seen: seen.add(s); work.append(s)
    return seen

def reach_sc(P):
    """SC: the TSO machine with every store flushed at once."""
    s0 = ((0, 0), ((0, 0, 0), (0, 0, 0)))
    seen, work = {s0}, [s0]
    while work:
        gk, cpus = work.pop()
        g = {'a': gk[0], 'd': gk[1]}
        for k in (0, 1):
            r = exec_tso(P, g, (), cpus[k])
            if r is None: continue
            g2, b2, c2 = r
            g2 = drain(g2, b2)
            s = (key(g2), tuple(c2 if j == k else cpus[j] for j in (0, 1)))
            if s not in seen: seen.add(s); work.append(s)
    return seen

def off(gk): return gk[0]

def main():
    load_dead = '--load' in sys.argv
    rng = random.Random(23)
    states = 0
    for t in range(3000):
        P = rand_prog(rng, rng.randrange(3, 8), load_dead)
        T = reach_tso(P)
        states += len(T)
        S = {(off(g), c) for g, c in reach_sc(P)}
        E = {(off(g), c) for g, c in reach_sc(erase(P))}
        Tp = {(off(g), c) for g, c, _ in T}
        bad = None
        if not Tp <= S: bad = '(1): a TSO state of P that is, off "d", no SC state of P'
        elif Tp != E: bad = '(2): the TSO states of P and the SC states of E differ off "d"'
        elif any(w != 'd' for _, _, bufs in T for b in bufs for w, _ in b): bad = '(3)'
        if bad:
            print(f'refuted at program {t}, {bad}:')
            for p, i in enumerate(P): print(f'  {p}: {i}')
            sys.exit(1)
    print(f'3000 programs, {states} TSO states: every check held')

if __name__ == '__main__':
    main()
