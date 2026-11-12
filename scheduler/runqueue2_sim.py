# Copyright 2026 Pebblebed Management Company, LLC.
# The doubly linked run queue and the requeue, on executions
# (scheduler/runqueue2.lean; PLAN.md, "Lending", (d); HACKING.md: check
# an invariant on executions before proving it). The program is read
# from runqueue2.lean's prog_eq and run by model/Sem.lean's semantics,
# transliterated. After every step, of every queue with no CPU inside
# its lock section:
#   - each level's list, followed from its head through qnext, ends,
#     holds no thread twice, and no thread is on two lists;
#   - qprev mirrors qnext: 0 at the head, the predecessor elsewhere;
#   - a non-empty list's tail word is its last thread;
#   - a thread on a list has qof = its queue + 1 and qlv = its level,
#     and is RUNNABLE; a thread whose qof names the queue is on it;
# and of every queue: at most one CPU is inside its lock section, and
# a CPU leaves a section within SECTION_MAX of its own steps (the
# largest seen is printed: the bound to prove).
# Of every requeue: one that is about to release after its insert has
# its thread on the list of the level asked, once; the four outcomes
# are counted (moved; already at the level; on no list at the first
# read; left the queue between the first read and the lock), and the
# run fails if one of them never happened.
# Random interleavings of 1 to 4 CPUs over six threads and three
# queues, a CPU now and then stalled for hundreds of steps. From the
# repository root:
#   python3 scheduler/runqueue2_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'runqueue2.lean')

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9«»]*|\d+', s)

def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        head = toks[i + 1]; i += 2; args = []
        while toks[i] != ')':
            a, i = parse_term(toks, i); args.append(a)
        return (head,) + tuple(args), i + 1
    if t.startswith('"'):
        return t[1:-1], i + 1
    if t.isdigit():
        return int(t), i + 1
    return (t,), i + 1

def load_prog():
    text = open(SRC).read()
    a = text.index('theorem prog_eq')
    prog = []
    for line in text[a:].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1))
        head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog), (m.group(2), len(prog))
        prog.append((head,) + tuple(args))
    return prog

PROG = load_prog()
N = len(PROG)
assert N == 143, N

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    if h == '.lt': return ev(c, k[1]) < ev(c, k[2])
    raise ValueError(k)

def ref(c, r):
    assert r[0] == 'Ref.at'
    return (r[1], ev(c, r[2]))

def gget(g, k): return g.get(k, 0)

class Bad(Exception):
    pass

def exec1(s, k, v):
    g, c = s['g'], s['cpu'][k]
    ins = PROG[c['pc']]
    h = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = gget(g, ref(c, ins[2]))
    elif h == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = gget(g, r); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        r = ref(c, ins[2]); old = gget(g, r)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def L_(c, x): return c['l'].get(x, 0)

NPRIO, NQ, NT = 4, 3, 6
RUNNABLE = 2

def in_crit(c):
    """Inside its queue's lock section: from the spin's exit to the
    serve. The requeue's (19 to 59, with its two early serves), the
    pick's, the enqueue's."""
    pc = c['pc']
    return 19 <= pc <= 21 or 26 <= pc <= 28 or 33 <= pc <= 59 or 81 <= pc <= 103 or 125 <= pc <= 139

def chain(g, i):
    out = []; t = gget(g, ('qhead', i))
    while t != 0:
        if t in out or len(out) > NT:
            raise Bad(f'list {i}: not a list: {out} then {t}')
        out.append(t); t = gget(g, ('qnext', t))
    return out

def check(s, n):
    g = s['g']
    busy = {}
    for k in range(n):
        c = s['cpu'][k]
        if in_crit(c):
            q = L_(c, 'q')
            if q in busy:
                raise Bad(f'queue {q}: cpus {busy[q]} and {k} both inside')
            busy[q] = k
    seen = {}
    for q in range(NQ):
        if q in busy:
            continue
        for p in range(NPRIO):
            i = q * NPRIO + p
            L = chain(g, i)
            prev = 0
            for t in L:
                if t in seen:
                    raise Bad(f'thread {t} on lists {seen[t]} and {i}')
                seen[t] = i
                if gget(g, ('qprev', t)) != prev:
                    raise Bad(f'list {i}: qprev[{t}] = {gget(g, ("qprev", t))}, not {prev}')
                if gget(g, ('qof', t)) != q + 1 or gget(g, ('qlv', t)) != p:
                    raise Bad(f'list {i}: thread {t} says queue {gget(g, ("qof", t))} level {gget(g, ("qlv", t))}')
                if gget(g, ('state', t)) != RUNNABLE:
                    raise Bad(f'list {i}: thread {t} in state {gget(g, ("state", t))}')
                prev = t
            if L and gget(g, ('qtail', i)) != L[-1]:
                raise Bad(f'list {i}: tail {gget(g, ("qtail", i))}, last {L[-1]}')
        for t in range(1, NT + 1):
            if gget(g, ('qof', t)) == q + 1 and seen.get(t, -1) // NPRIO != q:
                raise Bad(f'thread {t} says queue {q} and is on none of its lists')

def one_run(seed, n, steps, stats):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)]}
    stall = [0] * n
    insec = [0] * n
    for step in range(steps):
        live = [k for k in range(n) if stall[k] == 0] or list(range(n))
        for k in range(n):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        c = s['cpu'][k]; pc = c['pc']
        if rnd.random() < 0.002:
            stall[k] = rnd.randrange(50, 600)
        elif pc in (7, 11, 12, 13) and rnd.random() < 0.3:
            stall[k] = rnd.randrange(5, 200)      # between the requeue's two reads of qof
        if stall[k]:
            continue
        try:
            ins = PROG[pc]
            v = rnd.randrange(0, 1 << 20)
            if ins[0] == '.choose':
                b = ev(c, ins[2])
                v = v % {64: NT, 16: NQ}.get(b, b)
            if pc == 59:                          # the requeue's release after its insert
                i = L_(c, 'q') * NPRIO + L_(c, 'p')
                if chain(s['g'], i).count(L_(c, 't')) != 1:
                    raise Bad(f'requeue: thread {L_(c, "t")} not on list {i} once')
                stats['moved'] += 1
            elif pc == 8: stats['off'] += 1
            elif pc == 21: stats['left'] += 1
            elif pc == 28: stats['same'] += 1
            exec1(s, k, v)
            if in_crit(s['cpu'][k]):
                insec[k] += 1
                stats['section'] = max(stats['section'], insec[k])
            else:
                insec[k] = 0
            check(s, n)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step} cpu {k} pc {pc}: {e}')

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    stats = {'moved': 0, 'same': 0, 'off': 0, 'left': 0, 'section': 0}
    for r in range(runs):
        one_run(3000 + r, (1, 2, 3, 4, 4, 3, 4, 4)[r % 8], 60000, stats)
    if runs >= 8 and 0 in stats.values():
        raise Bad(f'an outcome the checks are about never happened: {stats}')
    print(f'{runs} runs, {N} instructions: {stats["moved"]} requeues moved a thread, '
          f'{stats["same"]} found it at the level, {stats["off"]} found it on no list, '
          f'{stats["left"]} lost it between the read and the lock; longest section '
          f'{stats["section"]} steps: every check held')

if __name__ == '__main__':
    main()
