# Copyright 2026 Pebblebed Management Company, LLC.
# The taking of a pending signal on executions (HACKING.md, traps:
# check an invariant on executions before proving it). The program is
# read from proc/sigtake.lean's prog_eq literal and run by
# model/Sem.lean's semantics, transliterated: every CPU is a thread
# of one group and, on random interleavings with one CPU now and then
# stalled for hundreds of steps, changes its own mask or, under
# proc_lock, takes a signal, sends one to the group or to a thread,
# cancels one, changes an action, or acts on a fault's signal. The sends are the emitted
# sig_post_group and sig_post_thread: the cell read, the sender's slot
# written if it is clear, the cell set.
#
# After every step:
#   the lock: at most one CPU between its compare-and-swap and its
#       release, and the owner word names it;
#   SIGKILL and SIGSTOP have no handler but SIG_DFL and are in no
#       thread's mask;
#   every write of a pending cell, a sender's slot or a handler is by
#       the lock's holder.
# At events:
#   a clear by sig_take (pc 51 a thread's own cell, 54 the group's):
#       the cell is set and the taker's mask does not block the signal
#       (a blocked signal stays pending); no lower signal of the same
#       set is pending and unblocked; a group signal is taken only
#       when no signal of the thread's own is deliverable; the
#       sender's slot read just before (pc 50, 53, under the lock)
#       is the slot's content: `fr` is tf's or gf's word for the
#       signal, and is the word the send that raised the cell wrote
#       (the slots start at random words, written by the sends);
#   a sender's slot written (pc 92 the group's, 100 a thread's): the
#       signal's cell is clear, so a second send while it is pending
#       keeps the first's sender;
#   sig_take finds none (pc 47 with sg 0): none is deliverable;
#   the outcome (pcs 58, 61 and 67): dropped only when the handler
#       is SIG_IGN, or SIG_DFL for a signal ignored by default, and
#       never SIGKILL or SIGSTOP; a handler entered never for SIGKILL
#       or SIGSTOP, and its word is neither SIG_DFL nor SIG_IGN;
#   the first process (pc 70, its drop; pc 72, the outcome made): a
#       group sig_is_init answers yes for is given the default only
#       for SIGKILL or SIGSTOP, and its drop is of a signal whose
#       handler is SIG_DFL, never SIGKILL or SIGSTOP;
#   an action stored (pc 82) is not SIGKILL's or SIGSTOP's and its
#       index is a signal's;
#   a fault's signal handled (pc 117; its SA_RESETHAND reset, pc 115):
#       a signal's, never SIGKILL or SIGSTOP, its handler neither
#       SIG_DFL nor SIG_IGN, and the thread's mask's cell clear.
# Counted, per cell: raises (a send that finds the cell clear), takes
#   and cancels (a clear that finds it set). After every step, raises
#   = takes + cancels + (1 if the cell is set): a pending signal is
#   delivered once.
# The events the theorems are about are counted and a run fails if
# one never happened. With `late` the group loop starts at signal 2,
# and with `blind` the mask is not read by the group's scan, with
# `fblind` not by the fault's action, with `nospare` the first
# process's drop is skipped: a run must then fail.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 proc/sigtake_sim.py [runs] [steps] [late|blind|fblind|nospare]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sigtake.lean')
NSIG = 64
MODE = next((m for m in ('late', 'blind', 'fblind', 'nospare') if m in sys.argv), 'plain')

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)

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
    a = text.index('theorem prog_eq : prog =')
    b = text.index('] := by', a)
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1)); i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((toks[0],) + tuple(args))
    return prog

PROG = load_prog()
assert len(PROG) == 122
if MODE == 'late':
    assert PROG[37] == ('.assign', 's', ('.lit', 1))
    PROG[37] = ('.assign', 's', ('.lit', 2))
if MODE == 'blind':
    assert PROG[40][0] == '.load' and PROG[40][1] == 'bl'
    PROG[40] = ('.assign', 'bl', ('.lit', 0))
if MODE == 'nospare':
    assert PROG[69][0] == '.br' and PROG[69][2] == 72
    PROG[69] = ('.jmp', 72)
if MODE == 'fblind':
    assert PROG[111][0] == '.load' and PROG[111][1] == 'bl'
    PROG[111] = ('.assign', 'bl', ('.lit', 0))

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    if h == '.lt': return ev(c, k[1]) < ev(c, k[2])
    if h == '.and': return evc(c, k[1]) and evc(c, k[2])
    if h == '.or': return evc(c, k[1]) or evc(c, k[2])
    raise ValueError(k)

def ref(c, r):
    if r[0] == 'Ref.scalar': return (r[1], 0)
    return (r[1], ev(c, r[2]))

def step(g, c, v):
    """One instruction of CPU c on memory g; v is the environment's value."""
    ins = PROG[c['pc']]; op = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if op == '.assign': l[ins[1]] = ev(c, ins[2])
    elif op == '.load': l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif op == '.store': g[ref(c, ins[1])] = ev(c, ins[2])
    elif op == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif op == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif op == '.choose': l[ins[1]] = v if v < ev(c, ins[2]) else 0
    elif op == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif op == '.jmp': nxt = ins[1]
    elif op in ('.label', '.prim'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

CAS, RELEASE = 17, 120
def holds(c):
    pc = c['pc']
    return (pc == CAS + 1 and c['l'].get('old', 0) == 0) or pc == CAS + 2 or CAS + 5 <= pc <= RELEASE

IGNORED_BY_DEFAULT = (17, 18, 23, 28)

class Bad(Exception): pass
def need(ok, what, c):
    if not ok:
        raise Bad('%s (CPU %d at pc %d, %r)' % (what, c['id'], c['pc'], c['l']))

def deliverable(g, kind, c, s):
    cellp = ('tp', c['id'] * 65 + s) if kind == 'tp' else ('gp', s)
    return g.get(cellp, 0) != 0 and g.get(('mk', c['id'] * 65 + s), 0) == 0

def before(g, cpus, c, cnt, ev_count):
    """Checks at the instruction CPU c is about to run."""
    pc, l = c['pc'], c['l']
    ins = PROG[pc]
    if ins[0] == '.store' and ins[1][1] in ('gp', 'tp', 'hd', 'gf', 'tf'):
        need(holds(c), 'a write of %s without proc_lock' % ins[1][1], c)
        r = ref(c, ins[1]); old = g.get(r, 0); new = ev(c, ins[2])
        if ins[1][1] in ('gp', 'tp'):
            need(1 <= r[1] % 65 <= NSIG, 'a pending cell that is no signal\'s', c)
            if new != 0 and old == 0: cnt['raise'][r] = cnt['raise'].get(r, 0) + 1
            if new == 0 and old != 0:
                kind = 'take' if pc in (51, 54) else 'cancel'
                cnt[kind][r] = cnt[kind].get(r, 0) + 1
    if ins[0] == '.load' and ins[2][1] in ('tf', 'gf'):
        need(holds(c), 'a read of a sender\'s slot without proc_lock', c)
    if pc in (92, 100):
        sig = l.get('sig', 0)
        cellp = ('gp', sig) if pc == 92 else ('tp', l.get('to', 0) * 65 + sig)
        need(1 <= sig <= NSIG, 'a sender\'s slot that is no signal\'s', c)
        need(g.get(cellp, 0) == 0, 'a sender\'s slot written while the signal is pending', c)
        ev_count['slot_g' if pc == 92 else 'slot_t'] += 1
    if ins[0] == '.store' and ins[1][1] in ('gp', 'tp') and pc not in (51, 54, 105, 106):
        r = ref(c, ins[1])
        if g.get(r, 0) == 0:
            slot = ('gf' if r[0] == 'gp' else 'tf', r[1])
            cnt['from'][r] = g.get(slot, 0)
    if pc in (51, 54):
        sg = l.get('sg', 0); kind = 'tp' if pc == 51 else 'gp'
        slot = ('tf', c['id'] * 65 + sg) if pc == 51 else ('gf', sg)
        need(l.get('fr', 0) == g.get(slot, 0), 'the sender taken is not the slot\'s', c)
        cellt = ('tp', c['id'] * 65 + sg) if pc == 51 else ('gp', sg)
        need(cellt not in cnt['from'] or cnt['from'][cellt] == l.get('fr', 0),
             'the sender taken is not the one the raising send wrote', c)
        need(1 <= sg <= NSIG, 'a signal taken that is none', c)
        need((pc == 51) == (l.get('own', 0) != 0), 'the wrong set cleared', c)
        need(deliverable(g, kind, c, sg), 'a signal taken that is not pending or is blocked', c)
        need(not any(deliverable(g, kind, c, s) for s in range(1, sg)), 'a lower signal passed over', c)
        if pc == 54:
            need(not any(deliverable(g, 'tp', c, s) for s in range(1, NSIG + 1)),
                 'the group\'s signal taken before the thread\'s own', c)
        ev_count['own' if pc == 51 else 'group'] += 1
    if pc == 47 and l.get('sg', 0) == 0:
        need(not any(deliverable(g, k, c, s) for k in ('tp', 'gp') for s in range(1, NSIG + 1)),
             'none taken while one is deliverable', c)
        ev_count['none'] += 1
    if pc in (58, 61, 67):
        sg, h = l.get('sg', 0), l.get('h', 0)
        if pc == 58:
            need(sg not in (9, 19), 'SIGKILL or SIGSTOP dropped', c)
            need(h == 1 or (h == 0 and sg in IGNORED_BY_DEFAULT), 'a signal dropped that is not ignored', c)
            ev_count['drop'] += 1
        if pc == 61:
            need(h == 0 and sg not in IGNORED_BY_DEFAULT, 'a default that is not the default', c)
            ev_count['default'] += 1
        if pc == 67:
            need(sg not in (9, 19), 'a handler for SIGKILL or SIGSTOP', c)
            need(h not in (0, 1), 'a handler that is none', c)
            ev_count['handler'] += 1
    if pc == 70:
        sg = l.get('sg', 0)
        need(l.get('ini', 0) != 0, 'a drop for the first process in another group', c)
        need(l.get('h', 0) == 0, 'the first process dropped a signal it handles or ignores', c)
        need(sg not in (9, 19), 'the first process dropped SIGKILL or SIGSTOP at the take', c)
        ev_count['init_drop'] += 1
    if pc == 72 and l.get('ini', 0) != 0:
        need(l.get('act', 0) != 2 or l.get('sg', 0) in (9, 19), 'the first process given a default', c)
        ev_count['init_spared'] += 1
    if pc == 82:
        sig = l.get('sig', 0)
        need(1 <= sig <= NSIG and sig not in (9, 19), 'an action stored for a signal that takes none', c)
        ev_count['action'] += 1
    if pc == 65: ev_count['reset'] += 1
    if pc in (115, 117):
        sig, h = l.get('sig', 0), l.get('h', 0)
        need(1 <= sig <= NSIG and sig not in (9, 19), 'a fault handled for a signal that takes none', c)
        need(h not in (0, 1), 'a fault handled with no handler', c)
        need(g.get(('mk', c['id'] * 65 + sig), 0) == 0, 'a fault handled while the signal is blocked', c)
        ev_count['fault_reset' if pc == 115 else 'fault'] += 1
    if pc == 119 and l.get('op', 0) == 6 and l.get('hdl', 0) == 0:
        ev_count['fault_unhandled'] += 1

def after(g, cpus, k, cnt):
    hs = [c for c in cpus if holds(c)]
    need(len(hs) <= 1, 'two holders of proc_lock', cpus[k])
    if hs: need(g.get(('owner', 1), 0) == hs[0]['id'] + 1, 'the owner word does not name the holder', hs[0])
    need(g.get(('hd', 9), 0) == 0 and g.get(('hd', 19), 0) == 0, 'SIGKILL or SIGSTOP has a handler', cpus[k])
    for c in cpus:
        need(g.get(('mk', c['id'] * 65 + 9), 0) == 0 and g.get(('mk', c['id'] * 65 + 19), 0) == 0,
             'SIGKILL or SIGSTOP is blocked', c)
    for r in set(cnt['raise']) | set(cnt['take']) | set(cnt['cancel']):
        need(cnt['raise'].get(r, 0) == cnt['take'].get(r, 0) + cnt['cancel'].get(r, 0) + (1 if g.get(r, 0) else 0),
             'cell %r: raises are not takes, cancels and the pending one' % (r,), cpus[k])

def run(seed, n, steps):
    rng = random.Random(seed)
    g = {}
    for s in range(1, NSIG + 1):
        g[('gf', s)] = rng.randrange(1 << 20)
        for t in range(n): g[('tf', t * 65 + s)] = rng.randrange(1 << 20)
    cpus = [{'id': i, 'pc': 0, 'l': {}} for i in range(n)]
    cnt = {'raise': {}, 'take': {}, 'cancel': {}, 'from': {}}
    evs = dict(own=0, group=0, none=0, drop=0, default=0, handler=0, action=0, reset=0,
               slot_g=0, slot_t=0, fault=0, fault_reset=0, fault_unhandled=0,
               init_drop=0, init_spared=0)
    stalled, until = -1, 0
    for i in range(steps):
        if i >= until:
            stalled = rng.randrange(n) if rng.random() < 0.5 else -1
            until = i + rng.randrange(50, 600)
        k = rng.randrange(n)
        if k == stalled:
            continue
        c = cpus[k]
        ins = PROG[c['pc']]
        v = 0
        if ins[0] == '.choose':
            x = ins[1]
            if x == 'op': v = rng.choice((0, 0, 1, 1, 1, 1, 2, 3, 3, 4, 4, 5, 6, 6))
            elif x == 'sig': v = rng.choice((0, 65, 9, 19, 17, 18)) if rng.random() < 0.2 else rng.randrange(1, 12)
            elif x == 'to': v = rng.randrange(n)
            elif x == 'hv': v = rng.choice((0, 1, 4096, 8192))
            elif x == 'fv': v = rng.randrange(1 << 20)
            else: v = rng.randrange(ev(c, ins[2]))
        before(g, cpus, c, cnt, evs)
        step(g, c, v)
        after(g, cpus, k, cnt)
    return evs, sum(cnt['take'].values()), sum(cnt['cancel'].values())

def main():
    nums = [int(a) for a in sys.argv[1:] if a.isdigit()]
    runs = nums[0] if nums else 20
    steps = nums[1] if len(nums) > 1 else 200000
    tot = {}; takes = cancels = 0
    for seed in range(runs):
        try:
            evs, t, x = run(seed, 2 + seed % 3, steps)
        except Bad as e:
            if MODE != 'plain':
                print('%s, seed %d: %s' % (MODE, seed, e)); print('ok'); return
            print('FAIL seed %d: %s' % (seed, e)); sys.exit(1)
        for a in evs: tot[a] = tot.get(a, 0) + evs[a]
        takes += t; cancels += x
    if MODE != 'plain':
        print('FAIL: no run broke the invariant'); sys.exit(1)
    print('%d runs: %s, %d takes, %d cancels' % (runs, tot, takes, cancels))
    if min(tot.values()) == 0 or cancels == 0:
        print('FAIL: an event the theorems are about never happened'); sys.exit(1)
    print('ok')

main()
