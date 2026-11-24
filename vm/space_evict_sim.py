# Copyright 2026 Pebblebed Management Company, LLC.
# The address-space switch, the last put, the eviction and its handler
# on executions, at the grain of the instructions to be emitted
# (PLAN.md, v7c, step 1; the fault is v7b's, the protocol's model
# vm/space_evict.lean). Every CPU has two levels, as HACKING.md's
# recipe 12: its thread level, and its interrupt level, which runs the
# cross-call's stub only while the thread level is unmasked and to its
# end before the thread level moves again. The Lean program is
# vm/space_switch.lean (step 2), proved in vm/space_switch_thm.lean;
# this file is not its text. Where the two differ, the Lean has more
# schedules or fewer threads: it reads the mask a cell at a time
# where this reads it whole, its waiting initiator's poll is its
# stub running (here a routine of its own, `poll`), a space has one
# thread there and up to three here, and it has no `boot`.
#
# The words. space[c] is ccb.space and cr3[c] the root CPU c has
# loaded (0 none, 1 the kernel space, 2 and up user spaces); cpus[S]
# is S's mask, a bit a CPU; refs[S] its count; IF[c] the interrupt
# flag. owe[r][t] is the cross-call's whole state as xcall2.lean's
# theorems leave it to a caller: initiator r's request is owed a run
# by target t from its push to t's acknowledgement (run_owed), and r
# returns only with nothing owed (wait_covers). live[S] is 0 before
# the space is made, 1 while it exists, 2 once freed: an instruction
# that reads or writes a freed space's words is the write after the
# free.
#
# The instructions (PROG below, one tuple a step):
#   switch(T)   intr_off; old = space[c]; kernel_cpus |= bit;
#               cpus[T] |= bit; space[c] = T; cr3[c] = T;
#               if (old != 0 && old != T) cpus[old] &= ~bit; intr_on
#   leave(S)    cur = space[c]; if (cur == S) switch(KERNEL)
#               (XCALL_SPACE_LEAVE's handler)
#   evict(S)    members = cpus[S]; a push to each member but this CPU;
#               leave(S) here if this CPU is a member (thread level,
#               preemption off, interrupts on); then, while a target
#               owes, the masked poll of this CPU's own mailbox
#   put(S)      n = refs[S]--; if (n == 1) { evict(S); the destroy's
#               check that cpus[S] is 0 (the panic); the free }
#   enter       cur = space[c]; if (cur != t->space) switch(t->space):
#               uaccess_enter (interrupts on) and, entered masked,
#               the return to ring 3 (hal/user.c)
# and what a thread does around them, each one step of the harness:
# a thread of S comes to run on the CPU (`attach`: one of S's threads,
# which the count covers, is the CPU's current thread) or leaves it
# with the root still loaded (`detach`: the lazy root); `spawn` is a
# reference taken for a new thread; `exit` clears t->space (v7e) and
# puts. A thread is on one CPU from its attach to its detach, so a
# switch runs to its end on the CPU that began it.
#
# What is checked after every step:
#   panic    the destroy's check finds a bit in the mask (v7b's panic)
#   freed    an instruction touches a freed space's words (v7b's
#            second window), or a CPU records or loads a freed space
#   evicted  when the eviction returns no CPU is in S's mask, has S as
#            CR3 or ccb.space, or is in a switch to or from S
#            (space_evict.lean's `evicted`)
#   cpuok    at every point where a CPU can take an interrupt, its bit
#            is in a space's mask exactly when ccb.space is that space
#            and CR3 its root (space_evict.lean's `CpuOK` at `out`;
#            arch/x86_64/INVARIANTS.md, vm/space_switch.c)
#   phase    while an eviction of S is out, a CPU in S's mask is a
#            member that has not yet run the handler to its end
#            (`PhaseOK`)
#   count    refs[S] covers S's threads; a freed space has none
# `evicted`, `cpuok` and `phase` are the proof's clauses and are read
# only with the mask on; with it off the run goes on to what the C
# does, `panic` or `freed`.
#
# Modes (from the root: python3 -B vm/space_evict_sim.py [mode] [runs]):
#   all       everything below; what the gate of step 1 ran
#   bfs       every state of two CPUs and two user spaces within a
#             budget of harness steps, masked: no check fails
#   random    random schedules on 2, 3 and 4 CPUs, masked: none fails
#   mutant    the same search with the switch's mask off (v7b's
#             text before the mend; the tag judge/v7 has it as C):
#             `panic` and `freed` are both
#             reached, and each failing switch's caller is counted
#   late      the mask on, t->space not cleared at the exit (v7e's
#             hazard, the callers' proviso broken): a later copy
#             switches to the freed space
#   directed  v7b's and v7's schedules on the mask-off program, each
#             forced by hand and ending in its named failure; the same
#             schedules cannot be made with the mask on (the stub's
#             start is refused inside the switch)
import random, sys

NONE, KERNEL = 0, 1

# One instruction a tuple; a frame is [fn, pc, locals]. `a` is the
# frame's argument (T or S), the other locals by name.
PROG = {
    'switch': ['intr_off', 'load_old', 'or_kernel', 'or_T', 'store_space', 'write_cr3',
               'br_leave', 'and_old', 'intr_on', 'ret'],
    'leave':  ['load_cur', 'br_cur', 'call_switch_kernel', 'ret'],
    'stub':   ['take', 'call_leave', 'ack', 'iret'],
    'poll':   ['intr_off', 'take', 'call_leave', 'ack', 'intr_on', 'ret'],
    'evict':  ['load_members', 'push', 'br_self', 'call_leave_self', 'br_wait', 'call_poll', 'ret'],
    'put':    ['fetch_sub', 'br_last', 'call_evict', 'returned', 'destroy_check', 'free', 'ret'],
    'enter':  ['load_cur', 'br_cur', 'call_switch_att', 'ret'],
    'boot':   ['call_switch_kernel', 'intr_on', 'ret'],
}
I_SWITCH = {name: i for i, name in enumerate(PROG['switch'])}


class Bad(Exception):
    pass


class St:
    def __init__(self, n, ns, fuel):
        self.n, self.ns = n, ns
        self.space = [NONE] * n
        self.cr3 = [NONE] * n
        self.IF = [0] * n
        self.att = [NONE] * n
        self.cpus = [0] * (ns + 2)
        self.kcpus = 0
        self.refs = [0] * (ns + 2)
        self.gift = [0] * (ns + 2)
        self.live = [0] * (ns + 2)
        self.live[KERNEL] = 1
        self.owe = [[0] * n for _ in range(n)]
        self.th = [[['boot', 0, {}]] for _ in range(n)]
        self.st = [[] for _ in range(n)]
        self.fuel = [fuel] * n
        # the first user space exists with one thread somewhere
        self.live[2], self.refs[2], self.gift[2] = 1, 1, 1

    def clone(self):
        t = St.__new__(St)
        t.n, t.ns = self.n, self.ns
        for f in ('space', 'cr3', 'IF', 'att', 'cpus', 'refs', 'gift', 'live', 'fuel'):
            setattr(t, f, list(getattr(self, f)))
        t.kcpus = self.kcpus
        t.owe = [list(r) for r in self.owe]
        t.th = [[[f[0], f[1], dict(f[2])] for f in s] for s in self.th]
        t.st = [[[f[0], f[1], dict(f[2])] for f in s] for s in self.st]
        return t

    def key(self):
        fr = lambda stk: tuple((f[0], f[1], tuple(sorted(f[2].items()))) for f in stk)
        return (tuple(self.space), tuple(self.cr3), tuple(self.IF), tuple(self.att), tuple(self.cpus),
                self.kcpus, tuple(self.refs), tuple(self.gift), tuple(self.live), tuple(self.fuel),
                tuple(tuple(r) for r in self.owe), tuple(fr(s) for s in self.th), tuple(fr(s) for s in self.st))


class Cfg:
    def __init__(self, masked=True, clear_att=True):
        self.masked, self.clear_att = masked, clear_att


def touch(s, S, what):
    if s.live[S] != 1:
        raise Bad(f'freed: {what} of space {S}, which is ' + ('freed' if s.live[S] == 2 else 'not made'))


def frames(s, c):
    return s.st[c] + s.th[c]


def touches(s, S, c):
    if s.cpus[S] >> c & 1 or s.cr3[c] == S or s.space[c] == S:
        return True
    for f in frames(s, c):
        # in a switch: from the read of ccb.space to the AND, which is
        # the last instruction that names the old space
        if f[0] == 'switch' and 2 <= f[1] <= I_SWITCH['and_old']:
            if f[2]['a'] == S or f[2]['old'] == S:
                return True
    return False


def exec1(s, cfg, c, stk):
    """One instruction of the top frame of `stk` (CPU c's thread level
    or its stub), in place."""
    f = stk[-1]
    fn, pc, L = f
    ins = PROG[fn][pc]
    bit = 1 << c
    nxt = pc + 1
    if fn == 'switch':
        T = L['a']
        if ins == 'intr_off':
            L['was'] = s.IF[c]
            if cfg.masked:
                s.IF[c] = 0
        elif ins == 'load_old':
            L['old'] = s.space[c]
        elif ins == 'or_kernel':
            s.kcpus |= bit
        elif ins == 'or_T':
            touch(s, T, "the join's OR into the mask")
            s.cpus[T] |= bit
        elif ins == 'store_space':
            s.space[c] = T
        elif ins == 'write_cr3':
            touch(s, T, "the load of the root")
            s.cr3[c] = T
        elif ins == 'br_leave':
            if not (L['old'] != NONE and L['old'] != T):
                nxt = I_SWITCH['intr_on']
        elif ins == 'and_old':
            touch(s, L['old'], "the leave's AND out of the mask")
            s.cpus[L['old']] &= ~bit
        elif ins == 'intr_on':
            if cfg.masked:
                s.IF[c] = L['was']
        elif ins == 'ret':
            stk.pop()
            return
    elif fn == 'leave':
        if ins == 'load_cur':
            L['cur'] = s.space[c]
        elif ins == 'br_cur':
            if L['cur'] != L['a']:
                nxt = 3
        elif ins == 'call_switch_kernel':
            f[1] = nxt
            stk.append(['switch', 0, {'a': KERNEL, 'by': 'leave'}])
            return
        elif ins == 'ret':
            stk.pop()
            return
    elif fn in ('stub', 'poll'):
        if ins == 'intr_off':
            L['was'] = s.IF[c]
            s.IF[c] = 0
        elif ins == 'take':
            rs = [r for r in range(s.n) if s.owe[r][c]]
            if not rs:
                nxt = PROG[fn].index('intr_on' if fn == 'poll' else 'iret')
            else:
                L['r'] = rs[0]
        elif ins == 'call_leave':
            f[1] = nxt
            stk.append(['leave', 0, {'a': s.owe[L['r']][c]}])
            return
        elif ins == 'ack':
            s.owe[L['r']][c] = 0
            nxt = PROG[fn].index('take')
        elif ins == 'intr_on':
            s.IF[c] = L['was']
        elif ins == 'iret':
            stk.pop()
            s.IF[c] = 1
            return
        elif ins == 'ret':
            stk.pop()
            return
    elif fn == 'evict':
        S = L['a']
        if ins == 'load_members':
            touch(s, S, "the eviction's read of the mask")
            L['members'] = s.cpus[S]
            L['t'] = 0
        elif ins == 'push':
            t = L['t']
            if t < s.n:
                if t != c and L['members'] >> t & 1:
                    s.owe[c][t] = S
                L['t'] = t + 1
                nxt = pc
        elif ins == 'br_self':
            if not L['members'] >> c & 1:
                nxt = PROG[fn].index('br_wait')
        elif ins == 'call_leave_self':
            f[1] = nxt
            stk.append(['leave', 0, {'a': S, 'by': 'self'}])
            return
        elif ins == 'br_wait':
            if not any(s.owe[c]):
                nxt = PROG[fn].index('ret')
        elif ins == 'call_poll':
            f[1] = PROG[fn].index('br_wait')
            stk.append(['poll', 0, {}])
            return
        elif ins == 'ret':
            stk.pop()
            return
    elif fn == 'put':
        S = L['a']
        if ins == 'fetch_sub':
            touch(s, S, "the put's count")
            L['n'] = s.refs[S]
            s.refs[S] -= 1
        elif ins == 'br_last':
            if L['n'] != 1:
                nxt = PROG[fn].index('ret')
        elif ins == 'call_evict':
            f[1] = nxt
            stk.append(['evict', 0, {'a': S}])
            return
        elif ins == 'returned':
            for d in range(s.n):
                if cfg.masked and touches(s, S, d):
                    raise Bad(f'evicted: the eviction of space {S} returned and cpu {d} still has to do with it '
                              f'(mask {s.cpus[S]:b}, cr3 {s.cr3[d]}, ccb.space {s.space[d]})')
        elif ins == 'destroy_check':
            if s.cpus[S] != 0:
                raise Bad(f'panic: space_destroy: a cpu has root {S} loaded (mask {s.cpus[S]:b})')
        elif ins == 'free':
            s.live[S] = 2
        elif ins == 'ret':
            stk.pop()
            return
    elif fn == 'enter':
        if ins == 'load_cur':
            L['cur'] = s.space[c]
        elif ins == 'br_cur':
            if L['cur'] == s.att[c]:
                nxt = 3
        elif ins == 'call_switch_att':
            f[1] = nxt
            stk.append(['switch', 0, {'a': s.att[c], 'by': 'enter'}])
            return
        elif ins == 'ret':
            if L.get('masked'):
                s.IF[c] = 1
            stk.pop()
            return
    elif fn == 'boot':
        if ins == 'call_switch_kernel':
            f[1] = nxt
            stk.append(['switch', 0, {'a': KERNEL, 'by': 'boot'}])
            return
        elif ins == 'intr_on':
            s.IF[c] = 1
        elif ins == 'ret':
            stk.pop()
            return
    f[1] = nxt


def harness_ops(s, c):
    """What a thread level with nothing running may begin."""
    ops = []
    if s.fuel[c] == 0:
        return ops
    a = s.att[c]
    if a == NONE:
        for S in range(2, s.ns + 2):
            if s.live[S] == 1 and s.gift[S] > 0:
                ops.append(('attach', S))
            if s.live[S] == 0 and all(s.live[X] for X in range(2, S)):
                ops.append(('create', S))
    else:
        ops += [('detach',), ('enter',), ('enterm',), ('exit',)]
        if s.refs[a] < 3:
            ops.append(('spawn',))
    return ops


def do_op(s, cfg, c, op):
    s.fuel[c] -= 1
    a = s.att[c]
    if op[0] == 'attach':
        s.gift[op[1]] -= 1
        s.att[c] = op[1]
    elif op[0] == 'create':
        S = op[1]
        s.live[S], s.refs[S], s.att[c] = 1, 1, S
    elif op[0] == 'detach':
        s.gift[a] += 1
        s.att[c] = NONE
    elif op[0] == 'spawn':
        touch(s, a, "a reference taken")
        s.refs[a] += 1
        s.gift[a] += 1
    elif op[0] == 'enter':
        s.th[c].append(['enter', 0, {}])
    elif op[0] == 'enterm':
        s.IF[c] = 0
        s.th[c].append(['enter', 0, {'masked': 1}])
    elif op[0] == 'exit':
        if cfg.clear_att:
            s.att[c] = NONE
        s.th[c].append(['put', 0, {'a': a, 'exit': 1}])


def moves(s, cfg):
    """Every (label, thunk) the discipline allows; the thunk steps a
    clone."""
    out = []
    for c in range(s.n):
        if s.st[c]:
            out.append(((c, 'stub'), None))
            continue
        if s.IF[c] and any(s.owe[r][c] for r in range(s.n)):
            out.append(((c, 'irq'), None))
        if s.th[c]:
            out.append(((c, 'thr'), None))
        else:
            for op in harness_ops(s, c):
                out.append(((c, 'op') + op, None))
    return out


def apply(s, cfg, mv):
    c, kind = mv[0], mv[1]
    if kind == 'stub':
        exec1(s, cfg, c, s.st[c])
    elif kind == 'irq':
        s.IF[c] = 0
        s.st[c].append(['stub', 0, {}])
    elif kind == 'thr':
        exec1(s, cfg, c, s.th[c])
        # a thread whose put kept t->space (the `late` mutant) and has
        # returned from it is detached now, so the harness goes on
    else:
        do_op(s, cfg, c, mv[2:])
    check(s, cfg)


def evictions(s):
    """(initiator, frame) of each eviction that has read its mask."""
    for r in range(s.n):
        for f in s.th[r]:
            if f[0] == 'evict' and f[1] > 0:
                yield r, f


def check(s, cfg):
    for c in range(s.n):
        for X in (s.space[c], s.cr3[c]):
            if X != NONE and s.live[X] != 1 and not s.th[c] and not s.st[c]:
                raise Bad(f'freed: cpu {c} has space {X}, which is freed, recorded or loaded')
    if cfg.masked:
        for c in range(s.n):
            if s.IF[c] and not s.st[c]:
                X = s.space[c]
                if s.cr3[c] != X:
                    raise Bad(f'cpuok: cpu {c} is interruptible with cr3 {s.cr3[c]} and ccb.space {X}')
                for S in range(1, s.ns + 2):
                    if (s.cpus[S] >> c & 1) != (1 if S == X else 0):
                        raise Bad(f'cpuok: cpu {c} is interruptible in mask {S} with ccb.space {X}')
        for r, f in evictions(s):
            S, L = f[2]['a'], f[2]
            for c in range(s.n):
                if not s.cpus[S] >> c & 1:
                    continue
                if not L['members'] >> c & 1:
                    raise Bad(f'phase: cpu {c} joined space {S} after its eviction read the mask')
                if c == r:
                    if f[1] >= PROG['evict'].index('br_wait') and f is s.th[r][-1]:
                        raise Bad(f'phase: the initiator {r} is past its own leave and in the mask of {S}')
                elif L['t'] > c and s.owe[r][c] != S:
                    raise Bad(f'phase: cpu {c} acknowledged the eviction of {S} and is in its mask')
    for S in range(2, s.ns + 2):
        held = s.gift[S] + sum(1 for c in range(s.n) if s.att[c] == S)
        if cfg.clear_att and s.live[S] == 1 and s.refs[S] < held:
            raise Bad(f'count: space {S} has {held} threads and {s.refs[S]} references')
        if cfg.clear_att and s.live[S] == 2 and held:
            raise Bad(f'count: space {S} is freed with {held} threads')


def bfs(n, ns, fuel, cfg, limit, want=None):
    """Every state within the budget. Returns (states, {kind: (count,
    trace)}), stopping at `limit` states."""
    s0 = St(n, ns, fuel)
    seen = {s0.key(): None}
    todo = [s0]
    found = {}
    by = {}
    while todo and len(seen) < limit:
        nxt = []
        for s in todo:
            for mv, _ in moves(s, cfg):
                t = s.clone()
                try:
                    apply(t, cfg, mv)
                except Bad as e:
                    kind = str(e).split(':')[0]
                    if kind not in found:
                        found[kind] = [0, trace(seen, s.key()) + [mv], str(e)]
                    found[kind][0] += 1
                    for f in [f for c in range(n) for f in frames(s, c)]:
                        if f[0] == 'switch' and 2 <= f[1] <= I_SWITCH['and_old']:
                            by[(kind, f[2].get('by'))] = by.get((kind, f[2].get('by')), 0) + 1
                            break
                    continue
                k = t.key()
                if k not in seen:
                    seen[k] = (s.key(), mv)
                    nxt.append(t)
        todo = nxt
    return len(seen), found, by, bool(todo)


def trace(seen, k):
    out = []
    while seen[k] is not None:
        k, mv = seen[k]
        out.append(mv)
    return out[::-1]


def rand(n, ns, fuel, cfg, runs, seed):
    rng = random.Random(seed)
    steps = evs = 0
    for run in range(runs):
        s = St(n, ns, fuel)
        tr = []
        while True:
            ms = moves(s, cfg)
            if not ms:
                break
            mv = rng.choice(ms)[0]
            # lean towards the windows: an interrupt as soon as it may
            for m, _ in ms:
                if m[1] == 'irq' and rng.random() < 0.5:
                    mv = m
            tr.append(mv)
            try:
                apply(s, cfg, mv)
            except Bad as e:
                return steps, evs, (run, str(e), tr)
            steps += 1
            if mv[1] == 'thr' and s.th[mv[0]] and s.th[mv[0]][-1][0] == 'put' and s.th[mv[0]][-1][1] == 4:
                evs += 1
    return steps, evs, None


def run_script(cfg, n, script):
    """A schedule by hand: each entry a move, or (move, k) for k of it,
    or ('until', cpu, fn, ins): that CPU's thread level stepped until
    its top frame is at that instruction, or ('stubdone', cpu): its
    stub to the iret. Returns the failure's text,
    or None; a move the discipline refuses is 'refused: ...'."""
    s = St(n, 2, 8)
    for e in script:
        if e[0] == 'stubdone':
            while s.st[e[1]]:
                try:
                    apply(s, cfg, (e[1], 'stub'))
                except Bad as x:
                    return str(x), s
            continue
        if e[0] == 'until':
            _, c, fn, ins = e
            for _ in range(200):
                f = s.th[c][-1] if s.th[c] else None
                if f and f[0] == fn and PROG[fn][f[1]] == ins:
                    break
                if ((c, 'thr'), None) not in moves(s, cfg):
                    return f'refused: cpu {c} cannot step to {fn}.{ins}', s
                try:
                    apply(s, cfg, (c, 'thr'))
                except Bad as x:
                    return str(x), s
            continue
        mv, k = (e, 1) if not isinstance(e[0], tuple) else e
        for _ in range(k):
            if (mv, None) not in moves(s, cfg):
                return f'refused: {mv}', s
            try:
                apply(s, cfg, mv)
            except Bad as x:
                return str(x), s
    return None, s


def drain(c):
    """CPU c's stub from its start to its iret."""
    return [(c, 'irq'), ('stubdone', c)]


def directed():
    """v7b's schedules (PLAN.md, v7b, "THE SCHEDULE"; v7's is its first,
    at the load). CPU 1 is B: a thread of space 2 ran on it and left
    (the lazy root), and a thread of space 3 copies there. CPU 0 is A:
    the last thread of space 2 exits. `at` is where B's switch stands
    when the handler runs."""
    def sched(at):
        boot = [('until', 0, 'boot', 'ret'), (0, 'thr'), ('until', 1, 'boot', 'ret'), (1, 'thr')]
        # B: a thread of space 2 runs, returns to ring 3 (the root is
        # loaded), and goes; a thread of a new space 3 comes
        lazy = [(1, 'op', 'attach', 2), (1, 'op', 'enterm'), ('until', 1, 'enter', 'ret'), (1, 'thr'),
                (1, 'op', 'detach'), (0, 'op', 'attach', 2),
                (1, 'op', 'create', 3)]
        # B: its copy's switch to space 3, up to `at`
        b1 = [(1, 'op', 'enter'), ('until', 1, 'switch', at)]
        # A: the exit: the put, the eviction's read and push; it waits
        a1 = [(0, 'op', 'exit'), ('until', 0, 'evict', 'br_wait')]
        # B: the stub, whole
        # A: the eviction returns, the destroy
        a2 = [('until', 0, 'put', 'ret')]
        # B: the rest of its switch
        b2 = [('until', 1, 'enter', 'ret')]
        return boot + lazy + b1 + a1 + drain(1) + a2 + b2

    cases = [
        ('after the root load, before the AND (v7b; v7, "at phase 3")', 'br_leave', 'panic'),
        ('after the store of ccb.space, before the root load (v7b)', 'write_cr3', 'panic'),
        ('after the OR, before the store (v7b, the second window)', 'store_space', 'freed'),
        ('after the read of ccb.space, before the OR', 'or_kernel', 'freed'),
    ]
    ok = True
    for name, at, want in cases:
        got, _ = run_script(Cfg(masked=False), 2, sched(at))
        hit = got is not None and got.startswith(want)
        on, _ = run_script(Cfg(masked=True), 2, sched(at))
        refused = on is not None and on.startswith('refused')
        print(f'directed: {name}\n    mask off: {got}\n    mask on:  {on}')
        ok = ok and hit and refused
    # the same four with the mask on and the stub left to start when
    # it may: nothing fails
    for name, at, want in cases:
        sc = sched(at)
        i = sc.index((1, 'irq'))
        sc = sc[:i] + [('until', 1, 'enter', 'ret'), (1, 'thr')] + drain(1) + sc[i + 2:-1]
        got, s = run_script(Cfg(masked=True), 2, sc)
        print(f'directed, mask on, the stub after the switch ({at}): {got or "no failure, space 2 freed"}')
        ok = ok and got is None and s.live[2] == 2
    return ok


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    ok = True
    if mode in ('all', 'directed'):
        ok = directed() and ok
    if mode in ('all', 'bfs'):
        for fuel in (4, 5):
            ns, found, by, cut = bfs(2, 2, fuel, Cfg(), 6_000_000)
            print(f'bfs: 2 cpus, 2 user spaces, {fuel} harness steps a cpu: {ns} states'
                  f'{" (cut)" if cut else ""}, failures {dict((k, v[0]) for k, v in found.items())}')
            for k, v in found.items():
                print(f'    {v[2]}\n    {v[1]}')
            ok = ok and not found
    if mode in ('all', 'mutant'):
        ns, found, by, cut = bfs(2, 2, 5, Cfg(masked=False), 6_000_000)
        print(f'mutant (mask off): 2 cpus, 5 harness steps a cpu: {ns} states{" (cut)" if cut else ""}, '
              f'failures {dict((k, v[0]) for k, v in found.items())}')
        print(f'    by the interrupted switch\'s caller: {by}')
        for k, v in found.items():
            print(f'    first {k}, {len(v[1])} moves: {v[2]}')
        ok = ok and 'panic' in found and 'freed' in found
    if mode in ('all', 'late'):
        ns, found, by, cut = bfs(2, 2, 4, Cfg(clear_att=False), 3_000_000)
        print(f'late (t->space kept at the exit): {ns} states{" (cut)" if cut else ""}, '
              f'failures {dict((k, v[0]) for k, v in found.items())}')
        for k, v in found.items():
            print(f'    first {k}, {len(v[1])} moves: {v[2]}')
        ok = ok and 'freed' in found
    if mode in ('all', 'random'):
        for n in (2, 3, 4):
            steps, evs, bad = rand(n, 2, 12, Cfg(), runs, 20261116 + n)
            print(f'random: {n} cpus, {runs} runs, {steps} steps, {evs} evictions returned: '
                  f'{"no check failed" if bad is None else bad[1]}')
            if bad:
                print(f'    run {bad[0]}: {bad[2]}')
            ok = ok and bad is None
        steps, evs, bad = rand(3, 2, 12, Cfg(masked=False), runs, 7)
        print(f'random, mask off: 3 cpus: {"NO FAILURE" if bad is None else "run " + str(bad[0]) + ": " + bad[1]}')
        ok = ok and bad is not None
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
