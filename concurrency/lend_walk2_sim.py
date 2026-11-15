# Copyright 2026 Pebblebed Management Company, LLC.
# Lending's walk with the release that wakes one, on executions
# (concurrency/lend_walk2.lean; the release is CONFIRMED by the owner,
# 2026-11-12, PLAN.md, "Lending"). The program is read from `prog_eq`
# there, run by model/Sem.lean's semantics on random schedules.
# Evidence, not proof. The walk is the one with the enrolment count
# (PLAN.md, B1's w12); `noepoch` is the walk without it, `prog0_eq`.
# The figures below are of the walk with the count, 2026-11-15.
# A thread popped by a release is in transit until it owns the lock
# or is enrolled on it again. Checked at every step:
#   - lock order: a CPU draws a ticket for a chain only while every
#     chain it holds has a lower index, and holds at most two;
#   - a walk makes at most NLOCKS hops;
#   - a walker's lend_inherit is refused at most once a hop (a
#     releaser's may be refused, and is counted);
#   - lend.lean's counts: back <= lent, and a turnstile that names an
#     inheritor is counted at its level;
#   - a wake finds its thread BLOCKED.
#   - lend_walk2_inv.lean's roles against the tickets actually held,
#     one holder a chain, and each of its clauses; and that a
#     turnstile lends only to a candidate of its lock (the cover's).
#   - the level clause (PLAN.md, B1's w3; failure `L:`): for a lock b
#     and a thread w with on[w] = b whose CPU is at 58 to 174
#     (enrolled, its level written at 57), if inh[b] is not 0 and no
#     CPU is in one of b's windows, then tepri[b] <= tpri[w]. The
#     windows, by pc, as the failures left them:
#       lending  a CPU holding b's chain at 58 with l = b, or at 59
#                to 109 with x = b (a blocker or walker that has not
#                finished lending at b: the scan 72 to 82, the lend
#                85 to 98, the refusal's return of a stale loan 103
#                to 109). Dropped (`drop=lending`): fails, seed 2000,
#                step 10707, pc 57: a sleeper's level, written
#                before its own walk lends it.
#       raised   a walker at 163 to 164 with l2 = b (it has raised a
#                sleeper of b at 162 and not yet lent at b). Dropped:
#                fails, seed 2000, step 16223, pc 162.
#     The grain's other starting windows were never needed and are
#     gone: a CPU at 110 to 133 or at 33 to 57, a walker at 162, a
#     releaser of b at 184 to 252, and a turnstile lending to a thread
#     neither b's owner nor in transit for b. `probe` lists, for every
#     state a window excused, the windows open: over 60 runs each
#     excused state has a `lending` or a `raised` window open, and the
#     others only ever came with one of those.
#     Counted, not a failure: `unlent_step`, a state with such
#     sleepers, no window open and a turnstile lending to nobody. Each
#     one has a CPU holding b's chain or a releaser of b between its
#     clear of the owner word and its chain lock (`probe` lists their
#     pcs; never neither), so none is quiet (`unlent_owner`,
#     `unlent_free`, both 0).
#   - lend_walk2_level.lean's per-CPU clauses (`LevOK`, failure
#     `LevOK.<clause>`), which are why the level clause holds: the
#     loop invariants of the three scans (the walk's turnstile_best 72
#     to 82 and its result to 127, the release's 221 to 231 and its
#     result to 248, the pop's 204 to 215: `p`, or `bq`, is at or
#     better than the level of every thread enrolled on the lock among
#     those scanned, and `wk` has `bq`), a free lock whose inheritor was
#     read as nobody (63 to 67, and 70 at the walk's own lock), and the
#     sleeper a walk raises still enrolled on the hop's lock (151 to
#     162). Checked in the plain run only: the variants below break the
#     program they are stated of.
#   - lend_walk2_hop.lean's clause and invariant (failures `H:`, `D:`;
#     the comment above check_hop): a thread a turnstile lends to,
#     itself asleep, is queued at least at what it is lent, but for a
#     walker that lent to it at that lock and is on its way to raise
#     it (`hop_wit`, lend_walk2_epoch.lean's `hopWit`: at 94 to 162,
#     and the count as it read it). `hoppc` states it with the window
#     by pc alone (a walker at 94 to 162 with x the lock), which is
#     wider and also holds. `hopquiet` states it with PLAN.md's
#     exception instead (a chain lock held on the lock) and fails: 150
#     n=4 stall=0.01, seed 2103, step 76913, a walker at 137 that has
#     let go of the lock's chain and not yet raised.
#   - E1's invariant (failures `X.<clause>`, `X1:`; the comment above
#     check_e1inv; lend_walk2_exact.lean's `Ex`, lend_walk2_warr.lean's
#     `Xa`): proved, 2026-11-15, of every thread no waive has taken a
#     loan from since it enrolled (`waived`; the comment above
#     waive_step), and checked here of those threads. E1 as first
#     stated, of every thread, is FALSE of the walk: `waive` and
#     `waive=owed` run a schedule, not random runs, on which a waive
#     (109) takes a loan from a thread already queued at its level (the
#     comment above waive_schedule). The random runs never reach it:
#     `e1_waived` counts the states with a queued thread that is
#     waived, and reads 0 in every batch below. On by default; `e1inv`
#     forces it on with `noepoch`, where it fails (800 n=4 stall=0.01
#     deep hold=1 noepoch e1inv).
#   - (3) of PLAN.md's B1 w5 with its invariant (failures `U:`,
#     `U.<clause>`; the comment above check_unlent;
#     lend_walk2_lends.lean's `Un`): proved, 2026-11-15, and checked
#     here as it is proved.
# its clear of the owner word and its chain lock, of each lock:
#   - its turnstile lends to nobody, to the owner, or to a thread in
#     transit for it;
#   - sleepers and no owner: some thread is in transit for it;
#   - sleepers and a turnstile that lends: at a level at least as
#     good as every sleeper's, and the effective priority of the
#     thread lent to, read from the counts, is at least that;
#   - an owner that is lent a level and is itself asleep is queued
#     at a level at least that.
# Counted, not failures: `window`, sleepers behind an owner while the
# turnstile lends to a thread in transit (until that thread blocks
# and walks); `unlent_owner` and `unlent_free`, sleepers and a
# turnstile that lends to nobody (never seen; `strict` makes them
# failures).
# From the repository root:
#   python3 concurrency/lend_walk2_sim.py [runs] [n=4] [stall=0.01]
#       [seed=N] [strict] [noreturn | noinherit | ownlevel] [noinv]
#       [nolevel] [drop=lending | drop=raised] [probe]
#       [hopquiet | hoppc]
#       [exact | exact=count] [drop=hopping | drop=raising |
#       drop=counting] [hold=P] [keep | noepoch] [e1inv]
#       [deep | deep=P] [win] [transit]
#   python3 concurrency/lend_walk2_sim.py waive | waive=owed
# `nolevel` turns the level clause off; `drop=` removes a window;
# `probe` prints the excused states' windows. `exact` and its windows
# are the comment above check_exact. `hold=P`: a walker that has let go
# of x's chain (136) and is about to draw its ticket for l2's (142, x
# not l) is stalled for 500 to 5000 steps with probability P, other
# CPUs going on. It can only happen at a walk's second hop or later.
# `deep=P` (PLAN.md, B1's w10; `deep` is P = 0.98) biases the
# simulator's own choices, not the program text, towards the chain
# a walk's second hop needs (n=4: one thread asleep on 1, 1's owner
# asleep on 2, 2's on 3). Each CPU has a role by its id: it starts at
# lock id mod NLOCKS + 1 and has base level (id + 1) mod NPRIO, so
# the last CPU, a second starter at lock 1, is the best. Values given:
#   choose p   (pc 1) the role's level, with probability P;
#   choose op  (pc 5) a thread holding nothing asks for a lock; one
#              holding one lock below NLOCKS nests with probability P;
#              otherwise it releases, and goes on releasing until it
#              holds nothing (unbiased: asks 3 times in 4);
#   choose l   (pc 7) a thread holding a lock asks for top + 1; one
#              holding nothing for its role's lock with probability P
#              (unbiased: any lock).
# The scheduler: a CPU spinning asleep (169 to 173, its state word
# BLOCKED) is not picked while another can be, and a thread holding
# NLOCKS alone is stalled 300 to 3000 steps at pc 5, so the chain
# behind it stands. It implies `win`.
# `win` counts the window 136 to 144 (a walker with x != l from its
# read of l2 at 133 to its re-read of on[o] at 150): `entered`, every
# passage; `next`, those that go on to l2's ticket (142); `held`, those
# stalled by `hold`; and, of every passage and of the held ones
# (`held_` ...), `reenrolled`, o's `on` word cleared and set again
# between the walker's 133 and 150 (o left the lock it slept on and
# enrolled again), and `rematched`, of those, the re-read at 150 equal
# to l2 (the walk goes on to raise o). `transit` (with `exact` or
# `exact=count`) adds E2t, E2 with a thread in transit for the lock
# counted as enrolled at its level (tpri); `exact` then stops at E1 or
# E2t, and E2 is counted. With these three, each class's first excess
# is reported with how long it lasted and the pc that ended it.
# The variants edit the program after load_prog (imitating
# lend_release_sim.py's --own and --waive); with 60 n=4 stall=0.01:
#   noreturn   pcs 36 to 43, the block path's lend_return, become
#              jumps to 44. Must fail, and does: first (seed 2000,
#              step 13327) at the cover's clause, a turnstile that
#              lends to a thread that is no candidate (the blocker
#              itself, left inheritor of the lock it now sleeps on).
#              The lock order message the change is about follows
#              from such a state: with `noinv` (lend_walk2_inv.lean's
#              checks off) seed 2006 fails at step 46241, pc 144,
#              "chain 2 wanted under [2]": the walk reads itself as
#              inheritor
#              and asks for the chain lock it holds.
#   noinherit  pc 62, `o = inh[x]`, loads from a word that is always 0
#              (a free lock's inheritor read as nobody). Must fail,
#              and does with `A:` (seed 2038, step 60388): lock 2
#              lends at 3 to sleepers whose best is 0, the case (2) of
#              lend_walk2.lean's header. That is with `nolevel`; with
#              the level clause it fails earlier, with `L:` (seed 2000,
#              step 16283, pc 67: lock 3 lends 2, a sleeper at 1).
#   keep       (not must-fail; PLAN.md, B1's w9) the walk keeps the
#              chain of the lock it stands at until it holds the next
#              one's (the comment above `if 'keep'`). A third chain is
#              then held, so the check of two is three, and the checks
#              stated by pc of the original roles (lend_walk2_inv's,
#              the level clause, LevOK, the hop's, the unlent clause's)
#              are off; the counts, the quiet checks and `exact` stay.
#   noepoch    (PLAN.md, B1's w10 to w12) the walk without the
#              enrolment count, `prog0_eq`: the walk goes on to raise
#              o whenever its re-read at 150 finds o on l2, though o
#              may have left and enrolled afresh. Every check but
#              E1's invariant runs and holds as it did; `exact`'s E1
#              has its excesses (800 n=4 stall=0.01 deep hold=1
#              exact=count transit noepoch: 7, each begun at pc 162,
#              the first at seed 2125, step 32162), and with `e1inv`
#              the invariant fails there. Of the walk with the count
#              every check is stated by pc read with an appended pc
#              at the pc of `prog0` it stands for (epoch_view).
#   ownlevel   pcs 72 to 82, the walk's turnstile_best, become jumps
#              to 83 (the walk lends its own level). With `nolevel`,
#              does NOT fail: `A:` is then a counter, `below`, of the
#              quiet states in which a turnstile lends below a sleeper;
#              it reads 0 (lend_inherit only ever lowers a loan, so the
#              blockers before have lent their levels already). The
#              level clause, checked at every step, does fail without
#              the scan: `L:` (seed 2003, step 2796, pc 122: the walk's
#              second lend, after returning a stale loan, puts lock 3
#              at 3 with a sleeper at 2). So turnstile_best is needed
#              for the clause, though not for the check at quiescence.
# The plain run passes with every check (150 n=4 stall=0.01,
# 2026-11-15: the level clause held in 10.9 million states, the hop
# clause in 1.6 million, E1's invariant in 26.8 million; the count
# differed at the comparison 13 times and ended the walk 5 times,
# `epoch_differs`, `epoch_ended`).
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lend_walk2.lean')
NPRIO, NLOCKS = 4, 3
BLOCKED, RUNNING, WAKING = 0, 1, 3

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)

def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        head = toks[i + 1]; i += 2; args = []
        while toks[i] != ')':
            a, i = parse_term(toks, i); args.append(a)
        return (head,) + tuple(args), i + 1
    if t.startswith('"'): return t[1:-1], i + 1
    if t.isdigit(): return int(t), i + 1
    return (t,), i + 1

def load_prog(name):
    text = open(SRC).read()
    text = text[text.index(f'theorem {name}_eq'):text.index(f'theorem {name}_storeFree')]
    prog = []
    for line in text.splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m: continue
        toks = tokenize(m.group(1)); head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((head,) + tuple(args))
    return prog

ARGS = sys.argv[1:]
RUNS = int(ARGS[0]) if ARGS and ARGS[0].isdigit() else 16
OPTS = set(a for a in ARGS if not a.isdigit())
# The walk is `prog`, the listing with the count (`prog_eq`). `noepoch`
# is the walk without it, `prog0` (`prog0_eq`), which `keep` edits.
EPOCH = not (OPTS & {'noepoch', 'keep'})
PROG = load_prog('prog' if EPOCH else 'prog0'); N = len(PROG)

# The must-fail variants: each edits the program after load_prog, so
# that a check above is seen to bite on the line it is about.
def jumps(lo, hi, to):
    for pc in range(lo, hi + 1): PROG[pc] = ('.jmp', to)
if 'noreturn' in OPTS:                  # the block path's lend_return
    assert PROG[36] == ('.load', 'i', ('Ref.at', 'inh', ('.var', 'ts')))
    jumps(36, 43, 44)
if 'noinherit' in OPTS:                 # a free lock's inheritor, read as nobody
    assert PROG[62] == ('.load', 'o', ('Ref.at', 'inh', ('.var', 'x')))
    PROG[62] = ('.load', 'o', ('Ref.at', 'unset', ('.var', 'x')))
if 'ownlevel' in OPTS:                  # the walk's turnstile_best
    assert PROG[72] == ('.assign', 'w', ('.lit', 1)) and PROG[83] == ('.assign', 'ts', ('.var', 'x'))
    jumps(72, 82, 83)
# keep: the walk keeps the chain of the lock it stands at until it
# holds the next one's. 135 to 137 (the drop at 136) become jumps to
# 139; the drop moves after the ticket for l2 is served (150 jumps
# to an appended block that drops x's chain when x is not l, then
# does 150's load) and before the walk ends with no next lock (140
# jumps to a second appended block). The program grows by nine
# instructions at its end, 259 to 267; no pc of the original moves.
if 'keep' in OPTS:
    assert PROG[136] == ('.fetchAdd', '_', ('Ref.at', 'lk_owner', ('.var', 'ch')), ('.lit', 1))
    PROG_150 = ('.load', 'm', ('Ref.at', 'on', ('.var', 'o')))
    assert PROG[140] == ('.jmp', 165) and PROG[150] == PROG_150
    assert len(PROG) == 259
    jumps(135, 137, 139)
    def drop_x(then):                   # if x != l: release x's chain
        return [('.br', ('.ne', ('.var', 'x'), ('.var', 'l')), len(PROG) + 3),
                ('.fetchAdd', '_', ('Ref.at', 'lk_owner', ('.var', 'x')), ('.lit', 1)),
                ('.prim', 'preempt_enable')] + then
    PROG[150] = ('.jmp', len(PROG))
    PROG += drop_x([PROG_150, ('.jmp', 151)])
    PROG[140] = ('.jmp', len(PROG))
    PROG += drop_x([('.jmp', 165)])
    assert len(PROG) == 268
    N = len(PROG)
# The count (PLAN.md, B1's w11, `epoch` there; the walk since w12): a
# word ep[t] counts t's enrolments, one more right after its
# on[t] = l at 33, under l's chain. The walker reads ep[o] into e0
# just before its read of on[o] at 133, again into e1 after its
# re-read at 150, and goes on to raise o only if e1 = e0 and m = l2;
# otherwise it lets l2's chain go and ends its walk at 152, as it does
# when m != l2. Nine instructions at 259 to 267, each standing for a
# pc of the listing without the count (EPOCH_AT; lend_walk2_view.lean's
# `at`), no pc of which moved:
#   34 (ts := l) jumps to 259: ep[self] += 1; ts := l; jmp 35.
#   103's target and 132's jump, 133, are 262: e0 := ep[o]; jmp 133.
#   151 (m = l2 goes on to 156) jumps to 264: e1 := ep[o];
#     if e1 != e0 to 152; then 151's own branch; jmp 152.
# No third chain lock: the walk holds what it held.
EPOCH_AT = {}
if EPOCH:
    assert len(PROG) == 268
    EP = lambda v: ('Ref.at', 'ep', ('.var', v))
    assert PROG[33] == ('.xchg', '_', ('Ref.at', 'on', ('.var', 'self')), ('.var', 'l'))
    assert PROG[34] == ('.jmp', 259) and PROG[132] == ('.jmp', 262) and PROG[151] == ('.jmp', 264)
    assert PROG[103] == ('.br', ('.eq', ('.var', 'ok'), ('.lit', 0)), 262)
    assert PROG[133] == ('.load', 'l2', ('Ref.at', 'on', ('.var', 'o'))) and PROG[152][0] == '.fetchAdd'
    assert PROG[259:] == [('.fetchAdd', 'en', EP('self'), ('.lit', 1)),
                          ('.assign', 'ts', ('.var', 'l')),
                          ('.jmp', 35),
                          ('.load', 'e0', EP('o')),
                          ('.jmp', 133),
                          ('.load', 'e1', EP('o')),
                          ('.br', ('.eq', ('.var', 'e1'), ('.var', 'e0')), 152),
                          ('.br', ('.ne', ('.var', 'm'), ('.var', 'l2')), 156),
                          ('.jmp', 152)]
    # The pc of the listing without the count each one stands for, by
    # the state it leaves: 259 and 260 have on[self] written and ts
    # not (34), 261 has ts written (35); 262 to 263 have not read
    # on[o] (133); 264 to 266 have read m and hold l2's chain (151);
    # 267 has found m not l2 and is on its way out (152).
    EPOCH_AT = {259: 34, 260: 34, 261: 35, 262: 133, 263: 133, 264: 151, 265: 151, 266: 151, 267: 152}
SEED0 = 2000
STALL = 0.003
HOLD = 0
DEEP = 0.98 if 'deep' in OPTS else 0
NFIX = 0
DROP = set()
PROBE = {}
for o in OPTS:
    if o.startswith('seed='): SEED0 = int(o[5:])
    if o.startswith('stall='): STALL = float(o[6:])
    if o.startswith('hold='): HOLD = float(o[5:])
    if o.startswith('deep='): DEEP = float(o[5:])
    if o.startswith('n='): NFIX = int(o[2:])
    if o.startswith('drop='): DROP.add(o[5:])

class Bad(Exception): pass

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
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
    raise ValueError(k)

def ref(c, r): return (r[1], ev(c, r[2]))

def exec1(s, k, v, stats):
    g, c = s['g'], s['cpu'][k]
    ins = PROG[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    me = c['id'] + 1
    if h == '.assign':
        if ins[1] == 'ok' and ev(c, ins[2]) == 0:
            if c['rel']: stats['rel_refused'] += 1
            else:
                c['refused'] += 1; stats['refused'] += 1
                if c['refused'] > 1: raise Bad('lend_inherit refused after a waive')
        if ins[1] == 'x':
            if ins[2] == ('.var', 'l'): c['hops'] = 0
            else: stats['hops'] += 1
        if ins[1] == 'top' and ins[2] == ('.var', 'nb'): c['rel'] = 0
        l[ins[1]] = ev(c, ins[2])
    elif h == '.load':
        if ins[1] == 'o' and ins[2][1] == 'owner':
            c['hops'] += 1; c['refused'] = 0
            if c['hops'] > NLOCKS: raise Bad('a walk of more than NLOCKS hops')
        l[ins[1]] = g.get(ref(c, ins[2]), 0)
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'lk_next':
            if any(b >= r[1] for b in c['held']): raise Bad(f'chain {r[1]} wanted under {c["held"]}')
            c['held'].append(r[1]); c['clearing'] = 0
            if len(c['held']) > (3 if 'keep' in OPTS else 2): raise Bad('three chain locks')
        if r[0] == 'lk_owner': c['held'].remove(r[1])
    elif h == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if r[0] == 'state' and old != BLOCKED: raise Bad(f'wake of a thread in state {old}')
        if old == ev(c, ins[3]):
            g[r] = ev(c, ins[4])
            if r[0] == 'owner': s['transit'].pop(me, None)
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'owner': c['clearing'] = r[1]; c['rel'] = 1
        if r[0] == 'tpri' and ins[2][2] == ('.var', 'o'): stats['raised'] += 1
        if r[0] == 'on' and ins[2][2] == ('.var', 'wk'):
            s['transit'][r[1]] = old; stats['pops'] += 1
        if r[0] == 'on' and ins[2][2] == ('.var', 'self') and g[r]: s['transit'].pop(me, None)
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def lent(g, t, p): return g.get(('lent', t * NPRIO + p), 0)
def back(g, t, p): return g.get(('back', t * NPRIO + p), 0)

def epri(g, t):
    b = g.get(('base', t), 0)
    for q in range(b):
        if back(g, t, q) != lent(g, t, q): return q
    return b

# lend_walk2_inv.lean's roles and clauses, by pc.
def L(c, x): return c['l'].get(x, 0)
def outer(c): return 25 <= c['pc'] <= 27 or 33 <= c['pc'] <= 167
def rel(c): return 192 <= c['pc'] <= 255
def hop_new(c): return 150 <= c['pc'] <= 152 or 156 <= c['pc'] <= 159 or c['pc'] in (162, 163)
def hop_old(c): return (c['pc'] == 164 or 59 <= c['pc'] <= 67 or 72 <= c['pc'] <= 136) and L(c, 'x') != L(c, 'l')
def holds(c):
    out = []
    if outer(c) or rel(c): out.append(L(c, 'l'))
    if hop_new(c): out.append(L(c, 'l2'))
    if hop_old(c): out.append(L(c, 'x'))
    return out
def waiting(c): return 20 <= c['pc'] <= 24 or 145 <= c['pc'] <= 149 or 187 <= c['pc'] <= 191
def blocking(c): return 34 <= c['pc'] <= 174
def pushing(c):
    return (c['pc'] in (12, 26) and L(c, 'old') == 0) or 13 <= c['pc'] <= 14 or 27 <= c['pc'] <= 30
def clearing(c): return 184 <= c['pc'] <= 191
def rel_win(c): return 184 <= c['pc'] <= 199
def tran_win(g, c):
    pc = c['pc']
    return (168 <= pc <= 174 and g.get(('on', c['id'] + 1), 0) == 0) or 175 <= pc <= 176 or 10 <= pc <= 12 \
        or 17 <= pc <= 26 or 33 <= pc <= 41
def cand(s, t, b):
    g = s['g']
    if g.get(('owner', b), 0) == t: return True
    if not 1 <= t <= len(s['cpu']): return False
    k = s['cpu'][t - 1]
    return L(k, 'l') == b and (rel_win(k) or tran_win(g, k))
def pinning(c): return 61 <= c['pc'] <= 64 or 72 <= c['pc'] <= 133

def check_inv(s, n):
    g = s['g']; cpus = s['cpu']
    seen = {}
    for c in cpus:
        pc = c['pc']
        hs = holds(c)
        if sorted(hs) != sorted(c['held'][:len(hs)]) and sorted(hs) != sorted(x for x in c['held'] if not waiting(c) or x != L(c, 'ch')):
            raise Bad(f'roles {hs} against tickets {c["held"]} at pc {pc}')
        for b in hs:
            if b in seen: raise Bad(f'chain {b} held twice')
            seen[b] = c['id']
            if waiting(c) and not b < L(c, 'ch'): raise Bad('LockOrder')
        if len(hs) == 2 and not (min(hs) == L(c, 'l') and outer(c)): raise Bad('TwoChains')
        me = c['id'] + 1
        if pc in (16, 32, 39, 52, 71, 89, 107, 118, 141, 155, 197, 238): raise Bad('a dead pc')
        if 9 <= pc <= 178 and not 1 <= L(c, 'l') <= NLOCKS: raise Bad('lRange')
        if L(c, 'top') > NLOCKS: raise Bad('topB')
        if L(c, 'top') and (pc <= 183 or pc == 258) and g.get(('owner', L(c, 'top')), 0) != me: raise Bad('topOwned')
        if pc == 181 and not L(c, 'top'): raise Bad('topPos')
        if pushing(c) and g.get(('owner', L(c, 'l')), 0) != me: raise Bad('won')
        if pc in (14, 30) and g.get(('below', L(c, 'l')), 0) != L(c, 'top'): raise Bad('pushed')
        if 184 <= pc <= 257 and g.get(('owner', L(c, 'l')), 0) == me: raise Bad('gave')
        if 182 <= pc <= 257 and not (L(c, 'l') == L(c, 'top') and L(c, 'l')): raise Bad('relL')
        on_me = g.get(('on', me), 0); st_me = g.get(('state', me), 0)
        if on_me and not (blocking(c) and on_me == L(c, 'l')): raise Bad('asleepAbove')
        if 166 <= pc <= 173 and on_me and st_me != BLOCKED: raise Bad('sleepSt')
        if pc in (170, 173) and L(c, 'st') and not (on_me == 0 and st_me != BLOCKED): raise Bad('stOn')
        if 174 <= pc <= 176 and on_me: raise Bad('woke')
        if (18 <= pc <= 28 or 185 <= pc <= 256) and L(c, 'ch') != L(c, 'l'): raise Bad('chOuter')
        if 143 <= pc <= 163 and L(c, 'ch') != L(c, 'l2'): raise Bad('chHop')
        if (66 <= pc <= 67 or 135 <= pc <= 136) and L(c, 'x') == L(c, 'l'): raise Bad('xNe')
        if pc in (67, 136) and L(c, 'ch') != L(c, 'x'): raise Bad('chDrop')
        if pc == 167 and L(c, 'ch') != L(c, 'l'): raise Bad('chOwn')
        if (10 <= pc <= 14 or 17 <= pc <= 30 or 33 <= pc <= 176) and not L(c, 'top') < L(c, 'l'): raise Bad('lAbove')
        for y in range(1, NLOCKS + 1):
            if g.get(('owner', y), 0) == me and not (y <= L(c, 'top') or (pushing(c) and y == L(c, 'l'))):
                raise Bad(f'ownsBelow: {me} owns {y} at pc {pc}')
        mine = [y for y in range(1, NLOCKS + 1) if g.get(('owner', y), 0) == me]
        for y in mine:
            if y <= L(c, 'top'):
                bl = g.get(('below', y), 0)
                if not (bl < y and (bl == 0 or bl in mine) and all(z <= bl for z in mine if z < y)):
                    raise Bad(f'stackOK at {y}')
        if 183 <= pc <= 257:
            nb = L(c, 'nb')
            if not (nb < L(c, 'l') and (nb == 0 or nb in mine) and all(z <= nb for z in mine if z < L(c, 'l'))):
                raise Bad('nbOK')
        if 59 <= pc <= 164 and not (L(c, 'l') <= L(c, 'x') <= NLOCKS): raise Bad('xAbove')
        if 134 <= pc <= 163 and not (L(c, 'l2') == 0 or L(c, 'x') < L(c, 'l2') <= NLOCKS): raise Bad('l2Above')
        if 142 <= pc <= 163 and not L(c, 'l2'): raise Bad('l2Pos')
        if pc == 207 and L(c, 'm') == L(c, 'l') and g.get(('on', L(c, 'w')), 0) != L(c, 'l'): raise Bad('mRd')
        if 208 <= pc <= 211 and g.get(('on', L(c, 'w')), 0) != L(c, 'l'): raise Bad('mOn')
        if 203 <= pc <= 217 and L(c, 'wk') and g.get(('on', L(c, 'wk')), 0) != L(c, 'l'): raise Bad('wkOn')
        if pinning(c) and L(c, 'o') and not cand(s, L(c, 'o'), L(c, 'x')):
            raise Bad(f'ownerPinned: {L(c, "o")} is no candidate of {L(c, "x")} at pc {pc}')
        if 218 <= pc <= 253 and L(c, 'wk'):
            wk = L(c, 'wk'); k = cpus[wk - 1] if 1 <= wk <= n else None
            if not (k and 168 <= k['pc'] <= 173 and L(k, 'l') == L(c, 'l') and g.get(('on', wk), 0) == 0
                    and g.get(('state', wk), 0) == BLOCKED):
                raise Bad(f'Popped: {wk} at pc {k and k["pc"]}')
    for b in range(1, NLOCKS + 1):
        i = g.get(('inh', b), 0)
        if i and not cand(s, i, b): raise Bad(f'turnstile {b} lends to {i}, no candidate')

# The level clause (PLAN.md, B1's w3), at every step: a sleeper w of
# lock b (on[w] = b, w's CPU at 58 to 174, its level written) is lent
# at least its level, tepri[b] <= tpri[w], whenever b's turnstile lends
# and no CPU is in one of b's exception windows (the header's list).
def level_windows(s, b):
    out = []
    for c in s['cpu']:
        pc = c['pc']
        if b in holds(c) and ((pc == 58 and L(c, 'l') == b) or (59 <= pc <= 109 and L(c, 'x') == b)):
            out.append(('lending', pc))
        if 163 <= pc <= 164 and L(c, 'l2') == b: out.append(('raised', pc))
    return [w for w in out if w[0] not in DROP]

def check_level(s, n, stats):
    g = s['g']
    for b in range(1, NLOCKS + 1):
        W = [w for w in range(1, n + 1) if g.get(('on', w), 0) == b and 58 <= s['cpu'][w - 1]['pc'] <= 174]
        if not W: continue
        i = g.get(('inh', b), 0)
        ws = level_windows(s, b)
        if not i:
            if not ws:
                stats['unlent_step'] += 1
                if 'probe' in OPTS:
                    k = ('unlent',) + tuple(sorted(c['pc'] for c in s['cpu'] if b in holds(c) or (rel_win(c) and L(c, 'l') == b)))
                    PROBE[k] = PROBE.get(k, 0) + 1
            continue
        e = g.get(('tepri', b), 0)
        if ws:
            if 'probe' in OPTS and any(e > g.get(('tpri', w), 0) for w in W):
                PROBE[tuple(sorted(ws))] = PROBE.get(tuple(sorted(ws)), 0) + 1
            continue
        stats['level_checked'] += 1
        for w in W:
            if e > g.get(('tpri', w), 0):
                raise Bad(f'L: lock {b} lends {e} to {i}, below sleeper {w} at {g.get(("tpri", w), 0)}, '
                          f'pcs {[c["pc"] for c in s["cpu"]]}')

# lend_walk2_level.lean's per-CPU clauses (LevOK), by pc: the three
# scans' loop invariants, a free lock's inheritor read as nobody, and
# the sleeper a walk raises still asleep on the hop's lock.
def scanned(g, b, p, lim):
    return all(p <= g.get(('tpri', w), 0) for w in range(1, lim) if g.get(('on', w), 0) == b)

def check_levok(s, n):
    g = s['g']
    on = lambda w: g.get(('on', w), 0)
    tp = lambda w: g.get(('tpri', w), 0)
    for c in s['cpu']:
        pc = c['pc']; x = L(c, 'x'); l = L(c, 'l'); p = L(c, 'p'); w = L(c, 'w'); m = L(c, 'm'); q = L(c, 'q')
        def need(name, ok):
            if not ok: raise Bad(f'LevOK.{name} at pc {pc}')
        if 73 <= pc <= 78 or pc == 82: need('scanW', scanned(g, x, p, w))
        if 79 <= pc <= 81: need('scanW1', scanned(g, x, p, w + 1))
        if 83 <= pc <= 127: need('scanned', scanned(g, x, p, 5))
        if pc == 75 and on(w) == x: need('mW', m == x)
        if 77 <= pc <= 78 and on(w) == x: need('qW', q <= tp(w))
        if (63 <= pc <= 64 and L(c, 'o') == 0) or 65 <= pc <= 67 or (pc == 70 and x == l):
            need('inhNone', g.get(('inh', x), 0) == 0)
        if (pc == 151 and m == L(c, 'l2')) or 156 <= pc <= 158 or pc == 162:
            need('oOn', on(L(c, 'o')) == L(c, 'l2'))
        if 222 <= pc <= 227 or pc == 231: need('scanR', scanned(g, l, p, w))
        if 228 <= pc <= 230: need('scanR1', scanned(g, l, p, w + 1))
        if 232 <= pc <= 248: need('scannedR', scanned(g, l, p, 5))
        if pc == 224 and on(w) == l: need('mR', m == l)
        if 226 <= pc <= 227 and on(w) == l: need('qR', q <= tp(w))
        if pc == 227: need('qLtR', q < p)
        bq = L(c, 'bq'); wk = L(c, 'wk')
        if 205 <= pc <= 210 or pc == 215: need('popW', scanned(g, l, bq, w))
        if 211 <= pc <= 214: need('popW1', scanned(g, l, bq, w + 1))
        if 216 <= pc <= 217: need('popped', scanned(g, l, bq, 5))
        if (205 <= pc <= 210 or 212 <= pc <= 217) and wk: need('wkBq', tp(wk) == bq)
        if 68 <= pc <= 69: need('xNe2', x != l)
        if pc == 164: need('xL2', x == L(c, 'l2'))
        if 203 <= pc <= 204: need('wk0', wk == 0)
        if pc == 210: need('qLtP', q < bq)
        if pc == 211: need('bqQ', bq == q)
        if pc == 207 and on(w) == l: need('mP', m == l)
        if 209 <= pc <= 211: need('qP', q == tp(w))

# The hop clause (PLAN.md, B1's w5, (2)), at every step: a thread o
# that a turnstile b lends to and that is itself enrolled on a lock is
# queued there at least at what b lends it, tpri[o] <= tepri[b]; or it
# is still reading its own level and has not passed b's (`direct`); or a
# walker that lent to o at b at that level is on its way to raise o
# (`hopwit`). `H:` is the clause a reader wants, with the window
# `hopping` (a walker at 94 to 162 with x = b); `D:` is the invariant.
def hop_direct(s, o, b):
    g = s['g']; c = s['cpu'][o - 1]; pc = c['pc']; e = g.get(('tepri', b), 0); q = L(c, 'q')
    if pc in (46, 47, 50, 54): return q <= e
    if pc == 48: return q <= e and (e != q or L(c, 'bk') < lent(g, o, q))
    if pc == 49: return q <= e and (e != q or L(c, 'bk') != L(c, 'ln'))
    if pc in (51, 56): return L(c, 'r') <= e
    if pc == 53: return q < e
    if pc == 55: return L(c, 'b') <= e
    if pc == 57: return L(c, 'p') <= e
    if 58 <= pc <= 174: return g.get(('tpri', o), 0) <= e
    return True

def hop_wit(s, c, b, o):
    g = s['g']; pc = c['pc']; rp = c.get('rpc', pc)
    if not (L(c, 'x') == b and L(c, 'o') == o and L(c, 'p') <= g.get(('tepri', b), 0)): return False
    if EPOCH_AT and (rp == 263 or 133 <= rp <= 151 or 264 <= rp <= 266 or 156 <= rp <= 158 or rp == 162) \
            and L(c, 'e0') != g.get(('ep', o), 0): return False      # Fresh
    on_o = g.get(('on', o), 0)
    if 94 <= pc <= 133: return True
    if (134 <= pc <= 139 or 142 <= pc <= 150 or 156 <= pc <= 158 or pc == 162) and L(c, 'l2') == on_o: return True
    return pc == 151 and L(c, 'l2') == on_o and L(c, 'm') == L(c, 'l2')

def check_hop(s, n, stats):
    g = s['g']
    for b in range(1, NLOCKS + 1):
        o = g.get(('inh', b), 0)
        if not o or not g.get(('on', o), 0): continue
        if not (hop_direct(s, o, b) or any(hop_wit(s, c, b, o) for c in s['cpu'])):
            raise Bad(f'D: lock {b} lends {g.get(("tepri", b), 0)} to {o} at pc {s["cpu"][o - 1]["pc"]}, '
                      f'pcs {[c["pc"] for c in s["cpu"]]}')
        if not 58 <= s['cpu'][o - 1]['pc'] <= 174: continue
        if 'hopquiet' in OPTS: open_ = any(b in holds(c) for c in s['cpu'])
        elif 'hoppc' in OPTS: open_ = any(94 <= c['pc'] <= 162 and L(c, 'x') == b for c in s['cpu'])
        else: open_ = any(hop_wit(s, c, b, o) for c in s['cpu'])
        if open_: continue
        stats['hop_checked'] += 1
        if g.get(('tpri', o), 0) > g.get(('tepri', b), 0):
            raise Bad(f'H: lock {b} lends {g.get(("tepri", b), 0)} to {o}, queued on {g.get(("on", o), 0)} at '
                      f'{g.get(("tpri", o), 0)}, pcs {[c["pc"] for c in s["cpu"]]}')

# (3) of PLAN.md's B1 w5, with its invariant (lend_walk2_lends.lean's
# `Un`; failure `U:` or `U.<clause>`). A lock b with a thread enrolled
# on it has a turnstile that lends, or a releaser of b stands between
# its clear of the owner word and b's chain lock, or a CPU holding b's
# chain is in a window (`un_win`): a blocker of b not yet at its walk
# (33 to 58), a walk standing at b that has not lent (59 to 122), a
# releaser of b that has not lent to the thread it popped (192 to 235
# and 239 to 242: one whose lend is refused, 236, leaves the turnstile
# lending). The per-CPU clauses that close the windows:
#   busy   a blocker that lost the compare-and-swap under its chain
#          (26 with old not 0, 33 to 164): its lock has an owner, or a
#          releaser of it is clearing (that releaser cannot go on
#          while the blocker holds the chain);
#   clr    a walk that found neither owner nor inheritor (61 to 70 and,
#          at its own lock, to 167): a releaser of that lock is
#          clearing; `o62`: at 62 the owner was read as nobody;
#   hop1,  a walk that has raised a sleeper of the next lock (163,
#   hopc   164) and arrived there (59 to 62, not its own lock): the
#          turnstile lends or a releaser is clearing;
#   tpB    every level written is below NPRIO; `bq4`, `wPos`: the
#          pop's best level is NPRIO while it has found nobody; so
#   noEnr  a release whose pop found nobody (219 with wk 0) has no
#          thread enrolled on its lock;
#   wkPos  past the pop with a thread in hand, wk is a thread.
def check_unlent(s, n, stats):
    g = s['g']; cpus = s['cpu']
    def clearing_of(b): return any(184 <= c['pc'] <= 191 and L(c, 'l') == b for c in cpus)
    for w in range(1, n + 1):
        if g.get(('tpri', w), 0) >= NPRIO: raise Bad('U.tpB')
    for c in cpus:
        pc = c['pc']; x = L(c, 'x'); l = L(c, 'l'); o = L(c, 'o'); wk = L(c, 'wk')
        def need(name, ok):
            if not ok: raise Bad(f'U.{name} at pc {pc}')
        if (pc == 26 and L(c, 'old') != 0) or 33 <= pc <= 164:
            need('busy', g.get(('owner', l), 0) or clearing_of(l))
        if pc == 62: need('o62', o == 0)
        if (61 <= pc <= 62 and o == 0 and x == l) or (63 <= pc <= 64 and o == 0) or 65 <= pc <= 67 \
                or (pc == 70 and x == l) or (165 <= pc <= 167 and x == l and o == 0):
            need('clr', clearing_of(x))
        if 163 <= pc <= 164: need('hop1', g.get(('inh', L(c, 'l2')), 0) or clearing_of(L(c, 'l2')))
        if 59 <= pc <= 62 and x != l: need('hopc', g.get(('inh', x), 0) or clearing_of(x))
        if 217 <= pc <= 218 or 220 <= pc <= 253: need('wkPos', wk != 0)
        if (204 <= pc <= 210 or 212 <= pc <= 216) and wk == 0: need('bq4', L(c, 'bq') == NPRIO)
        if 205 <= pc <= 215: need('wPos', L(c, 'w') >= 1)
        if pc == 219 and wk == 0: need('noEnr', not any(g.get(('on', w), 0) == l for w in range(1, n + 1)))
    for b in range(1, NLOCKS + 1):
        if not any(g.get(('on', w), 0) == b for w in range(1, n + 1)): continue
        if g.get(('inh', b), 0) or clearing_of(b): continue
        if any(un_win(c, b) for c in cpus): continue
        raise Bad(f'U: lock {b} has threads enrolled and lends to nobody, pcs {[c["pc"] for c in cpus]}')
    for c in cpus:                      # a window is inside b's chain section
        for b in range(1, NLOCKS + 1):
            if un_win(c, b) and b not in holds(c): raise Bad(f'U.held at pc {c["pc"]}')

def un_win(c, b):                       # lend_walk2_lends.lean's `unWin`
    pc = c['pc']; x = L(c, 'x'); l = L(c, 'l')
    return (33 <= pc <= 58 and l == b) or (59 <= pc <= 122 and x == b and (x == l or pc <= 67 or 72 <= pc)) \
        or ((192 <= pc <= 235 or 239 <= pc <= 242) and l == b)

# exact (PLAN.md, B1's w9): no level better than something standing
# warrants. Off unless `exact` (fails at the first excess) or
# `exact=count` (counts each excess, how long it lasts, what ends it).
# A thread w is enrolled on lock b when on[w] = b and its CPU is at 58
# to 174, as in the level clause: on[w] is written at 33 and tpri[w]
# at 57, under b's chain, and nothing reads the pair in between.
#   E1  a thread enrolled on a lock is queued at its own base level or
#       at a level some turnstile lends it now: tpri[w] = base[w], or
#       tpri[w] = tepri[b] for a b with inh[b] = w.
#   E2  a turnstile that lends (inh[b] != 0) lends at the queued level
#       of some thread enrolled on its lock: tepri[b] = tpri[w] for a
#       w enrolled on b.
# The windows, by pc, as the runs left them (`drop=` removes one):
#   hopping  E1 of w: a walker at 99 to 162 with o = w, that lent to w
#            at x (98, or 93, or 127) and has not raised it under l2's
#            chain (162); w is then queued worse than it is lent, not
#            better (lend_walk2_hop.lean's hopWin). It spans 136 to
#            144, where the walker holds no chain. It excuses only
#            a level worse than every warrant. Dropped
#            (`drop=hopping`, 300 n=4 stall=0.01 exact=count): seed
#            2012, step 56027, a walker at 99 that has lowered its
#            loan to a thread still queued at the old level.
#   counting E1 of w: a lender with t = w that has counted a loan to w
#            (lent, 91, 97, 120, 126, 240, 246) and not yet shown it
#            in the turnstile (tepri, inh: 92 to 93, 98, 121 to 122,
#            127, 241 to 242, 247). A blocker w that reads its counts
#            meanwhile (45 to 55) is queued at the new level at 57
#            before the turnstile names it (`drop=counting`, 300 n=4
#            stall=0.01 exact=count: seed 2055, step 36065, a
#            walker at 93, its thread at 57 on another lock).
#   raising  E2 of b: a walker at 163 to 164 with l2 = b, or at 59 to
#            109 with x = b and x != l: it raised a sleeper of b at 162
#            and has not yet lent at b (98, 127) or given back a stale
#            loan (109).
# Every failure outside them is an excess. Its kind says which way the
# level is off (E1) or whom the turnstile lends to and whether a thread
# in transit for b is at that level (E2), the pc that began it, and
# whether a walker stood between 136 and 144 (x != l) as it began.
EXACT = 'exact' in OPTS or 'exact=count' in OPTS
E1INV = (EPOCH or 'e1inv' in OPTS) and 'noinv' not in OPTS and not (OPTS & {'noreturn', 'noinherit', 'ownlevel', 'keep'})
TRANSIT = EXACT and 'transit' in OPTS
WIN = bool(DEEP) or 'win' in OPTS
NEW = WIN or TRANSIT                    # w10's options: report more

def opc(c):                             # keep's and epoch's appended
    pc = c['pc']                        # pcs, as the pc each stands in for
    if EPOCH_AT: return EPOCH_AT.get(pc, pc)
    return pc if pc < 259 else 150 if pc <= 263 else 140

def queued(s, w):                       # enrolled, its level written
    return s['g'].get(('on', w), 0) and 58 <= opc(s['cpu'][w - 1]) <= 174

def lends_to(g, w): return [b for b in range(1, NLOCKS + 1) if g.get(('inh', b), 0) == w]

def exact_failing(s, n):
    g = s['g']
    out = {}
    for w in range(1, n + 1):
        if not queued(s, w): continue
        t = g.get(('tpri', w), 0)
        if t == g.get(('base', w), 0) or any(g.get(('tepri', b), 0) == t for b in lends_to(g, w)): continue
        out[('E1', w)] = t
    for b in range(1, NLOCKS + 1):
        if not g.get(('inh', b), 0): continue
        e = g.get(('tepri', b), 0)
        if any(g.get(('on', w), 0) == b and queued(s, w) and g.get(('tpri', w), 0) == e for w in range(1, n + 1)):
            continue
        out[('E2', b)] = e
        if TRANSIT and not any(s['transit'][w] == b and g.get(('tpri', w), 0) == e for w in s['transit']):
            out[('E2t', b)] = e
    return out

def exact_windows(s, key):
    cl, x = key; out = []
    for c in s['cpu']:
        pc = opc(c)
        if cl == 'E1' and 99 <= pc <= 162 and L(c, 'o') == x and not better(s, x): out.append(('hopping', pc))
        if cl == 'E1' and pc in (92, 93, 98, 121, 122, 127, 241, 242, 247) and L(c, 't') == x:
            out.append(('counting', pc))
        if cl in ('E2', 'E2t') and ((163 <= pc <= 164 and L(c, 'l2') == x) or
                           (59 <= pc <= 109 and L(c, 'x') == x != L(c, 'l'))): out.append(('raising', pc))
    return [w for w in out if w[0] not in DROP]

def better(s, w):                       # queued better than every warrant
    g = s['g']
    return g.get(('tpri', w), 0) < min([g.get(('base', w), 0)] + [g.get(('tepri', b), 0) for b in lends_to(g, w)])

def in_hop(s): return any(137 <= c['pc'] <= 144 and L(c, 'x') != L(c, 'l') for c in s['cpu'])

def exact_desc(s, key, v):
    g = s['g']; cl, x = key; pcs = [c['pc'] for c in s['cpu']]
    if cl == 'E1':
        lends = [(b, g.get(('tepri', b), 0)) for b in lends_to(g, x)]
        return (f'E1: thread {x} on lock {g.get(("on", x), 0)} queued at {v}, base '
                f'{g.get(("base", x), 0)}, lent (lock, level) {lends}, pcs {pcs}')
    q = [(w, g.get(('tpri', w), 0)) for w in range(1, len(pcs) + 1) if g.get(('on', w), 0) == x]
    tr = [(w, g.get(('tpri', w), 0)) for w in s['transit'] if s['transit'][w] == x]
    return (f'{cl}: lock {x} lends {v} to {g.get(("inh", x), 0)}, enrolled (thread, level) {q}, '
            f'in transit {tr}, pcs {pcs}')

def exact_kind(s, key, pc0):
    g = s['g']; cl, x = key; cpus = s['cpu']
    tail = ', hop window open' if in_hop(s) else ''
    if cl in ('E2', 'E2t'):
        i = g.get(('inh', x), 0); c = cpus[i - 1]; e = g.get(('tepri', x), 0)
        if g.get(('owner', x), 0) == i: who = 'owner'
        elif s['transit'].get(i) == x: who = 'in transit'
        elif clearing(c) and L(c, 'l') == x: who = 'releaser clearing'
        else: who = f'other at {c["pc"]}'
        tr = any(s['transit'].get(w) == x and g.get(('tpri', w), 0) == e for w in range(1, len(cpus) + 1))
        return f'to {who}, ' + ('one in transit at that level' if tr else 'none in transit at it') + tail
    return ('better' if better(s, x) else 'worse') + ' than its best warrant' + tail

# A failure begins at the step a clause first fails and lasts until it
# holds again; the instruction whose step makes it hold ends it. It is
# an excess if at some step of it no window is open.
def check_exact(s, n, stats, st, k, pc, open_, seed):
    fail = exact_failing(s, n)
    if in_hop(s): stats['hop_steps'] += 1
    for key in list(open_):
        if key in fail: continue
        t0, pc0, kind = open_.pop(key)
        if kind: EXCESS.append((key[0], st - t0, pc, kind, pc0))
        if kind and FIRST_KEY.get(key[0]) == (seed, key, t0): FIRST_END[key[0]] = (st - t0, pc)
    for key, v in fail.items():
        if key not in open_: open_[key] = (st, pc, None)
        t0, pc0, kind = open_[key]
        if kind: continue
        ws = exact_windows(s, key)
        if ws:
            if 'probe' in OPTS:
                pk = (key[0],) + tuple(sorted(set(ws)))
                PROBE[pk] = PROBE.get(pk, 0) + 1
            continue
        open_[key] = (t0, pc0, exact_kind(s, key, pc0))
        stats['exact_' + key[0]] += 1
        msg = exact_desc(s, key, v)
        if key[0] not in FIRST:
            FIRST[key[0]] = f'seed {seed} n {n} step {st} cpu {k} pc {pc}: {msg}'
            FIRST_KEY[key[0]] = (seed, key, t0)
        if 'probe' in OPTS and 'none in transit' in open_[key][2]: print(f'seed {seed} step {st} pc {pc}: {msg}')
        if 'exact' in OPTS and key[0] != ('E2' if TRANSIT else ''): raise Bad(msg)
EXCESS, FIRST, FIRST_KEY, FIRST_END = [], {}, {}, {}

# E1's invariant (PLAN.md, B1's w12 and w13; lend_walk2_warr.lean's
# `Xa`, proved; checked here at every step, failure `X.<clause>`). Of
# a thread w that is not `waived`, the level it is queued at, or is
# about to queue at, is warranted: `warr(w, q)` is
#   q = base[w]; or a turnstile lends w the level q; or
#   counting  a lender with t = w and p = q stands between its count
#             and its turnstile's words (92, 93, 98, 121, 122, 241,
#             242, 247); or
#   hopping   a turnstile b lends w a level better than q, and a
#             walker that lent it is on its way to raise w and will
#             (`hop_wit`, lend_walk2_epoch.lean's `hopWit`, from 99
#             on: the count as the walker read it, once it has).
# By the pc of w's CPU, with on[w] set:
#   bk     48: bk is back[w][q] still, or hopping (a walker lowered a
#          loan of level q meanwhile and counted it back);
#   ln     49: if bk != ln, warr(w, q);
#   lvl    50: warr(w, q); 51 and 56: warr(w, r); 57: warr(w, p);
#   bs     45 to 55: b is base[w];
#   queued 58 to 174: warr(w, tpri[w]).
# E1 is `queued` read with the two windows: a warrant is the base, a
# turnstile's level, `counting`, or `hopping` with a turnstile that
# lends w better than it is queued. `X1:` checks that reading.
# Beside it, the clauses that make it inductive:
#   pLtE     a walker about to lower a loan (97 to 99) has p < e;
#   owed     a walker at 110 owes its count to a thread that is waived
#            if it is enrolled;
#   e0Le     a walker's reading of a count is not ahead of the count;
#   passed   a walker past the comparison (156 to 162) holds the
#            count of its thread;
#   stands   a walker past its read of the lock its thread sleeps on
#            (134 to 162, the thread still enrolled there), live for
#            it (the count as it read it, the thread past its own
#            count) and the thread not waived: the turnstile it lent
#            at still lends to that thread, at the walker's level or
#            better (`stands94`: and no walker stands at 94 there);
#   hopn     the hop's invariant with its witness at 94 or from 99 on
#            (lend_walk2_hopn.lean).
def e1_hopping(s, w, q):
    g = s['g']
    return any(g.get(('inh', b), 0) == w and g.get(('tepri', b), 0) < q and c['pc'] >= 99 and hop_wit(s, c, b, w)
               for b in range(1, NLOCKS + 1) for c in s['cpu'])

def e1_counting(s, w, q):
    return any(c['pc'] in (92, 93, 98, 121, 122, 241, 242, 247) and L(c, 't') == w and L(c, 'p') == q
               for c in s['cpu'])

def e1_warr(s, w, q):
    g = s['g']
    return q == g.get(('base', w), 0) or any(g.get(('tepri', b), 0) == q for b in lends_to(g, w)) \
        or e1_counting(s, w, q) or e1_hopping(s, w, q)

def read_e0(rp):                        # lend_walk2_epoch.lean's readE0
    return rp == 263 or 133 <= rp <= 151 or 264 <= rp <= 266 or 156 <= rp <= 158 or rp == 162

def raise_shape(s, c, o):               # past its read of the lock o sleeps on
    pc = c['pc']; on_o = s['g'].get(('on', o), 0)
    if L(c, 'o') != o or L(c, 'l2') != on_o: return False
    if 134 <= pc <= 139 or 142 <= pc <= 150 or 156 <= pc <= 158 or pc == 162: return True
    return pc == 151 and L(c, 'm') == L(c, 'l2')

def live(s, c, o):                      # the count as c read it, and o has counted
    k = s['cpu'][o - 1]
    return L(c, 'e0') == s['g'].get(('ep', o), 0) and k.get('rpc', k['pc']) not in (34, 259)

def check_e1inv(s, n, stats):
    g = s['g']; W = s['waived']
    def bad(name, c): raise Bad(f'X.{name}: cpu {c["id"]} at pc {c.get("rpc", c["pc"])}, '
                                f'pcs {[k.get("rpc", k["pc"]) for k in s["cpu"]]}')
    for c in s['cpu']:
        pc = c['pc']; rp = c.get('rpc', pc); o = L(c, 'o'); x = L(c, 'x')
        if 97 <= pc <= 99 and not L(c, 'p') < L(c, 'e'): bad('pLtE', c)
        if pc == 110 and g.get(('on', L(c, 'i')), 0) and L(c, 'i') not in W: bad('owed', c)
        if EPOCH_AT:
            if read_e0(rp) and L(c, 'e0') > g.get(('ep', o), 0): bad('e0Le', c)
            if (156 <= pc <= 158 or pc == 162) and L(c, 'e0') != g.get(('ep', o), 0): bad('passed', c)
        if 1 <= o <= n and g.get(('on', o), 0) and o not in W and raise_shape(s, c, o) and live(s, c, o):
            stats['e1_loans'] += 1
            if not (g.get(('inh', x), 0) == o and g.get(('tepri', x), 0) <= L(c, 'p')): bad('stands', c)
            if any(k['pc'] == 94 and L(k, 'x') == x for k in s['cpu']): bad('stands94', c)
    for b in range(1, NLOCKS + 1):      # the hop's invariant, its witness at 94 or from 99
        o = g.get(('inh', b), 0)
        if not o or not g.get(('on', o), 0): continue
        if not (hop_direct(s, o, b) or any((c['pc'] == 94 or c['pc'] >= 99) and hop_wit(s, c, b, o) for c in s['cpu'])):
            raise Bad(f'X.hopn: lock {b} lends {g.get(("tepri", b), 0)} to {o}, pcs {[c["pc"] for c in s["cpu"]]}')
    for w in range(1, n + 1):
        if not g.get(('on', w), 0): continue
        c = s['cpu'][w - 1]; pc = c['pc']; q = L(c, 'q')
        if w in W:
            if 58 <= pc <= 174:
                stats['e1_waived'] += 1
                if ('E1', w) in exact_failing(s, n) and not exact_windows(s, ('E1', w)): stats['e1_waived_fail'] += 1
            continue
        def need(name, ok):
            if not ok: raise Bad(f'X.{name}: thread {w} at pc {c.get("rpc", pc)}, '
                                 f'pcs {[k.get("rpc", k["pc"]) for k in s["cpu"]]}')
        if 45 <= pc <= 55: need('bs', L(c, 'b') == g.get(('base', w), 0))
        if pc == 48: need('bk', L(c, 'bk') == back(g, w, q) or e1_hopping(s, w, q))
        if pc == 49 and L(c, 'bk') != L(c, 'ln'): need('ln', e1_warr(s, w, q))
        if pc == 50: need('lvl50', e1_warr(s, w, q))
        if pc in (51, 56): need('lvl', e1_warr(s, w, L(c, 'r')))
        if pc == 57: need('lvl57', e1_warr(s, w, L(c, 'p')))
        if 58 <= pc <= 174:
            t = g.get(('tpri', w), 0)
            need('queued', e1_warr(s, w, t))
            stats['e1_checked'] += 1
            # E1 as `exact` states it, from the invariant's reading
            if ('E1', w) in exact_failing(s, n) and not exact_windows(s, ('E1', w)):
                raise Bad(f'X1: {exact_desc(s, ("E1", w), t)}')

# The waive: what a step does to the set of threads a waive has taken
# a loan from since they enrolled (lend_walk2_exact.lean's `waived`).
# Read before the step.
def waive_step(s, c):
    pc = c['pc']; me = c['id'] + 1; g = s['g']
    if pc == 109:
        i = g.get(('inh', L(c, 'ts')), 0)
        if i: s['waived'].add(i)
    if pc == 33:
        s['waived'].discard(me)
        if any(k['pc'] == 110 and L(k, 'i') == me for k in s['cpu']): s['waived'].add(me)

def check(s, n, stats):
    if EPOCH_AT: s = epoch_view(s)
    g = s['g']
    if 'noinv' not in OPTS and 'keep' not in OPTS: check_inv(s, n)
    if 'noinv' not in OPTS and not (OPTS & {'noreturn', 'noinherit', 'ownlevel', 'keep'}): check_unlent(s, n, stats)
    if 'noinv' not in OPTS and not (OPTS & {'noreturn', 'noinherit', 'ownlevel', 'keep'}): check_hop(s, n, stats)
    if 'noinv' not in OPTS and not (OPTS & {'noreturn', 'noinherit', 'ownlevel', 'keep'}): check_levok(s, n)
    if 'nolevel' not in OPTS and 'keep' not in OPTS: check_level(s, n, stats)
    for t in range(1, n + 1):
        for p in range(NPRIO):
            if back(g, t, p) > lent(g, t, p): raise Bad(f'back above lent at {t},{p}')
    for l in range(1, NLOCKS + 1):
        t = g.get(('inh', l), 0)
        if t:
            p = g.get(('tepri', l), 0)
            if p >= NPRIO or back(g, t, p) >= lent(g, t, p): raise Bad(f'turnstile {l} lends uncounted')
    if any(g.get(('lk_owner', b), 0) != g.get(('lk_next', b), 0) for b in range(1, NLOCKS + 1)): return
    if any(c['clearing'] for c in s['cpu']): return
    stats['quiet'] += 1
    tr = s['transit']
    for l in range(1, NLOCKS + 1):
        S = [t for t in range(1, n + 1) if g.get(('on', t), 0) == l and g.get(('state', t), 0) == BLOCKED]
        i = g.get(('inh', l), 0); o = g.get(('owner', l), 0)
        intr = [w for w in tr if tr[w] == l]
        if i and not (i == o or i in intr): raise Bad(f'lock {l} lends to {i}: owner {o}, in transit {intr}, sleepers {S}')
        if not S: continue
        if not o and not intr: raise Bad(f'lock {l}: sleepers {S}, no owner, nobody in transit')
        best = min(g.get(('tpri', t), 0) for t in S)
        if i == 0:
            if o: stats['unlent_owner'] += 1
            else: stats['unlent_free'] += 1
            if 'strict' in OPTS: raise Bad(f'lock {l}: sleepers {S}, owner {o}, transit {intr}, lends to nobody')
            continue
        if g.get(('tepri', l), 0) > best:
            if 'ownlevel' in OPTS: stats['below'] += 1; continue
            raise Bad(f'A: lock {l} lends {g.get(("tepri", l), 0)}, below sleepers {S} best {best}')
        if epri(g, i) > best: raise Bad(f'C: {i} runs below sleepers of {l}')
        if i == o:
            l2 = g.get(('on', o), 0)
            if l2 and g.get(('tpri', o), 0) > g.get(('tepri', l), 0): raise Bad(f'B: owner {o} queued below what {l} lends')
            stats['lends'] += 1
        else:
            if o: stats['window'] += 1
            else: stats['transit_lent'] += 1

# epoch: every check stated by pc reads the state with each CPU at an
# appended pc put at the pc of the original it stands for (EPOCH_AT).
def epoch_view(s):
    return dict(s, cpu=[dict(c, pc=EPOCH_AT.get(c['pc'], c['pc']), rpc=c['pc']) for c in s['cpu']])

def new_state(n):
    return {'g': {}, 'transit': {}, 'waived': set(),
            'cpu': [{'pc': 0, 'id': k, 'l': {}, 'held': [], 'hops': 0, 'clearing': 0, 'refused': 0, 'rel': 0} for k in range(n)]}

def run(seed, n, steps, stats):
    rnd = random.Random(seed)
    s = new_state(n)
    stall = [0] * n
    open_ = {}
    onv = [0] * (n + 1)                 # times on[t] went from 0 to set or back
    for st in range(steps):
        for k in range(n):
            if stall[k]: stall[k] -= 1
        ready = [k for k in range(n) if not stall[k]] or list(range(n))
        if DEEP: ready = [k for k in ready if not asleep(s, k)] or ready
        k = rnd.choice(ready)
        if rnd.random() < STALL: stall[k] = rnd.randrange(30, 400)
        c = s['cpu'][k]; pc = c['pc']; ins = PROG[pc]
        v = rnd.randrange(0, 1 << 20)
        if ins[0] == '.choose':
            v = v % ev(c, ins[2])
            if ins[1] == 'op': v = rnd.choice([0, 0, 0, 1])
            if DEEP: v = deep_choice(s, c, ins[1], v, rnd)
        try:
            if EPOCH_AT and pc == 265: epoch_count(c, stats)
            if WIN: on_r = win_before(s, c, ins)
            waive_step(s, c)
            exec1(s, k, v, stats)
            if WIN: win_after(s, c, ins, on_r, onv, stats)
            check(s, n, stats)
            if E1INV: check_e1inv(epoch_view(s) if EPOCH_AT else s, n, stats)
            if EXACT: check_exact(epoch_view(s) if EPOCH_AT else s, n, stats, st, k, pc, open_, seed)
            if HOLD and c['pc'] == 142 and L(c, 'x') != L(c, 'l') and rnd.random() < HOLD:
                stall[k] = rnd.randrange(500, 5000); stats['held'] += 1
                if WIN: c['w10'][1] = True
            if DEEP and c['pc'] == 5 and L(c, 'top') == NLOCKS and held_by(s, c) == 1:
                stall[k] = rnd.randrange(300, 3000); stats['slowed'] += 1
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {st} cpu {k} pc {pc}: {e}')
    for key, (t0, pc0, kind) in open_.items():
        if kind: EXCESS.append((key[0], steps - t0, 'run end', kind, pc0))
        if kind and FIRST_KEY.get(key[0]) == (seed, key, t0): FIRST_END[key[0]] = (steps - t0, 'run end')

def held_by(s, c):
    return sum(s['g'].get(('owner', b), 0) == c['id'] + 1 for b in range(1, NLOCKS + 1))

def asleep(s, k):                       # spinning on its own state word
    c = s['cpu'][k]
    return 169 <= c['pc'] <= 173 and s['g'].get(('state', c['id'] + 1), 0) == BLOCKED

# deep=P: the values given to `choose p`, `choose op` and `choose l`
# (the header's `deep`). A CPU's role is its id: id mod NLOCKS is the
# lock it starts at, (id + 1) mod NPRIO its base level.
def deep_choice(s, c, what, v, rnd):
    top = L(c, 'top')
    if what == 'p' and rnd.random() < DEEP: return (c['id'] + 1) % NPRIO
    if what == 'op':                    # 0 asks for a lock, 1 releases top
        if top == 0: c['unwind'] = 0; return 0
        if c.get('unwind') or held_by(s, c) >= 2 or top >= NLOCKS or rnd.random() >= DEEP:
            c['unwind'] = 1; return 1
        return 0
    if what == 'l' and top: return top  # l = top + 1
    if what == 'l' and rnd.random() < DEEP: return c['id'] % NLOCKS
    return v

# win: the window 136 to 144, counted from the walker's read of l2 at
# 133 (x != l) to its re-read of on[o] at 150 (pc 262 under `keep`).
READ_L2 = ('.load', 'l2', ('Ref.at', 'on', ('.var', 'o')))
READ_M = ('.load', 'm', ('Ref.at', 'on', ('.var', 'o')))

def win_before(s, c, ins):
    if ins[0] == '.xchg' and ins[2][1] == 'on':
        r = ref(c, ins[2]); return r, s['g'].get(r, 0)
    return None

def win_after(s, c, ins, on_r, onv, stats):
    if on_r and (on_r[1] == 0) != (s['g'].get(on_r[0], 0) == 0): onv[on_r[0][1]] += 1
    if ins == READ_L2:
        c.pop('w10', None)
        if L(c, 'x') != L(c, 'l'): stats['win_entered'] += 1
        if L(c, 'x') != L(c, 'l') and L(c, 'l2'):
            c['w10'] = [onv[L(c, 'o')], False]; stats['win_next'] += 1
    if ins == READ_M: c['w11'] = c.get('w10') and c['w10'][1]
    if ins == READ_M and c.get('w10'):
        snap, held = c.pop('w10')
        if onv[L(c, 'o')] - snap >= 2:
            ks = ['win_reenrolled'] + (['win_held_reenrolled'] if held else [])
            if L(c, 'm') == L(c, 'l2'): ks += [k + '_rematched' for k in ks]
            for k2 in ks: stats[k2] += 1

# epoch: at 265, the walks whose epoch differs (`differs`) and, of
# those, the ones the comparison ends with m = l2 (`ended`: the walk
# as it is would have gone on to raise o); with `win`, those of a
# passage of the window (x != l) and of a held one.
def epoch_count(c, stats):
    if L(c, 'e1') == L(c, 'e0'): return
    stats['epoch_differs'] += 1
    if L(c, 'm') != L(c, 'l2'): return
    stats['epoch_ended'] += 1
    if WIN and L(c, 'x') != L(c, 'l'): stats['win_epoch_ended'] += 1
    if WIN and c.get('w11'): stats['win_held_epoch_ended'] += 1

# waive, waive=owed: E1 as PLAN.md's w9 to w12 state it is false of the
# walk, with the count too (found on paper, 2026-11-15, while proving
# it; the random runs never reach it). A schedule, not a random run:
# four threads j, s, B and R, locks x = 1 and y = 2, bases 3, 3, 0, 0.
#   R takes x; j and s block on it. R releases: j is popped and lent
#   s's level 3. R takes x again; B fails both tries and enrols; R
#   clears the owner word; B reads no owner, lends to the inheritor j
#   and lowers its loan to its own level 0; B sleeps. R's release pops
#   B. R takes and releases x once more (s is popped), s takes x,
#   releases it and takes y. R takes x a last time. B wakes, enrols on
#   x again, reads the owner R and the inheritor j: refused (87), on
#   its way to waive. R clears the owner word. j wakes, takes x, and
#   blocks on y, which s owns: it reads its counts, finds the loan at
#   0 standing, queues at 0 (its base is 3) and sleeps. B waives (109):
#   x lends to nobody, and j is queued at 0 with no warrant, no lender
#   counting for it and no walker hopping for it.
# The walker's `o` is the owner it read at 60; the owner word changes
# without the chain lock (183, 11), so by 109 the inheritor it takes
# the loan from may be the owner, asleep on the next lock at the level
# of that loan. `waive=owed` is the same with the waive (109) made
# before j enrols and its count (110) after j has read `back` (47): j
# reads the loan as standing.
# Every other check holds at every step of both; E1's invariant holds
# of every thread no waive has taken a loan from since it enrolled
# (`waived`: set at 109 for the inheritor, cleared at a thread's 33
# unless a walker stands at 110 owing its count).
def waive_schedule(owed):
    n = 4; J, SX, B, R = 0, 1, 2, 3; X, Y = 1, 2
    s = new_state(n); stats = {}
    class Z(dict):
        def __missing__(self, k): return 0
    stats = Z(); st = [0]
    def step(k, v=0):
        c = s['cpu'][k]
        waive_step(s, c)
        exec1(s, k, v, stats)
        check(s, n, stats)
        check_e1inv(epoch_view(s), n, stats)
        st[0] += 1
    def go(k, pc, ch=()):
        ch = list(ch)
        while s['cpu'][k]['pc'] != pc:
            c = s['cpu'][k]
            step(k, ch.pop(0) if PROG[c['pc']][0] == '.choose' else 0)
    def take(k, l, to=5): step(k, 0); go(k, to, [l - 1])
    def release(k, to=5): step(k, 1); go(k, to)
    for k, b in ((J, 3), (SX, 3), (B, 0), (R, 0)): go(k, 5, [b])
    take(R, X); take(J, X, 169); take(SX, X, 169)
    release(R)                          # pops j, lends it 3
    take(R, X); take(B, X, 60); release(R, 184); go(B, 169)   # B lowers the loan to 0
    go(R, 5)                            # pops B; the lend to it refused
    take(R, X); release(R)              # pops s
    go(SX, 5); release(SX); take(SX, Y)
    take(R, X); go(B, 104)              # B refused: owner R, inheritor j
    release(R, 184)
    go(J, 5)                            # j takes x
    if owed:
        take(J, Y, 33); go(B, 110); go(J, 48); step(B); go(J, 169)
    else:
        take(J, Y, 169); go(B, 110)
    v = epoch_view(s); g = s['g']
    fails = ('E1', J + 1) in exact_failing(v, n) and not exact_windows(v, ('E1', J + 1))
    print(f'waive{"=owed" if owed else ""}: step {st[0]}, pcs {[c["pc"] for c in s["cpu"]]}: '
          + exact_desc(v, ('E1', J + 1), g.get(('tpri', J + 1), 0)))
    print('E1', 'FAILS' if fails else 'holds', 'of thread', J + 1, '(no window open);',
          'waived' if J + 1 in s['waived'] else 'NOT waived', '; every other check held at every step')
    sys.exit(0 if fails and J + 1 in s['waived'] else 1)

def exact_report():
    def tally(xs):
        d = {}
        for x in xs: d[x] = d.get(x, 0) + 1
        return ', '.join(f'{x} ({d[x]})' for x in sorted(d, key=str))
    for cl in sorted(FIRST): print('first', cl, 'at', FIRST[cl])
    for cl in sorted(FIRST_END if NEW else ()): print('first', cl, 'lasted', FIRST_END[cl][0], 'steps, ended at pc', FIRST_END[cl][1])
    for cl in ('E1', 'E2') + (('E2t',) if TRANSIT else ()):
        if not any(x[0] == cl for x in EXCESS):
            print(cl, 'no excess outside every window'); continue
        for kind in sorted(set(x[3] for x in EXCESS if x[0] == cl)):
            xs = [x for x in EXCESS if x[0] == cl and x[3] == kind]
            d = sorted(x[1] for x in xs)
            print(f'{cl} {kind}: {len(d)}, steps max {d[-1]} median {d[len(d) // 2]}; '
                  f'begun at pc {tally(x[4] for x in xs)}; ended at pc {tally(x[2] for x in xs)}')

if __name__ == '__main__':
    if OPTS & {'waive', 'waive=owed'}: waive_schedule('waive=owed' in OPTS)
    runs = RUNS
    stats = {'hops': 0, 'raised': 0, 'quiet': 0, 'lends': 0, 'refused': 0, 'rel_refused': 0, 'pops': 0,
             'window': 0, 'transit_lent': 0, 'unlent_owner': 0, 'unlent_free': 0, 'below': 0,
             'level_checked': 0, 'unlent_step': 0, 'hop_checked': 0}
    if EXACT: stats.update(exact_E1=0, exact_E2=0, hop_steps=0)
    if HOLD: stats['held'] = 0
    if TRANSIT: stats['exact_E2t'] = 0
    if DEEP: stats['slowed'] = 0
    if WIN: stats.update({'win_' + k: 0 for k in ('entered', 'next', 'reenrolled', 'reenrolled_rematched',
                                                    'held_reenrolled', 'held_reenrolled_rematched')})
    if EPOCH_AT: stats.update(epoch_differs=0, epoch_ended=0)
    if E1INV: stats.update(e1_checked=0, e1_loans=0, e1_waived=0, e1_waived_fail=0)
    if EPOCH_AT and WIN: stats.update(win_epoch_ended=0, win_held_epoch_ended=0)
    for r in range(runs):
        run(SEED0 + r, NFIX or 2 + r % 3, 80000, stats)
    if not (stats['hops'] and stats['raised'] and stats['lends'] and stats['pops'] and stats['transit_lent']):
        print(f'nothing exercised: {stats}'); sys.exit(1)
    print(f'{runs} runs, {N} instructions, {stats}: every check held')
    if WIN: print('window 136 to 144:', ', '.join(f'{k[4:]} {v}' for k, v in stats.items() if k.startswith('win_'))
                  + (f', held {stats["held"]}' if HOLD else ''))
    for k in sorted(PROBE, key=str): print('excused', k, PROBE[k])
    if EXACT: exact_report()
