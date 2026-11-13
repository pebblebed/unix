# Copyright 2026 Pebblebed Management Company, LLC.
# Lending's walk with the release that wakes one, on executions
# (concurrency/lend_walk2.lean; the release is CONFIRMED by the owner,
# 2026-11-12, PLAN.md, "Lending"). The program is read from `prog_eq`
# there, run by model/Sem.lean's semantics on random schedules.
# Evidence, not proof.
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
#                step 8006, pc 57: a sleeper's level, written
#                before its own walk lends it.
#       raised   a walker at 163 to 164 with l2 = b (it has raised a
#                sleeper of b at 162 and not yet lent at b). Dropped:
#                fails, seed 2000, step 29429, pc 162.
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
#     the comment above check_hop): a thread a turnstile lends to, itself
#     asleep, is queued at least at what it is lent, but for a walker at
#     94 to 162 standing at or come from that lock. `hopquiet` states it
#     with PLAN.md's exception instead (a chain lock held on the lock)
#     and fails: 150 n=4 stall=0.01, seed 2046, step 42307, a walker at
#     137 that has let go of the lock's chain and not yet raised.
#   - (3) of PLAN.md's B1 w5 with the invariant it would be proved by
#     (failures `U:`, `U.<clause>`; the comment above check_unlent): not
#     proved, checked.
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
#       [nolevel] [drop=lending | drop=raised] [probe] [hopquiet]
# `nolevel` turns the level clause off; `drop=` removes a window;
# `probe` prints the excused states' windows.
# The variants edit the program after load_prog (imitating
# lend_release_sim.py's --own and --waive); with 60 n=4 stall=0.01:
#   noreturn   pcs 36 to 43, the block path's lend_return, become
#              jumps to 44. Must fail, and does: first (seed 2000,
#              step 4870) at the cover's clause, a turnstile that lends
#              to a thread that is no candidate (the blocker itself,
#              left inheritor of the lock it now sleeps on). The lock
#              order message the change is about follows from that
#              state: with `noinv` (lend_walk2_inv.lean's checks off)
#              the same seed fails at step 52798, pc 144, "chain 1
#              wanted under [1]": the walk reads itself as inheritor
#              and asks for the chain lock it holds.
#   noinherit  pc 62, `o = inh[x]`, loads from a word that is always 0
#              (a free lock's inheritor read as nobody). Must fail,
#              and does with `A:` (seed 2004, step 49062): lock 2
#              lends at 3 to sleepers whose best is 2, the case (2) of
#              lend_walk2.lean's header. That is with `nolevel`; with
#              the level clause it fails earlier, with `L:` (seed 2000,
#              step 16034, pc 70: lock 1 lends 2, a sleeper at 1).
#   ownlevel   pcs 72 to 82, the walk's turnstile_best, become jumps
#              to 83 (the walk lends its own level). With `nolevel`,
#              does NOT fail: `A:` is then a counter, `below`, of the
#              quiet states in which a turnstile lends below a sleeper;
#              it reads 0 (lend_inherit only ever lowers a loan, so the
#              blockers before have lent their levels already). The
#              level clause, checked at every step, does fail without
#              the scan: `L:` (seed 2003, step 3620, pc 122: the walk's
#              second lend, after returning a stale loan, puts lock 3
#              at 3 with a sleeper at 2). So turnstile_best is needed
#              for the clause, though not for the check at quiescence.
# The plain run passes with every check (150 n=4 stall=0.01, 2026-11-12:
# the level clause held in 10.9 million states; 2026-11-13, with LevOK's
# clauses, the hop's and the unlent clause's: the same 150 runs, every
# check held, the hop clause in 1.6 million states).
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

def load_prog():
    text = open(SRC).read()
    text = text[text.index('theorem prog_eq'):text.index('theorem prog_storeFree')]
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

PROG = load_prog(); N = len(PROG)
ARGS = sys.argv[1:]
RUNS = int(ARGS[0]) if ARGS and ARGS[0].isdigit() else 16
OPTS = set(a for a in ARGS if not a.isdigit())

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
SEED0 = 2000
STALL = 0.003
NFIX = 0
DROP = set()
PROBE = {}
for o in OPTS:
    if o.startswith('seed='): SEED0 = int(o[5:])
    if o.startswith('stall='): STALL = float(o[6:])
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
            if len(c['held']) > 2: raise Bad('three chain locks')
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
    g = s['g']; pc = c['pc']
    return L(c, 'x') == b and L(c, 'o') == o and L(c, 'p') <= g.get(('tepri', b), 0) and \
        (94 <= pc <= 133 or (134 <= pc <= 162 and L(c, 'l2') == g.get(('on', o), 0)))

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
        else: open_ = any(94 <= c['pc'] <= 162 and L(c, 'x') == b for c in s['cpu'])
        if open_: continue
        stats['hop_checked'] += 1
        if g.get(('tpri', o), 0) > g.get(('tepri', b), 0):
            raise Bad(f'H: lock {b} lends {g.get(("tepri", b), 0)} to {o}, queued on {g.get(("on", o), 0)} at '
                      f'{g.get(("tpri", o), 0)}, pcs {[c["pc"] for c in s["cpu"]]}')

# (3) of PLAN.md's B1 w5, with the invariant it would be proved by
# (not proved: checked here, failure `U:` or `U.<clause>`). A lock b
# with a thread enrolled on it has a turnstile that lends, or a
# releaser of b stands between its clear of the owner word and b's
# chain lock, or a CPU holding b's chain is in a window: a blocker of b
# not yet at its walk (33 to 58), a walk standing at b that has not
# lent (59 to 122), a releaser of b that has not lent to the thread it
# popped (192 to 242). The per-CPU clauses that close the windows:
#   busy   a blocker that lost the compare-and-swap under its chain
#          (26 with old not 0, 33 to 60): its lock has an owner, or a
#          releaser of it is clearing (that releaser cannot go on
#          while the blocker holds the chain);
#   clr    a walk that found neither owner nor inheritor (61 to 70 and,
#          at its own lock, to 167): a releaser of that lock is
#          clearing;
#   hopc   a walk arrived at a hop (59 to 62, not its own lock): the
#          turnstile lends or a releaser is clearing;
#   tpB    every level written is below NPRIO (so a scan that returns
#          NPRIO found nobody enrolled).
def check_unlent(s, n, stats):
    g = s['g']; cpus = s['cpu']
    def clearing_of(b): return any(184 <= c['pc'] <= 191 and L(c, 'l') == b for c in cpus)
    for w in range(1, n + 1):
        if g.get(('tpri', w), 0) >= NPRIO: raise Bad('U.tpB')
    for c in cpus:
        pc = c['pc']; x = L(c, 'x'); l = L(c, 'l'); o = L(c, 'o')
        if (pc == 26 and L(c, 'old') != 0) or 33 <= pc <= 60:
            if not (g.get(('owner', l), 0) or clearing_of(l)): raise Bad(f'U.busy at pc {pc}')
        if (61 <= pc <= 62 and o == 0 and x == l) or (63 <= pc <= 64 and o == 0) or 65 <= pc <= 67 \
                or (pc == 70 and x == l) or (165 <= pc <= 167 and x == l and o == 0):
            if not clearing_of(x): raise Bad(f'U.clr at pc {pc}')
        if 59 <= pc <= 62 and x != l:
            if not (g.get(('inh', x), 0) or clearing_of(x)): raise Bad(f'U.hopc at pc {pc}')
    for b in range(1, NLOCKS + 1):
        if not any(g.get(('on', w), 0) == b for w in range(1, n + 1)): continue
        if g.get(('inh', b), 0) or clearing_of(b): continue
        if any(b in holds(c) and ((33 <= c['pc'] <= 58 and L(c, 'l') == b) or (59 <= c['pc'] <= 122 and L(c, 'x') == b)
                                  or (192 <= c['pc'] <= 242 and L(c, 'l') == b)) for c in cpus): continue
        raise Bad(f'U: lock {b} has threads enrolled and lends to nobody, pcs {[c["pc"] for c in cpus]}')

def check(s, n, stats):
    g = s['g']
    if 'noinv' not in OPTS: check_inv(s, n)
    if 'noinv' not in OPTS and not (OPTS & {'noreturn', 'noinherit', 'ownlevel'}): check_unlent(s, n, stats)
    if 'noinv' not in OPTS and not (OPTS & {'noreturn', 'noinherit', 'ownlevel'}): check_hop(s, n, stats)
    if 'noinv' not in OPTS and not (OPTS & {'noreturn', 'noinherit', 'ownlevel'}): check_levok(s, n)
    if 'nolevel' not in OPTS: check_level(s, n, stats)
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

def run(seed, n, steps, stats):
    rnd = random.Random(seed)
    s = {'g': {}, 'transit': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}, 'held': [], 'hops': 0, 'clearing': 0, 'refused': 0, 'rel': 0} for k in range(n)]}
    stall = [0] * n
    for st in range(steps):
        for k in range(n):
            if stall[k]: stall[k] -= 1
        ready = [k for k in range(n) if not stall[k]] or list(range(n))
        k = rnd.choice(ready)
        if rnd.random() < STALL: stall[k] = rnd.randrange(30, 400)
        c = s['cpu'][k]; pc = c['pc']; ins = PROG[pc]
        v = rnd.randrange(0, 1 << 20)
        if ins[0] == '.choose':
            v = v % ev(c, ins[2])
            if ins[1] == 'op': v = rnd.choice([0, 0, 0, 1])
        try:
            exec1(s, k, v, stats); check(s, n, stats)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {st} cpu {k} pc {pc}: {e}')

if __name__ == '__main__':
    runs = RUNS
    stats = {'hops': 0, 'raised': 0, 'quiet': 0, 'lends': 0, 'refused': 0, 'rel_refused': 0, 'pops': 0,
             'window': 0, 'transit_lent': 0, 'unlent_owner': 0, 'unlent_free': 0, 'below': 0,
             'level_checked': 0, 'unlent_step': 0, 'hop_checked': 0}
    for r in range(runs):
        run(SEED0 + r, NFIX or 2 + r % 3, 80000, stats)
    if not (stats['hops'] and stats['raised'] and stats['lends'] and stats['pops'] and stats['transit_lent']):
        print(f'nothing exercised: {stats}'); sys.exit(1)
    print(f'{runs} runs, {N} instructions, {stats}: every check held')
    for k in sorted(PROBE, key=str): print('excused', k, PROBE[k])
