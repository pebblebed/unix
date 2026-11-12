# Copyright 2026 Pebblebed Management Company, LLC.
# The process tree's invariant on executions (HACKING.md, traps: check
# an invariant on executions before proving it). The program is read
# from proc/proc_tree.lean's prog_eq literal and run by model/Sem.lean's
# semantics, transliterated: CPUs that are threads of groups fork, make
# threads, leave, wait and look pids up, on random interleavings, one
# CPU now and then stalled for hundreds of steps.
#
# The pcs are found from the program's text (the lock's
# compare-and-swaps and releases, the stores that link and unlink), so
# a change to the program does not renumber this file. What a clause
# reads of a CPU besides its locals is kept beside it as the program
# runs (`sh`): whether its thread has come off its group's list, the
# group it has counted a thread for and not yet listed, and the
# records in its hand. The proofs will say the same by pc.
#
# After every step:
#   the lock: at most one CPU between its compare-and-swap and its
#       release, and the owner word names it;
#   no CPU at a dead pc (the bad paths: an unlink of a group or a
#       thread that is not on its list).
# Stable, when no CPU is inside a section's body:
#   table     the chain T from `all` through `nall` has no record
#             twice; each record of it is allocated (`used`), LIVE or
#             ZOMBIE, with a pid of 1..npid that no other has;
#   tree      for p in T the chain K(p) from kids[p] through sib has
#             no record twice and is exactly the c in T with
#             par[c] = p; a parent is in T and LIVE (a zombie has no
#             children) and its pid is less than its child's, so the
#             parent words make a forest;
#   init      initp, when set, is in T, LIVE, with pid 1 and no
#             parent, and every other record of T has a parent; with
#             it clear no LIVE record has pid 1; a ZOMBIE always has a
#             parent (one with none left the table as it exited);
#   threads   for p in T the chain L(p) from thr[p] through gnext has
#             no thread twice and no thread of another list; each
#             thread of it is allocated, was created in p, and is
#             runnable and not yet running or is the thread of
#             exactly one CPU, which has not left; a CPU's thread,
#             until it leaves, is on its group's list, and so is a
#             runnable thread: a thread is on its group's list from
#             before it can first run until its own exit takes it
#             off, once; nthr[p] is the length of L(p) plus the
#             creators between their count and their listing; p is
#             LIVE exactly when nthr[p] is not 0; said without the
#             CPUs, which is the form the proof takes: L(p) is exactly
#             the threads created in p whose `trun` is not 0 and that
#             are in no CPU's hand (a leaver's own, from its unlink to
#             the free; "that no leaver has taken off" is false: the
#             record is free and may be another thread before the
#             leaver forgets it);
#   hands     a group or thread record a CPU took from its allocator
#             and has not listed, or took off its list and has not
#             freed, is allocated, on no list, and no other CPU's; a
#             CPU's group is in T and LIVE;
#   views     each CPU outside the sections: proc_tree_step.lean's
#             `view`, computed from its pc and locals as the Lean
#             does (`view` here), names what the shadow holds: owes,
#             hand, and thand, a leaver's own thread counted as
#             `tdead` while its mark is 2.
# At events:
#   a free    of a group: allocated, off the table, nobody's parent
#             or child there, no CPU's group, no other CPU's hand; of
#             a thread: allocated and on no list. Freed once, and no
#             orphan and no list is left naming it;
#   a pid or a thread id is never handed out twice;
#   thread_out's count is not 0 before its decrement;
#   proc_table_find returns the record of T with the pid, or NULL and
#             none has it.
# At every entry to a section: the CPU run alone reaches its release
#   within SECTION_MAX steps and Stable holds there.
#
# What executions refute (set the name in the environment to see the
# failing run):
#   LIVE_PARENT=1  "every live process but init has a parent that is
#       live": false once init has exited, when a group's children
#       lose their parent (proc/INVARIANTS.md says so in a
#       parenthesis); true while init lives, which is the clause
#       above.
#   OLD_ORDER=1  proc.c's order before the mend of 2026-11-11: a new
#       thread made runnable before proc_lock is taken to list it.
#       The thread is taken up and leaves first: its leave finds it
#       on no list (the bad path, which the C passed in silence), and
#       it is listed after it is gone.
# The events the theorems are about are counted and a run fails if
# one never happened.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 proc/proc_tree_sim.py [runs] [steps]
import copy, os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'proc_tree.lean')
NPROC, NTHR, LIVE, ZOMBIE = 4, 4, 1, 2
LIVE_PARENT = os.environ.get('LIVE_PARENT') == '1'
OLD_ORDER = os.environ.get('OLD_ORDER') == '1'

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

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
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
    elif op == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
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

def is_ref(r, name): return r[0] in ('Ref.at', 'Ref.scalar') and r[1] == name
def ref_var(r): return r[2][1] if r[0] == 'Ref.at' and r[2][0] == '.var' else None

def old_order(prog):
    """The program with each thread made runnable before the lock is
    taken to list it: the two exchanges moved ahead of the acquire."""
    prog = list(prog)
    for x in [i for i, ins in enumerate(prog) if ins[0] == '.xchg' and is_ref(ins[2], 'tgrp')]:
        lo = x - 9                                   # the acquire: nine instructions
        assert prog[lo][0] == '.assign' and prog[lo][1] == 'l'
        fix = lambda t: t + 2 if lo <= t <= x else t
        lock = []
        for ins in prog[lo:x]:
            if ins[0] == '.br': ins = ('.br', ins[1], fix(ins[2]))
            if ins[0] == '.jmp': ins = ('.jmp', fix(ins[1]))
            lock.append(ins)
        prog[lo:x + 2] = [prog[x], prog[x + 1]] + lock
    return prog

if OLD_ORDER: PROG = old_order(PROG)

# Roles by pc, from the text. A section's body is from the instruction
# after the lock is taken to the one before its release.
CAS = [i for i, ins in enumerate(PROG) if ins[0] == '.cas' and is_ref(ins[2], 'owner')]
RELEASE = [min(j for j, ins in enumerate(PROG) if j > c and ins[0] == '.xchg' and is_ref(ins[2], 'owner')) for c in CAS]
BODIES = [(c + 5, r - 1) for c, r in zip(CAS, RELEASE)]
# The bad paths (a prim named _bad_) and the jump after each; the
# exit's orphaned-group check is a prim that returns.
DEAD = [j for i, ins in enumerate(PROG) if ins[0] == '.prim' and '_bad_' in ins[1] for j in (i, i + 1)]

def body(pc): return any(a <= pc <= b for a, b in BODIES)
def holds(c):
    pc = c['pc']
    return body(pc) or pc in RELEASE or (pc - 1 in CAS and c['l'].get('old', 0) == 0) or (pc - 2 in CAS)

def new_shadow(): return {'left': False, 'owes': 0, 'hand': set(), 'thand': set(), 'adopt': 0}

def thread_of(c):
    """The thread a CPU is, until it has come off its group's list."""
    if c['sh']['left']: return 0
    return c['l'].get('th', 0) or c['sh']['adopt']

def chain(g, h, link, n):
    out = []
    while h != 0:
        assert h not in out, f'{link} chain loops at {h}'
        assert 1 <= h <= n, f'{link} chain leaves the records at {h}'
        out.append(h); h = g.get((link, h), 0)
    return out

def stable(g, cpus):
    W = lambda w, p: g.get((w, p), 0)
    T = chain(g, W('all', 0), 'nall', NPROC)
    npid, ip = W('npid', 0), W('initp', 0)
    pids = [W('pid', p) for p in T]
    assert len(set(pids)) == len(pids), f'a pid twice: {pids}'
    listed = []
    for p in T:
        assert W('used', p) == 1, f'{p} on the table and not allocated'
        assert W('st', p) in (LIVE, ZOMBIE), f'{p} has state {W("st", p)}'
        assert 1 <= W('pid', p) <= npid, f'pid {W("pid", p)} beyond the counter {npid}'
        K = chain(g, W('kids', p), 'sib', NPROC)
        assert sorted(K) == sorted(c for c in T if W('par', c) == p), f'children of {p}: {K}'
        if K: assert W('st', p) == LIVE, f'zombie {p} has children'
        q = W('par', p)
        if q != 0:
            assert q in T, f'parent {q} of {p} is off the table'
            assert W('pid', q) < W('pid', p), f'parent pid {W("pid", q)} not below {W("pid", p)}'
        elif W('st', p) == ZOMBIE:
            assert False, f'zombie {p} has no parent'
        if LIVE_PARENT and W('st', p) == LIVE and W('pid', p) != 1:
            assert q != 0 and W('st', q) == LIVE, f'live {p} (pid {W("pid", p)}) has no live parent'
        if ip != 0 and p != ip:
            assert q != 0, f'{p} has no parent while init lives'
        if ip == 0:
            assert not (W('pid', p) == 1 and W('st', p) == LIVE), 'init lives and initp is clear'
        L = chain(g, W('thr', p), 'gnext', NTHR)
        for m in L:
            assert m not in listed, f'thread {m} on two lists'
            assert W('tused', m) == 1 and W('tgrp', m) == p, f'thread {m} on the list of {p}: not its thread'
            owners = [j for j, x in enumerate(cpus) if thread_of(x) == m]
            assert (W('trun', m) == 1 and not owners) or (W('trun', m) == 2 and len(owners) == 1), \
                f'thread {m} of {p}: trun {W("trun", m)}, CPUs {owners}'
        listed += L
        inhand = [h for x in cpus for h in x['sh']['thand']]
        assert sorted(L) == sorted(m for m in range(1, NTHR + 1)
                                   if W('tgrp', m) == p and W('trun', m) != 0 and m not in inhand), \
            f'list of {p} is {L}: not its runnable and running threads that are in no hand'
        owes = sum(1 for x in cpus if x['sh']['owes'] == p)
        assert W('nthr', p) == len(L) + owes, f'nthr[{p}] = {W("nthr", p)}, listed {L}, creators {owes}'
        assert (W('st', p) == LIVE) == (W('nthr', p) != 0), f'{p}: state {W("st", p)}, nthr {W("nthr", p)}'
    if ip != 0:
        assert ip in T and W('st', ip) == LIVE and W('pid', ip) == 1 and W('par', ip) == 0, 'initp'
    for j, x in enumerate(cpus):
        m = thread_of(x)
        if m != 0:
            grp = W('tgrp', m)
            assert m in listed and grp in T and W('st', grp) == LIVE, f'CPU {j} is thread {m}, on no list'
            if x['l'].get('th', 0): assert x['l'].get('grp', 0) == grp, f'CPU {j}: grp'
        if x['sh']['owes']:
            assert x['sh']['owes'] in T and W('st', x['sh']['owes']) == LIVE
    for m in range(1, NTHR + 1):
        if W('trun', m) == 1: assert m in listed, f'thread {m} is runnable and on no list'
    hands = [h for x in cpus for h in x['sh']['hand']]
    assert len(set(hands)) == len(hands), f'a record in two hands: {hands}'
    for h in hands: assert W('used', h) == 1 and h not in T, f'hand {h}'
    thands = [h for x in cpus for h in x['sh']['thand']]
    assert len(set(thands)) == len(thands), f'a thread in two hands: {thands}'
    for h in thands: assert W('tused', h) == 1 and h not in listed, f'thread hand {h}'
    for j, x in enumerate(cpus):
        for h in x['sh']['thand']:
            # a creator's thread has not run; a leaver's own is still marked running until it clears the mark
            dead = x['sh']['left'] and h == x['l'].get('th', 0)
            assert W('trun', h) == 0 or (dead and W('trun', h) == 2), f'thread hand {h} of CPU {j}: trun {W("trun", h)}'
    for m in range(1, NTHR + 1):
        if W('trun', m) != 0: assert W('tused', m) == 1, f'thread {m} is marked and not allocated'
    return T

def view(c):
    """A CPU's view by its pc and locals, as proc_tree_step.lean's `view`
    computes it: what the proof says a CPU holds that memory does not.
    The pcs are the Lean's own literals, so this is the one place the
    file follows the program's numbering (OLD_ORDER renumbers and skips
    it)."""
    pc, L = c['pc'], c['l']
    l = lambda x: L.get(x, 0)
    r = lambda a, b: a <= pc <= b
    owes = l('p') if r(54, 70) or r(133, 149) or r(180, 195) else 0
    if (pc == 18 and l('old') == 0) or r(20, 53) or (pc == 97 and l('old') == 0) or r(99, 132):
        hand = l('np')
    elif r(289, 292):
        hand = l('p') if l('parent') == 0 else 0
    elif pc in (350, 351):
        hand = l('z')
    else:
        hand = 0
    if (pc == 11 and l('old') == 0) or r(13, 70) or pc == 73 or (pc == 90 and l('old') == 0) or \
            r(92, 149) or pc == 152 or (pc == 160 and l('old') == 0) or r(162, 195):
        thand = l('nth')
    elif pc == 290:
        thand = l('th')
    else:
        thand = 0
    tdead = l('th') if pc == 289 else 0
    if (pc == 80 and l('old') == 1) or pc in (81, 82):
        run_ = l('a')
    elif r(289, 295):
        run_ = 0
    else:
        run_ = l('th')
    grp = 0 if r(289, 295) else l('grp')
    gk = not ((pc == 80 and l('old') == 1) or pc == 81)
    boot = c['id'] == 0 and (l('bt') == 0 or r(6, 53))
    return {'owes': owes, 'hand': hand, 'thand': thand, 'tdead': tdead, 'run': run_, 'grp': grp,
            'gk': gk, 'boot': boot}

def check_views(g, cpus):
    """At a stable state, each CPU outside the sections: the Lean's view
    against the shadow, where both speak. A leaver's own thread, in the
    shadow's thread hand from its unlink, is the view's `tdead` while
    its mark is 2 and its `thand` after."""
    if OLD_ORDER:
        return
    for j, x in enumerate(cpus):
        if body(x['pc']) or x['pc'] in RELEASE:
            continue                                  # inside a section the view is not read
        V, sh = view(x), x['sh']
        assert V['owes'] == sh['owes'], f'CPU {j} at {x["pc"]}: view owes {V["owes"]}, shadow {sh["owes"]}'
        hand = sole(sh['hand'], j, 'hand')
        assert V['hand'] == hand, f'CPU {j} at {x["pc"]}: view hand {V["hand"]}, shadow {sorted(sh["hand"])}'
        th = x['l'].get('th', 0)
        dead = {h for h in sh['thand'] if sh['left'] and h == th and g.get(('trun', h), 0) == 2}
        tdead, thand = sole(dead, j, 'tdead'), sole(sh['thand'] - dead, j, 'thand')
        assert V['tdead'] == tdead, f'CPU {j} at {x["pc"]}: view tdead {V["tdead"]}, shadow {sorted(dead)}'
        assert V['thand'] == thand, \
            f'CPU {j} at {x["pc"]}: view thand {V["thand"]}, shadow {sorted(sh["thand"] - dead)}'

def sole(S, j, what):
    """The one record of a shadow set, or 0: a view names at most one."""
    assert len(S) <= 1, f'CPU {j}: shadow {what} {sorted(S)} holds more than the view can name'
    return next(iter(S), 0)

def section_max(t):
    """The bound a section's run is checked against: the exit's loop
    visits each child and may walk the table for each; a leave walks
    its group's threads."""
    return 40 + 14 * t + 4 * t * t + 4 * NTHR

def freed(g, cpus, k, p, in_exit):
    """Group record p is being freed by CPU k (the exchange is its next step)."""
    W = lambda w, x: g.get((w, x), 0)
    assert W('used', p) == 1, f'free of {p}, not allocated'
    T = chain(g, W('all', 0), 'nall', NPROC)
    assert p not in T, f'free of {p}, on the table'
    for c in T:
        if in_exit and c == cpus[k]['l'].get('p', 0):
            continue                                  # the exiting group's own words are mid-section
        assert W('par', c) != p, f'free of {p}, the parent of {c}'
        assert p not in chain(g, W('kids', c), 'sib', NPROC), f'free of {p}, a child of {c}'
    for j, x in enumerate(cpus):
        m = thread_of(x)
        assert not (m and W('tgrp', m) == p), f'free of {p}, the group of CPU {j}'
        assert x['sh']['owes'] != p, f'free of {p}, counted for by CPU {j}'
        if j != k: assert p not in x['sh']['hand'], f'free of {p}, in the hand of CPU {j}'

def do_step(g, cpus, k, v, count, handed):
    """One step of CPU k, with the bookkeeping kept beside it and the
    checks made at events."""
    c = cpus[k]; pc = c['pc']; l = c['l']; sh = c['sh']
    ins = PROG[pc]; op = ins[0]
    W = lambda w, x: g.get((w, x), 0)
    ev_ = lambda e: ev(c, e)
    bump = (lambda n: count.__setitem__(n, count.get(n, 0) + 1)) if count is not None else (lambda n: None)
    if op == '.cas' and is_ref(ins[2], 'used') and W('used', l.get('np', 0)) == 0:
        sh['hand'].add(l['np'])
    if op == '.cas' and is_ref(ins[2], 'tused') and W('tused', l.get('nth', 0)) == 0:
        sh['thand'].add(l['nth'])
    if op == '.cas' and is_ref(ins[2], 'trun') and W('trun', l.get('a', 0)) == 1:
        sh['adopt'] = l['a']; bump('adopt')
    if op == '.assign' and ins[1] == 'th':
        sh['adopt'] = 0
        if ev_(ins[2]) == 0: sh['left'] = False
    if op == '.xchg' and is_ref(ins[2], 'used'):
        x = l.get(ref_var(ins[2]), 0)
        if handed is not None: freed(g, cpus, k, x, ref_var(ins[2]) == 'c')
        sh['hand'].discard(x)
        bump({'c': 'orphan_freed', 'p': 'parentless', 'z': 'reap'}[ref_var(ins[2])])
    if op == '.xchg' and is_ref(ins[2], 'tused'):
        x = l.get(ref_var(ins[2]), 0)
        assert W('tused', x) == 1, f'free of thread {x}, not allocated'
        for p in range(1, NPROC + 1):
            assert x not in chain(g, W('thr', p), 'gnext', NTHR) or W('used', p) == 0 or \
                p not in chain(g, W('all', 0), 'nall', NPROC), f'free of thread {x}, on the list of {p}'
        sh['thand'].discard(x)
    if op == '.store':
        r = ins[1]; val = ev_(ins[2])
        if is_ref(r, 'all') and ins[2] == ('.var', 'p'): sh['hand'].discard(l.get('p', 0))
        if (is_ref(r, 'all') or is_ref(r, 'nall')) and ins[2] == ('.var', 'zn'):
            sh['hand'].add(l.get('z', 0))
            if is_ref(r, 'nall'): bump('unlink_mid')
        if is_ref(r, 'sib') and ins[2] == ('.var', 'zn'): bump('reap_mid')
        if is_ref(r, 'nthr') and (ins[2] == ('.lit', 1) or ins[2][0] == '.add'):
            sh['owes'] = l.get('p', 0)
        if is_ref(r, 'thr') and ins[2] == ('.var', 'tj'):
            sh['owes'] = 0; sh['thand'].discard(l.get('tj', 0)); bump('join')
        if (is_ref(r, 'thr') or is_ref(r, 'gnext')) and ins[2] == ('.var', 'tn'):
            sh['left'] = True; sh['thand'].add(l.get('tj', 0))
            if is_ref(r, 'gnext'): bump('leave_mid')
        if is_ref(r, 'st') and val == ZOMBIE: bump('exit')
        if is_ref(r, 'par') and ins[2] == ('.var', 'ip'): bump('to_init')
        if is_ref(r, 'par') and ref_var(r) == 'c' and val == 0: bump('orphan')
        if is_ref(r, 'initp') and val == 0: bump('init_exit')
        if (is_ref(r, 'pid') or (is_ref(r, 'npid') and PROG[pc + 1][0] != '.store')) and handed is not None:
            assert l['id'] not in handed, f'id {l["id"]} handed out twice'
            handed.add(l['id'])
            bump('enter' if is_ref(r, 'pid') else 'thread')
    if op == '.assign' and ins[1] == 'nt' and ins[2][0] == '.sub':
        assert l.get('nt', 0) >= 1, 'thread_out of a group with no thread'
        bump('out')
    if op == '.label' and ins[1] == 'found':
        T = chain(g, W('all', 0), 'nall', NPROC)
        have = [p for p in T if W('pid', p) == l.get('want', 0)]
        q = l.get('q', 0)
        assert (have == [q]) if q != 0 else (have == []), f'find({l.get("want", 0)}) = {q}, table has {have}'
        bump('find_hit' if q != 0 else 'find_miss')
    step(g, c, v)

def run(seed, n, steps):
    rng = random.Random(seed)
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}, 'sh': new_shadow()} for i in range(n)]
    count = dict.fromkeys(('enter', 'thread', 'join', 'adopt', 'out', 'exit', 'to_init', 'orphan', 'orphan_freed',
                           'init_exit', 'parentless', 'reap', 'reap_mid', 'find_hit', 'find_miss', 'stable',
                           'unlink_mid', 'leave_mid', 'forest3'), 0)
    handed = set()
    stalled, until = -1, 0
    worst = 0
    for t in range(steps):
        if g.get(('all', 0), 0) == 0 and count['enter'] > 0 and not any(holds(x) for x in cpus) \
                and all(g.get(('tused', m), 0) == 0 for m in range(1, NTHR + 1)):
            break                                     # every group and thread is gone: nothing more can happen
        if t >= until:
            stalled = rng.randrange(n) if rng.random() < 0.5 else -1
            until = t + rng.randrange(50, 600)
        k = rng.randrange(n)
        if k == stalled:
            continue
        c = cpus[k]; pc = c['pc']; l = c['l']
        ins = PROG[pc]
        v = 0
        if ins[0] == '.choose':
            if ins[1] == 'op': v = rng.choice((0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4))
            elif ins[1] == 'want':
                v = rng.randrange(l.get('wb', 0) + 3)
                if rng.random() < 0.5: v = g.get(('pid', rng.randrange(1, NPROC + 1)), 0)
            else: v = rng.randrange(6)
        was_body = body(pc)
        do_step(g, cpus, k, v, count, handed)
        hs = [j for j in range(n) if holds(cpus[j])]
        assert len(hs) <= 1, f'two CPUs hold proc_lock: {hs}'
        own = g.get(('owner', 1), 0)
        assert own == (hs[0] + 1 if hs else 0), f'owner word {own}, holders {hs}'
        for x in cpus: assert x['pc'] not in DEAD, f'bad path at {x["pc"]}: {PROG[x["pc"]]}'
        if not any(body(x['pc']) for x in cpus):
            T = stable(g, cpus)
            check_views(g, cpus)
            count['stable'] += 1
            depth = lambda p: 0 if g.get(('par', p), 0) == 0 else 1 + depth(g[('par', p)])
            if any(depth(p) >= 2 for p in T): count['forest3'] += 1
        elif body(c['pc']) and not was_body:
            # just entered: the run to the release, alone
            T = chain(g, g.get(('all', 0), 0), 'nall', NPROC)
            g2, cpus2, m = dict(g), copy.deepcopy(cpus), 0
            while body(cpus2[k]['pc']):
                do_step(g2, cpus2, k, 0, None, None); m += 1
                assert m <= section_max(len(T)), f'section of {m} steps over a table of {len(T)}'
                assert cpus2[k]['pc'] not in DEAD, f'bad path at {cpus2[k]["pc"]}'
            assert cpus2[k]['pc'] in RELEASE
            stable(g2, cpus2)
            check_views(g2, cpus2)
            worst = max(worst, m)
    return count, worst

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
    total, worst = {}, 0
    for seed in range(runs):
        n = 1 + seed % 8
        count, w = run(seed, n, steps)
        worst = max(worst, w)
        for a, b in count.items(): total[a] = total.get(a, 0) + b
    print('events:', ' '.join(f'{a}={b}' for a, b in total.items()))
    print('section: longest run', worst, 'steps (bound', section_max(NPROC), 'on a full table)')
    zero = [a for a, b in total.items() if b == 0]
    assert not zero, f'never happened: {zero}'
    print('ok')

if __name__ == '__main__':
    main()
