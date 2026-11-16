# Copyright 2026 Pebblebed Management Company, LLC.
# The socket table's program on executions (HACKING.md, traps: check
# on executions before proving). The program is files/sock.lean's
# prog_eq literal, run by model/Sem.lean's semantics on random
# interleavings in which a CPU now and then stalls. The table has 3
# slots here, a sequence number is below 6 and a mask below 4, so
# that slots are reused and notifications collide within a few
# steps; the program's text is otherwise as the Lean has it.
#
# Checked after every step, of what files/sock_wake.lean,
# sock_inv.lean and sock_cover.lean prove:
#   wakeup     a waiter in sleepq_wait whose wait word is still what
#              it read has the slot's word still the one it sleeps
#              on, or a wake is on its way: some CPU has changed the
#              word and not yet counted the wait word up.
#   stale      the word changes only by a notification's exchange
#              from an older sequence to its own sequence and mask,
#              by a creator's reset to 0, or to SOCK_DEAD; a dead
#              word of a published socket stays dead.
#   exact      a notification's exchange lands on a slot whose `st`
#              is the id it names, 0 or SOCK_CLAIM, and never while
#              a creator is past its look at the pins (a ledger
#              beside the run: every word of a published socket since
#              its reset was written for its id or is dead).
#   fresh      an id is published once (the ledger of ids).
#   cover      on a table that is down, every published socket's word
#              is dead, or the abort's scan has not passed it, or its
#              creator has not yet looked at `down` or is about to
#              kill it.
#   by pc      the invariants as the proofs state them.
#   counted    the runs did the things.
#
# Mutants, each of which must fail:
#   nopin      the creator does not look at the pins: `exact` fails
#              (a late notification lands in the next socket).
#   nodown     the creator does not look at `down`: `cover` fails.
#   nostale    a notification does not compare sequences: `stale`.
#   noreload   the waiter reads the word before its wait word:
#              `wakeup` fails.
#
# From the root:  python3 files/sock_sim.py [runs]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T

SM = 3
KW = 4
SQB = 6
DEAD = 1000
CLAIM = 1


def resize(t):
    if isinstance(t, tuple):
        if t[0] == '.sym' and t[1] == 'NETSOCK_SOCK_MAX': return ('.sym', t[1], SM)
        if t[0] == '.sym' and t[1] == 'SOCK_SEQ_STEP': return ('.sym', t[1], KW)
        if t[0] == '.sym' and t[1] == 'SOCK_DEAD': return ('.sym', t[1], DEAD)
        return tuple(resize(x) for x in t)
    return t


PROG0 = [resize(i) for i in T.load_prog(os.path.join(HERE, 'sock.lean'))]
UNREACH = (24, 42, 50, 62, 78, 91)


def find(prog, pred):
    out = [pc for pc, ins in enumerate(prog) if pred(pc, ins)]
    assert len(out) == 1, out
    return out[0]


def nopin(prog):
    out = list(prog)
    pc = find(prog, lambda pc, i: i[0] == '.load' and i[1] == 'pi')
    out[pc] = ('.assign', 'pi', ('.var', 'po'))
    return out


def nodown(prog):
    out = list(prog)
    pc = find(prog, lambda pc, i: i[0] == '.load' and i[1] == 'd')
    out[pc] = ('.assign', 'd', ('.lit', 0))
    return out


def nostale(prog):
    out = list(prog)
    pc = find(prog, lambda pc, i: i[0] == '.br' and i[1] == ('.lt', ('.var', 'w'), ('.var', 'lo')))
    out[pc] = ('.br', ('.lt', ('.var', 'w'), ('.lit', DEAD)), prog[pc][2])
    return out


def noreload(prog):
    """The waiter's two loads the other way round."""
    out = list(prog)
    a = find(prog, lambda pc, i: i[0] == '.load' and i[1] == 'sq')
    assert prog[a + 1][0] == '.load' and prog[a + 1][1] == 'w'
    out[a], out[a + 1] = prog[a + 1], prog[a]
    return out


def L(c, x): return c['l'].get(x, 0)


def step_sc(prog, g, c, val):
    buf = []
    T.exec_tso(prog, g, buf, c, val)
    for e in buf:
        g[e[0]] = e[1]


def owes(c):
    return c['pc'] in (13, 21, 58, 99) or (c['pc'] == 57 and L(c, 'old') == L(c, 'w'))


def inside(c):
    pc = c['pc']
    return 45 <= pc <= 47 or 51 <= pc <= 59 or pc in (63, 64, 67)


def checked(c):
    pc = c['pc']
    return (pc == 46 and L(c, 't') == L(c, 'id')) or 51 <= pc <= 59 or pc in (63, 64, 67)


def ownc(c):
    pc = c['pc']
    return (pc == 8 and L(c, 'old') == 0) or 9 <= pc <= 17 or pc == 25


def quiet(c):
    pc = c['pc']
    return (pc == 11 and L(c, 'pi') == L(c, 'po')) or 12 <= pc <= 17


def held(c):
    pc = c['pc']
    if 18 <= pc <= 23 or pc == 29: return L(c, 'r')
    if pc == 32: return L(c, 'id')
    if pc == 33 or 4 <= pc <= 28: return 0
    return L(c, 'mine')


def owns(c):
    if ownc(c): return L(c, 'i') + 1
    h = held(c)
    return h % SM + 1 if h != 0 else 0


def abp(c, i):
    pc = c['pc']; ci = L(c, 'i')
    return pc == 96 or (pc in (97, 98, 101) and ci <= i) or (pc in (99, 100) and ci < i)


def crp(c, i):
    pc = c['pc']
    return L(c, 'i') == i and (pc == 18 or (pc == 19 and L(c, 'd') != 0) or pc == 20)


class Model:
    def __init__(self, prog, n, rng):
        self.prog, self.n, self.rng = prog, n, rng
        self.g = {}
        self.cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
        self.pub = set()                    # every id ever published
        self.life = [None] * SM             # slot i: the id whose word it holds, since its reset
        self.count = dict(steps=0, alloc=0, full=0, backoff=0, free=0, taken=0, stale=0,
                          enoent=0, late=0, retry=0, sleep=0, woken=0, intr=0, changed=0,
                          abort=0, selfkill=0, deadkept=0, lowid=0)

    def gw(self, name, i=0): return self.g.get((name, i), 0)

    def step(self, k):
        c = self.cpus[k]; pc = c['pc']; ins = self.prog[pc]; h = ins[0]; cnt = self.count
        cnt['steps'] += 1
        g = self.gw
        val = 0
        if h == '.choose':
            x = ins[1]
            if x == 'op': val = self.rng.choice((0, 0, 0, 1, 1, 1, 1, 2, 2, 3 if self.rng.random() < 0.02 else 4))
            elif x == 'id':
                r = self.rng.random()
                live = [g('st', i) for i in range(SM) if g('st', i) >= SM]
                if r < 0.6 and live: val = self.rng.choice(live)
                elif r < 0.8 and self.pub: val = self.rng.choice(sorted(self.pub))
                else: val = self.rng.randrange(SM * 6)
            elif x == 'sq': val = self.rng.randrange(1, SQB)
            elif x == 'm': val = self.rng.randrange(KW)
            elif x == 'i': val = self.rng.randrange(SM)
            elif x == 'w0':
                val = g('word', L(c, 'i')) if self.rng.random() < 0.8 else self.rng.randrange(SQB * KW)
            elif x == 'sg': val = 1 if self.rng.random() < 0.01 else 0
        ci = L(c, 'i')
        words = [g('word', i) for i in range(SM)]
        sts = [g('st', i) for i in range(SM)]
        quiet_on = [any(quiet(d) and L(d, 'i') == i for d in self.cpus) for i in range(SM)]
        step_sc(self.prog, self.g, c, val)
        for i in range(SM):
            now = g('word', i)
            if now == words[i]:
                continue
            assert i == ci, ('stale: another slot', pc)
            if pc == 56:
                lo = L(c, 'sq') * KW
                assert words[i] < lo and now == lo + L(c, 'm'), ('stale: not newer', pc, words[i], now)
                assert words[i] != DEAD, ('stale: a dead word revived', pc)
                assert sts[i] in (L(c, 'id'), 0, CLAIM), ('exact: another socket', pc, sts[i], L(c, 'id'))
                assert not quiet_on[i], ('exact: after the creator looked', pc)
                if sts[i] != L(c, 'id'): cnt['late'] += 1
                else: cnt['taken'] += 1
                assert self.life[i] in (None, L(c, 'id')), ('exact: ledger at the write', pc, self.life[i])
            elif pc == 12:
                assert now == 0 and sts[i] == CLAIM, ('stale: reset', pc)
            else:
                assert pc in (20, 98) and now == DEAD, ('stale: who', pc)
        if pc == 56 and L(c, 'old') != L(c, 'w'): cnt['retry'] += 1
        if pc == 12: self.life[ci] = 'reset'
        if pc == 25: self.life[ci] = None
        if pc == 17:
            r = L(c, 'r')
            assert r not in self.pub and r >= SM and r % SM == ci, ('fresh', r)
            self.pub.add(r); cnt['alloc'] += 1
            assert self.life[ci] == 'reset', ('exact: the word at publication', self.life[ci])
            self.life[ci] = r
        if pc == 32: cnt['free'] += 1; self.life[L(c, 'id') % SM] = None
        if pc == 6 and c['pc'] == 29: cnt['full'] += 1
        if pc == 25: cnt['backoff'] += 1
        if pc in (40, 48):
            cnt['enoent'] += 1
            if pc == 40: cnt['lowid'] += 1
        if pc == 64: cnt['stale'] += 1
        if pc == 64 and g('word', ci) == DEAD: cnt['deadkept'] += 1
        if pc == 75 and c['pc'] == 79: cnt['sleep'] += 1
        if pc == 81 and c['pc'] == 88 and L(c, 'ws') != 3: cnt['woken'] += 1
        if pc == 89: cnt['intr'] += 1
        if pc == 76: cnt['changed'] += 1
        if pc == 95: cnt['abort'] += 1
        if pc == 20: cnt['selfkill'] += 1

    def check(self):
        g = self.gw
        down = g('down')
        for i in range(SM):
            st = g('st', i)
            assert g('pin', i) == g('pout', i) + sum(1 for c in self.cpus if inside(c) and L(c, 'i') == i), 'pins'
            if st >= SM:
                assert st % SM == i and st // SM <= g('ctr'), ('id', st)
                assert self.life[i] == st, ('exact: ledger', i, st, self.life[i])
                if down:
                    assert g('word', i) == DEAD or any(abp(c, i) for c in self.cpus) \
                        or any(crp(c, i) for c in self.cpus), ('cover', i)
        for a in self.cpus:
            for b in self.cpus:
                if a is not b and owns(a) != 0:
                    assert owns(a) != owns(b), ('excl', a['pc'], b['pc'])
        for c in self.cpus:
            pc = c['pc']; i = L(c, 'i'); sq = L(c, 'sq'); w = L(c, 'w')
            assert pc not in UNREACH, ('unreachable', pc)
            debt = any(owes(d) and L(d, 'i') == i for d in self.cpus)
            if 79 <= pc <= 87 and L(c, 'ws') != 3 and g('wseq', i) == sq:
                assert g('word', i) == L(c, 'w0') or debt, ('wakeup', pc)
            if 74 <= pc <= 87: assert sq <= g('wseq', i), ('sqle', pc)
            if 75 <= pc <= 87: assert g('wseq', i) != sq or g('word', i) == w or debt, ('sl', pc)
            if 79 <= pc <= 87: assert w == L(c, 'w0'), ('weq', pc)
            if ownc(c): assert g('st', i) == CLAIM and i < SM, ('claim', pc)
            if 10 <= pc <= 11: assert L(c, 'po') <= g('pout', i), ('po', pc)
            if quiet(c): assert not any(checked(d) and L(d, 'i') == i for d in self.cpus), ('quiet', pc)
            h = held(c)
            if h != 0: assert g('st', h % SM) == h and h >= SM, ('held', pc)
            if 4 <= pc <= 28: assert L(c, 'mine') == 0, ('mine0', pc)
            if 5 <= pc <= 16 or 25 <= pc <= 28: assert L(c, 'r') == 0, ('r0', pc)
            if 15 <= pc <= 15: assert L(c, 't') < g('ctr'), ('tk', pc)
            if 16 <= pc <= 17: assert 1 <= L(c, 't') <= g('ctr'), ('tk', pc)
            if pc == 17: assert L(c, 'r') == L(c, 't') * SM + i, ('rid', pc)
            if 43 <= pc <= 67: assert L(c, 'id') >= SM, ('idge', pc)
            if 44 <= pc <= 67: assert i == L(c, 'id') % SM, ('islot', pc)
            if checked(c): assert g('st', i) in (L(c, 'id'), 0, CLAIM), ('k1', pc)
            if 38 <= pc <= 67: assert sq < SQB, ('sqb', pc)
            if 39 <= pc <= 67: assert L(c, 'm') < KW, ('mb', pc)
            if 52 <= pc <= 67: assert L(c, 'lo') == sq * KW, ('lo', pc)
            if 53 <= pc <= 67: assert L(c, 'nw') == L(c, 'lo') + L(c, 'm'), ('nw', pc)
            if 56 <= pc <= 57: assert w < L(c, 'lo'), ('wlt', pc)


def run(prog, rng, n, steps):
    m = Model(prog, n, rng)
    stall = {}
    for _ in range(steps):
        k = rng.randrange(n)
        if stall.get(k, 0) > 0:
            stall[k] -= 1; continue
        if rng.random() < 0.01: stall[k] = rng.randrange(150)
        m.step(k)
        m.check()
    return m.count


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    tot = {}
    for seed in range(runs):
        rng = random.Random(seed)
        cnt = run(PROG0, rng, rng.choice((1, 2, 3, 4, 5)), 6000)
        for a, b in cnt.items(): tot[a] = tot.get(a, 0) + b
    for a in tot:
        assert tot[a] > 0, ('counted', a, tot)
    print('sock_sim: %d runs agree' % runs, tot)
    for name, mut, kinds in (('nopin', nopin, ('exact', 'quiet', 'k1')),
                             ('nodown', nodown, ('cover',)),
                             ('nostale', nostale, ('stale', 'wlt')),
                             ('noreload', noreload, ('wakeup', 'sl', 'sqle'))):
        bad = mut(PROG0); caught = 0
        for seed in range(runs):
            rng = random.Random(seed)
            try:
                run(bad, rng, rng.choice((2, 3, 4, 5)), 6000)
            except AssertionError as ex:
                what = ex.args[0][0] if isinstance(ex.args[0], tuple) else ex.args[0]
                if any(str(what).startswith(k) for k in kinds): caught += 1
                else: raise
        assert caught > 0, '%s: not found' % name
        print('sock_sim: %s fails in %d of %d runs' % (name, caught, runs))


if __name__ == '__main__':
    main()
