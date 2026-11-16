# Copyright 2026 Pebblebed Management Company, LLC.
# The FUSE connection's program on executions (HACKING.md, traps:
# check on executions before proving). The program is files/fuse.lean's
# prog_eq literal, run by model/Sem.lean's semantics on random
# interleavings in which a CPU now and then stalls for hundreds of
# steps. FUSE_REQ_MAX is 3 here (and the phases and FUSE_UNIQ_STEP
# scaled with it), so that every slot is taken in a few steps; the
# program's text is otherwise as the Lean has it.
#
# The daemon is the adversary: a reply's unique id is a live request's,
# a live one with a phase added or taken away, one that was answered
# or forgotten, or noise; replies come in any order, twice, or never;
# any CPU aborts at any moment; a sender's thread is dying whenever
# the run says so.
#
# Checked, of the run (a ledger of every request beside it):
#   one reader   a request is claimed by at most one reader.
#   one answer   a reply's claim succeeds only on a request that was
#                read, is awaited and has the reply's id; at most once.
#   freed once   a request's slot is freed exactly once, by the party
#                its phase gives it to: its sender (answered, aborted,
#                interrupted before or after it was read), the reader
#                of a request that expects no reply, the abort or the
#                sender of one still queued.
#   result       a sender that returns a reply was answered once; one
#                that returns ENOTCONN was not, on an aborted
#                connection; EINTR only when dying.
#   fresh        a ticket is drawn once.
# and after every step, of the state, what files/fuse_inv.lean proves:
#   wakeup       a sender in its wait whose sequence word is still
#                what it read, its slot's word no longer what it
#                loaded, has a wake on its way; a reader in its wait
#                likewise, with a request queued or the connection
#                aborted.
#   abort        on an aborted connection every slot queued or with
#                the daemon has a CPU on it (the abort's scan, or the
#                sender or reader that put it there and will look at
#                the abort word).
#   orphan       a word that is not free has the CPU that frees it:
#                its sender, the sender filling it, or the reader of
#                a request that expects no reply.
#   by pc        the invariant's clauses as the proof states them.
#   counted      the runs did the things.
#
# Mutants, each of which must fail: `nocheck` (fuse_reply without its
# test that the id has no phase in it), `norecheck` (the sender does
# not look at the abort word after queueing), `noreload` (the reader
# sleeps on a sequence word read after its scan).
#
# From the root:  python3 files/fuse_sim.py [runs]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T

RM = 3
K = 16 * RM
FILL, PEND, PENDN, READ, READN, SENT, ANSW, DONE, DONEA = (p * RM for p in range(1, 10))
SYMS = {'FUSE_REQ_MAX': RM, 'FUSE_UNIQ_STEP': K, 'FUSE_FILL': FILL, 'FUSE_PEND': PEND,
        'FUSE_PENDN': PENDN, 'FUSE_SENT': SENT, 'FUSE_ANSW': ANSW, 'FUSE_DONE': DONE,
        'FUSE_DONEA': DONEA, 'FUSE_TO_READ': READ - PEND, 'FUSE_PEND_TO_SENT': SENT - PEND,
        'FUSE_PEND_TO_DONEA': DONEA - PEND, 'FUSE_SENT_TO_DONEA': DONEA - SENT}
ENOTCONN = 2 ** 64 - 107
EINTR = 2 ** 64 - 4
INFLIGHT = (PEND, READ, SENT, ANSW, DONE, DONEA)


def resize(t):
    if isinstance(t, tuple):
        if t[0] == '.sym' and t[1] in SYMS: return ('.sym', t[1], SYMS[t[1]])
        return tuple(resize(x) for x in t)
    return t


PROG0 = [resize(i) for i in T.load_prog(os.path.join(HERE, 'fuse.lean'))]
assert len(PROG0) == 219


def nocheck(prog):
    out = list(prog); assert out[157][0] == '.br'
    out[157] = ('.jmp', 161)
    return out


def norecheck(prog):
    out = list(prog); assert out[39] == ('.load', 'ab', ('Ref.scalar', 'abort'))
    out[39] = ('.assign', 'ab', ('.lit', 0))
    return out


def noreload(prog):
    """The reader's sequence word loaded after the scan: 126 is the
    scan's end, and the armed path reads it there."""
    out = list(prog); assert out[127][0] == '.assign' and out[127][1] == 'ws'
    out[127] = ('.load', 'sq', ('Ref.scalar', 'rseq'))
    return out


def L(c, x): return c['l'].get(x, 0)


def step_sc(prog, g, c, val):
    buf = []
    T.exec_tso(prog, g, buf, c, val)
    assert not buf, 'a plain store'


def base(c): return L(c, 'u') * K + K + L(c, 'i')


def owesR(c): return c['pc'] in (36, 38, 172)


def owesS(c, x):
    pc = c['pc']; st = L(c, 'st'); old = L(c, 'old'); uq = L(c, 'uq')
    return L(c, 'i') == x and (
        (pc == 102 and old == st) or pc in (103, 104) or (pc == 108 and old == st + SENT - PEND)
        or pc == 109 or (pc == 162 and old == uq + SENT) or pc in (166, 167, 168)
        or (pc == 181 and old == st) or pc == 182 or (pc == 187 and old == st) or pc == 188)


def holdF(c):
    pc = c['pc']
    return (pc == 15 and L(c, 'old') == 0) or pc == 16 or \
        (L(c, 'got') != 0 and pc in (11, 13, 17, 19, 20, 32)) or pc in (33, 34, 35, 37)


def sown(c):
    pc = c['pc']
    return (38 <= pc <= 40 and L(c, 'nr') == 0) or 48 <= pc <= 65 or \
        (pc == 66 and L(c, 'old') != L(c, 'st')) or 70 <= pc <= 81


def seen_done(c):
    pc = c['pc']
    st = L(c, 'st'); uq = L(c, 'uq')
    return (pc in (55, 59) and st in (uq + DONE, uq + DONEA)) or pc in (56, 57, 58, 60, 61, 62) or \
        (L(c, 'fin') != 0 and pc in (80, 52)) or pc == 81


def rown(c):
    pc = c['pc']
    return (pc in (102, 118) and L(c, 'old') == L(c, 'st')) or pc in (103, 119)


def wown(c):
    pc = c['pc']
    return (pc == 162 and L(c, 'old') == L(c, 'uq') + SENT) or pc in (166, 167)


def hold(c): return holdF(c) or seen_done(c) or rown(c) or wown(c)


def pend(w, x): return w % K in (PEND + x, PENDN + x)


def pend3(w, x): return w % K in (PEND + x, PENDN + x, SENT + x)


def cover(g, c, x):
    pc = c['pc']; i = L(c, 'i'); st = L(c, 'st'); uq = L(c, 'uq'); nr = L(c, 'nr'); ab = L(c, 'ab')
    w = g.get(('state', x), 0)
    if pc in (172, 173, 176) and L(c, 'old') == 0: return True
    if pc in (177, 178, 195) and i <= x: return True
    if 179 <= pc <= 194 and i < x: return True
    if pc in (179, 180, 185, 186, 191, 192) and x == i and w == st: return True
    if i == x and nr != 0 and w == uq + PENDN and \
            (pc in (36, 38, 39) or (ab != 0 and 40 <= pc <= 44)): return True
    if i == x and nr == 0 and w == uq + PEND and \
            (pc in (38, 39) or (ab != 0 and pc in (40, 48, 49))): return True
    if i == x and w == st + SENT - PEND and \
            (pc in (104, 105) or (ab != 0 and pc in (106, 107))): return True
    return False


class Model:
    def __init__(self, prog, n, rng):
        self.prog, self.n, self.rng = prog, n, rng
        self.g = {}
        self.cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(n)]
        self.req = {}            # unique -> record
        self.gone = []           # uniques freed
        self.tickets = set()
        self.aborted = False
        self.count = dict(steps=0, sent=0, sentn=0, taken=0, takenn=0, answered=0, enoent=0,
                          forged=0, late=0, twice=0, aborted=0, abort_done=0, intr_pend=0,
                          intr_sent=0, self_abort=0, self_abortn=0, reader_abort=0, ssleep=0,
                          rsleep=0, eagain=0, full=0, enotconn=0, enodev=0, eperm=0, pollin=0,
                          got_reply=0, cas_lost=0)

    def gw(self, name, i): return self.g.get((name, i), 0)

    def pick_uq(self):
        r = self.rng.random(); live = list(self.req)
        sent = [u for u, q in self.req.items() if q['read'] and not q['ans']]
        if sent and r < 0.45: return self.rng.choice(sent)
        r = self.rng.random()
        if live and r < 0.55:
            u = self.rng.choice(live)
            if r < 0.40: return u
            self.count['forged'] += 1
            return max(u + self.rng.choice((-2, -1, 1, 2, 3)) * RM, 0)
        if self.gone and r < 0.80:
            return self.rng.choice(self.gone)
        return self.rng.randrange(8 * K)

    def free(self, uq, how):
        q = self.req.pop(uq)
        assert q['freed'] == 0, ('freed once', uq)
        q['freed'] = 1; q['how'] = how
        self.gone.append(uq)
        if len(self.gone) > 50: self.gone.pop(0)

    def step(self, k):
        c = self.cpus[k]; pc = c['pc']; ins = self.prog[pc]; h = ins[0]; cnt = self.count
        cnt['steps'] += 1
        val = 0
        if h == '.choose':
            x = ins[1]
            if x == 'op':
                val = self.rng.choice((0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4, 5)) \
                    if self.rng.random() > self.pabort else 3
                if self.pabort > 0 and self.rng.random() < 0.3 and \
                        any(d['pc'] in (36, 37, 38, 39, 102, 103, 104, 105) for d in self.cpus):
                    val = 3                 # an abort aimed at a sender's or a reader's window
            elif x == 'nr': val = 1 if self.rng.random() < 0.25 else 0
            elif x == 'nb': val = 1 if self.rng.random() < 0.2 else 0
            elif x == 'sg': val = 1 if self.rng.random() < 0.02 else 0
            elif x == 'fat': val = 1 if self.rng.random() < 0.02 else 0
            elif x == 'uq': val = self.pick_uq()
            elif x == 'r': val = self.rng.randrange(1000)
        i = L(c, 'i'); st = L(c, 'st'); uq = L(c, 'uq')
        before = dict(self.g)
        step_sc(self.prog, self.g, c, val)
        old = L(c, 'old')
        w0 = before.get(('state', i), 0); w1 = self.gw('state', i)
        for key, a in self.g.items():
            if key[0] == 'state' and a != before.get(key, 0):
                assert key == ('state', i), ('a write to another slot', pc)
        # the ledger
        if pc == 9:
            u = L(c, 'u'); assert u not in self.tickets, 'fresh'; self.tickets.add(u)
        if pc == 14:
            if old == 0:
                b = base(c); assert b not in self.req and b not in self.gone, 'fresh'
                self.req[b] = dict(slot=i, read=0, ans=0, freed=0, nr=None, how=None, ab=False)
            else: cnt['cas_lost'] += 1
        if pc in (35, 37):
            self.req[uq]['nr'] = (pc == 35); cnt['sentn' if pc == 35 else 'sent'] += 1
        if pc in (101, 117) and old == st:
            q = self.req[st - (PEND if pc == 101 else PENDN)]
            assert q['read'] == 0 and q['nr'] == (pc == 117), ('one reader', pc)
            q['read'] = 1; cnt['taken' if pc == 101 else 'takenn'] += 1
        if pc == 119: self.free(st - PENDN, 'reader')
        if pc == 161:
            if old == uq + SENT:
                q = self.req.get(uq)
                assert q is not None and q['read'] == 1 and q['ans'] == 0 and not q['nr'] \
                    and q['slot'] == i, ('one answer', pc, uq)
                q['ans'] = 1; cnt['answered'] += 1
            else:
                cnt['enoent'] += 1
                if uq in self.gone: cnt['late'] += 1
                if uq in self.req and self.req[uq]['ans']: cnt['twice'] += 1
        if pc == 157 and c['pc'] == 158: cnt['enoent'] += 1
        if pc == 171:
            cnt['aborted'] += 1; self.aborted = True
        if pc == 177 and c['pc'] == 196: cnt['abort_done'] += 1
        if pc in (180, 186) and old == st:
            self.req[st - (PEND if pc == 180 else SENT)]['ab'] = True
        if pc == 192 and old == st: self.free(st - PENDN, 'abort')
        if pc == 107 and old == st + SENT - PEND:
            self.req[st - PEND]['ab'] = True; cnt['reader_abort'] += 1
        if pc == 44 and old == uq + PENDN:
            self.free(uq, 'sender'); cnt['self_abortn'] += 1
        if pc == 49 and old == uq + PEND:
            self.req[uq]['ab'] = True; cnt['self_abort'] += 1
        if pc == 65 and old == st:
            q = self.req[uq]; assert L(c, 'fat') != 0, 'result: EINTR of a thread not dying'
            cnt['intr_sent' if st == uq + SENT else 'intr_pend'] += 1
            self.free(uq, 'interrupted')
        if pc == 81:
            q = self.req[uq]; r = L(c, 'r')
            if st == uq + DONE:
                assert q['ans'] == 1 and not q['ab'], 'result: a reply not written'
                cnt['got_reply'] += 1
            else:
                assert st == uq + DONEA and q['ans'] == 0 and q['ab'] and r == ENOTCONN \
                    and self.aborted, 'result: ENOTCONN'
            self.free(uq, 'sender')
        if pc in (6, 28) or (pc == 43):
            assert self.aborted, 'result: ENOTCONN on a live connection'; cnt['enotconn'] += 1
        if pc == 94: assert self.aborted; cnt['enodev'] += 1
        if pc in (87, 153): cnt['eperm'] += 1
        if pc == 142: cnt['eagain'] += 1
        if pc == 20 and c['pc'] == 21: cnt['full'] += 1
        if pc == 73 and c['pc'] == 74: cnt['ssleep'] += 1
        if pc == 129 and c['pc'] == 130: cnt['rsleep'] += 1
        if pc == 214: cnt['pollin'] += 1

    def check(self):
        g = self.gw; G = self.g
        for u, q in self.req.items():
            w = g('state', q['slot'])
            assert w != 0 and w - (w % K - q['slot']) == u, ('ledger: a slot and its request', u, w)
        for x in range(RM):
            w = g('state', x)
            if w != 0:
                assert w % RM == x and (w % K) // RM in range(1, 10) and w // K >= 1, ('word', x, w)
                assert w - (w % K - x) in self.req, ('ledger: a word with no request', x, w)
        owedR = any(owesR(d) for d in self.cpus)
        for x in range(RM):
            ph = g('state', x) % K - x
            if ph in INFLIGHT:
                assert any(sown(d) and L(d, 'i') == x for d in self.cpus), ('orphS', x, ph)
            if ph == FILL:
                assert any(holdF(d) and L(d, 'i') == x for d in self.cpus), ('orphF', x)
            if ph == READN:
                assert any(rown(d) and L(d, 'i') == x for d in self.cpus), ('orphN', x)
        if g('abort', 0) != 0:
            for x in range(RM):
                if pend3(g('state', x), x):
                    assert any(cover(G, d, x) for d in self.cpus), ('abort', x, g('state', x))
        hs = [(L(d, 'i'), j) for j, d in enumerate(self.cpus) if hold(d)]
        assert len(set(x for x, _ in hs)) == len(hs), ('hexcl', hs)
        ts = [L(d, 'u') for d in self.cpus if 10 <= d['pc'] <= 81]
        assert len(set(ts)) == len(ts), 'tdist'
        for c in self.cpus:
            pc = c['pc']; i = L(c, 'i'); st = L(c, 'st'); uq = L(c, 'uq'); sq = L(c, 'sq')
            u = L(c, 'u'); got = L(c, 'got'); nr = L(c, 'nr'); armed = L(c, 'armed')
            old = L(c, 'old'); ab = L(c, 'ab'); fin = L(c, 'fin')
            w = g('state', i); B = u * K + K + i
            owedS = any(owesS(d, i) for d in self.cpus)
            assert pc not in (8, 25, 30, 47, 69, 89, 96, 114, 122, 139, 144, 155, 160, 165, 175), 'dead'
            # wakeup, as a property of the run
            if 71 <= pc <= 79 and g('seq', i) == sq and w != st:
                assert owedS, ('wakeup: a sender sleeps on a changed word with no wake owed', pc)
            if 127 <= pc <= 135 and armed != 0 and g('rseq', 0) == sq and \
                    (g('abort', 0) != 0 or any(pend(g('state', x), x) for x in range(RM))):
                assert owedR, ('wakeup: a reader sleeps on a queued request with no wake owed', pc)
            # by pc: the sender
            if 10 <= pc <= 81: assert u < g('ctr', 0), ('tkt', pc)
            if pc in (12, 14, 15, 18) or 21 <= pc <= 31: assert got == 0, ('g0', pc)
            if pc in (14, 15): assert i < RM, ('ilt14', pc)
            if holdF(c): assert i < RM and w == B + FILL, ('fillv', pc)
            if 34 <= pc <= 81: assert uq == B and i < RM, ('uqv', pc)
            if pc in (35, 36) or 41 <= pc <= 46: assert nr != 0, ('nrn', pc)
            if pc == 37 or 48 <= pc <= 81: assert nr == 0, ('nrz', pc)
            if sown(c): assert w - uq in INFLIGHT, ('sown', pc, w - uq)
            if seen_done(c): assert w == st and st in (uq + DONE, uq + DONEA), ('done', pc)
            if 53 <= pc <= 55 or pc == 59 or 63 <= pc <= 79: assert fin == 0, ('fz', pc)
            if 63 <= pc <= 79: assert st not in (uq + DONE, uq + DONEA), ('stnd', pc)
            if pc == 59: assert st != uq + DONE, ('st5', pc)
            if pc == 65: assert st in (uq + PEND, uq + SENT), ('sab', pc)
            if 54 <= pc <= 79: assert sq <= g('seq', i), ('sqleS', pc)
            if pc in (55, 59) or 63 <= pc <= 65 or 71 <= pc <= 79:
                assert g('seq', i) != sq or w == st or owedS, ('slS', pc)
            # the reader
            if 99 <= pc <= 124: assert i < RM, ('rilt', pc)
            if 101 <= pc <= 115: assert st % K == PEND + i, ('rpe', pc)
            if 117 <= pc <= 123: assert st % K == PENDN + i, ('rpn', pc)
            if pc == 116: assert st % K != PEND + i, ('rnp', pc)
            if rown(c): assert w == st + READ - PEND, ('rown', pc)
            if 126 <= pc <= 135: assert i >= RM, ('ige', pc)
            if 127 <= pc <= 135: assert armed != 0, ('arm', pc)
            if armed != 0 and (pc == 147 or 91 <= pc <= 140) and 84 <= pc <= 148:
                assert sq <= g('rseq', 0), ('sqleR', pc)
            if armed != 0 and g('rseq', 0) == sq and 84 <= pc <= 148:
                if (pc == 93 and ab == 0) or 97 <= pc <= 102 or 115 <= pc <= 118 or 123 <= pc <= 135:
                    assert g('abort', 0) == 0 or owedR, ('slRa', pc)
                if 98 <= pc <= 101 or 115 <= pc <= 117 or 123 <= pc <= 135 or \
                        (pc in (102, 118) and old != st):
                    for x in range(min(i, RM)):
                        assert not pend(g('state', x), x) or owedR, ('slRs', pc, x)
                if pc in (100, 101, 116, 117):
                    assert not pend(w, i) or w == st or owedR, ('slRc3', pc)
                if (pc in (102, 118) and old != st) or pc in (115, 123, 124):
                    assert not pend(w, i) or owedR, ('slRc2', pc)
            # the writer
            if pc == 157: assert i < RM, ('wi', pc)
            if 161 <= pc <= 168: assert i < RM and uq % K == i, ('wv', pc)
            if wown(c): assert w == uq + ANSW, ('wown', pc)
            # the abort
            if 178 <= pc <= 194: assert i < RM, ('ailt', pc)
            if 180 <= pc <= 184: assert st % K == PEND + i, ('ape', pc)
            if 186 <= pc <= 190: assert st % K == SENT + i, ('ase', pc)
            if 192 <= pc <= 193: assert st % K == PENDN + i, ('apn', pc)
            if pc in (185, 191): assert st % K != PEND + i, ('anp', pc)
            if pc == 191: assert st % K != SENT + i, ('ans', pc)


def run(prog, rng, n, steps, pabort):
    m = Model(prog, n, rng); m.pabort = pabort
    stall = {}
    for _ in range(steps):
        k = rng.randrange(n)
        if stall.get(k, 0) > 0:
            stall[k] -= 1; continue
        if rng.random() < 0.01: stall[k] = rng.randrange(300)
        c = m.cpus[k]                       # a sleeper mostly sleeps
        if (73 <= c['pc'] <= 79 and m.gw('seq', L(c, 'i')) == L(c, 'sq')
                or 129 <= c['pc'] <= 135 and m.gw('rseq', 0) == L(c, 'sq')) and rng.random() < 0.9:
            continue
        m.step(k)
        m.check()
    return m.count


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    tot = {}
    for seed in range(runs):
        rng = random.Random(seed)
        cnt = run(PROG0, rng, rng.choice((2, 3, 4, 5)), 20000, rng.choice((0.0, 0.0, 0.003, 0.02)))
        for a, b in cnt.items(): tot[a] = tot.get(a, 0) + b
    for a, b in tot.items():
        assert b > 0, ('counted', a, tot)
    print('fuse_sim: %d runs agree' % runs, tot)
    for name, mut, tags in (('nocheck', nocheck, ('one answer', 'wown', 'hexcl', 'sown', 'done', 'word', 'ledger', 'result', 'wv')),
                            ('norecheck', norecheck, ('abort',)),
                            ('noreload', noreload, ('wakeup', 'slR', 'sqleR'))):
        bad = mut(PROG0); caught = 0
        for seed in range(runs):
            rng = random.Random(seed)
            try:
                run(bad, rng, rng.choice((2, 3, 4, 5)), 20000, rng.choice((0.0, 0.0, 0.003, 0.02)))
            except AssertionError as ex:
                tag = ex.args[0][0] if isinstance(ex.args[0], tuple) else str(ex.args[0])
                assert any(str(tag).startswith(t) for t in tags), (name, ex.args)
                caught += 1
        assert caught > 0, name + ': not found'
        print('fuse_sim: %s fails in %d of %d runs' % (name, caught, runs))


if __name__ == '__main__':
    main()
