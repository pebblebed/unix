# Copyright 2026 Pebblebed Management Company, LLC.
# The pc map of the joined program's last part (the arms on the round's
# end: sys_dup, sys_fcntl, sys_pipe2's three) onto files/fdg.lean's
# program, which files/calls_fdg.lean has as the literal `phiTail`.
# The two listings are walked together from the round's second choice:
# an instruction equal to fdg.lean's at the place reached is a match
# and its successors go to that instruction's; one that writes only a
# local fdg.lean's program has not stays where it is; a jump goes with
# fdg.lean's jump or stays, whichever the places its target is reached
# from allow; a ghost after a put stands for fdg.lean's jump there. The
# four instructions that are none of these are printed last, by kind:
# they are files/calls_fdg_tab.lean's named places for these calls, and
# that file's check (`cls`, by evaluation) is what the map is held to.
#
# The listings: in a scratch file that imports files.calls_fdg,
#   #eval IO.println (progEqSource Files.Fdg.progP)
#   #eval IO.println (progEqSource Files.CallsFdg.prog)
# each output to a file; then, with the pc of the joined program's
# second `choose "op"` (where the last part begins),
#   python3 files/calls_fdg_phi.py <fd listing> <joined listing> <pc>
# prints the map's last part, to paste as `phiTail`.
import re, sys
def parse(path, which=0):
    progs, cur = [], None
    for ln in open(path):
        m = re.match(r'\s*(\..*?),?\s+-- (\d+)\s*$', ln)
        if ln.startswith('theorem') or ln.startswith('def '):
            cur = []; progs.append(cur)
        elif m:
            assert int(m.group(2)) == len(cur); cur.append(m.group(1))
    return progs[which]
def kind(i): return i.split()[0]
def tgt(i): return int(i.split()[-1])
def cond(i): return i[len('.br '):i.rindex(' ')]
KEPT = set('_ bx cloexec cmd e f fa fb fd fdt fl ge gf go gr gv hf i j kA kB kRd kT kWr l me minfd n newfd nf ns nsl nt of ok old oldfd on op os ov pf pr pt r ra rb rf rv s self sk sl sn src tab two'.split())
def wlocal(i):
    m = re.match(r'\.(assign|load|choose|cas|xchg|fetchAdd) "([^"]*)"', i)
    return m.group(2) if m else None
def run(conc, absp, start, lo):
    phi, named, work, defer, soft = {}, {}, [start], [], []
    def find(pat):
        r = [i for i, x in enumerate(absp) if i >= start[1] and re.match(pat, x)]
        assert len(r) == 1, (pat, r); return r[0]
    CMD = find(r'\.choose "cmd"'); PA = find(r'\.choose "rf"')
    INST = PA + 10
    assert 'F_DUPFD' in absp[PA + 9] and 'ERR(EMFILE)' in absp[INST]
    def setphi(p, a):
        if p < lo: return False
        if p in phi:
            assert phi[p] == a, (p, phi[p], a, conc[p]); return False
        phi[p] = a; return True
    def push(p, a): work.append((p, a))
    def drain():
        while work:
            p, a = work.pop()
            if not setphi(p, a): continue
            c, x = conc[p], absp[a]
            kc, kx = kind(c), kind(x)
            if kc == '.br':
                cd = cond(c)
                if kx == '.br' and cond(x) == cd:
                    push(p + 1, a + 1); push(tgt(c), tgt(x))
                elif kx == '.br':
                    named[p] = 'brEq'; push(p + 1, a + 1); soft.append((p, a))
                elif '"kind"' in cd:
                    push(p + 1, a); push(tgt(c), a)
                else: raise Exception((p, a, c, x))
            elif kc == '.jmp':
                if kx == '.jmp': defer.append((p, a))
                else: push(tgt(c), a)
            elif c == x:
                push(p + 1, a + 1)
            elif c == '.assign "g_" (.lit 0)' and kx == '.jmp':
                push(p + 1, tgt(x))
            elif c == '.assign "cmd" (.lit 0)' and a == CMD:
                named[p] = 'cmd0'; push(p + 1, a + 1)
            elif c == '.assign "rf" (.lit 0)' and a == PA:
                named[p] = 'dupPa'; push(p + 1, INST)
            else:
                w = wlocal(c)
                assert w is not None, (p, a, c, x)
                if w in KEPT:
                    assert re.match(r'\.assign "\w+" \(\.var "k\w+"\)$', c), (p, a, c, x)
                    named[p] = 'same'
                push(p + 1, a)
    def chain(P, q):
        n = 0
        while kind(P[q]) == '.jmp' and n < 50: q = tgt(P[q]); n += 1
        return n
    drain()
    while defer or soft:
        prog = False
        for (p, a) in list(defer):
            t, t2 = tgt(conc[p]), tgt(absp[a])
            if t < lo or t in phi:
                defer.remove((p, a)); prog = True
                if t >= lo: assert phi[t] in (t2, a), (p, a, t, phi[t], t2)
        for (p, a) in list(soft):
            t, t2 = tgt(conc[p]), tgt(absp[a])
            if t in phi:
                soft.remove((p, a)); prog = True
                if phi[t] != t2:
                    assert kind(absp[t2]) == '.jmp' and phi[t] == tgt(absp[t2]), (p, a, t, phi[t], t2)
                    named[p] = 'brEqJ'
        if prog: continue
        # a join several jumps reach: the one place all of them allow
        cands = {}
        for (p, a) in defer:
            t, t2 = tgt(conc[p]), tgt(absp[a])
            cands[t] = cands.get(t, {t2, a}) & {t2, a}
        for (p, a) in soft:
            t, t2 = tgt(conc[p]), tgt(absp[a])
            c2 = {t2} | ({tgt(absp[t2])} if kind(absp[t2]) == '.jmp' else set())
            if t in cands: cands[t] &= c2
        one = [(t, c) for t, c in cands.items() if len(c) == 1]
        if one:
            for t, c in one: push(t, next(iter(c)))
            drain(); continue
        if defer:
            p, a = defer.pop(0)
            t, t2 = tgt(conc[p]), tgt(absp[a])
            push(t, t2 if chain(conc, t) <= chain(absp, t2) else a)
        else:
            p, a = soft.pop(0); push(tgt(conc[p]), tgt(absp[a]))
        drain()
    return phi, named
def compute(listing, joined, lo, a0=741):
    absp = parse(listing, 0)
    conc = parse(joined, 0)
    phi, named = run(conc, absp, (lo, a0), lo)
    for q in range(lo, len(conc)):
        if q not in phi:   # an instruction no path reaches: beside its neighbour
            phi[q] = phi[q - 1] + 1
            assert kind(conc[q]) == kind(absp[phi[q]]) == '.jmp' and phi[tgt(conc[q])] == tgt(absp[phi[q]]), q
    by = {}
    for p, k in sorted(named.items()): by.setdefault(k, []).append(p)
    return [phi[p] for p in range(lo, len(conc))], by
if __name__ == '__main__':
    lo = int(sys.argv[3])
    t, by = compute(sys.argv[1], sys.argv[2], lo)
    print(t); print(by)
