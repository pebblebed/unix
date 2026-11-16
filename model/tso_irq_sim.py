# Copyright 2026 Pebblebed Management Company, LLC.
# The machine of model/TSOIrq.lean on executions (HACKING.md, traps:
# check on executions before proving): x86-TSO for the interrupt
# discipline, n CPUs, 2n agents (agent c is CPU c's thread level, agent
# n + c its interrupt level), and ONE store buffer per CPU, shared by
# its two levels. A load is forwarded from that buffer whichever level
# stored; a read-modify-write drains all of it; nothing is drained when
# a stub starts or ends.
#
# Beside the machine it keeps what the proof keeps: each buffered store
# tagged with the level that made it (a ghost), and a shadow machine in
# which every agent has a buffer of its own (model/TSO.lean's, the one
# concurrency/xcall_tso.lean and scheduler/wakebatch_tso.lean are
# theorems of). The shadow takes the same steps; before a shared
# read-modify-write it flushes the two levels' buffers in the order the
# shared buffer holds them. After every step: the two memories are
# equal, the shared buffer is an interleaving of the shadow's two, and
# every load read the same value in both. That is TSOIrq.lean's
# simulation, and it holds as long as no load is forwarded across
# levels, which is counted (`cross`) and must be zero.
#
# The clients (concurrency/xcall_tso_irq_sim.py and
# xcall2_tso_irq_sim.py; until X12g also
# scheduler/wakelist_tso_irq_sim.py, the whole-list drain's) give the
# program, the discipline and the checks of their theorems.
import re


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


def load_prog(path, consts=None, refs=None):
    """The `prog_eq` literal of a module, as tuples. `consts` gives the
    module's named numbers, `refs` its abbreviations of `Ref.at`."""
    consts = consts or {}; refs = refs or {}
    text = open(path).read()
    a = text.index('theorem prog_eq : prog =')
    b = text.index('decide', a)
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*\[?\s*(\.\w+.*?)\s*,?\s*(?:\] := by)?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1)); i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog), line
        prog.append(norm((toks[0],) + tuple(args), consts, refs))
    return prog


def norm(t, consts, refs):
    if not isinstance(t, tuple):
        return t
    if len(t) == 1 and t[0] in consts:
        return consts[t[0]]
    if t[0] in refs:
        return ('Ref.at', refs[t[0]], norm(t[1], consts, refs))
    return tuple(norm(x, consts, refs) for x in t)


def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    if h == '.mod': return ev(c, e[1]) % ev(c, e[2])
    if h == '.sub': return max(ev(c, e[1]) - ev(c, e[2]), 0)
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
    if r[0] == 'Ref.scalar':
        return (r[1], 0)
    assert r[0] == 'Ref.at', r
    return (r[1], ev(c, r[2]))


RMW = ('.fetchAdd', '.cas', '.xchg', '.fence')


def buf_read(buf, g, key):
    for e in reversed(buf):
        if e[0] == key:
            return e[1]
    return g.get(key, 0)


def exec_tso(prog, g, buf, c, val, tag=None):
    """model/TSO.lean's execT on one buffer, in place. `tag` marks the
    stores (the shared machine's ghost). Returns the value a load read."""
    ins = prog[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1; read = None
    if h in RMW:
        for e in buf:
            g[e[0]] = e[1]
        del buf[:]
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load':
        read = buf_read(buf, g, ref(c, ins[2])); l[ins[1]] = read
    elif h == '.store':
        buf.append((ref(c, ins[1]), ev(c, ins[2]), tag))
    elif h == '.fetchAdd':
        k = ref(c, ins[2]); old = g.get(k, 0); g[k] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        k = ref(c, ins[2]); old = g.get(k, 0)
        if old == ev(c, ins[3]): g[k] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        k = ref(c, ins[2]); old = g.get(k, 0); g[k] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose': l[ins[1]] = val if val < ev(c, ins[2]) else 0
    elif h == '.br': nxt = c['pc'] + 1 if evc(c, ins[1]) else ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label', '.fence'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt
    return read


class Shared:
    """The shared-buffer machine with its ghost tags and its shadow."""

    def __init__(self, prog, n, shadow=True):
        self.prog, self.n = prog, n
        self.g = {}
        self.cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(2 * n)]
        self.buf = [[] for _ in range(n)]
        self.shadow = shadow
        if shadow:
            self.g2 = {}
            self.cpus2 = [{'pc': 0, 'id': i, 'l': {}} for i in range(2 * n)]
            self.buf2 = [[] for _ in range(2 * n)]
        # what happened, so a run that never tried the thing is seen
        self.count = dict(steps=0, flushes=0, loads=0, fwd=0, cross=0, partner_at_load=0,
                          stub_starts_pending=0, stub_ends_pending=0, rmw_drains_other=0,
                          both_levels_pending=0)

    def view(self):
        g = dict(self.g)
        for b in self.buf:
            for e in b:
                g[e[0]] = e[1]
        return g

    def step(self, a, val):
        n = self.n; c = a % n; lvl = a // n; cpu = self.cpus[a]
        ins = self.prog[cpu['pc']]; h = ins[0]; buf = self.buf[c]; cnt = self.count
        cnt['steps'] += 1
        if lvl == 1 and cpu['pc'] == 0 and buf:
            cnt['stub_starts_pending'] += 1
        if h == '.load':
            key = ref(cpu, ins[2]); cnt['loads'] += 1
            if any(e[2] != lvl for e in buf): cnt['partner_at_load'] += 1
            hit = [e for e in buf if e[0] == key]
            if hit: cnt['fwd'] += 1
            if any(e[2] != lvl for e in hit): cnt['cross'] += 1
        if h in RMW and any(e[2] != lvl for e in buf):
            cnt['rmw_drains_other'] += 1
        if self.shadow and h in RMW:
            # the shadow flushes both levels' buffers in the shared order
            for e in buf:
                b2 = self.buf2[e[2] * n + c]
                assert b2 and b2[0] == e, 'shadow: not an interleaving'
                self.g2[e[0]] = e[1]; b2.pop(0)
        r = exec_tso(self.prog, self.g, buf, cpu, val, tag=lvl)
        if self.shadow:
            r2 = exec_tso(self.prog, self.g2, self.buf2[a], self.cpus2[a], val, tag=lvl)
            assert r == r2, ('a load read differently with a buffer of its own', a, ins, r, r2)
            assert cpu == self.cpus2[a]
        if lvl == 1 and cpu['pc'] == 0 and buf:
            cnt['stub_ends_pending'] += 1
        if len({e[2] for e in buf}) == 2:
            cnt['both_levels_pending'] += 1

    def flush(self, c):
        buf = self.buf[c]
        if not buf:
            return
        e = buf.pop(0); self.g[e[0]] = e[1]; self.count['flushes'] += 1
        if self.shadow:
            b2 = self.buf2[e[2] * self.n + c]
            assert b2 and b2[0] == e, 'shadow: flush out of order'
            b2.pop(0); self.g2[e[0]] = e[1]

    def check_shadow(self):
        """Memory is one; each shared buffer is an interleaving of the
        shadow's two (the tags say which)."""
        if not self.shadow:
            return
        assert self.g == self.g2, 'shadow: memory differs'
        for c in range(self.n):
            for lvl in (0, 1):
                assert [e for e in self.buf[c] if e[2] == lvl] == self.buf2[lvl * self.n + c], \
                    'shadow: not an interleaving'


def run(m, rng, steps, allowed, choose, after, pflush):
    """Random disciplined schedule. `allowed(m)` lists the agents that may
    step, `choose(m, a)` the value an agent's `choose` takes (None: do not
    step it now), `after(m)` the client's checks. Buffers are flushed with
    probability `pflush` a step, and a CPU's buffer now and then not at
    all for a few hundred steps."""
    hold = {}
    for _ in range(steps):
        if rng.random() < pflush:
            c = rng.randrange(m.n)
            if hold.get(c, 0) > 0:
                hold[c] -= 1
            else:
                m.flush(c)
                if rng.random() < 0.01: hold[c] = rng.randrange(400)
        else:
            a = rng.choice(allowed(m))
            v = choose(m, a)
            if v is None:
                continue
            m.step(a, v)
        m.check_shadow()
        after(m)
