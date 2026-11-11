# Copyright 2026 Pebblebed Management Company, LLC.
# The scan that reads a thread's effective priority, on executions
# (PLAN.md, "Lending", (a) and (d); concurrency/lend.lean; HACKING.md:
# try a statement on executions before proving it). Turnstiles lend
# and stop lending by lend.lean's two procedures, an instruction at a
# time, while scanners read back[t][p] and lent[t][p] for p = 0, 1,
# ... below a base and return the first level at which the two
# differ, or the base. The scan is not a snapshot: the words move
# under it. What is checked of every scan that returns r for thread t
# and base b:
#   upper: r = b, or level r was lent to t at some instant between
#          the scan's two reads of level r (so: never better than the
#          base or a level lent at some instant of the scan);
#   lower: no level q < r was lent to t at every instant from the
#          scan's first read to its return (never worse than a level
#          lent throughout).
# "Lent" at an instant is back[t][p] < lent[t][p] in memory then.
# The order of the two reads matters, and the script shows it: with
# `back` read first both hold; with `lent` read first (`--lent-first`)
# the lower bound fails, a level lent throughout being read as equal
# when one lending ends and another begins between the reads. From
# the repository root:
#   python3 concurrency/lend_scan_sim.py [runs] [--lent-first]
import random, sys

NPRIO, NT = 4, 3

class Bad(Exception):
    pass

def lent_now(g, t, p):
    return g['back'][t][p] < g['lent'][t][p]

def run(seed, steps, lent_first, stats):
    rnd = random.Random(seed)
    nts, nsc = rnd.randint(1, 4), rnd.randint(1, 3)
    g = {'lent': [[0] * NPRIO for _ in range(NT + 1)],
         'back': [[0] * NPRIO for _ in range(NT + 1)]}
    # a turnstile: inheritor, level, and the instructions it has left
    ts = [{'inh': 0, 'e': 0, 'todo': []} for _ in range(nts)]
    sc = [None] * nsc
    def notify():
        """After every write: each scan in flight notes what is lent."""
        for s in sc:
            if s is None:
                continue
            for q in range(s['b']):
                if lent_now(g, s['t'], q):
                    if s['p'] == q and s['half']:
                        s['seen'] = True
                else:
                    s['always'][q] = False
    for _ in range(steps):
        if rnd.random() < 0.6:
            u = ts[rnd.randrange(nts)]
            if not u['todo']:
                if u['inh'] == 0:
                    t, p = rnd.randint(1, NT), rnd.randrange(NPRIO)
                    u['todo'] = [('lent', t, p), ('e', p), ('inh', t)]
                elif rnd.random() < 0.5:
                    p = rnd.randrange(NPRIO)
                    if p < u['e']:      # a better level: new before old
                        u['todo'] = [('lent', u['inh'], p), ('e', p), ('back', u['inh'], u['e'])]
                else:
                    u['todo'] = [('inh', 0), ('back', u['inh'], u['e'])]
                continue
            op = u['todo'].pop(0)
            if op[0] in ('lent', 'back'):
                g[op[0]][op[1]][op[2]] += 1
            else:
                u[op[0]] = op[1]
            notify()
        else:
            i = rnd.randrange(nsc)
            s = sc[i]
            if s is None:
                t, b = rnd.randint(1, NT), rnd.randint(0, NPRIO)
                sc[i] = {'t': t, 'b': b, 'p': 0, 'half': False, 'first': 0, 'seen': False,
                         'always': [lent_now(g, t, q) for q in range(b)]}
                continue
            t, p = s['t'], s['p']
            if p >= s['b']:
                finish(s, s['b'], stats)
                sc[i] = None
            elif not s['half']:
                s['first'] = g['lent' if lent_first else 'back'][t][p]
                s['half'] = True
                s['seen'] = lent_now(g, t, p)
            else:
                second = g['back' if lent_first else 'lent'][t][p]
                if second != s['first']:
                    if not s['seen']:
                        raise Bad(f'seed {seed}: upper: level {p} of thread {t} never lent '
                                  f'between the reads')
                    finish(s, p, stats)
                    sc[i] = None
                else:
                    s['p'] += 1
                    s['half'] = False

def finish(s, r, stats):
    for q in range(r):
        if s['always'][q]:
            raise Bad(f'lower: returned {r} with level {q} of thread {s["t"]} lent throughout')
    stats['scans'] += 1
    stats['lentres'] += r < s['b']
    stats['moved'] += any(not a for a in s['always'][:r]) and r > 0

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    lent_first = '--lent-first' in sys.argv
    runs = int(args[0]) if args else 200
    stats = {'scans': 0, 'lentres': 0, 'moved': 0}
    for r in range(runs):
        run(5000 + r, 4000, lent_first, stats)
    if 0 in stats.values():
        raise Bad(f'an event the checks are about never happened: {stats}')
    print(f'{runs} runs, {stats["scans"]} scans, {stats["lentres"]} returned a lent level, '
          f'{stats["moved"]} passed a level that was lent at some instant: both bounds held')

if __name__ == '__main__':
    main()
