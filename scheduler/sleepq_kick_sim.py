# Copyright 2026 Pebblebed Management Company, LLC.
# The kick's retries have no bound in the number of threads (PLAN.md,
# X11c; scheduler/INVARIANTS.md, "What the cap on threads bounds"):
# a schedule of scheduler/sleepq.lean's program, three CPUs, on which
# one sleepq_kick goes round its loop as many times as asked.
#
# CPU 0's thread waits on a channel and stays asleep. CPU 1 kicks it.
# CPU 2 requeues it from the queue it is on to the other, again and
# again. The kick reads the thread's index (pc 287, then 323), and
# before it takes that queue's ticket (290) the requeue runs whole and
# moves the thread; the kick then takes the old queue's lock, reads
# the index again (296), finds it changed and goes round (324). Each
# round is one requeue by another CPU; nothing else is needed, so the
# rounds are as many as the requeues, and the cap on threads does not
# bound them. The sleeper is never woken: the requeue moves a marked
# thread like any other.
#
# The program and the invariant's clauses are sleepq_sim.py's, checked
# after every step of this schedule too. From the repository root:
#   python3 scheduler/sleepq_kick_sim.py [rounds]
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sleepq_sim as S

def run(rounds):
    g = {}
    cpus = [{'pc': 0, 'id': i, 'l': {}} for i in range(3)]
    steps = [0]

    def step(k, pick):
        c = cpus[k]
        ins = S.PROG[c['pc']]
        v = pick(c, ins[1]) if ins[0] == '.choose' else 0
        S.exec1(g, c, v)
        S.check(g, cpus)
        steps[0] += 1

    sqi = lambda: S.g_(g, 'sqi', 1)

    # The sleeper: wait(c = (0, 0)), no word, no timeout, not
    # interruptible, until it is on a list, blocked, and its queue's
    # lock served (pc 82, where the model's thread stands for one
    # switched out).
    def sleeper(c, x):
        return {'op': 0, 'c.a': 0, 'c.b': 0, 'word': 0, 'uaddr': 0, 'expected': 0,
                'ticks': 0, 'flags': 1}.get(x, 0)
    n = 0
    while not (sqi() != 0 and S.g_(g, 'state', 1) == S.BLOCKED and cpus[0]['pc'] == 82):
        step(0, sleeper); n += 1
        assert n < 2000, 'the sleeper did not block'

    # The kicker: kick(thread 1), up to its first read of the index.
    def kicker(c, x):
        return {'op': 3, 'kt': 0, 'kr': 0}.get(x, 0)
    while cpus[1]['pc'] != 288:
        step(1, kicker)
    assert cpus[1]['l']['kt'] == 1 and cpus[1]['l']['i'] == sqi()

    # The requeuer: from the thread's channel to one on the other queue.
    def requeuer(c, x):
        a = S.g_(g, 'wca', 1); b = S.g_(g, 'wcb', 1)
        return {'op': 2, 'c.a': a, 'c.b': b, 'd.a': 1 - a, 'd.b': b, 'nwake': 0, 'nmove': 1}.get(x, 0)

    retries = 0
    for _ in range(rounds):
        was = sqi()
        assert cpus[1]['pc'] == 288 and cpus[1]['l']['i'] == was
        n = 0
        while sqi() == was or cpus[2]['pc'] != 2:      # one whole requeue
            step(2, requeuer); n += 1
            assert n < 2000, 'the requeue did not move the thread'
        assert sqi() not in (0, was) and S.g_(g, 'state', 1) == S.BLOCKED
        n = 0
        while True:                                    # the kick, to its next read
            pc = cpus[1]['pc']
            step(1, kicker); n += 1
            if pc == 324:
                retries += 1
                break
            assert cpus[1]['pc'] != 2 and n < 200, 'the kick ended'
    assert retries == rounds
    assert not S.F, dict(S.F)
    return retries, steps[0]

rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 100
r, n = run(rounds)
print('one kick, %d rounds of its loop (NTH = %d threads), %d steps, every clause held' % (r, S.NTH, n))
print('ok')
