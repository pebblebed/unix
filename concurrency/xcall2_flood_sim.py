# Copyright 2026 Pebblebed Management Company, LLC.
# concurrency/xcall2_flood_sim.py: xcall_flood_sim.py's schedule on the
# second family's program, where the wait's poll is masked (PLAN.md, row
# C2, grain C2.1). The schedule that kept issuer 2 waiting for ever on
# the first family is refused by the discipline at its first stub: thread
# level 0 holds issuer 2's request in its poll, masked, so stub 0 may not
# start. Run with the thread level allowed its steps, thread level 0
# drains the request and issuer 2 returns; stub 0 then answers CPU 1.
# Run from the repository's root: python3 -B concurrency/xcall2_flood_sim.py
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import xcall2_sim as S
n = 3
g, cpus = S.fresh(2 * n)
L = S.L
def allowed(k):
    "xcall_irq.lean's discipline, masked set the push window and the poll"
    c = k % n
    if cpus[n + c]['pc'] != 0: return k == n + c
    return k == c or cpus[c]['pc'] not in S.MASKED
def run(k, val_at, until, limit=4000):
    c = cpus[k]; cnt = 0
    while not until(c):
        assert allowed(k), ('refused', k, c['pc'])
        S.step(g, c, val_at(c)); cnt += 1
        S.held_moves(g, cpus, n)
        assert cnt < limit, ('stuck', k, c['pc'])
    return cnt
def issue_to(target):
    def val(c):
        p = c['pc']
        if p == 1: return 0
        if p == 13: return n
        if p == 16: return 1 if L(c, 't') == target else 0
        return 0
    return val
def stub_val(k):
    def val(c):
        p = c['pc']
        if p == 1: return 1
        if p == 54: return k - n
        return 0
    return val
# thread level 0 calls CPU 1 and reaches its wait loop
run(0, issue_to(1), lambda c: c['pc'] == 32)
# thread level 2 calls CPU 0 and waits
run(2, issue_to(0), lambda c: c['pc'] == 32)
assert g[('head', 0)] == 4
# thread level 0's poll masks, takes request 4 (issuer 2's) onto its private chain
run(0, lambda c: 0, lambda c: c['pc'] == 36)
assert L(cpus[0], 'cur') == 4 and g[('head', 0)] == 0 and cpus[0]['pc'] in S.MASKED
# thread level 1 calls CPU 0: push, then waits
run(1, issue_to(0), lambda c: c['pc'] == 32)
assert g[('head', 0)] == 3
# the first family's schedule now starts stub 0: the discipline refuses it
assert cpus[n + 0]['pc'] == 0 and not allowed(n + 0)
# thread level 0 takes its steps instead: request 4 is acknowledged, the poll unmasks
steps0 = run(0, lambda c: 0, lambda c: c['pc'] == 49)
assert g[('done', 4)] == 1 and allowed(n + 0)
# issuer 2 sees its acknowledgement and returns
run(2, lambda c: 0, lambda c: c['pc'] == S.END)
# stub 0 answers CPU 1, which returns
S.step(g, cpus[n + 0], 0)
run(n + 0, stub_val(n + 0), lambda c: c['pc'] == 0)
run(1, lambda c: 0, lambda c: c['pc'] == S.END)
assert g[('done', 3)] == 1
print(f'the flood refused: stub 0 may not start while thread level 0 holds request 4 in its masked '
      f'poll; thread level 0 drained it in {steps0} steps, issuer 2 returned, then stub 0 answered '
      f'CPU 1 and it returned')
