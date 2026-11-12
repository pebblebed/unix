# Copyright 2026 Pebblebed Management Company, LLC.
# concurrency/xcall_flood_sim.py: why a cross-call has no bound as emitted
# (PLAN.md, "Cross-calls, realised", DECIDED 2026-11-12, and row C2's grains).
# Run from the repository's root: python3 -B concurrency/xcall_flood_sim.py
# A schedule under xcall_irq's discipline (window masked, a stub started only
# with its mailbox non-empty) on which issuer 2's request sits on thread level
# 0's private chain while stub 0 answers issuer 1's calls for ever.
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, 'concurrency')
import xcall_sim as X
n = 3
g, cpus = X.fresh(2 * n)
L = X.L
def run(k, val_at, until, limit=4000):
    c = cpus[k]; cnt = 0
    while not until(c):
        if k < n: assert cpus[n + k]['pc'] == 0, 'thread level under its stub'
        X.step(g, c, val_at(c)); cnt += 1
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
        if p == 52: return k - n
        return 0
    return val
# thread level 0 calls CPU 1 and reaches its wait loop
run(0, issue_to(1), lambda c: c['pc'] == 32)
# thread level 2 calls CPU 0 and waits
run(2, issue_to(0), lambda c: c['pc'] == 32)
assert g[('head', 0)] == 4
# thread level 0's poll takes request 4 (issuer 2's) onto its private chain
run(0, lambda c: 0, lambda c: c['pc'] == 35)
assert L(cpus[0], 'cur') == 4 and g[('head', 0)] == 0
rounds = 0; stub_steps = 0
for _ in range(200):
    # thread level 1 calls CPU 0: push, then waits
    run(1, issue_to(0), lambda c: c['pc'] == 32)
    assert g[('head', 0)] == 3 and cpus[0]['pc'] not in (21, 22, 23, 24)
    # stub 0 starts (mailbox non-empty, CPU unmasked), runs to its end
    X.step(g, cpus[n + 0], 0); stub_steps += 1
    stub_steps += run(n + 0, stub_val(n + 0), lambda c: c['pc'] == 0)
    # thread level 1 sees its acknowledgement and returns
    run(1, lambda c: 0, lambda c: c['pc'] == 0)
    rounds += 1
    assert cpus[0]['pc'] == 35 and cpus[2]['pc'] in range(30, 50)
    assert g.get(('done', 4), 0) == 0
print(f'{rounds} calls by CPU 1 answered by stub 0 in {stub_steps} stub steps; thread level 0 '
      f'never moved, holding request 4; issuer 2 still waits')
