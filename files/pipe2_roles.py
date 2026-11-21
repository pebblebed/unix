# Copyright 2026 Pebblebed Management Company, LLC.
"""files/pipe2_roles.py: the roles by pc of files/pipe2.lean's flat form,
by a dataflow over its edges, printed as the range tables of
files/pipe2_lock.lean (PLAN.md, p3, step 2b).

Which locks a CPU holds (the pipe's lock; the call mutex, held, or held
when `cm` is not 0, the branches on `cm` refining what is known of it
and pruning the paths it rules out), what `l` names (`p`, the pipe's
lock, or `p + NP`, the call mutex), where each acquire's exchange,
test and release are, and the pcs nothing reaches. The fixpoint is
checked: no lock held on one path into a pc and not on another, every
release of a lock held, every acquire of one not held, `p` and `cm`
assigned with no lock held. The tables are checked again in Lean, by
`decide` over the program (`quiet_table`, `special_table`); this
computes them.

    python3 files/pipe2_roles.py
"""
import os
import sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'model'))
import tso_irq_sim as T  # noqa: E402

prog = T.load_prog(os.path.join(HERE, 'pipe2.lean'))
N = len(prog)


def succs(pc):
    ins = prog[pc]
    if ins[0] == '.jmp':
        return [ins[1]]
    if ins[0] == '.br':
        if ins[1] == ('.tt',):
            return [pc + 1]
        return [pc + 1, ins[2]]
    return [pc + 1] if pc + 1 < N else []


# reachability
reach = set()
work = [0]
while work:
    pc = work.pop()
    if pc in reach or pc >= N:
        continue
    reach.add(pc)
    work.extend(succs(pc))

L_P = ('.var', 'p')
L_C = ('.add', ('.var', 'p'), ('.lit', 2))
CAS = ('.cas', 'old', ('Ref.at', 'owner', ('.var', 'l')), ('.sym', 'THREAD_NONE', 0), ('.var', 'self'))
REL = ('.xchg', '_', ('Ref.at', 'owner', ('.var', 'l')), ('.sym', 'THREAD_NONE', 0))

# forward dataflow: state = (held P, held C, l, cm known); held C is
# False, True or 'cm' (held iff cm != 0); l is 'p', 'c' or None; cm
# known is 'z', 'nz' or None
BR_CM = ('.ne', ('.var', 'cm'), ('.lit', 0))
state = {0: (False, False, None, None)}
work = [0]


def join(a, b):
    if a == b:
        return a
    hp = a[0] if a[0] == b[0] else 'X'
    if a[1] == b[1]:
        hc = a[1]
    elif {(a[1], a[3]), (b[1], b[3])} == {(True, 'nz'), (False, 'z')}:
        hc = 'cm'
    elif {(a[1], a[3]), (b[1], b[3])} == {('cm', None), (False, 'z')} or \
            {(a[1], a[3]), (b[1], b[3])} == {('cm', None), (True, 'nz')}:
        hc = 'cm'
    else:
        hc = 'X'                        # a conflict: checked after the fixpoint
    lv = a[2] if a[2] == b[2] else None
    cmk = a[3] if a[3] == b[3] else None
    return (hp, hc, lv, cmk)


def refine(st, nz):
    hp, hc, lv, cmk = st
    if cmk == ('z' if nz else 'nz'):
        return None                     # a branch this path cannot take
    if hc == 'cm':
        hc = nz
    return (hp, hc, lv, 'nz' if nz else 'z')


while work:
    pc = work.pop()
    hp, hc, lv, cmk = state[pc]
    ins = prog[pc]
    outs = []
    if ins[0] == '.assign' and ins[1] == 'l':
        nl = 'p' if ins[2] == L_P else 'c' if ins[2] == L_C else None
        outs = [(q, (hp, hc, nl, cmk)) for q in succs(pc)]
    elif ins[0] == '.assign' and ins[1] == 'cm':
        k = 'z' if ins[2] == ('.lit', 0) else 'nz'
        outs = [(q, (hp, hc, lv, k)) for q in succs(pc)]
    elif ins == REL:
        if lv == 'p':
            outs = [(q, (False, hc, lv, cmk)) for q in succs(pc)]
        else:
            outs = [(q, (hp, False, lv, cmk)) for q in succs(pc)]
    elif ins[0] == '.br' and ins[1] == ('.eq', ('.var', 'old'), ('.sym', 'THREAD_NONE', 0)):
        held = (True, hc, lv, cmk) if lv == 'p' else (hp, True, lv, cmk)
        outs = [(pc + 1, held), (ins[2], (hp, hc, lv, cmk))]
    elif ins[0] == '.br' and ins[1] == BR_CM:
        outs = [(pc + 1, refine(state[pc], True)), (ins[2], refine(state[pc], False))]
    elif ins[0] == '.assign' and ins[1] == 'p':
        outs = [(q, (hp, hc, None, cmk)) for q in succs(pc)]      # l no longer names p's lock
    else:
        outs = [(q, (hp, hc, lv, cmk)) for q in succs(pc)]
    for q, st in outs:
        if q >= N or st is None:
            continue
        if q in state:
            j = join(state[q], st)
            if j != state[q]:
                state[q] = j
                work.append(q)
        else:
            state[q] = st
            work.append(q)

assert set(state) == reach
# the fixpoint's checks
for pc in reach:
    hp, hc, lv, cmk = state[pc]
    ins = prog[pc]
    assert hp != 'X' and hc != 'X', ('a lock held on one path and not another', pc, state[pc])
    if ins == REL:
        assert (lv == 'p' and hp is True) or (lv == 'c' and hc is True), ('a release of what is not held', pc, state[pc])
    if ins == CAS:
        assert lv in ('p', 'c') and ((lv == 'p' and hp is False) or (lv == 'c' and hc is False)), ('an acquire of what is held', pc)
        assert prog[pc + 1][0] == '.br' and prog[pc + 1][1] == ('.eq', ('.var', 'old'), ('.sym', 'THREAD_NONE', 0))
    if ins[0] == '.assign' and ins[1] in ('p', 'cm'):
        assert hp is False and hc is False, ('p or cm assigned with a lock held', pc, state[pc])


def ranges(pcs):
    pcs = sorted(pcs)
    out = []
    for pc in pcs:
        if out and out[-1][1] == pc - 1:
            out[-1][1] = pc
        else:
            out.append([pc, pc])
    return out


def table(name, pcs, doc):
    rs = ranges(pcs)
    body = ', '.join(f'({a}, {b})' for a, b in rs)
    print(f'/-- {doc} -/\ndef {name} (pc : Nat) : Bool :=\n  inR [{body}] pc\n')


cas = [pc for pc in range(N) if prog[pc] == CAS and pc in reach]
casP = [pc for pc in cas if state[pc][2] == 'p']
casC = [pc for pc in cas if state[pc][2] == 'c']
assert len(casP) + len(casC) == len(cas)
rel = [pc for pc in range(N) if prog[pc] == REL and pc in reach]
relP = [pc for pc in rel if state[pc][2] == 'p']
relC = [pc for pc in rel if state[pc][2] == 'c']
# the acquire's eight pcs: assign me .cpu at cas - 3
acqs = []
for pc in cas:
    assert prog[pc - 3] == ('.assign', 'me', ('.cpu',)), pc
    acqs.append(pc)
# held: pipe lock held after the test's fall through, until the release (included)
# exclude the test pc itself (state there is before the test decides)
heldP = [pc for pc in reach if state[pc][0]]
heldC = [pc for pc in reach if state[pc][1] is True]
heldCm = [pc for pc in reach if state[pc][1] == 'cm']
mePcs, selfPcs, lpPcs, lcPcs = set(), set(), set(), set()
for pc in cas:
    s0 = pc - 3          # assign me
    mePcs |= set(range(s0 + 1, pc + 5))
    selfPcs |= set(range(s0 + 2, pc + 5))
lp_all = [pc for pc in reach if state[pc][2] == 'p']
lc_all = [pc for pc in reach if state[pc][2] == 'c']
tailP = [pc + 1 for pc in relP]
tailC = [pc + 1 for pc in relC]
dead = [pc for pc in range(N) if pc not in reach]

print(f'-- {N} instructions; {len(casP)} pipe-lock acquires, {len(casC)} call-mutex acquires; '
      f'{len(relP)} and {len(relC)} releases; {len(dead)} dead pcs')
print('-- casP', casP)
print('-- casC', casC)
print('-- relP', relP)
print('-- relC', relC)
print('-- me ranges', ranges(mePcs))
print('-- acquire starts (me assign)', [pc - 3 for pc in cas])
table('heldPc', heldP, 'The pipe\'s lock held: from the test\'s fall through to the release.')
table('heldCPc', heldC, 'The call mutex held.')
table('heldCmPc', heldCm, 'The call mutex held when `cm` is not 0.')
table('casPc', casP, 'A pipe-lock acquire\'s exchange.')
table('casCPc', casC, 'A call-mutex acquire\'s exchange.')
table('relPc', relP, 'A pipe-lock release.')
table('relCPc', relC, 'A call-mutex release.')
table('lpPc', lp_all, '`l` is `p`.')
table('lcPc', lc_all, '`l` is `p + NP`.')
table('tailPc', tailP, 'After a pipe-lock release.')
table('tailCPc', tailC, 'After a call-mutex release.')
table('deadPc', dead, 'Nothing reaches these.')
cz = [pc for pc in reach if state[pc][3] == 'z']
table('czPc', cz, '`cm` is 0.')
brcm = [pc for pc in reach if prog[pc][0] == '.br' and prog[pc][1] == BR_CM]
print('-- branches on cm', brcm)
assert set(heldP) <= set(lp_all), sorted(set(heldP) - set(lp_all))
assert set(tailP) <= set(lp_all) and set(tailC) <= set(lc_all)
print('-- pipe-lock held within l = p; tails within their l')
