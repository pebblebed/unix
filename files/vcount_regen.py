# Copyright 2026 Pebblebed Management Company, LLC.
# Move the joined count's family (files/vcount.lean, vcount_step.lean,
# vcount_inv.lean, vcount_c.lean) after files/vnode.lean's program
# changed length. The family has vnode.lean's round in its programs
# by pc: the listings are printed again and every constant at or
# after the round's end moves by the difference. No statement
# changes. From the repository root, with no other lake running:
#
#   python3 files/vcount_regen.py a
#       files/vcount.lean's listing printed from its own definitions
#       (a scratch file with the module's text down to `progA`), and
#       the constants of vcount.lean, vcount_step.lean and
#       vcount_inv.lean moved: every integer from the old round's
#       last pc but one on (the old length is read from `inV`). Then
#       `lake build files.vcount_inv`.
#   python3 files/vcount_regen.py c
#       files/vcount_c.lean's listing and pc map printed likewise,
#       its chunks and lengths written for the new length, and the
#       constants of its theorems (after the check) moved. Then
#       `lake build files.vcount_c`.
#
# What is left by hand: a local vnode.lean's program gained goes into
# vcount_c.lean's `keepL` (the check `respects_ok` fails without it),
# and files/vcount_sim.py's event pcs (HACKING.md, traps: a
# simulator's event table is pcs). LEAN_PATH, if set, is used with a
# bare `lean` in place of `lake env lean` (a scratch tree).
import os, re, subprocess, sys, tempfile, textwrap

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
F = lambda n: os.path.join(ROOT, 'files', n)
NUM = r'(?<![\w."])\d+(?![\w."])'

def lean(src):
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False, dir=ROOT) as f:
        f.write(src)
    try:
        if os.environ.get('LEAN_PATH'):
            cmd = [os.path.expanduser('~/.elan/bin/lean'), '-j', '2', f.name]
        else:
            cmd = [os.path.expanduser('~/.elan/bin/lake'), 'env', 'lean', '-j', '2', f.name]
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if r.returncode != 0 or 'error' in r.stdout:
        sys.exit(r.stdout[-3000:] + r.stderr[-3000:])
    return r.stdout

def listing_of(out):
    """The lines of `progEqSource`'s list, without its theorem."""
    a = out.index('    [\n'); b = out.index('\n    ] := by', a)
    return out[a:b] + '\n    ]'

def splice(text, name, new):
    a = text.index(f'def {name} : List Instr :=\n') + len(f'def {name} : List Instr :=\n')
    b = text.index('\n    ]\n', a) + len('\n    ]')
    return text[:a] + new + text[b:], (a, a + len(new))

def shift_outside(text, span, lo, d):
    a, b = span
    sh = lambda t: re.sub(NUM, lambda m: str(int(m.group()) + d) if lo <= int(m.group()) < 2000 else m.group(), t)
    return sh(text[:a]) + text[a:b] + sh(text[b:])

def step_a():
    vn = open(F('vnode.lean')).read()
    new_len = len(re.findall(r'(?m)^      \..*-- \d+$', vn[vn.index('def progL'):vn.index('theorem prog_eq')]))
    src = open(F('vcount.lean')).read()
    old_len = int(re.search(r'def inV \(p : Nat\) : Prop := 6 ≤ p ∧ p ≤ (\d+)', src).group(1)) - 4
    d = new_len - old_len
    head = src[:src.index('set_option maxRecDepth 16000 in\n/-- The program as a literal')]
    out = lean(head + '#eval IO.println (progEqSource progA)\nend Files.Vc\n')
    src, span = splice(src, 'progL', listing_of(out))
    if d:
        src = shift_outside(src, span, old_len - 2, d)
        for n in ('vcount_step.lean', 'vcount_inv.lean'):
            t = open(F(n)).read()
            open(F(n), 'w').write(shift_outside(t, (0, 0), old_len - 2, d))
    open(F('vcount.lean'), 'w').write(src)
    print(f'vnode.lean: {old_len} instructions to {new_len}; constants from {old_len - 2} moved by {d}')

def step_c():
    src = open(F('vcount_c.lean')).read()
    head = src[:src.index('/-- The pc map as a literal')]
    out = lean(head + '#eval IO.println (progEqSource progC)\n#eval IO.println s!"PHI {phiOf testC (test absAcquire absRelease) 0}"\n'
               '#eval IO.println s!"LEN {progA.length}"\nend Files.Vc\n')
    phi = re.search(r'PHI \[(.*?)\]', out, re.S).group(1).replace('\n', ' ')
    alen = int(re.search(r'LEN (\d+)', out).group(1))
    table = textwrap.fill('[' + ', '.join(x.strip() for x in phi.split(',')) + ']', 99,
                          initial_indent='  ', subsequent_indent='   ')
    a = src.index('def phiTable : List Nat :=\n') + len('def phiTable : List Nat :=\n')
    b = src.index('\n\n#guard phiOf', a)
    src = src[:a] + table + src[b:]
    src, _ = splice(src, 'progCL', listing_of(out))
    n = len(re.findall(r'(?m)^      \..*-- \d+$', listing_of(out)))
    # the constants after the listing (the views' bounds): from the
    # old round's last pc but one on, moved as vcount.lean's were
    old_alen = int(re.search(r'φ := fun p => phiTable.getD p (\d+)', src).group(1))
    fsc = int(re.search(r'\(List\.range (\d+)\)\.all fun i =>\n    match Fsc\.progAL', open(F('vcount.lean')).read()).group(1))
    lo, d = old_alen - fsc - 8, alen - old_alen
    src = re.sub(r'φ := fun p => phiTable.getD p \d+', f'φ := fun p => phiTable.getD p {alen}', src)
    # the chunks of the check, a hundred pcs each
    chunks = [(lo, min(100, n - lo)) for lo in range(0, n, 100)]
    a = src.index('set_option maxRecDepth 100000 in\ntheorem sim_chunk0')
    b = src.index('set_option maxRecDepth 100000 in\ntheorem sim_ok')
    block = ''.join(f'set_option maxRecDepth 100000 in\ntheorem sim_chunk{i} : (List.range\' {lo} {k}).all simAt = true '
                    f':= by decide +kernel\n' for i, (lo, k) in enumerate(chunks)) + '\n'
    src = src[:a] + block + src[b:]
    src = re.sub(r'have hp\' : p < \d+ := by', f"have hp' : p < {n} := by", src)
    src = re.sub(r'have e : progCL\.length = \d+ := by decide \+kernel', f'have e : progCL.length = {n} := by decide +kernel', src)
    a = src.index('  by_cases h0 : p < 100\n')
    b = src.index('\n\n', a)
    cases = []
    for i, (lo, k) in enumerate(chunks[:-1]):
        cases.append(f'  by_cases h{i} : p < {lo + k}\n  · exact List.all_eq_true.1 sim_chunk{i} p (hmem {lo} {k} (by omega) (by omega))')
    lo, k = chunks[-1]
    cases.append(f'  exact List.all_eq_true.1 sim_chunk{len(chunks) - 1} p (hmem {lo} {k} (by omega) (by omega))')
    src = src[:a] + '\n'.join(cases) + src[b:]
    if d:
        a = src.index('/-! ## The theorems, of the program as the C has it -/')
        src = src[:a] + re.sub(NUM, lambda m: str(int(m.group()) + d) if lo <= int(m.group()) < old_alen else m.group(), src[a:])
    open(F('vcount_c.lean'), 'w').write(src)
    print(f'vcount_c.lean: {n} instructions, {len(chunks)} chunks; vcount.lean has {alen}')

if __name__ == '__main__':
    {'a': step_a, 'c': step_c}[sys.argv[1]]()
