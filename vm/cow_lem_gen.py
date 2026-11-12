#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""Write `CpuOK.frame` and `CpuOK.write` of vm/cow_lem.lean from the
fields of `CpuOK` in vm/cow_inv.lean, between the two marks. A clause
that reads no memory is carried as it is; one that reads `current`,
the lock's word or the entry is rewritten by the hypothesis that the
word is untouched; one that reads a frame's two words is carried by
the hypothesis (frame) or by the case of whether the frame is the one
written (write). Run it after a change to the structure:

    python3 vm/cow_lem_gen.py
"""
import re, pathlib

here = pathlib.Path(__file__).parent
inv = (here / 'cow_inv.lean').read_text()
body = inv[inv.index('structure CpuOK'):inv.index('structure Inv')]
fields = []
for ln in body.split('\n')[1:]:
    m = re.match(r'  (\w+) : (.*)', ln)
    if m:
        fields.append([m.group(1), m.group(2)])
    elif fields and ln.startswith('   ') and not ln.strip().startswith(('--', '/--')) and '-/' not in ln:
        fields[-1][1] += ' ' + ln.strip()
    # comment lines and doc comments are skipped

BY_F = {  # the clauses about the two words of the frame `f` names: the premise that makes the CPU sensitive
    'so1': None, 'win': None,
    'so2': 'Or.inl ⟨e, by simp [a0, a1]⟩', 'so3': 'Or.inl ⟨e, by omega⟩',
    'last': 'Or.inl ⟨e, Or.inl ⟨a0, a1⟩⟩', 'rest': 'Or.inl ⟨e, by omega⟩', 'fr': 'Or.inl ⟨e, by omega⟩',
}

def one(name, ty, write):
    k = ty.count('→')
    args = ' '.join(f'a{i}' for i in range(k))
    app = f'h.{name} {args}'.strip()
    if '"shared"' in ty or '"dropped"' in ty:
        if not write:
            return f'  {name} := fun {args} => by\n    simp only [hsn, hdn, hsf, hdf]; exact {app}'
        if name == 'nFresh':
            return (f'  {name} := fun a0 => by\n    by_cases e : c.l "n" = x\n'
                    f'    · exact absurd (Or.inr ⟨e, a0.2, a0.1⟩) hns\n'
                    f'    · rw [hs _ e, hd _ e]; exact h.nFresh a0')
        sens = BY_F[name]
        if sens is None:   # a lower bound on `dropped`, which only grows
            return (f'  {name} := fun {args} => by\n    have := {app}\n    by_cases e : c.l "f" = x\n'
                    f'    · rw [e] at this ⊢; omega\n    · rw [hd _ e]; exact this')
        return (f'  {name} := fun {args} => by\n    by_cases e : c.l "f" = x\n'
                f'    · exact absurd ({sens}) hns\n    · rw [hs _ e, hd _ e]; exact {app}')
    if '"current"' in ty:
        return f'  {name} := fun {args} => by\n    simp only [hcur]; exact {app}'
    if '"owner"' in ty:
        return f'  {name} := fun hh => by rw [hown hh]; exact h.{name} hh'
    if '"pte"' in ty or '"prm"' in ty:
        return (f'  {name} := fun {args} => by\n    have hh : inE c := by in_entry\n'
                f'    simp only [hpte hh, hprm hh]; exact {app}')
    assert 'g "' not in ty, name
    return f'  {name} := h.{name}'

HEAD = '''    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsL c → g' "owner" (c.l "S") = g "owner" (c.l "S"))
    (hpte : inE c → g' "pte" (c.l "e") = g "pte" (c.l "e"))
    (hprm : inE c → g' "prm" (c.l "e") = g "prm" (c.l "e"))
'''
out = '''/-- A CPU's clauses survive a change of memory that leaves alone its
`current`, its lock's word while it is in a section, its entry while
it has one, and the two words of the frames its `n` and `f` name. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
''' + HEAD + '''    (hsn : g' "shared" (c.l "n") = g "shared" (c.l "n"))
    (hdn : g' "dropped" (c.l "n") = g "dropped" (c.l "n"))
    (hsf : g' "shared" (c.l "f") = g "shared" (c.l "f"))
    (hdf : g' "dropped" (c.l "f") = g "dropped" (c.l "f")) : CpuOK g' c where
''' + '\n'.join(one(n, t, False) for n, t in fields) + '''

/-- A CPU whose clauses do not pin frame `x`'s two words keeps its
clauses when those words grow and nothing else it reads changes. -/
theorem CpuOK.write {g g' : Store} {c : Cpu} (h : CpuOK g c) (x : Nat) (hns : ¬ Sens c x)
''' + HEAD + '''    (hs : ∀ i, i ≠ x → g' "shared" i = g "shared" i) (hd : ∀ i, i ≠ x → g' "dropped" i = g "dropped" i)
    (hmono : g "dropped" x ≤ g' "dropped" x) : CpuOK g' c where
''' + '\n'.join(one(n, t, True) for n, t in fields) + '\n'

p = here / 'cow_lem.lean'
s = p.read_text()
a, b = '-- generated: vm/cow_lem_gen.py\n', '-- end generated\n'
s = s[:s.index(a) + len(a)] + out + s[s.index(b):]
p.write_text(s)
print(f'{len(fields)} clauses')
