# Copyright 2026 Pebblebed Management Company, LLC.
# Regenerate the mechanical parts of syscall/dispatch.lean after the
# dispatcher's program changes (HACKING.md, traps): prog_eq from the
# printed program, the pc-window theorems for its length, and
# inv_step. The sites, the invariant's clauses and calls_eq are
# written by hand; append new cases at the end of `cases` so the pcs
# the clauses name do not move. From the repository root:
#   1. print the program: copy dispatch.lean up to `def prog`, append
#      `#eval IO.println (progEqSource prog)`, run
#      `lake env lean -j 2 -M 6144` on the copy, keep the output;
#   2. python3 syscall/regen_proof.py N OUTPUT, N the instruction
#      count (the last pc plus one);
#   3. add the new sites and clauses by the new pcs, then check the
#      module.
import re, sys
N = int(sys.argv[1]); progfile = sys.argv[2]
p = 'syscall/dispatch.lean'
s = open(p).read()
prog_txt = open(progfile).read()
prog_eq = prog_txt[prog_txt.index('theorem prog_eq'):]
prog_eq = prog_eq[:prog_eq.index('decide') + len('decide')]
a = s.index('theorem prog_eq : prog =')
b = s.index('/-! ## The sites')
s = s[:a] + prog_eq + '\n\n' + s[b:]
sites = re.findall(r'^def (site\w+) : Nat', s, re.M)
site_list = ', '.join(sites)
a = s.index('set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\ntheorem inv_step_w0')
b = s.index('/-! ## The theorems -/')
windows = []; conds = []; cases = []
lo = 0; w = 0
while lo < N:
    hi = min(lo + 32, N)
    if lo == 0:
        rng = f'pc_cases (s.cpu c).pc : {hi} with hp'
        hyp = f'(hw : (s.cpu c).pc < {hi})'
        conds.append(f'(s.cpu c).pc < {hi}'); cases.append(f'    · exact inv_step_w{w} s c v h hw')
    elif hi < N:
        rng = f'pc_cases (s.cpu c).pc : {lo} .. {hi} with hp'
        hyp = f'(hlo : {lo} ≤ (s.cpu c).pc) (hw : (s.cpu c).pc < {hi})'
        conds.append(f'({lo} ≤ (s.cpu c).pc ∧ (s.cpu c).pc < {hi})'); cases.append(f'    · exact inv_step_w{w} s c v h h1 h2')
    else:
        rng = f'pc_cases (s.cpu c).pc : {lo} .. {hi} with hp'
        hyp = f'(hlo : {lo} ≤ (s.cpu c).pc)'
        conds.append(f'{lo} ≤ (s.cpu c).pc'); cases.append(f'    · exact inv_step_w{w} s c v h hw')
    last = '' if hi < N else '''
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)'''
    windows.append(f'''set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w{w} (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    {hyp} : InvCpu ((step prog s c v).cpu c) := by
  {rng}
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, {site_list}] at hi
       site_closer hp hi){last}

''')
    lo = hi; w += 1
pat = ' | '.join('hw' if (i == 0 or i == w - 1) else '⟨h1, h2⟩' for i in range(w))
nl = '\n'
inv_step = f'''theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : {' ∨ '.join(conds)}) with {pat}
{nl.join(cases)}
  · rw [step_other s k c v hck]; exact h c

'''
s = s[:a] + ''.join(windows) + inv_step + s[b:]
open(p, 'w').write(s)
print("windows:", w, "sites:", len(sites))
