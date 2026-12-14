# Copyright 2026 Pebblebed Management Company, LLC.
# Regenerate the mechanical parts of syscall/dispatch.lean after the
# dispatcher's program or its invariant changes (HACKING.md, traps):
# prog_eq from the printed program, `quiet` (the clauses' ranges as a
# Bool, read from InvCpu's own text; InvCpu_quiet proves it is those
# ranges), each window's text, the pc-window theorems for the
# program's length, and inv_step (the first half of the windows in
# dispatch.lean, the rest and inv_step in syscall/dispatch_step.lean,
# whose calls_eq names the call texts). The sites, the invariant's
# clauses and calls_eq are written by hand; append new cases at the end of
# `cases` so the pcs the clauses name do not move. From the
# repository root:
#   1. print the program: copy dispatch.lean up to `def prog`, append
#      `#eval IO.println (progEqSource prog)`, run `lake env lean
#      -j $LEAN_NUM_THREADS -M 8192` on the copy, keep the output;
#   2. python3 syscall/regen_proof.py N OUTPUT, N the instruction
#      count (the last pc plus one);
#   3. add the new sites and clauses by the new pcs, run the script
#      again as `python3 syscall/regen_proof.py N` (no OUTPUT: the
#      program as it stands, `quiet` and the windows anew), then
#      check the module.
# A clause's antecedent is a test of the pc alone (`c.pc = site`,
# `lo <= c.pc /\ c.pc <= hi`, or a range defined as execRange is),
# one clause a line: `quiet` is written from the text before the
# arrow.
import re, sys
N = int(sys.argv[1]); progfile = sys.argv[2] if len(sys.argv) > 2 else None
p = sys.argv[3] if len(sys.argv) > 3 else 'syscall/dispatch.lean'
s = open(p).read()
if progfile:
    prog_txt = open(progfile).read()
    prog_eq = prog_txt[prog_txt.index('theorem prog_eq'):]
    prog_eq = prog_eq[:prog_eq.index('decide') + len('decide')]
    a = s.index('theorem prog_eq : prog =')
    b = s.index('/-! ## The sites')
    s = s[:a] + prog_eq + '\n\n' + s[b:]
sites = re.findall(r'^def (site\w+) : Nat', s, re.M)
site_list = ', '.join(sites)

# quiet: one conjunct a clause, in the clauses' order, nested to the
# right as the invariant is (InvCpu_quiet walks the two together).
a = s.index('def InvCpu (c : Cpu) : Prop :=')
b = s.index('variable {n : Nat}', a)
ants = []
for line in s[a:b].split('\n')[1:]:
    line = line.strip()
    if not line:
        continue
    assert line.startswith('(') and line.count(' → ') == 1, line
    x = line[1:].split(' → ')[0]
    m = re.fullmatch(r'(\w+) c\.pc', x)
    if m:
        x = re.search(r'def %s \(pc : Nat\) : Prop := (.*)' % m.group(1), s).group(1).replace('pc', 'c.pc')
    ants.append(x.replace('c.pc', 'p'))
quiet = 'def quiet (p : Nat) : Bool :=\n' + ''.join(f'  !decide ({x}) && (\n' for x in ants[:-1])
quiet += f'  !decide ({ants[-1]})' + ')' * (len(ants) - 1) + '\n'
a = s.index('def quiet (p : Nat) : Bool :=')
b = s.index('/-- At a quiet pc')
# Past some 190 clauses `quiet` and the simp of InvCpu_quiet need the
# recursion depth raised (without it the module ran out of memory
# rather than saying so): the line before `def quiet` is kept as it
# stands, the one before InvCpu_quiet's docstring is written here.
s = s[:a] + quiet + '\nset_option maxRecDepth 100000 in\n' + s[b:]

a = s.index('set_option maxRecDepth 100000 in\ndef text0 ')
b = s.index('/-! The windows from here on')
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
    windows.append(f'''set_option maxRecDepth 100000 in
def text{w} : {{ C : List Instr // (prog.drop {lo}).take 32 = C }} :=
  ⟨_, by simp only [prog_eq, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
                    List.take_nil]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w{w} (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    {hyp} : InvCpu ((step prog s c v).cpu c) := by
  {rng}
  all_goals first
    | (exfalso; omega)
    | exact step_quiet text{w}.2 v hp (by decide)
    | (have hi := h c
       simp only [InvCpu, execRange, waitRange, {site_list}] at hi
       site_closer hp hi text{w}){last}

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
# The first half of the windows stays in dispatch.lean, the rest and
# inv_step go to dispatch_step.lean, before its theorems (one module
# of them all passed lean's memory cap).
q = p.replace('dispatch.lean', 'dispatch_step.lean')
t = open(q).read()
ta = t.index('set_option maxRecDepth 100000 in\ndef text')
tb = t.index('/-! ## The theorems -/')
K = (w + 1) // 2
s = s[:a] + ''.join(windows[:K]) + s[b:]
t = t[:ta] + ''.join(windows[K:]) + inv_step + t[tb:]
open(p, 'w').write(s)
open(q, 'w').write(t)
print("windows:", w, "cut at:", K, "sites:", len(sites))
