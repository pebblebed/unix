-- Copyright 2026 Pebblebed Management Company, LLC.
import files.path_run
import files.vcount_model

/-!
# files/alone.lean

A function proved as run alone (files/path_run.lean's `run`), carried
to a CPU that runs it among others.

A region of a program is the function's instructions at an address
(`Emb`). The function reads memory nobody writes (`ro`) and words
that are its caller's own (`pr`, each at the index its local `X`
holds: a structure on the caller's stack), and writes only those and
words it never reads (`jk`: its outputs). If every instruction of the
whole program leaves `ro` alone, writes a `pr` word only at its own
`X`, and never assigns `X`, and no two CPUs have the same `X`, then
other CPUs' steps do not disturb the function and its own steps are
the steps of `run`:

* `Alone … s k g0 c0 m`: CPU `k` in `s` is where `run` is after `m`
  instructions from memory `g0` and CPU `c0`, and the memory agrees
  with `run`'s on what the function reads.
* `Alone.enter`, `Alone.self`, `Alone.other`: at the region's first
  instruction; kept by a step of `k` inside the region; kept by a
  step of any other CPU.

So an invariant may say, at every pc of the region, "`Alone` from an
entry that satisfied the precondition", and at the pc after it what
the function's theorem says of `run`'s last state. Nothing here is
about files.
-/

set_option warningAsError true

namespace Files.Alone
open Model Files.Path Files.Join

variable {n : Nat}

/-- The word an instruction writes. -/
def writeOf : Instr → Option Ref
  | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => some r
  | _ => none

/-- The reference is indexed by the local `X`. -/
def atX (X : String) (r : Ref) : Bool :=
  match r.idx with
  | some (.var x) => x == X
  | _ => false

/-- What a function reads and writes. -/
structure Foot where
  ro : List String
  pr : List String
  jk : List String
  X : String

/-- An instruction of the function. -/
def quietI (F : Foot) : Instr → Bool
  | .assign x _ => x != F.X
  | .br _ _ | .jmp _ | .label _ => true
  | .load x r => x != F.X && (F.ro.contains r.name || (F.pr.contains r.name && atX F.X r))
  | .store r _ =>
      (F.pr.contains r.name && atX F.X r && !F.ro.contains r.name) ||
      (F.jk.contains r.name && !F.ro.contains r.name && !F.pr.contains r.name)
  | _ => false

/-- An instruction of the program the function is in. -/
def calmI (F : Foot) (ins : Instr) : Bool :=
  ins.plain && (localOf ins != some F.X) &&
  match writeOf ins with
  | none => true
  | some r => !F.ro.contains r.name && (!F.pr.contains r.name || atX F.X r)

/-- Two memories the function cannot tell apart, for a caller whose
`X` is `x`. -/
def Agree (F : Foot) (x : Nat) (g g' : Store) : Prop :=
  (∀ w, w ∈ F.ro → ∀ i, g w i = g' w i) ∧ (∀ w, w ∈ F.pr → g w x = g' w x)

theorem atX_eval {X : String} {r : Ref} (h : atX X r = true) (c : Cpu) : r.eval c = c.l X := by
  unfold atX at h; unfold Ref.eval
  cases hi : r.idx with
  | none => rw [hi] at h; cases h
  | some e =>
    rw [hi] at h
    cases e <;> simp at h
    subst h; rfl

/-- Memory after an instruction is memory before, except at the word
it writes. -/
theorem exec_write (g : Store) (c : Cpu) (v : Nat) (ins : Instr) (w : String) (i : Nat) :
    (execInstr g c v ins).1 w i = g w i ∨ ∃ r, writeOf ins = some r ∧ r.name = w ∧ r.eval c = i := by
  cases ins <;> simp only [execInstr, writeOf] <;> try exact .inl trivial
  case store r e =>
    by_cases h : w = r.name ∧ i = r.eval c
    · exact .inr ⟨r, rfl, h.1.symm, h.2.symm⟩
    · exact .inl (by simp [Store.set_def, h])
  case fetchAdd x r e =>
    by_cases h : w = r.name ∧ i = r.eval c
    · exact .inr ⟨r, rfl, h.1.symm, h.2.symm⟩
    · exact .inl (by simp [Store.set_def, h])
  case xchg x r e =>
    by_cases h : w = r.name ∧ i = r.eval c
    · exact .inr ⟨r, rfl, h.1.symm, h.2.symm⟩
    · exact .inl (by simp [Store.set_def, h])
  case cas x r a b =>
    by_cases h : w = r.name ∧ i = r.eval c
    · exact .inr ⟨r, rfl, h.1.symm, h.2.symm⟩
    · by_cases e : g r.name (r.eval c) = a.eval c
      · exact .inl (by simp [e, Store.set_def, h])
      · exact .inl (by simp [e])

/-- The function's instruction, on two memories it cannot tell apart:
the same CPU after, the memories still not told apart, `X` as it was. -/
theorem quiet_exec {F : Foot} {ins : Instr} (hq : quietI F ins = true) {g g' : Store} {c : Cpu} (v : Nat)
    (ha : Agree F (c.l F.X) g g') :
    (execInstr g c v ins).2 = (execInstr g' c 0 ins).2 ∧
    Agree F (c.l F.X) (execInstr g c v ins).1 (execInstr g' c 0 ins).1 ∧
    (execInstr g' c 0 ins).2.l F.X = c.l F.X := by
  cases ins <;> simp only [quietI, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.contains_iff_mem, Bool.not_eq_true', Bool.false_eq_true] at hq
  case assign x e => exact ⟨rfl, ha, upd_ne _ _ _ _ (Ne.symm hq)⟩
  case br cd t => exact ⟨rfl, ha, rfl⟩
  case jmp t => exact ⟨rfl, ha, rfl⟩
  case label t => exact ⟨rfl, ha, rfl⟩
  case load x r =>
    have hv : g r.name (r.eval c) = g' r.name (r.eval c) := by
      rcases hq.2 with h | h
      · exact ha.1 _ h _
      · rw [atX_eval h.2 c]; exact ha.2 _ h.1
    refine ⟨?_, ha, upd_ne _ _ _ _ (Ne.symm hq.1)⟩
    simp only [execInstr, hv]
  case store r e =>
    refine ⟨rfl, ⟨fun w hw i => ?_, fun w hw => ?_⟩, rfl⟩
    · have hne : w ≠ r.name := by
        rcases hq with h | h
        · intro e; subst e; simp at h; exact absurd hw (by simpa using h.2)
        · intro e; subst e; simp at h; exact absurd hw (by simpa using h.1.2)
      simp only [execInstr, Store.set_def, hne, false_and, ite_false]
      exact ha.1 w hw i
    · simp only [execInstr, Store.set_def]
      by_cases h : w = r.name ∧ c.l F.X = r.eval c
      · simp [h]
      · simp only [h, ite_false]; exact ha.2 w hw

/-- The function `P` sits in `prog` at `a`. -/
def Emb (prog : List Instr) (a : Nat) (P : List Instr) : Prop :=
  ∀ q ins, P[q]? = some ins → prog[q + a]? = some (shiftI a ins)

/-- CPU `k` is `m` instructions into `P`, entered at memory `g0` as
CPU `c0`. -/
structure Alone (P : List Instr) (a : Nat) (F : Foot) (s : Sys n) (k : Fin n) (g0 : Store) (c0 : Cpu)
    (m : Nat) : Prop where
  pc : (s.cpu k).pc = (run P m (g0, c0, [])).2.1.pc + a
  l : (s.cpu k).l = (run P m (g0, c0, [])).2.1.l
  id : (s.cpu k).id = (run P m (g0, c0, [])).2.1.id
  x : (s.cpu k).l F.X = c0.l F.X
  agree : Agree F (c0.l F.X) s.g (run P m (g0, c0, [])).1

theorem run_succ (P : List Instr) (m : Nat) (s : St) : run P (m + 1) s = step1 P (run P m s) := by
  rw [run_add P m 1]; rfl

/-- At the function's first instruction. -/
theorem Alone.enter (P : List Instr) (F : Foot) {a : Nat} {s : Sys n} {k : Fin n} (h : (s.cpu k).pc = a) :
    Alone P a F s k s.g { s.cpu k with pc := 0 } 0 :=
  ⟨by simp [run, h], rfl, rfl, rfl, ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩⟩

/-- A step of the CPU inside the function is the next step of `run`. -/
theorem Alone.self {prog P : List Instr} {a : Nat} {F : Foot} (he : Emb prog a P)
    (hP : P.all (quietI F) = true) {s : Sys n} {k : Fin n} {g0 : Store} {c0 : Cpu} {m : Nat}
    (h : Alone P a F s k g0 c0 m) (hin : (s.cpu k).pc < a + P.length) (v : Nat) :
    Alone P a F (step prog s k v) k g0 c0 (m + 1) := by
  obtain ⟨hpc, hl, hid, hx, hag⟩ := h
  generalize hR : run P m (g0, c0, []) = R at hpc hl hid hag
  have hq : R.2.1.pc < P.length := by omega
  have hP' : P[R.2.1.pc]? = some P[R.2.1.pc] := List.getElem?_eq_getElem hq
  generalize P[R.2.1.pc] = ins at hP'
  have hqi : quietI F ins = true := List.all_eq_true.1 hP ins (List.mem_of_getElem? hP')
  have hpl : ins.plain = true := by cases ins <;> simp [quietI] at hqi <;> rfl
  have hprog : prog[(s.cpu k).pc]? = some (shiftI a ins) := by rw [hpc]; exact he _ _ hP'
  have hc : s.cpu k = { R.2.1 with pc := R.2.1.pc + a } := Cpu.ext' hpc hid hl
  have hxR : R.2.1.l F.X = c0.l F.X := by rw [← hl]; exact hx
  have hq3 := quiet_exec hqi v (c := R.2.1) (g := s.g) (g' := R.1) (by rw [hxR]; exact hag)
  have hstep : run P (m + 1) (g0, c0, []) =
      ((execInstr R.1 R.2.1 0 ins).1, (execInstr R.1 R.2.1 0 ins).2, R.2.2 ++ rd R.2.1 ins) := by
    rw [run_succ, hR]; unfold step1; rw [hP']
  have hg : (step prog s k v).g = (execInstr s.g R.2.1 v ins).1 := by
    rw [step_g hprog (by rw [shiftI_plain]; exact hpl), hc, exec_g_shift]
  have hk : (step prog s k v).cpu k = (execInstr s.g { R.2.1 with pc := R.2.1.pc + a } v (shiftI a ins)).2 := by
    rw [step_cpu_self hprog (by rw [shiftI_plain]; exact hpl), hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep, hk, exec_pc_shift, hq3.1]
  · rw [hstep, hk, exec_l_shift, hq3.1]
  · rw [hstep, hk]; show _ = (execInstr R.1 R.2.1 0 ins).2.id
    rw [← hq3.1]; cases ins <;> rfl
  · rw [hk, exec_l_shift, hq3.1, hq3.2.2, hxR]
  · rw [hstep, hg, ← hxR]; exact hq3.2.1

/-- A step of another CPU does not disturb it. -/
theorem Alone.other {prog P : List Instr} {a : Nat} {F : Foot} (hprog : prog.all (calmI F) = true)
    {s : Sys n} {k j : Fin n} {g0 : Store} {c0 : Cpu} {m : Nat} (h : Alone P a F s k g0 c0 m) (hj : j ≠ k)
    (hne : (s.cpu j).l F.X ≠ (s.cpu k).l F.X) (v : Nat) : Alone P a F (step prog s j v) k g0 c0 m := by
  cases hins : prog[(s.cpu j).pc]? with
  | none => rw [step_none hins]; exact h
  | some ins =>
    have hcalm : calmI F ins = true := List.all_eq_true.1 hprog ins (List.mem_of_getElem? hins)
    simp only [calmI, Bool.and_eq_true] at hcalm
    have hk : (step prog s j v).cpu k = s.cpu k := step_cpu_ne (Ne.symm hj)
    have hg : (step prog s j v).g = (execInstr s.g (s.cpu j) v ins).1 := step_g hins hcalm.1.1
    refine ⟨by rw [hk]; exact h.pc, by rw [hk]; exact h.l, by rw [hk]; exact h.id, by rw [hk]; exact h.x,
      ⟨fun w hw i => ?_, fun w hw => ?_⟩⟩
    · rw [hg]
      rcases exec_write s.g (s.cpu j) v ins w i with e | ⟨r, hr, hn, _⟩
      · rw [e]; exact h.agree.1 w hw i
      · have := hcalm.2; rw [hr] at this
        simp [hn, hw] at this
    · rw [hg]
      rcases exec_write s.g (s.cpu j) v ins w (c0.l F.X) with e | ⟨r, hr, hn, hi⟩
      · rw [e]; exact h.agree.2 w hw
      · have := hcalm.2; rw [hr] at this
        simp only [hn, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at this
        have hat : atX F.X r = true := by simpa [hw] using this.2
        rw [atX_eval hat, ← h.x] at hi
        exact absurd hi hne

/-- No step of the program changes a CPU's `X`. -/
theorem step_X {prog : List Instr} {F : Foot} (hprog : prog.all (calmI F) = true) (s : Sys n) (j i : Fin n)
    (v : Nat) : ((step prog s j v).cpu i).l F.X = (s.cpu i).l F.X := by
  cases hins : prog[(s.cpu j).pc]? with
  | none => rw [step_none hins]
  | some ins =>
    have hcalm : calmI F ins = true := List.all_eq_true.1 hprog ins (List.mem_of_getElem? hins)
    simp only [calmI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcalm
    by_cases hi : i = j
    · subst hi
      rw [step_cpu_self hins hcalm.1.1]; exact exec_l_other _ _ _ _ _ hcalm.1.2
    · rw [step_cpu_ne hi]

/-- No step of the program writes memory nobody writes. -/
theorem step_ro {prog : List Instr} {F : Foot} (hprog : prog.all (calmI F) = true) (s : Sys n) (j : Fin n)
    (v : Nat) {w : String} (hw : w ∈ F.ro) (i : Nat) : (step prog s j v).g w i = s.g w i := by
  cases hins : prog[(s.cpu j).pc]? with
  | none => rw [step_none hins]
  | some ins =>
    have hcalm : calmI F ins = true := List.all_eq_true.1 hprog ins (List.mem_of_getElem? hins)
    simp only [calmI, Bool.and_eq_true] at hcalm
    rw [step_g hins hcalm.1.1]
    rcases exec_write s.g (s.cpu j) v ins w i with e | ⟨r, hr, hn, _⟩
    · exact e
    · have := hcalm.2; rw [hr] at this
      simp [hn, hw] at this

/-- A step of a CPU whose `X` is not `x` leaves the words at `x` alone. -/
theorem step_pr_other {prog : List Instr} {F : Foot} (hprog : prog.all (calmI F) = true) (s : Sys n)
    (j : Fin n) (v : Nat) {x : Nat} (hne : (s.cpu j).l F.X ≠ x) {w : String} (hw : w ∈ F.pr) :
    (step prog s j v).g w x = s.g w x := by
  cases hins : prog[(s.cpu j).pc]? with
  | none => rw [step_none hins]
  | some ins =>
    have hcalm : calmI F ins = true := List.all_eq_true.1 hprog ins (List.mem_of_getElem? hins)
    simp only [calmI, Bool.and_eq_true] at hcalm
    rw [step_g hins hcalm.1.1]
    rcases exec_write s.g (s.cpu j) v ins w x with e | ⟨r, hr, hn, hi⟩
    · exact e
    · have := hcalm.2; rw [hr] at this
      simp only [hn, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at this
      have hat : atX F.X r = true := by simpa [hw] using this.2
      rw [atX_eval hat] at hi
      exact absurd hi hne

/-! ## The function's place, checked; its end -/

/-- `Emb`, as a check. -/
def embOK (prog : List Instr) (a : Nat) (P : List Instr) : Bool :=
  (List.range P.length).all (fun q => prog[q + a]? == (P[q]?).map (shiftI a))

theorem emb_of_ok {prog P : List Instr} {a : Nat} (h : embOK prog a P = true) : Emb prog a P := by
  intro q ins hq
  have hlt : q < P.length := by
    rcases Nat.lt_or_ge q P.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hq; cases hq
  have := List.all_eq_true.1 h q (List.mem_range.2 hlt)
  rw [beq_iff_eq, hq] at this
  exact this

/-- Every jump of the function lands in it or just past it. -/
def jumpsIn (P : List Instr) : Bool :=
  P.all (fun ins => match ins with
    | .br _ t => decide (t ≤ P.length)
    | .jmp t => decide (t ≤ P.length)
    | _ => true)

theorem step1_pc_le {P : List Instr} (h : jumpsIn P = true) (s : St) (hlt : s.2.1.pc < P.length) :
    (step1 P s).2.1.pc ≤ P.length := by
  have hP : P[s.2.1.pc]? = some P[s.2.1.pc] := List.getElem?_eq_getElem hlt
  generalize P[s.2.1.pc] = ins at hP
  have hj := List.all_eq_true.1 h ins (List.mem_of_getElem? hP)
  unfold step1; rw [hP]
  cases ins <;> simp only [execInstr] <;> try omega
  case br cd t =>
    simp only [decide_eq_true_eq] at hj
    split <;> omega
  case jmp t => simpa using hj

/-- Two runs that have both ended are the same run. -/
theorem run_stop {P : List Instr} {a b : Nat} {s : St} (ha : P[(run P a s).2.1.pc]? = none)
    (hb : P[(run P b s).2.1.pc]? = none) : run P a s = run P b s := by
  rcases Nat.le_total a b with h | h
  · exact (run_le ha h).symm
  · exact run_le hb h

/-- At the function's end, the CPU and what it reads of memory are
what the function's theorem says of `run`'s last state. -/
theorem Alone.exit {P : List Instr} {a : Nat} {F : Foot} {s : Sys n} {k : Fin n} {g0 : Store} {c0 : Cpu}
    {m : Nat} (h : Alone P a F s k g0 c0 m) (hend : P[(run P m (g0, c0, [])).2.1.pc]? = none) {N : Nat}
    {g' : Store} {c' : Cpu} {t' : List Nat} (hrun : run P N (g0, c0, []) = (g', c', t'))
    (hpc : P[c'.pc]? = none) :
    (s.cpu k).pc = c'.pc + a ∧ (s.cpu k).l = c'.l ∧ Agree F (c0.l F.X) s.g g' := by
  have e : run P m (g0, c0, []) = (g', c', t') := (run_stop hend (by rw [hrun]; exact hpc)).trans hrun
  obtain ⟨h1, h2, _, _, h5⟩ := h
  rw [e] at h1 h2 h5
  exact ⟨h1, h2, h5⟩

end Files.Alone
