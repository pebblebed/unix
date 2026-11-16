-- Copyright 2026 Pebblebed Management Company, LLC.
import files.parent

/-!
# files/parent_inv.lean

vnode.c's walk to the parent arrives at the directory the path's
last component would be looked up in and hands the component out:
files/parent.lean's `ParentArrives` and `ParentArrivesTab`, proved of
files/walk.lean's program (`parent_arrives`, `parent_arrives_tab`).

The directory. files/walk_j.lean's invariant is of either walk: its
constants say which (`Kc.par`) and its turn's fact is of
files/naming.lean's `walkZ`, the loop with the arm a walk to the
parent has (`walkZ_last`); files/walk_own.lean's steps are the same
steps, and files/walk_env.lean's and files/walk_inst.lean's layers
over them take either walk (`inv_envZ`, `sees_mounts`). So at the
walk's end `r` and `w` are `walkPz true`'s answer, which
`parent_names` says is `ParentOf`'s.

The name. `path_component` stores it through `nmout` and `nlout`,
two words files/walk_inv.lean's footprint counts as written and never
read, so the invariant there says nothing of them. Here (`CInv`):
while the CPU is in `path_component`, the two words in memory are the
two words of the function's run alone from its entry (`InC`; a quiet
instruction leaves a word the same in two memories that had it the
same, `quiet_cell`); at its return `compSpec` says what the run
stored; and from a return with `wk` PATH_END and no frame open, which
is the only way on to the walk's success (`Done`, by the program's
control flow: `flow_all`), no instruction of this CPU writes either
word (`out_pcs`) and no other CPU's does (`step_out_g`: each writes
at its own `nmout` and `nlout`). What was stored is the text the
turn's fact names (`K.tl`), which `parent_tail` says is `lastTail`.
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Files.Walk
open Model Files.Naming Files.Path Files.Alone Files.Join Files.Mtab

variable {n : Nat}

/-! ## The two words the name goes out through -/

/-- Every instruction that writes `nmout` or `nlout` writes it at the
index its own local of that name holds, and none assigns those
locals. -/
def outI (ins : Instr) : Bool :=
  localOf ins != some "nmout" && localOf ins != some "nlout" &&
  match writeOf ins with
  | none => true
  | some r => (r.name != "nmout" || atX "nmout" r) && (r.name != "nlout" || atX "nlout" r)

theorem out_all : progL.all outI = true := by decide

/-- No step changes a CPU's `nmout` or `nlout`. -/
theorem step_out_l (s : Sys n) (j i : Fin n) (v : Nat) :
    ((step progL s j v).cpu i).l "nmout" = (s.cpu i).l "nmout" ∧
    ((step progL s j v).cpu i).l "nlout" = (s.cpu i).l "nlout" := by
  cases hins : progL[(s.cpu j).pc]? with
  | none => rw [step_none hins]; exact ⟨rfl, rfl⟩
  | some ins =>
    have ho : outI ins = true := List.all_eq_true.1 out_all ins (List.mem_of_getElem? hins)
    have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hins)
    simp only [calmI, Bool.and_eq_true] at hcalm
    simp only [outI, Bool.and_eq_true, bne_iff_ne, ne_eq] at ho
    by_cases hi : i = j
    · subst hi
      rw [step_cpu_self hins hcalm.1.1]
      exact ⟨exec_l_other _ _ _ _ _ ho.1.1, exec_l_other _ _ _ _ _ ho.1.2⟩
    · rw [step_cpu_ne hi]; exact ⟨rfl, rfl⟩

/-- A step of a CPU whose `nmout` and `nlout` are not `N` and `L`
leaves the two words alone. -/
theorem step_out_g (s : Sys n) (j : Fin n) (v : Nat) {N L : Nat} (hN : (s.cpu j).l "nmout" ≠ N)
    (hL : (s.cpu j).l "nlout" ≠ L) :
    (step progL s j v).g "nmout" N = s.g "nmout" N ∧ (step progL s j v).g "nlout" L = s.g "nlout" L := by
  cases hins : progL[(s.cpu j).pc]? with
  | none => rw [step_none hins]; exact ⟨rfl, rfl⟩
  | some ins =>
    have ho : outI ins = true := List.all_eq_true.1 out_all ins (List.mem_of_getElem? hins)
    have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hins)
    simp only [calmI, Bool.and_eq_true] at hcalm
    simp only [outI, Bool.and_eq_true] at ho
    rw [step_g hins hcalm.1.1]
    constructor
    · rcases exec_write s.g (s.cpu j) v ins "nmout" N with e | ⟨r, hr, hn, hi⟩
      · exact e
      · have := ho.2; rw [hr] at this
        simp only [hn, Bool.and_eq_true, Bool.or_eq_true, bne_self_eq_false, Bool.false_eq_true, false_or] at this
        rw [atX_eval this.1] at hi
        exact absurd hi hN
    · rcases exec_write s.g (s.cpu j) v ins "nlout" L with e | ⟨r, hr, hn, hi⟩
      · exact e
      · have := ho.2; rw [hr] at this
        simp only [hn, Bool.and_eq_true, Bool.or_eq_true, bne_self_eq_false, Bool.false_eq_true, false_or] at this
        rw [atX_eval this.2] at hi
        exact absurd hi hL

/-- Outside `path_component` no instruction writes either word. -/
theorem out_pcs : (List.range 492).all (fun p => (36 ≤ p && p < 84) ||
    match progL[p]? with
    | some ins => (match writeOf ins with
        | none => true
        | some r => r.name != "nmout" && r.name != "nlout")
    | none => true) = true := by decide

theorem step_out_own (s : Sys n) (k : Fin n) (v : Nat) (hpc : ¬ (36 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 84))
    (N L : Nat) :
    (step progL s k v).g "nmout" N = s.g "nmout" N ∧ (step progL s k v).g "nlout" L = s.g "nlout" L := by
  cases hins : progL[(s.cpu k).pc]? with
  | none => rw [step_none hins]; exact ⟨rfl, rfl⟩
  | some ins =>
    have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hins)
    simp only [calmI, Bool.and_eq_true] at hcalm
    have hlt : (s.cpu k).pc < 492 := by
      rcases Nat.lt_or_ge (s.cpu k).pc 492 with h | h
      · exact h
      · rw [List.getElem?_eq_none (by simpa [progL] using h)] at hins; cases hins
    have ht := List.all_eq_true.1 out_pcs _ (List.mem_range.2 hlt)
    rw [hins] at ht
    have hpc' : ((36 ≤ (s.cpu k).pc) && decide ((s.cpu k).pc < 84)) = false := by
      simpa using hpc
    simp only [hpc', Bool.false_or] at ht
    rw [step_g hins hcalm.1.1]
    constructor
    · rcases exec_write s.g (s.cpu k) v ins "nmout" N with e | ⟨r, hr, hn, _⟩
      · exact e
      · rw [hr] at ht; simp [hn] at ht
    · rcases exec_write s.g (s.cpu k) v ins "nlout" L with e | ⟨r, hr, hn, _⟩
      · exact e
      · rw [hr] at ht; simp [hn] at ht

/-- A quiet instruction on two memories that have the same word and
one CPU leaves them with the same word. -/
theorem quiet_cell {ins : Instr} (hq : quietI F ins = true) {g g' : Store} {c : Cpu} (v : Nat) (w : String)
    (i : Nat) (h : g w i = g' w i) : (execInstr g c v ins).1 w i = (execInstr g' c 0 ins).1 w i := by
  cases ins <;> simp only [quietI, Bool.false_eq_true] at hq <;> simp only [execInstr] <;> try exact h
  case store r e => simp only [Store.set_def]; split <;> first | rfl | exact h

/-! ## The control flow -/

/-- Where an instruction at `p` can go. -/
def nxt (p : Nat) : Instr → List Nat
  | .br _ t => [p + 1, t]
  | .jmp t => [t]
  | _ => [p + 1]

theorem exec_nxt (g : Store) (c : Cpu) (v : Nat) (ins : Instr) : (execInstr g c v ins).2.pc ∈ nxt c.pc ins := by
  cases ins <;> simp only [execInstr, nxt, List.mem_cons, List.not_mem_nil, or_false]
  case br cd t => split <;> simp

/-- How the walk's success tail is reached: each pc of it from the
one before, the loop's head from 35, the return from the tail or from
an error's assignment. -/
def flowOK (p q : Nat) : Bool :=
  (q != 36 || p == 35) && (!(37 ≤ q && q ≤ 84) || (36 ≤ p && p < 84)) &&
  (q != 85 || p == 84) && (q != 86 || p == 85) && (q != 87 || p == 86) &&
  (q != 96 || p == 87 || p == 95) && (q != 106 || p == 96 || p == 105) && (q != 107 || p == 106) &&
  (!(108 ≤ q && q ≤ 112) || (107 ≤ p && p ≤ 111)) && (q != 125 || p == 112) && (q != 126 || p == 125) &&
  (q != 127 || p == 126) &&
  (!(467 ≤ q) || 467 ≤ p || p == 35 || p == 123 || p == 127 || p == 150 || p == 163 || p == 370 || p == 417)

theorem flow_all : (List.range 492).all (fun p =>
    match progL[p]? with
    | some ins => (nxt p ins).all (flowOK p)
    | none => true) = true := by decide

theorem step_flow (s : Sys n) (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 492) :
    flowOK (s.cpu k).pc ((step progL s k v).cpu k).pc = true := by
  have ht := List.all_eq_true.1 flow_all _ (List.mem_range.2 hlt)
  cases hins : progL[(s.cpu k).pc]? with
  | none => rw [List.getElem?_eq_none_iff] at hins; simp [progL] at hins; omega
  | some ins =>
    rw [hins] at ht
    have hcalm : calmI F ins = true := List.all_eq_true.1 calm ins (List.mem_of_getElem? hins)
    simp only [calmI, Bool.and_eq_true] at hcalm
    rw [step_cpu_self hins hcalm.1.1]
    exact List.all_eq_true.1 ht _ (exec_nxt _ _ _ _)
/-! ## The invariant of the two words -/

variable {E : Env} {K : Kc}

/-- The two words hold the name: the address of the text handed out,
and the length of its first component. -/
def Cells (E : Env) (K : Kc) (N L : Nat) (g : Store) : Prop :=
  Str E.g0 (g "nmout" N) K.tl ∧ g "nlout" L = (word K.tl).length

/-- The CPU is past a return of `path_component` with PATH_END and no
frame open, on the way to the walk's success. -/
def Done (K : Kc) (c : Cpu) : Prop :=
  (c.pc = 84 ∧ c.l "wk" = 0 ∧ c.l "wfd" = 0) ∨ (c.pc = 85 ∧ c.l "wfd" = 0) ∨ c.pc = 86 ∨ c.pc = 87 ∨
  (c.pc = 96 ∧ c.l "lnk" = 0) ∨ (c.pc = 106 ∧ c.l "lnk" = 0) ∨ (107 ≤ c.pc ∧ c.pc ≤ 112) ∨
  (125 ≤ c.pc ∧ c.pc ≤ 127) ∨ (467 ≤ c.pc ∧ ∃ d, K.A = .ok d)

/-- The CPU is in `path_component`, entered where the loop's head
held, and the two words in memory are its run's. -/
def InC (E : Env) (K : Kc) (N L : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ∃ G g1 c1 m, Alone componentW 36 F (subS E.g0 s) k g1 c1 m ∧ c1.pc = 0 ∧ RO E g1 ∧
    H31 E K G c1.l (g1 "ws_p" K.X) ∧ c1.l "ws" = K.X ∧ c1.l "nmout" = N ∧ c1.l "nlout" = L ∧
    (run componentW m (g1, c1, [])).2.1.pc < componentW.length ∧
    s.g "nmout" N = (run componentW m (g1, c1, [])).1 "nmout" N ∧
    s.g "nlout" L = (run componentW m (g1, c1, [])).1 "nlout" L

structure CInv (E : Env) (K : Kc) (N L : Nat) (k : Fin n) (s : Sys n) : Prop where
  nm : (s.cpu k).l "nmout" = N
  nl : (s.cpu k).l "nlout" = L
  oth : ∀ j, j ≠ k → (s.cpu j).l "nmout" ≠ N ∧ (s.cpu j).l "nlout" ≠ L
  head : (s.cpu k).pc = 36 → ∃ G, Jg E K G (sub E.g0 s.g) (s.cpu k)
  inc : 36 < (s.cpu k).pc → (s.cpu k).pc < 84 → InC E K N L s k
  done : Done K (s.cpu k) → Cells E K N L s.g

/-- Outside the readers the invariant has the pc's predicate. -/
theorem jg_of {k : Fin n} {s : Sys n} (h : InvE E K k s)
    (hp : ¬ (6 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 22) ∧ ¬ (36 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 84) ∧
      ¬ (170 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 196) ∧ ¬ (215 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 222) ∧
      ¬ (253 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 260) ∧ ¬ (264 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 297) ∧
      ¬ (315 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 326) ∧ ¬ (426 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 442)) :
    ∃ G, Jg E K G (sub E.g0 s.g) (s.cpu k) := by
  have l1 : beginL.length = 16 := by decide
  have l2 : componentW.length = 48 := by decide
  have l3 : stepKindL.length = 26 := by decide
  have l7 : Ifs.ifsL.length = 33 := by decide
  rcases h.j with (⟨G, hJ⟩ | hin | hin | hin | hin | hin) | hw | hw | hw
  · exact ⟨G, hJ⟩
  iterate 5
    obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt'⟩ := hin
    have := hal.pc
    have hc : ((subS E.g0 s).cpu k).pc = (s.cpu k).pc := rfl
    omega
  all_goals
    obtain ⟨G, l1', hlo, hhi, _, _⟩ := hw
    omega

/-- A step inside `path_component`: a word that was the run's is the
run's. -/
theorem cell_self {s : Sys n} {k : Fin n} {g1 : Store} {c1 : Cpu} {m : Nat}
    (hal : Alone componentW 36 F (subS E.g0 s) k g1 c1 m)
    (hlt : (run componentW m (g1, c1, [])).2.1.pc < componentW.length) (v : Nat) (w : String) (i : Nat)
    (hc : s.g w i = (run componentW m (g1, c1, [])).1 w i) :
    (step progL s k v).g w i = (run componentW (m + 1) (g1, c1, [])).1 w i := by
  obtain ⟨hpc, hl, hid, _, _⟩ := hal
  generalize hR : run componentW m (g1, c1, []) = R at hpc hl hid hlt hc
  have hP' : componentW[R.2.1.pc]? = some componentW[R.2.1.pc] := List.getElem?_eq_getElem hlt
  generalize componentW[R.2.1.pc] = ins at hP'
  have hqi : quietI F ins = true := List.all_eq_true.1 q_component ins (List.mem_of_getElem? hP')
  have hpl : ins.plain = true := by cases ins <;> simp [quietI] at hqi <;> rfl
  have hpc' : (s.cpu k).pc = R.2.1.pc + 36 := hpc
  have hprog : progL[(s.cpu k).pc]? = some (shiftI 36 ins) := by rw [hpc']; exact e_component _ _ hP'
  have hc' : s.cpu k = { R.2.1 with pc := R.2.1.pc + 36 } := Cpu.ext' hpc hid hl
  rw [run_succ, hR]
  unfold step1
  rw [hP', step_g hprog (by rw [shiftI_plain]; exact hpl), hc', exec_g_shift]
  exact quiet_cell hqi v w i hc

theorem i35 : progL[35]? = some (.br .tt 467) := by decide
theorem i84 : progL[84]? = some (.br (.eq (.var "wk") (.sym "PATH_END" 0)) 139) := by decide
theorem i85 : progL[85]? = some (.br (.eq (.var "wfd") (.lit 0)) 88) := by decide
theorem i95 : progL[95]? = some (.assign "wfl" (.var "sq")) := by decide
theorem i96 : progL[96]? = some (.br (.ne (.var "lnk") (.sym "NULL" 0)) 106) := by decide
theorem i105 : progL[105]? = some (.jmp 106) := by decide
theorem i106 : progL[106]? = some (.br (.eq (.var "lnk") (.sym "NULL" 0)) 129) := by decide

/-- The success tail is entered only at `path_component`'s return:
a step outside the function that is on it began on it. -/
theorem done_back {k : Fin n} {s : Sys n} (h : InvE E K k s) (v : Nat)
    (hp : ¬ (36 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 84)) (hd : Done K ((step progL s k v).cpu k)) :
    Done K (s.cpu k) := by
  by_cases hge : 492 ≤ (s.cpu k).pc
  · have : progL[(s.cpu k).pc]? = none := List.getElem?_eq_none (by simpa [progL] using hge)
    rw [step_none this] at hd; exact hd
  have hlt : (s.cpu k).pc < 492 := by omega
  have hf := step_flow s k v hlt
  obtain ⟨q, hq⟩ : ∃ q, ((step progL s k v).cpu k).pc = q := ⟨_, rfl⟩
  unfold Done at hd
  rw [hq] at hf hd
  simp only [flowOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f36, f84⟩, f85⟩, f86⟩, f87⟩, f96⟩, f106⟩, f107⟩, f108⟩, f125⟩, f126⟩, f127⟩, f467⟩ := hf
  have jg := fun hr => jg_of h hr
  rcases hd with ⟨e, _, _⟩ | ⟨e, hw⟩ | e | e | ⟨e, hw⟩ | ⟨e, hw⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e, d, hA⟩
  · exfalso; rcases f84 with x | x
    · omega
    · exact hp x
  · -- 85, from 84
    have p : (s.cpu k).pc = 84 := by omega
    have hi := i84; rw [← p] at hi
    obtain ⟨_, a2, a3⟩ := st_br (v := v) hi
    rw [hq, e, p] at a2
    rw [a3] at hw
    refine .inl ⟨p, ?_, hw⟩
    by_cases hc : (Cond.eq (.var "wk") (.sym "PATH_END" 0)).eval (s.cpu k) = true
    · simpa [Cond.eval, Expr.eval] using hc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at a2; omega
  · -- 86, from 85
    have p : (s.cpu k).pc = 85 := by omega
    have hi := i85; rw [← p] at hi
    obtain ⟨_, a2, _⟩ := st_br (v := v) hi
    rw [hq, e, p] at a2
    refine .inr (.inl ⟨p, ?_⟩)
    by_cases hc : (Cond.eq (.var "wfd") (.lit 0)).eval (s.cpu k) = true
    · simpa [Cond.eval, Expr.eval] using hc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at a2; omega
  · have p : (s.cpu k).pc = 86 := by omega
    exact .inr (.inr (.inl p))
  · -- 96, from 87 or from the frame's closing
    have p : (s.cpu k).pc = 87 ∨ (s.cpu k).pc = 95 := by
      rcases f96 with (x | x) | x
      · exact absurd e x
      · exact .inl x
      · exact .inr x
    rcases p with p | p
    · exact .inr (.inr (.inr (.inl p)))
    · exfalso
      have hi := i95; rw [← p] at hi
      obtain ⟨_, _, a3⟩ := st_assign (v := v) hi
      rw [a3] at hw
      have hl0 : (s.cpu k).l "lnk" = 0 := by simpa [upd_apply] using hw
      obtain ⟨G, hJ⟩ := jg (by omega)
      unfold Jg at hJ; rw [p] at hJ; simp only [jp95] at hJ
      obtain ⟨⟨he, _, hl⟩, hpair⟩ := hJ
      obtain ⟨f, tl, hst⟩ := List.exists_cons_of_ne_nil he.2.2.2.2.1
      have : pair ((s.cpu k).l "sq") ((s.cpu k).l "lnk") = pair (enc (tl.map Fr.link)) f.link := by
        rw [hpair, hl, hst]; rfl
      have e2 := (pair_inj this).2
      have := (he.2.2.2.2.2.1.1 f (by rw [hst]; exact List.mem_cons_self ..)).2
      rw [← e2, hl0] at this; exact this rfl
  · -- 106, from 96 or from the frame closed
    have p : (s.cpu k).pc = 96 ∨ (s.cpu k).pc = 105 := by
      rcases f106 with (x | x) | x
      · exact absurd e x
      · exact .inl x
      · exact .inr x
    rcases p with p | p
    · have hi := i96; rw [← p] at hi
      obtain ⟨_, _, a3⟩ := st_br (v := v) hi
      rw [a3] at hw
      exact .inr (.inr (.inr (.inr (.inl ⟨p, hw⟩))))
    · exfalso
      have hi := i105; rw [← p] at hi
      obtain ⟨_, _, a3⟩ := st_jmp (v := v) hi
      rw [a3] at hw
      obtain ⟨G, hJ⟩ := jg (by omega)
      unfold Jg at hJ; rw [p] at hJ; simp only [jp105] at hJ
      exact hJ.2 hw
  · -- 107 to 112
    by_cases e7 : q = 107
    · have p : (s.cpu k).pc = 106 := by omega
      have hi := i106; rw [← p] at hi
      obtain ⟨_, a2, _⟩ := st_br (v := v) hi
      rw [hq, e7, p] at a2
      refine .inr (.inr (.inr (.inr (.inr (.inl ⟨p, ?_⟩)))))
      by_cases hc : (Cond.eq (.var "lnk") (.sym "NULL" 0)).eval (s.cpu k) = true
      · simpa [Cond.eval, Expr.eval] using hc
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at a2; omega
    · have : 107 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 111 := by
        rcases f108 with x | x
        · omega
        · exact x
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨this.1, by omega⟩))))))
  · -- 125 to 127
    have : (s.cpu k).pc = 112 ∨ (s.cpu k).pc = 125 ∨ (s.cpu k).pc = 126 := by
      rcases f125 with x | x
      · rcases f126 with y | y
        · rcases f127 with z | z
          · omega
          · exact .inr (.inr z)
        · exact .inr (.inl y)
      · exact .inl x
    rcases this with p | p | p
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))))))
  · -- the return
    have hA' : ∀ e', K.A ≠ .error e' := fun e' x => by rw [hA] at x; cases x
    rcases f467 with (((((((x | x) | x) | x) | x) | x) | x) | x) | x
    · omega
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨x, d, hA⟩)))))))
    · exfalso
      have hi := i35; rw [← x] at hi
      obtain ⟨_, a2, _⟩ := st_br (v := v) hi
      rw [hq, x] at a2
      simp only [Cond.eval, ite_true] at a2
      omega
    · exfalso
      obtain ⟨G, hJ⟩ := jg (by omega)
      unfold Jg at hJ; rw [x] at hJ; simp only [jp123] at hJ
      exact hA' _ hJ.2.1
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))))))
    · exfalso
      obtain ⟨G, hJ⟩ := jg (by omega)
      unfold Jg at hJ; rw [x] at hJ; simp only [jp150] at hJ
      exact hA' _ hJ.2.1
    · exfalso
      obtain ⟨G, hJ⟩ := jg (by omega)
      unfold Jg at hJ; rw [x] at hJ; simp only [jp163] at hJ
      exact hA' _ hJ.2.1
    · exfalso
      obtain ⟨G, hJ⟩ := jg (by omega)
      unfold Jg at hJ; rw [x] at hJ; simp only [jp370] at hJ
      obtain ⟨_, e', he', _⟩ := hJ
      exact hA' _ he'
    · exfalso
      obtain ⟨G, hJ⟩ := jg (by omega)
      unfold Jg at hJ; rw [x] at hJ; simp only [jp417] at hJ
      exact hA' _ hJ.2.1

/-- The invariant is kept by a step that is not the walking CPU's
and writes neither word. -/
theorem cinv_frame {N L : Nat} {k : Fin n} {s s' : Sys n} (h : CInv E K N L k s) (ho : Out E.g0 K.X k s s')
    (hl : ∀ i, (s'.cpu i).l "nmout" = (s.cpu i).l "nmout" ∧ (s'.cpu i).l "nlout" = (s.cpu i).l "nlout")
    (hg : s'.g "nmout" N = s.g "nmout" N ∧ s'.g "nlout" L = s.g "nlout" L) : CInv E K N L k s' := by
  have hpr' : ∀ w, w ∈ F.pr → sub E.g0 s'.g w K.X = sub E.g0 s.g w K.X := fun w hw => by
    rw [sub_read _ _ (pr_ne hw).1 (pr_ne hw).2, sub_read _ _ (pr_ne hw).1 (pr_ne hw).2]; exact ho.pr w hw
  refine ⟨by rw [(hl k).1]; exact h.nm, by rw [(hl k).2]; exact h.nl,
    fun j hj => by rw [(hl j).1, (hl j).2]; exact h.oth j hj, ?_, ?_, ?_⟩
  · intro hp
    rw [ho.c] at hp ⊢
    obtain ⟨G, hJ⟩ := h.head hp
    refine ⟨G, ?_⟩
    unfold Jg at hJ ⊢
    rw [hpr' _ (by simp [F]), hpr' _ (by simp [F]), hpr' _ (by simp [F]), hpr' _ (by simp [F])]
    exact hJ
  · intro h1 h2
    rw [ho.c] at h1 h2
    obtain ⟨G, g1, c1, m, hal, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.inc h1 h2
    have e : c1.l F.X = K.X := a4
    have hc' : (subS E.g0 s').cpu k = (subS E.g0 s).cpu k := ho.c
    refine ⟨G, g1, c1, m, ⟨by rw [hc']; exact hal.pc, by rw [hc']; exact hal.l, by rw [hc']; exact hal.id,
      by rw [hc']; exact hal.x, ⟨fun w hw i => ?_, fun w hw => ?_⟩⟩, a1, a2, a3, a4, a5, a6, a7,
      by rw [hg.1]; exact a8, by rw [hg.2]; exact a9⟩
    · have := hal.agree.1 w hw i
      rw [← this]; exact ho.ro w hw i
    · have := hal.agree.2 w hw
      rw [e] at this ⊢
      rw [← this]; exact hpr' w hw
  · intro hd
    rw [ho.c] at hd
    have := h.done hd
    exact ⟨by show Str E.g0 (s'.g "nmout" N) K.tl; rw [hg.1]; exact this.1,
      by show s'.g "nlout" L = _; rw [hg.2]; exact this.2⟩

/-- What `path_component` stored at a return with PATH_END and no
frame open, on a walk to the parent. -/
theorem comp_cells (hpar : K.par = true) {N L : Nat} (hN0 : N ≠ 0) {s : Sys n} {k : Fin n} {G : Gh}
    {g1 : Store} {c1 : Cpu} {m : Nat}
    (hal : Alone componentW 36 F s k g1 c1 m) (hpc0 : c1.pc = 0) (hro : RO E g1)
    (hJ : H31 E K G c1.l (g1 "ws_p" K.X)) (hx : c1.l "ws" = K.X) (hn : c1.l "nmout" = N)
    (hlo : c1.l "nlout" = L)
    (hend : (run componentW m (g1, c1, [])).2.1.pc = componentW.length)
    (hwk : (s.cpu k).l "wk" = 0) (hwfd : (s.cpu k).l "wfd" = 0) :
    Str E.g0 ((run componentW m (g1, c1, [])).1 "nmout" N) K.tl ∧
    (run componentW m (g1, c1, [])).1 "nlout" L = (word K.tl).length := by
  obtain ⟨mm, g', hg', _, fr, _, s3, hspec⟩ := comp_exit hal hpc0 hro hJ hx hend
  obtain ⟨hHc, _, hP⟩ := hJ
  have hfx := hd_fx hHc.1
  have hI := hd_it hHc.1
  have hwfd1 : c1.l "wfd" = G.stk.length := (hd_fw hHc.1).1
  have hwl : c1.l "want_last" = 0 := hfx.2.2.2.1.1 hpar
  have hwfd0 : c1.l "wfd" = 0 := by rw [← fr "wfd" (by decide)]; exact hwfd
  have hstk : G.stk = [] := List.length_eq_zero_iff.1 (by rw [← hwfd1]; exact hwfd0)
  have ht : G.texts = [] := by simp [Gh.texts, hstk]
  have hflag : (if c1.l "want_last" = 0 ∧ c1.l "wfd" = 0 then 0 else 1) = 0 := by simp [hwl, hwfd0]
  unfold compSpec at hspec
  rw [hP, hro.1, hro.2.1, hflag, hn, hlo, hwk] at hspec
  rw [hg']
  have e := hI.2
  have hnil := Str.nil_iff hI.1
  by_cases hrem : G.rem = []
  · have h0 : E.g0 "pbyte" G.p = 0 := hnil.2 hrem
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hN0⟩)] at hspec
    have hgg := (Prod.mk.inj hspec).1
    rw [hrem, ht, walkZ_end] at e
    have htl : K.tl = [] := (Prod.mk.inj e).2.symm
    rw [hgg, htl]
    refine ⟨?_, by simp [Store.set_def, word]⟩
    have : ((g1.set "nmout" N G.p).set "nlout" L 0) "nmout" N = G.p := by simp [Store.set_def]
    rw [this, ← hrem]; exact hI.1
  have h0 : ¬ E.g0 "pbyte" G.p = 0 := fun h => hrem (hnil.1 h)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hspec
  by_cases hlong : 255 < G.wd.length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlong)] at hspec
    have := (Prod.mk.inj hspec).2
    split at this <;> omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hlong)] at hspec
  have hrest : (E.g0 "pbyte" (G.p + G.wd.length + mm) = 0) ↔ G.rest = [] := Str.nil_iff s3
  by_cases hr : G.rest = []
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hrest.2 hr, rfl⟩)] at hspec
    by_cases hd : E.g0 "isdir" G.cur = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)] at hspec
      have := (Prod.mk.inj hspec).2
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at hspec
      have hgg := (Prod.mk.inj hspec).1
      rw [ht, hpar, walkZ_last _ _ _ _ _ _ hrem hlong hr] at e
      have htl : K.tl = G.rem := (Prod.mk.inj e).2.symm
      rw [hgg, htl]
      refine ⟨?_, by simp [Store.set_def, Gh.wd]⟩
      have : ((g1.set "nmout" N G.p).set "nlout" L G.wd.length) "nmout" N = G.p := by simp [Store.set_def]
      rw [this]; exact hI.1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun x => hr (hrest.1 x.1)))] at hspec
    have := (Prod.mk.inj hspec).2
    split at this <;> omega

/-- The invariant is kept by the walking CPU's step. -/
theorem cinv_self (hB : Boot E.W K.root) (hW : Lnk E) (hS : Str E.g0 K.path K.s)
    (hA : walkPz K.par E.W K.root K.start K.follow K.s = (K.A, K.tl)) (hpar : K.par = true)
    {N L : Nat} (hN0 : N ≠ 0) {k : Fin n} {s : Sys n} (h : InvE E K k s) (hc : CInv E K N L k s) (v : Nat)
    (hsee : ∀ r, reading s (step progL s k v) k = some r → E.Sees r) :
    CInv E K N L k (step progL s k v) := by
  have hl := fun i => step_out_l s k i v
  by_cases hge : 492 ≤ (s.cpu k).pc
  · have : progL[(s.cpu k).pc]? = none := List.getElem?_eq_none (by simpa [progL] using hge)
    rw [step_none this]; exact hc
  have hlt : (s.cpu k).pc < 492 := by omega
  have hf := step_flow s k v hlt
  simp only [flowOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f36, f84⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hf
  refine ⟨by rw [(hl k).1]; exact hc.nm, by rw [(hl k).2]; exact hc.nl,
    fun j hj => by rw [(hl j).1, (hl j).2]; exact hc.oth j hj, ?_, ?_, ?_⟩ <;>
  by_cases hin : 36 ≤ (s.cpu k).pc ∧ (s.cpu k).pc < 84
  -- the loop's head, from inside the function: never
  · intro hp; omega
  -- the loop's head, from 35
  · intro hp
    have p : (s.cpu k).pc = 35 := by omega
    obtain ⟨G, hJ⟩ := jg_of h (by omega)
    have hi := i35; rw [← p] at hi
    have hsim : subS E.g0 (step progL s k v) = step progL (subS E.g0 s) k v :=
      step_sim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsee
    obtain ⟨G', hG'⟩ := own hB hW hS hA h.ro hJ hi (by omega) (v := v)
    refine ⟨G', ?_⟩
    have e1 : sub E.g0 (step progL s k v).g = (step progL (subS E.g0 s) k v).g := congrArg Sys.g hsim
    have e2 : (step progL s k v).cpu k = (step progL (subS E.g0 s) k v).cpu k := congrFun (congrArg Sys.cpu hsim) k
    rw [e1, e2, step_g (s := subS E.g0 s) hi rfl, step_cpu_self (s := subS E.g0 s) hi rfl]
    exact hG'
  -- inside the function
  · intro h1 h2
    have hsim : subS E.g0 (step progL s k v) = step progL (subS E.g0 s) k v :=
      step_sim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsee
    have hw : ∃ G g1 c1 m, Alone componentW 36 F (subS E.g0 s) k g1 c1 m ∧ c1.pc = 0 ∧ RO E g1 ∧
        H31 E K G c1.l (g1 "ws_p" K.X) ∧ c1.l "ws" = K.X ∧ c1.l "nmout" = N ∧ c1.l "nlout" = L ∧
        (run componentW m (g1, c1, [])).2.1.pc < componentW.length ∧
        s.g "nmout" N = (run componentW m (g1, c1, [])).1 "nmout" N ∧
        s.g "nlout" L = (run componentW m (g1, c1, [])).1 "nlout" L := by
      by_cases p36 : (s.cpu k).pc = 36
      · obtain ⟨G, hJ⟩ := hc.head p36
        unfold Jg at hJ; rw [p36] at hJ; simp only [jp36] at hJ
        exact ⟨G, sub E.g0 s.g, { s.cpu k with pc := 0 }, 0,
          Alone.enter componentW F (s := subS E.g0 s) p36, rfl, h.ro, hJ, h.x, hc.nm, hc.nl,
          (by show 0 < componentW.length; decide),
          (show s.g "nmout" N = sub E.g0 s.g "nmout" N from (sub_read E.g0 s.g (by decide) (by decide) N).symm),
          (show s.g "nlout" L = sub E.g0 s.g "nlout" L from (sub_read E.g0 s.g (by decide) (by decide) L).symm)⟩
      · exact hc.inc (by omega) hin.2
    obtain ⟨G, g1, c1, m, hal, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hw
    have hal' : Alone componentW 36 F (subS E.g0 (step progL s k v)) k g1 c1 (m + 1) := by
      rw [hsim]
      exact hal.self e_component q_component (by rw [hal.pc]; omega) v
    have hle := step1_pc_le j_component (run componentW m (g1, c1, [])) a7
    rw [← run_succ] at hle
    have hpc' := hal'.pc
    have hpc'' : ((step progL s k v).cpu k).pc = (run componentW (m + 1) (g1, c1, [])).2.1.pc + 36 := hpc'
    have l2 : componentW.length = 48 := by decide
    exact ⟨G, g1, c1, m + 1, hal', a1, a2, a3, a4, a5, a6, by omega, cell_self hal a7 v _ _ a8,
      cell_self hal a7 v _ _ a9⟩
  -- into the function from outside: never
  · intro h1 h2; exfalso; rcases f84 with x | x
    · omega
    · exact hin x
  -- the success tail, at the function's return
  · intro hd
    have hsim : subS E.g0 (step progL s k v) = step progL (subS E.g0 s) k v :=
      step_sim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsee
    have hw : ∃ G g1 c1 m, Alone componentW 36 F (subS E.g0 s) k g1 c1 m ∧ c1.pc = 0 ∧ RO E g1 ∧
        H31 E K G c1.l (g1 "ws_p" K.X) ∧ c1.l "ws" = K.X ∧ c1.l "nmout" = N ∧ c1.l "nlout" = L ∧
        (run componentW m (g1, c1, [])).2.1.pc < componentW.length ∧
        s.g "nmout" N = (run componentW m (g1, c1, [])).1 "nmout" N ∧
        s.g "nlout" L = (run componentW m (g1, c1, [])).1 "nlout" L := by
      by_cases p36 : (s.cpu k).pc = 36
      · obtain ⟨G, hJ⟩ := hc.head p36
        unfold Jg at hJ; rw [p36] at hJ; simp only [jp36] at hJ
        exact ⟨G, sub E.g0 s.g, { s.cpu k with pc := 0 }, 0,
          Alone.enter componentW F (s := subS E.g0 s) p36, rfl, h.ro, hJ, h.x, hc.nm, hc.nl,
          (by show 0 < componentW.length; decide),
          (show s.g "nmout" N = sub E.g0 s.g "nmout" N from (sub_read E.g0 s.g (by decide) (by decide) N).symm),
          (show s.g "nlout" L = sub E.g0 s.g "nlout" L from (sub_read E.g0 s.g (by decide) (by decide) L).symm)⟩
      · exact hc.inc (by omega) hin.2
    obtain ⟨G, g1, c1, m, hal, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hw
    have hal' : Alone componentW 36 F (subS E.g0 (step progL s k v)) k g1 c1 (m + 1) := by
      rw [hsim]
      exact hal.self e_component q_component (by rw [hal.pc]; omega) v
    have hle := step1_pc_le j_component (run componentW m (g1, c1, [])) a7
    rw [← run_succ] at hle
    have hpc'' : ((step progL s k v).cpu k).pc = (run componentW (m + 1) (g1, c1, [])).2.1.pc + 36 := hal'.pc
    have l2 : componentW.length = 48 := by decide
    have c8 := cell_self hal a7 v _ _ a8
    have c9 := cell_self hal a7 v _ _ a9
    unfold Done at hd
    rcases hd with ⟨e, hwk, hwfd⟩ | ⟨e, _⟩ | e | e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e, _⟩ <;> try omega
    have hend : (run componentW (m + 1) (g1, c1, [])).2.1.pc = componentW.length := by omega
    have := comp_cells hpar hN0 hal' a1 a2 a3 a4 a5 a6 hend hwk hwfd
    exact ⟨by show Str E.g0 ((step progL s k v).g "nmout" N) K.tl; rw [c8]; exact this.1,
      by show (step progL s k v).g "nlout" L = _; rw [c9]; exact this.2⟩
  -- the success tail, outside the function
  · intro hd
    have := hc.done (done_back h v hin hd)
    obtain ⟨g1, g2⟩ := step_out_own s k v hin N L
    exact ⟨by show Str E.g0 ((step progL s k v).g "nmout" N) K.tl; rw [g1]; exact this.1,
      by show (step progL s k v).g "nlout" L = _; rw [g2]; exact this.2⟩

/-- The invariant of the two words at every instant up to `T`. -/
theorem cinv_run (hB : Boot E.W K.root) (hW : Lnk E) (hS : Str E.g0 K.path K.s)
    (hA : walkPz K.par E.W K.root K.start K.follow K.s = (K.A, K.tl)) (hpar : K.par = true)
    {N L : Nat} (hN0 : N ≠ 0) {k : Fin n} {S : Nat → Sys n} (hr : IsRunE S) (T : Nat)
    (hinv : ∀ t, t ≤ T → InvE E K k (S t))
    (hsee : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → E.Sees r)
    (h0 : CInv E K N L k (S 0)) : ∀ t, t ≤ T → CInv E K N L k (S t)
  | 0, _ => h0
  | t + 1, ht => by
    have ih := cinv_run hB hW hS hA hpar hN0 hr T hinv hsee h0 t (by omega)
    have hi := hinv t (by omega)
    rcases hr t with ⟨i, v, e⟩ | henv
    · by_cases hik : i = k
      · subst hik
        rw [e]
        exact cinv_self hB hW hS hA hpar hN0 hi ih v (fun r hrd => hsee t (by omega) r (by rw [e]; exact hrd))
      · rw [e]
        exact cinv_frame ih (out_step hik (hi.inj i hik) v) (fun j => step_out_l (S t) i j v)
          (step_out_g (S t) i v (ih.oth i hik).1 (ih.oth i hik).2)
    · exact cinv_frame ih (out_env henv) (fun j => by rw [henv.1]; exact ⟨rfl, rfl⟩)
        ⟨by rw [henv.2 _ (by decide) (by decide) (by decide)], by rw [henv.2 _ (by decide) (by decide) (by decide)]⟩

/-! ## The theorems -/

/-- vnode.c's walk to the parent, beside mounts and unmounts:
files/parent.lean's statement. -/
theorem parent_arrives : ParentArrives := by
  intro n kids tab lt ra cv g0 S k text T hr hH htab hg0 hpc hwl hnm hS hl0 hlt hX hNL htree hB hag hend
  have hwl' : true = true ↔ ((S 0).cpu k).l "want_last" = 0 := by simp [hwl]
  have hsee := sees_mounts true kids tab lt ra cv g0 S k text T hr hH htab hg0 hpc hwl' hS hl0 hlt hX htree
    hB hag
  have hinv := fun t (ht : t ≤ T) => inv_envZ true kids lt ra cv g0 S k text t hr hg0 hpc hwl' hS hl0 hlt hX
    htree hB (fun u hu => hsee u (by omega))
  generalize hEE : envW g0 kids lt ra cv = E at hB hsee hinv ⊢
  generalize hAA : walkPz true E.W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start")
    (decide (((S 0).cpu k).l "follow" ≠ 0)) text = A at hinv
  generalize hKK : kcZ ((S 0).cpu k) text true A = K at hinv
  have eg : E.g0 = g0 := by rw [← hEE]; rfl
  have hbytes : ∀ i, E.g0 "pbyte" i = (S 0).g "pbyte" i := fun i => by
    rw [eg, hg0 "pbyte" (by decide) (by decide)]
  have hW : Lnk E :=
    ⟨by rw [eg, hg0 "islnk" (by decide) (by decide)]; exact hl0,
     fun v hv => by
      have hv' : (S 0).g "islnk" v ≠ 0 := by
        rw [← hg0 "islnk" (by decide) (by decide), ← eg]; exact hv
      have e1 : E.g0 "vlink" v = (S 0).g "vlink" v := by rw [eg, hg0 "vlink" (by decide) (by decide)]
      have e2 : E.lt v = lt v := by rw [← hEE]; rfl
      rw [e1, e2]
      exact Str.congr hbytes (hlt v hv')⟩
  have hroot : K.root = ((S 0).cpu k).l "root" := by rw [← hKK]; rfl
  have hS' : Str E.g0 K.path K.s := by
    rw [← hKK]; exact Str.congr hbytes hS
  have hA' : walkPz K.par E.W K.root K.start K.follow K.s = (K.A, K.tl) := by
    rw [← hKK]; show _ = (A.1, A.2); rw [← hAA]; rfl
  have hpar : K.par = true := by rw [← hKK]; rfl
  have hKA : K.A = A.1 := by rw [← hKK]; rfl
  have hKt : K.tl = A.2 := by rw [← hKK]; rfl
  have h0 : CInv E K (((S 0).cpu k).l "nmout") (((S 0).cpu k).l "nlout") k (S 0) :=
    ⟨rfl, rfl, hNL, fun h => by omega, fun h _ => by omega, fun hd => by
      unfold Done at hd; rw [hpc] at hd; omega⟩
  have hc := cinv_run (by rw [hroot]; exact hB) hW hS' hA' hpar hnm hr T hinv hsee h0 T (Nat.le_refl _)
  have hP : Post K ((S T).cpu k).l := by
    have l1 : beginL.length = 16 := by decide
    have l2 : componentW.length = 48 := by decide
    have l3 : stepKindL.length = 26 := by decide
    have l7 : Ifs.ifsL.length = 33 := by decide
    rcases (hinv T (Nat.le_refl _)).j with (⟨G, hJ⟩ | hin | hin | hin | hin | hin) | hw | hw | hw
    · have hJ' : Jg _ _ G (S T).g ((S T).cpu k) := jg_sub.1 hJ
      unfold Jg at hJ'; rw [hend] at hJ'; simp only [jp492] at hJ'
      exact hJ'.2
    iterate 5
      obtain ⟨G, g1, c1, m, hal, _, _, _, _, hlt'⟩ := hin
      have := hal.pc
      have hc' : ((subS E.g0 (S T)).cpu k).pc = 492 := hend
      omega
    all_goals
      obtain ⟨G, l1', hlo, hhi, _, _⟩ := hw
      omega
  refine ⟨A.1, by rw [← hAA]; exact parent_names hB _ _ _, ?_⟩
  unfold Post at hP
  rw [hKA] at hP
  unfold ParentArrived
  cases hA1 : A.1 with
  | error e => rw [hA1] at hP; exact hP
  | ok d =>
    rw [hA1] at hP
    have hcell := hc.done (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨by omega, d, by rw [hKA]; exact hA1⟩))))))))
    have htl : K.tl = lastTail (skip text) := by
      rw [hKt, ← hAA]
      exact parent_tail hB _ _ _ d (by rw [hAA]; exact hA1)
    have hro := (hinv T (Nat.le_refl _)).ro.1
    have hb : ∀ i, (S T).g "pbyte" i = E.g0 "pbyte" i := fun i => by
      rw [← hro, sub_read _ _ (by decide) (by decide)]
    refine ⟨hP.1, hP.2, ?_, ?_⟩
    · rw [hc.nm, ← htl]; exact Str.congr hb hcell.1
    · rw [hc.nl, hcell.2, htl]; rfl

/-- info: 'Files.Walk.parent_arrives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parent_arrives

/-- The same over a table that does not change during the walk. -/
theorem parent_arrives_tab : ParentArrivesTab := by
  intro n kids tab lt s0 k text hpc hwl hnm hS hl0 hlt hX hNL htree htab hT hL hv0 hroot hpar s h hend
  have hB : Boot (envOf s0.g kids tab lt).W ((s0.cpu k).l "root") :=
    boot_tab s0.g _ lt tab _ hT hL hv0 hroot (fun m hm => by simp [Ifs.lkOf, Naming.DOTDOT, hpar m hm])
  obtain ⟨S, T, e0, eT, hstep, hstay⟩ := reach_run h
  subst e0 eT
  have hr : IsRunE S := fun t => by
    rcases Nat.lt_or_ge t T with hlt | hge
    · exact .inl (hstep t hlt)
    · exact .inr ⟨by rw [hstay t hge], fun _ _ _ _ => by rw [hstay t hge]⟩
  have hconst : ∀ {w : String}, w ∈ F.ro → ∀ t, (S t).g w = (S 0).g w := by
    intro w hw t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← ih]
      rcases Nat.lt_or_ge t T with hlt | hge
      · obtain ⟨i, v, e⟩ := hstep t hlt
        rw [e]; funext j; exact step_ro calm (S t) i v hw j
      · rw [hstay t hge]
  have hcov : ∀ t, (S t).g "mcov" = (S 0).g "mcov" := hconst (by simp [F])
  have hrt : ∀ t, (S t).g "mroot" = (S 0).g "mroot" := hconst (by simp [F])
  have hvm : ∀ t, (S t).g "vmnt" = (S 0).g "vmnt" := hconst (by simp [F])
  have hH : Mtabd.Hist (fun t m => (S t).g "mcov" m) :=
    ⟨fun t m1 m2 he hm => by
        simp only [hcov t] at he hm
        exact hT.uq m1 m2 he hm,
      fun t => ⟨0, fun m' _ => by simp only [hcov (t + 1), hcov t], .inl (by simp only [hcov (t + 1), hcov t])⟩⟩
  exact parent_arrives kids tab lt (raOf (S 0).g) (cvOf (S 0).g tab) (S 0).g S k text T hr hH
    htab (fun _ _ _ => rfl) hpc hwl hnm hS hl0 hlt hX hNL htree hB
    (fun t _ r _ t' _ => by
      cases r with
      | ra d m => exact (raOf_congr (hvm t') (hrt t') d).symm
      | cv w m =>
        show cvOf (S 0).g tab w = cvOf (S t').g tab w
        simp only [cvOf]; exact (cvFind_congr (hcov t') w tab).symm
      | cov m x => show (S 0).g "mcov" m = (S t').g "mcov" m; rw [hcov t']
      | root m x => show (S 0).g "mroot" m = (S t').g "mroot" m; rw [hrt t'])
    hend

/-- info: 'Files.Walk.parent_arrives_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parent_arrives_tab

end Files.Walk
