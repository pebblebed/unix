-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lf

/-!
# scheduler/whole4_ll.lean

The lender's two cases of "every step keeps R" (Linear PEB-1171):
a lender's step, and its next call. With scheduler/whole4_lf.lean's
frame steps these are three of the cases; the loop's stretches and
its boundary pcs are not here, and NO REACHABLE-STATE THEOREM OF THE
LISTS FOLLOWS FROM THIS FILE.

They are the cases the whole piece is for: the lender is the party
no theorem of the loop knew, and here its every step is a step of
scheduler/runqueue3.lean's program at its seat in the related
state, so runqueue3's invariant holds after it by runqueue3's OWN
step theorem (`RunQueue3.inv_step`), with nothing of that proof
repeated.

    R_lstep   in a reachable state x related by R to S, with
              runqueue3's invariant of S: after lender j's step,
              `step RunQueue3.prog S (seatL j) v` has the invariant
              and is related to the new state. Same Wk.
    R_lcall   likewise after the lender's next call, the related
              state having taken its seat's eight steps from the
              call's return to the next choice (`lcall_walk`:
              runqueue3's 149, 150, 151, 189, 190, 0, 1, 2, which
              write nothing and change `mode`, `op` and, at 189,
              the test's choice of a pick's limit, `lw`, only; a
              lender's path does not name `lw`).

## What they rest on

  - The seat and the lender AGREE (`LSeat`, whole4_lr.lean): one pc,
    and equal locals of `LV`, the locals the lender's path names
    (`lender_locals`, decided of the listing), but that `mode` may
    differ at pcs 3 to 5. `exec_agree`: two CPUs that agree on the
    locals an instruction names do the same to one store and still
    agree (scheduler/whole4_ls.lean's `exec_ren` at the identity).
    At 3, 4 and 5 the instruction does not name `mode` until 5
    stores it.
  - The seat's store is the VIEW of the lender's (whole4_lv.lean):
    `exec_view` with `lender_kept`, no word the lender's path names
    is erased.
  - The lender writes none of the loop's own words (`lender_own`),
    and its seat is no other seat (`seatA_ne_L` and the like), so
    every other clause of R reads what it read.
  - For the call: `lself_reach`, a lender in the call has `self` 0
    in every reachable state, so its seat's test at 151 goes to 189
    (the test's choice of `lw`, then 190 and round) and not into an
    enqueue.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## Two CPUs that agree step alike -/

theorem expr_ren_id : ∀ e : Expr, Scheduler.Whole.Expr.ren id e = e
  | .lit _ => rfl
  | .var _ => rfl
  | .add a b => by simp only [Scheduler.Whole.Expr.ren, expr_ren_id a, expr_ren_id b]
  | .mul a b => by simp only [Scheduler.Whole.Expr.ren, expr_ren_id a, expr_ren_id b]
  | .cpu => rfl
  | .sym _ _ => rfl
  | .mod a b => by simp only [Scheduler.Whole.Expr.ren, expr_ren_id a, expr_ren_id b]
  | .sub a b => by simp only [Scheduler.Whole.Expr.ren, expr_ren_id a, expr_ren_id b]

theorem ref_ren_id (r : Ref) : Scheduler.Whole.Ref.ren id id r = r := by
  cases r with
  | mk name idx =>
    cases idx with
    | none => rfl
    | some e => simp [Scheduler.Whole.Ref.ren, expr_ren_id]

theorem cond_ren_id : ∀ c : Cond, Scheduler.Whole.Cond.ren id c = c
  | .tt => rfl
  | .eq a b => by simp only [Scheduler.Whole.Cond.ren, expr_ren_id]
  | .ne a b => by simp only [Scheduler.Whole.Cond.ren, expr_ren_id]
  | .lt a b => by simp only [Scheduler.Whole.Cond.ren, expr_ren_id]
  | .and a b => by simp only [Scheduler.Whole.Cond.ren, cond_ren_id a, cond_ren_id b]
  | .or a b => by simp only [Scheduler.Whole.Cond.ren, cond_ren_id a, cond_ren_id b]

theorem renI_id (ins : Instr) : renI id id ins = ins := by
  cases ins <;> simp [renI, expr_ren_id, ref_ren_id, cond_ren_id]

/-- **Two CPUs that agree on `V` and run an instruction over `V` do
the same**: one store, CPUs that still agree, one pc. -/
theorem exec_agree {V : List String} {c c' : Cpu} (h : Corr id V c c') (hpc : c.pc = c'.pc)
    (g : Store) (v : Nat) (ins : Instr) (hv : instrIn V ins = true) :
    (execInstr g c v ins).1 = (execInstr g c' v ins).1 ∧
    Corr id V (execInstr g c v ins).2 (execInstr g c' v ins).2 ∧
    (execInstr g c v ins).2.pc = (execInstr g c' v ins).2.pc := by
  have := exec_ren (f := id) (d := id) (V := V) (fun x _ y _ e => e) h hpc rfl g v ins hv
  rwa [renI_id] at this

/-- Every instruction on the lender's path names locals of `LV`
only. -/
theorem lender_locals :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p) (fun _ i => instrIn LV i) = true := by
  decide +kernel

/-! ## The seats' indices -/

theorem seatA_ne_L (k : Fin n) (j : Fin m) : (seatA k : Fin (Seats n m)) ≠ seatL j := by
  intro h
  have := congrArg Fin.val h
  have hk := k.isLt
  simp only [seatA, seatL] at this
  omega

theorem seatB_ne_L (k : Fin n) (j : Fin m) : (seatB k : Fin (Seats n m)) ≠ seatL j := by
  intro h
  have := congrArg Fin.val h
  have hj := j.isLt
  simp only [seatB, seatL] at this
  omega

theorem seatT_ne_L (w : Fin Scheduler.Loop.NWORK) (j : Fin m) :
    (seatT w : Fin (Seats n m)) ≠ seatL j := by
  intro h
  have := congrArg Fin.val h
  have hj := j.isLt
  simp only [seatT, seatL] at this
  omega

theorem seatL_ne {j j' : Fin m} (h : j' ≠ j) : (seatL j' : Fin (Seats n m)) ≠ seatL j := by
  intro e
  have := congrArg Fin.val e
  simp only [seatL] at this
  exact h (Fin.ext (by omega))

/-! ## A lender's step -/

/-- The lender's instruction, run by the lender on the loop's store
and by its seat on the view: the view of the one store is the
other, and the two CPUs still correspond. -/
private theorem lseat_exec {x : Joint n m} {S : Sys (Seats n m)} {j : Fin m} (v : Nat)
    (hl : LPath (x.ag j)) (hg : S.g = viewG x.p.g) (hs : LSeat (x.ag j) (S.cpu (seatL j)))
    {i : Instr} (hi : RunQueue3.prog[(x.ag j).pc]? = some i) (hin : instrIn LV i = true) :
    (execInstr S.g (S.cpu (seatL j)) v i).1 = viewG (execInstr x.p.g (x.ag j) v i).1 ∧
    LSeat (execInstr x.p.g (x.ag j) v i).2 (execInstr S.g (S.cpu (seatL j)) v i).2 := by
  obtain ⟨hpc, hloc⟩ := hs
  have ev := exec_view (g := x.p.g) (v := v) (fun r hr' => lender_kept hl hi hr')
  by_cases h6 : 6 ≤ (x.ag j).pc
  · have corr : Corr id LV (S.cpu (seatL j)) (x.ag j) := fun y hy => hloc y hy (fun _ => h6)
    obtain ⟨e1, e2, e3⟩ := exec_agree corr hpc (viewG x.p.g) v i hin
    rw [ev] at e1 e2 e3
    rw [hg]
    exact ⟨e1, e3, fun y hy _ => e2 y hy⟩
  · have h35 : (x.ag j).pc = 3 ∨ (x.ag j).pc = 4 ∨ (x.ag j).pc = 5 := by
      unfold LPath at hl; omega
    rw [hg]
    rcases h35 with q | q | q
    all_goals
      simp only [q, RunQueue3.prog_eq, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hi
      subst hi
      refine ⟨by simp [execInstr], by simp [execInstr, hpc], fun y hy hm => ?_⟩
      simp only [execInstr, Expr.eval, upd_apply]
      split
      · first
        | rfl
        | (rw [hloc "t" (by simp [LV]) (fun em => absurd em (by decide))])
      · next ne =>
        refine hloc y hy (fun em => ?_)
        first
        | exact absurd em ne
        | exact absurd (hm em) (by simp [execInstr, q])

/-- **A lender's step keeps R**: the related state takes the same
step at the lender's seat, and has runqueue3's invariant after it
by runqueue3's own step theorem. -/
theorem R_lstep {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (hr : JReach x)
    (inv : RunQueue3.InvL S) (h : R Wk x S) (j : Fin m) (v : Nat) :
    RunQueue3.InvL (step RunQueue3.prog S (seatL j) v) ∧
    R Wk (lstep x j v) (step RunQueue3.prog S (seatL j) v) := by
  refine ⟨RunQueue3.invl_step S (seatL j) v inv, ?_⟩
  have hl := lpath_reach hr j
  have hb := lpath_pc hl
  obtain ⟨i, hi, hin⟩ := allPcs_get lender_locals hb.2 (by simp [hb.1])
  have pl := instrIn_plain hin
  have hiS : RunQueue3.prog[(S.cpu (seatL j)).pc]? = some i := by rw [(h.lend j).1]; exact hi
  have hiX : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
  obtain ⟨a1, a2⟩ := lseat_exec v hl h.store (h.lend j) hi hin
  have hS := step_plain (v := v) hiS pl
  have hX := step_plain (v := v) hiX pl
  have other : ∀ c : Fin (Seats n m), c ≠ seatL j →
      (step RunQueue3.prog S (seatL j) v).cpu c = S.cpu c := fun c hc =>
    step_cpu_other RunQueue3.prog S (seatL j) c v hc
  -- the lender writes none of the loop's own words
  obtain ⟨i', hi', own⟩ := allPcs_get lender_own hb.2 (by simp [hb.1])
  rw [hi] at hi'; cases hi'
  simp only [Bool.and_eq_true] at own
  have keep : ∀ w, i.keepsW w = true → ∀ y, (lstep x j v).p.g w y = x.p.g w y := fun w hw y =>
    step_keepsW (s := x.sa) (fun ins h' => by
      have h'' : RunQueue3.prog[(x.ag j).pc]? = some ins := h'
      rw [hi] at h''; cases h''; exact hw) y
  refine ⟨?_, fun j' => ?_, fun k => ?_, fun k w => ?_, fun w hW => ?_, fun w hne => ?_,
    h.oneHand, h.offHand⟩
  · show (step RunQueue3.prog S (seatL j) v).g = viewG (step RunQueue3.prog x.sa j v).g
    rw [hS, hX]; exact a1
  · by_cases e : j' = j
    · subst e
      show LSeat ((step RunQueue3.prog x.sa j' v).cpu j') _
      rw [hS, hX]; simp only [upd_same]; exact a2
    · show LSeat ((step RunQueue3.prog x.sa j v).cpu j') _
      rw [step_cpu_other RunQueue3.prog x.sa j j' v e, other _ (seatL_ne e)]
      exact h.lend j'
  · obtain ⟨b, hb'⟩ := h.loop k
    refine ⟨b, ?_⟩
    have e1 : (step RunQueue3.prog S (seatL j) v).cpu (if b then seatA k else seatB k) =
        S.cpu (if b then seatA k else seatB k) :=
      other _ (by cases b <;> simp [seatA_ne_L, seatB_ne_L])
    have e2 : (step RunQueue3.prog S (seatL j) v).cpu (if b then seatB k else seatA k) =
        S.cpu (if b then seatB k else seatA k) :=
      other _ (by cases b <;> simp [seatA_ne_L, seatB_ne_L])
    rw [e1, e2]
    exact hb'.of_g (keep _ own.1.1.1 _) (keep _ own.1.1.2 _) (keep _ own.1.2 _)
  · rw [other _ (seatT_ne_L w j)]; exact h.hands k w
  · rw [other _ (seatT_ne_L w j)]; exact h.listed w hW
  · rw [other _ (seatT_ne_L w j)] at hne; exact h.idleT w hne

/-- info: 'Scheduler.Whole4.R_lstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_lstep

/-! ## A lender's next call -/

private theorem self_tbl :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p || p == 70)
      (fun p i => i.plain && i.def? != some "self" &&
        (i.succs p).all (fun q => !(71 ≤ q && q ≤ 149) || (71 ≤ p && p ≤ 149))) = true := by
  decide +kernel

/-- **A lender in the call has `self` 0**, in every reachable state:
it took relevel's other arm (pc 70 with `mode` 2) and nothing on the
path assigns `self` after. -/
theorem lself_reach {x : Joint n m} (h : JReach x) :
    ∀ j, 71 ≤ (x.ag j).pc → (x.ag j).pc ≤ 149 → (x.ag j).l "self" = 0 := by
  induction h with
  | init => intro j h1; simp [jinit] at h1
  | @step x0 y0 hr hs ih =>
    cases hs with
    | prog k v => exact ih
    | lender i v hne =>
      intro j h1 h2
      by_cases e : j = i
      · subst e
        have hl := lpath_reach hr j
        have hb := lpath_pc hl
        by_cases h70 : (x0.ag j).pc = 70
        · have hm : (x0.ag j).l "mode" = 2 := by
            unfold LPath at hl; omega
          have hp : (x0.sa.cpu j).pc = 70 := h70
          show ((step RunQueue3.prog x0.sa j v).cpu j).l "self" = 0
          step_simp hp RunQueue3.prog_eq
          simp only [upd_same]
          show (x0.ag j).l "mode" - 2 = 0
          omega
        · obtain ⟨ins, hi, chk⟩ := allPcs_get self_tbl hb.2 (by simp [hb.1, h70])
          simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
            Bool.not_eq_true', decide_eq_true_eq] at chk
          obtain ⟨⟨pl, hd⟩, hsucc⟩ := chk
          have hi' : RunQueue3.prog[(x0.sa.cpu j).pc]? = some ins := hi
          have hq := hsucc _ (step_pc_succs (v := v) hi' pl)
          have hpc' : ((step RunQueue3.prog x0.sa j v).cpu j).pc = ((lstep x0 j v).ag j).pc := rfl
          have hrng : 71 ≤ (x0.ag j).pc ∧ (x0.ag j).pc ≤ 149 := by
            rcases hq with q | q
            · rw [hpc'] at q; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at q
              omega
            · exact q
          have hk : ((step RunQueue3.prog x0.sa j v).cpu j).l "self" = (x0.ag j).l "self" :=
            step_keeps_local RunQueue3.prog x0.sa j v hi'
              (fun a b e => by subst e; simp [Instr.plain] at pl) hd
          show ((step RunQueue3.prog x0.sa j v).cpu j).l "self" = 0
          rw [hk]; exact ih j hrng.1 hrng.2
      · have e' : (lstep x0 i v).ag j = x0.ag j := step_cpu_other RunQueue3.prog x0.sa i j v e
        rw [e'] at h1 h2 ⊢; exact ih j h1 h2
    | call i hp =>
      intro j h1 h2
      by_cases e : j = i
      · subst e; simp [lcall] at h1
      · simp only [lcall, upd_ne _ _ _ _ e] at h1 h2 ⊢; exact ih j h1 h2

/-- A CPU of runqueue3's program at pc `p` with locals `l`. -/
def walkC (c : Cpu) (p : Nat) (l : String → Nat) : Cpu := { pc := p, id := c.id, l := l }

/-- One step of a seat whose instruction writes nothing. -/
theorem seated_step {N : Nat} (S : Sys N) (i : Fin N) (c c' : Cpu) (v : Nat) {ins : Instr}
    (hins : RunQueue3.prog[c.pc]? = some ins) (pl : ins.plain = true)
    (he : execInstr S.g c v ins = (S.g, c')) :
    step RunQueue3.prog { S with cpu := upd S.cpu i c } i v = { S with cpu := upd S.cpu i c' } := by
  have hi : RunQueue3.prog[(({ S with cpu := upd S.cpu i c } : Sys N).cpu i).pc]? = some ins := by
    simp only [upd_same]; exact hins
  rw [step_plain hi pl]
  simp only [upd_same, he, upd_twice]

/-- runqueue3's invariant along a CPU's own steps. -/
theorem inv_stepsK {N : Nat} (i : Fin N) (vs : List Nat) :
    ∀ S : Sys N, RunQueue3.InvL S → RunQueue3.InvL (stepsK RunQueue3.prog i S vs) := by
  induction vs with
  | nil => intro S h; exact h
  | cons v vs ih => intro S h; exact ih _ (RunQueue3.invl_step S i v h)

/-- **The seat's walk from a call's return to its next choice**:
runqueue3's 149, 150, 151, 189 (the test's choice of a pick's limit,
here 0), 190, 0, 1 (choosing the lender's operation) and 2. It
writes nothing; `mode`, `lw` and `op` are the only locals it
changes. -/
theorem lcall_walk {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 149)
    (hs : (S.cpu i).l "self" = 0) :
    stepsK RunQueue3.prog i S [0, 0, 0, 0, 0, 0, 2, 0] =
      { S with
        cpu := (upd S.cpu i
          (walkC (S.cpu i) 3 (upd (upd (upd (S.cpu i).l "mode" 0) "lw" 0) "op" 2))) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with cpu := upd S.cpu i (walkC (S.cpu i) 150 (upd (S.cpu i).l "mode" 0)) } := by
    have := seated_step S i (S.cpu i) (walkC (S.cpu i) 150 (upd (S.cpu i).l "mode" 0)) 0
      (ins := .assign "mode" (.var "self")) (by rw [hp, RunQueue3.prog_eq]; rfl) rfl
      (by simp [execInstr, Expr.eval, walkC, hp, hs])
    rw [upd_eq_self] at this; exact this
  have h2 := seated_step S i (walkC (S.cpu i) 150 (upd (S.cpu i).l "mode" 0))
    (walkC (S.cpu i) 151 (upd (S.cpu i).l "mode" 0)) 0 (ins := .jmp 151)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  have h3 := seated_step S i (walkC (S.cpu i) 151 (upd (S.cpu i).l "mode" 0))
    (walkC (S.cpu i) 189 (upd (S.cpu i).l "mode" 0)) 0
    (ins := .br (.eq (.var "mode") (.lit 1)) 189)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h4 := seated_step S i (walkC (S.cpu i) 189 (upd (S.cpu i).l "mode" 0))
    (walkC (S.cpu i) 190 (upd (upd (S.cpu i).l "mode" 0) "lw" 0)) 0
    (ins := .choose "lw" (.lit 4))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h4' := seated_step S i (walkC (S.cpu i) 190 (upd (upd (S.cpu i).l "mode" 0) "lw" 0))
    (walkC (S.cpu i) 0 (upd (upd (S.cpu i).l "mode" 0) "lw" 0)) 0 (ins := .jmp 0)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  have h5 := seated_step S i (walkC (S.cpu i) 0 (upd (upd (S.cpu i).l "mode" 0) "lw" 0))
    (walkC (S.cpu i) 1 (upd (upd (S.cpu i).l "mode" 0) "lw" 0)) 0 (ins := .br .tt 191)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, walkC])
  have h6 := seated_step S i (walkC (S.cpu i) 1 (upd (upd (S.cpu i).l "mode" 0) "lw" 0))
    (walkC (S.cpu i) 2 (upd (upd (upd (S.cpu i).l "mode" 0) "lw" 0) "op" 2)) 2
    (ins := .choose "op" (.lit 3))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h7 := seated_step S i (walkC (S.cpu i) 2 (upd (upd (upd (S.cpu i).l "mode" 0) "lw" 0) "op" 2))
    (walkC (S.cpu i) 3 (upd (upd (upd (S.cpu i).l "mode" 0) "lw" 0) "op" 2)) 0
    (ins := .br (.eq (.var "op") (.lit 2)) 7)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  simp only [stepsK_cons, stepsK_nil, h1, h2, h3, h4, h4', h5, h6, h7]

/-- **A lender's next call keeps R**: the related state takes the
seat's eight steps from the call's return to the next choice. -/
theorem R_lcall {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (hr : JReach x)
    (inv : RunQueue3.InvL S) (h : R Wk x S) (j : Fin m) (hp : (x.ag j).pc = LRET) :
    RunQueue3.InvL (stepsK RunQueue3.prog (seatL j) S [0, 0, 0, 0, 0, 0, 2, 0]) ∧
    R Wk (lcall x j) (stepsK RunQueue3.prog (seatL j) S [0, 0, 0, 0, 0, 0, 2, 0]) := by
  refine ⟨inv_stepsK _ _ S inv, ?_⟩
  obtain ⟨hpc, hloc⟩ := h.lend j
  have hp' : (x.ag j).pc = 149 := hp
  have hpS : (S.cpu (seatL j)).pc = 149 := by rw [hpc, hp']
  have hsS : (S.cpu (seatL j)).l "self" = 0 := by
    rw [hloc "self" (by simp [LV]) (fun e => absurd e (by decide))]
    exact lself_reach hr j (by omega) (by omega)
  rw [lcall_walk S (seatL j) hpS hsS]
  refine ⟨h.store, fun j' => ?_, fun k => ?_, fun k w => ?_, fun w hW => ?_, fun w hne => ?_,
    h.oneHand, h.offHand⟩
  · by_cases e : j' = j
    · subst e
      simp only [lcall, upd_same]
      refine ⟨rfl, fun y hy hm => ?_⟩
      have hym : y ≠ "mode" := fun e => by
        have := hm e; simp at this
      have hyo : y ≠ "op" := fun e => by subst e; simp [LV] at hy
      have hyl : y ≠ "lw" := fun e => by subst e; simp [LV] at hy
      simp only [walkC, upd_apply, hym, hyo, hyl, ite_false]
      exact hloc y hy (fun e => absurd e hym)
    · simp only [lcall, upd_ne _ _ _ _ e, upd_ne _ _ _ _ (seatL_ne e)]
      exact h.lend j'
  · obtain ⟨b, hb⟩ := h.loop k
    refine ⟨b, ?_⟩
    have e1 : (if b then seatA k else seatB k : Fin (Seats n m)) ≠ seatL j := by
      cases b <;> simp [seatA_ne_L, seatB_ne_L]
    have e2 : (if b then seatB k else seatA k : Fin (Seats n m)) ≠ seatL j := by
      cases b <;> simp [seatA_ne_L, seatB_ne_L]
    simp only [upd_ne _ _ _ _ e1, upd_ne _ _ _ _ e2]
    exact hb
  · simp only [upd_ne _ _ _ _ (seatT_ne_L w j)]; exact h.hands k w
  · simp only [upd_ne _ _ _ _ (seatT_ne_L w j)]; exact h.listed w hW
  · simp only [upd_ne _ _ _ _ (seatT_ne_L w j)] at hne; exact h.idleT w hne

/-- info: 'Scheduler.Whole4.R_lcall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_lcall

end Scheduler.Whole4
