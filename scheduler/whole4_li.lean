-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_ls
import scheduler.whole4_r

/-!
# scheduler/whole4_li.lean

The idle threads' state words, and the lender that finds its thread
on no queue (Linear PEB-1171). STEP LEMMAS ONLY: nothing here is a
theorem about the run queues of a reachable state of the joined
system (scheduler/whole4_la.lean), and none of
scheduler/whole4_lq.lean's statements is concluded here.

## Why the idle threads' state words

The proof planned for PEB-1171 relates a state of the joined system
to a state of scheduler/runqueue3.lean's own program on the same
store, so that runqueue3's invariant (`RunQueue3.Inv`, in step form)
speaks of the kernel's lists. One word differs. The loop's CPU `k`
writes RUNNING to the state word of its idle thread, `k + 1`, once
at boot (pc 3) and the thread is RUNNING for ever after: it is on no
list, no wake wakes it, no pick claims it. runqueue3's program has
no such thread: there a RUNNING thread is one a CPU holds in a role.
So the related state reads the idle threads' state words as BLOCKED
(`maskG`), the state of a thread nobody has woken, and this file
proves that the mask is not seen:

    lender_mask    a lender's step is the same step of the masked
                   store: no instruction on the lender's path names
                   the state word (`lender_off_state`, decided)
    loop_mask      so is a step of the loop at any pc but seven
                   (`loop_off_state`, decided: the state word is
                   named at 3, 25, 72, 132, 180, 269 and 274 only)
    loop_boot      at 3 the write is to the CPU's own idle thread:
                   the masked store does not change
    loop_wake      at 25 the wake's thread is a worker (5 or more),
                   so the compare-and-swap reads and writes the same
                   under the mask
    loop_live      at the other five (the enqueue's store of
                   RUNNABLE at 72, 132, 269; the pick's claim at
                   180; the block at 274) the step is the same under
                   the mask IF the thread indexed is not an idle
                   thread

The last hypothesis is OWED: not discharged here or anywhere yet.
What is to discharge it is a theorem planned before R and apart
from it, that every thread id a list word, a wake word or a local
loaded from one holds is 0 or no idle thread's (a typing of the two
listings; no file yet). The same theorem is to give that no idle
thread is ever on a list, on a wake list or claimed by a pick, of
the loop with lenders beside it, which is not proved in this file
(of the loop alone it is scheduler/whole4_thm.lean's
`idle_honest`). Failing that, both come inside R's induction from
runqueue3's invariant of the masked state.

`boot_jreach` is the one fact of reachable states here, and it is of
the loop's own locals: at pc 2 and 3 `self` is the CPU's number plus
one, at pc 25 `t` is at least 5, and saved contexts resume at the
entry. Lenders write no local and no context of the loop.

## The lender that finds its thread on no queue

A lender chooses ANY thread, an idle one included (pcs 3 and 4: a
number from 1 to 64). `lquiet_step`: a lender whose read of
`qof[t]` at pc 74 returns 0 goes 75, 76, 77, 146 and returns (by 147
and 148, the look, or straight to 149); from its choice of the
thread to its return it asks for no lock and writes one word of the
store, the lending count it moved (`lent` at 67 or `back` at 69).
The hypothesis is of the ONE read at 74; what `qof[t]` is before or
after is not asked. That `qof` of an idle thread is 0 in every
reachable state is OWED likewise, to the same planned theorem (a
nonzero `qof` is written only by an enqueue's exchange, at its own
thread).

The look at 147 is a primitive (`sched_mark_runner`, trusted,
scheduler/lender_prims.h): a step that writes nothing in the model.
What it reads in the kernel is in arch/x86_64/INVARIANTS.md's line
for it and is no part of this lemma.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The mask -/

/-- The ids the idle threads have at MAX_CPUS CPUs: CPU `k`'s is
`k + 1`. A worker's id is above them (scheduler/loop.lean). -/
def Idle (τ : Nat) : Prop := 1 ≤ τ ∧ τ ≤ Scheduler.Loop.NCPU

instance : DecidablePred Idle := fun τ => by unfold Idle; exact inferInstance

/-- The store with every idle thread's state word read as BLOCKED. -/
def maskG (g : Store) : Store :=
  fun a i => if a = "state" ∧ Idle i then Threads.BLOCKED else g a i

/-- The system on the masked store. -/
def masked (s : Sys n) : Sys n := { s with g := maskG s.g }

theorem maskG_read {a : String} {i : Nat} (h : a = "state" → ¬ Idle i) (g : Store) :
    maskG g a i = g a i := by
  unfold maskG
  split
  · next e => exact absurd e.2 (h e.1)
  · rfl

theorem maskG_set {a : String} {i : Nat} (h : a = "state" → ¬ Idle i) (g : Store) (v : Nat) :
    maskG (g.set a i v) = (maskG g).set a i v := by
  funext b j
  simp only [maskG, Store.set_def]
  by_cases e : b = a ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e
    have ne : ¬ (b = "state" ∧ Idle j) := fun e' => h e'.1 e'.2
    simp [ne]
  · simp [e]

/-- A write to an idle thread's state word is not seen. -/
theorem maskG_idle {i : Nat} (h : Idle i) (g : Store) (v : Nat) :
    maskG (g.set "state" i v) = maskG g := by
  funext b j
  simp only [maskG, Store.set_def]
  by_cases e : b = "state" ∧ Idle j
  · simp [e]
  · have ne : ¬ (b = "state" ∧ j = i) := fun e' => e ⟨e'.1, e'.2 ▸ h⟩
    simp [e, ne]

/-- An instruction whose word, if it is a state word, is not an idle
thread's does the same on the masked store. -/
theorem exec_mask {ins : Instr} {c : Cpu}
    (h : ∀ r, ins.ref? = some r → r.name = "state" → ¬ Idle (r.eval c)) (g : Store) (v : Nat) :
    execInstr (maskG g) c v ins = (maskG (execInstr g c v ins).1, (execInstr g c v ins).2) := by
  cases ins with
  | load x r =>
    have hr := h r rfl
    simp only [execInstr, maskG_read hr]
  | store r e =>
    have hr := h r rfl
    simp only [execInstr, maskG_set hr]
  | fetchAdd x r e =>
    have hr := h r rfl
    simp only [execInstr, maskG_read hr, maskG_set hr]
  | cas x r a b =>
    have hr := h r rfl
    simp only [execInstr, maskG_read hr]
    split <;> simp only [maskG_set hr]
  | xchg x r e =>
    have hr := h r rfl
    simp only [execInstr, maskG_read hr, maskG_set hr]
  | _ => rfl

/-- **A step is the same step of the masked store**, if the word its
instruction names is no idle thread's state word. -/
theorem step_mask {P : List Instr} (s : Sys n) (k : Fin n) (v : Nat)
    (h : ∀ ins r, P[(s.cpu k).pc]? = some ins → ins.ref? = some r → r.name = "state" →
      ¬ Idle (r.eval (s.cpu k))) :
    step P (masked s) k v = masked (step P s k v) := by
  have hpc : P[((masked s).cpu k).pc]? = P[(s.cpu k).pc]? := rfl
  cases hi : P[(s.cpu k).pc]? with
  | none => rw [step_none (hpc.trans hi), step_none hi]
  | some ins =>
    by_cases pl : ins.plain = true
    · rw [step_plain (hpc.trans hi) pl, step_plain hi pl]
      show ({ g := (execInstr (maskG s.g) (s.cpu k) v ins).1,
              cpu := upd s.cpu k (execInstr (maskG s.g) (s.cpu k) v ins).2, ctx := s.ctx } : Sys n) = _
      rw [exec_mask (fun r hr => h ins r hi hr)]
      rfl
    · unfold step; rw [hpc, hi]
      cases ins <;> first | rfl | exact absurd rfl pl

/-! ## The two programs' uses of the state word -/

/-- The instruction names no word of the array `w`. -/
def offW (w : String) (ins : Instr) : Bool :=
  match ins.ref? with
  | some r => r.name != w
  | none => true

theorem offW_ref {w : String} {ins : Instr} (h : offW w ins = true) {r : Ref}
    (hr : ins.ref? = some r) : r.name ≠ w := by
  simpa [offW, hr] using h

/-- The pcs of the lender's path. -/
def lenderPc (p : Nat) : Bool := (3 ≤ p && p ≤ 6) || (63 ≤ p && p ≤ 71) || (74 ≤ p && p ≤ 149)

/-- No instruction on the lender's path names the state word. -/
theorem lender_off_state :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p) (fun _ i => offW "state" i) = true := by
  decide +kernel

/-- The loop's pcs whose instruction names the state word. -/
def statePcs : List Nat := [3, 25, 72, 132, 180, 269, 274]

/-- No other instruction of the loop names it. -/
theorem loop_off_state :
    allPcs prog 284 statePcs.contains (fun _ i => offW "state" i) = true := by decide +kernel

theorem lpath_pc {c : Cpu} (h : LPath c) : lenderPc c.pc = true ∧ c.pc < 150 := by
  unfold LPath at h
  simp only [lenderPc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **A lender's step is the same step of the masked store.** -/
theorem lender_mask (s : Sys m) (j : Fin m) (v : Nat) (hl : LPath (s.cpu j)) :
    step RunQueue3.prog (masked s) j v = masked (step RunQueue3.prog s j v) := by
  obtain ⟨i, hi, chk⟩ := allPcs_get lender_off_state (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
  refine step_mask s j v fun ins r h' hr e => ?_
  rw [hi] at h'; cases h'
  exact absurd e (offW_ref chk hr)

/-- **So is a step of the loop** at any pc but the seven. -/
theorem loop_mask (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc ∉ statePcs) :
    step prog (masked s) k v = masked (step prog s k v) := by
  refine step_mask s k v fun ins r h' hr e => ?_
  by_cases bound : (s.cpu k).pc < 284
  · obtain ⟨i, hi, chk⟩ := allPcs_get loop_off_state bound (by simpa using hp)
    rw [hi] at h'; cases h'
    exact absurd e (offW_ref chk hr)
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [endPC] at h'; cases h'

/-- At the wake's compare-and-swap, of a thread that is a worker. -/
theorem loop_wake (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25)
    (ht : 5 ≤ (s.cpu k).l "t") : step prog (masked s) k v = masked (step prog s k v) := by
  refine step_mask s k v fun ins r h' hr _ => ?_
  simp only [hp, prog_eq, progL, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at h'
  subst h'
  simp only [Instr.ref?, Option.some.injEq] at hr
  subst hr
  simp only [Ref.eval_at, Expr.eval, Idle, Scheduler.Loop.NCPU]
  omega

/-- At the enqueue's store of RUNNABLE (72, 132, 269), the pick's
claim (180) and the block (274): the same step of the masked store
IF the thread is not an idle thread. The hypothesis is the
induction's to discharge (the header). -/
theorem loop_live (s : Sys n) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 72 ∨ (s.cpu k).pc = 132 ∨ (s.cpu k).pc = 269 ∨ (s.cpu k).pc = 180 ∨
      (s.cpu k).pc = 274)
    (het : (s.cpu k).pc = 72 ∨ (s.cpu k).pc = 132 ∨ (s.cpu k).pc = 269 →
      ¬ Idle ((s.cpu k).l "et"))
    (hnx : (s.cpu k).pc = 180 → ¬ Idle ((s.cpu k).l "next"))
    (hpv : (s.cpu k).pc = 274 → ¬ Idle ((s.cpu k).l "p")) :
    step prog (masked s) k v = masked (step prog s k v) := by
  refine step_mask s k v fun ins r h' hr _ => ?_
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    simp only [hp, prog_eq, progL, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h'
    subst h'
    simp only [Instr.ref?, Option.some.injEq] at hr
    subst hr
    simp only [Ref.eval_at, Expr.eval]
    first
    | exact het (by omega)
    | exact hnx hp
    | exact hpv hp

/-- At boot the write is to the CPU's own idle thread: the masked
store does not change. -/
theorem loop_boot (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 3)
    (hs : Idle ((s.cpu k).l "self")) : maskG (step prog s k v).g = maskG s.g := by
  step_simp hp prog_eq with [progL]
  exact maskG_idle hs _ _

/-! ## The loop's own locals at those pcs -/

/-- A CPU's number is its index. -/
def IdsOK (s : Sys n) : Prop := ∀ k, (s.cpu k).id = k.val

theorem idsOK_step {P : List Instr} {s : Sys n} (h : IdsOK s) (k : Fin n) (v : Nat) :
    IdsOK (step P s k v) := by
  intro j
  by_cases hj : j = k
  · subst hj
    cases hi : P[(s.cpu j).pc]? with
    | none => rw [step_none hi]; exact h j
    | some ins =>
      by_cases pl : ins.plain = true
      · rw [step_cpu hi pl, exec_id]; exact h j
      · cases ins <;> first
          | exact absurd rfl pl
          | (simp only [step, hi, upd_same]; exact h j)
  · rw [step_cpu_other P s k j v hj]; exact h j

/-- At pc 2 and 3 `self` is the CPU's number plus one; at 25 the
wake's thread is a worker. -/
def BootInv (s : Sys n) : Prop :=
  ∀ k, (((s.cpu k).pc = 2 ∨ (s.cpu k).pc = 3) → (s.cpu k).l "self" = (s.cpu k).id + 1) ∧
       ((s.cpu k).pc = 25 → 5 ≤ (s.cpu k).l "t")

private def bootEdge : List Nat := [28, 216, 1, 2, 24]

private theorem boot_tbl : allPcs prog 284 bootEdge.contains
    (fun p i => i.plain && (i.succs p).all (fun q => q != 2 && q != 3 && q != 25)) = true := by
  decide +kernel

theorem bootInv_step {s : Sys n} (h : BootInv s) (hs : SavedAt s) (k : Fin n) (v : Nat) :
    BootInv (step prog s k v) := by
  intro j
  by_cases hj : j = k
  · subst hj
    by_cases bound : (s.cpu j).pc < 284
    · by_cases ex : bootEdge.contains (s.cpu j).pc = true
      · have hk := h j
        simp only [bootEdge, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ex
        rcases ex with hp | hp | hp | hp | hp
        · step_simp hp prog_eq with [progL]; simp [upd_same]
        · step_simp hp prog_eq with [progL]
          simp only [upd_same, upd_apply]
          refine ⟨fun hb => ?_, fun hb => ?_⟩ <;>
          · split at hb
            · simp at hb
            · rcases hs ((s.cpu j).l "next") with e | e <;> rw [e] at hb <;>
                simp [ENTRY] at hb
        · step_simp hp prog_eq with [progL]; simp [upd_same]
        · have := hk.1 (Or.inl hp)
          step_simp hp prog_eq with [progL]; simp [upd_same, this]
        · step_simp hp prog_eq with [progL]; simp [upd_same]
      · obtain ⟨i, hi, chk⟩ := allPcs_get boot_tbl bound (by simpa using ex)
        simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at chk
        have hq := chk.2 _ (step_pc_succs (v := v) hi chk.1)
        exact ⟨fun hb => by omega, fun hb => by omega⟩
    · have endPC : prog[(s.cpu j).pc]? = none :=
        List.getElem?_eq_none (by rw [prog_length]; omega)
      rw [step_none endPC]; exact h j
  · rw [step_cpu_other prog s k j v hj]; exact h j

/-- **Of every state the joined system reaches**: the loop's CPUs
are numbered, `self` and the wake's thread are as `BootInv` says,
and saved contexts resume at the entry. A lender writes none of
these. -/
theorem boot_jreach {x : Joint n m} (h : JReach x) : IdsOK x.p ∧ BootInv x.p ∧ SavedAt x.p := by
  induction h with
  | init =>
    refine ⟨fun _ => rfl, fun k => ⟨fun hb => ?_, fun hb => ?_⟩, fun _ => Or.inl rfl⟩ <;>
      simp [jinit, init] at hb
  | step _ hs ih =>
    cases hs with
    | prog k v => exact ⟨idsOK_step ih.1 k v, bootInv_step ih.2.1 ih.2.2 k v, savedAt_step ih.2.2 k v⟩
    | lender j v _ => exact ih
    | call j _ => exact ih

/-- At boot, in a reachable state of at most MAX_CPUS CPUs, the
thread written is an idle thread. -/
theorem boot_idle (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) (k : Fin n)
    (hp : (x.p.cpu k).pc = 3) : Idle ((x.p.cpu k).l "self") := by
  obtain ⟨ids, boot, _⟩ := boot_jreach h
  rw [(boot k).1 (Or.inr hp), ids k]
  exact ⟨by omega, by have := k.isLt; omega⟩

/-! ## The lender that finds its thread on no queue -/

/-- A lender from its choice of a thread to its return, having read
`qof[t]` as 0: outside every lock and every list. -/
def LQuiet (c : Cpu) : Prop :=
  (3 ≤ c.pc ∧ c.pc ≤ 5) ∨ ((c.pc = 6 ∨ (63 ≤ c.pc ∧ c.pc ≤ 70)) ∧ c.l "mode" = 2) ∨
  (c.pc = 71 ∧ c.l "self" = 0) ∨ c.pc = 74 ∨ (c.pc = 75 ∧ c.l "on" = 0) ∨
  c.pc = 76 ∨ c.pc = 77 ∨ (146 ≤ c.pc ∧ c.pc ≤ 149)

theorem LQuiet.path {c : Cpu} (h : LQuiet c) : LPath c := by
  unfold LQuiet at h; unfold LPath; omega

/-- Closes a goal about one evaluated step of the quiet lender. -/
macro "qclose" : tactic => `(tactic| first
  | done
  | omega
  | (simp [LQuiet, upd_apply]; done)
  | (simp_all [LQuiet, upd_apply]; done)
  | (simp [LQuiet, upd_apply] <;> omega)
  | (intro w h1 h2; funext i; simp [h1, h2]; done)
  | (split <;> simp_all [LQuiet, upd_apply] <;> omega))

/-- **The lender that reads `qof[t]` as 0 returns having written
nothing but the count it moved.** One step: it stays quiet; off pcs
67 and 69 the store is unchanged; at those two, only `lent` or
`back` changes. The hypothesis is of the read at 74 alone. -/
theorem lquiet_step (s : Sys m) (j : Fin m) (v : Nat) (h : LQuiet (s.cpu j))
    (hne : (s.cpu j).pc ≠ LRET)
    (hq : (s.cpu j).pc = 74 → s.g "qof" ((s.cpu j).l "t") = 0) :
    LQuiet ((step RunQueue3.prog s j v).cpu j) ∧
    ((s.cpu j).pc ≠ 67 → (s.cpu j).pc ≠ 69 → (step RunQueue3.prog s j v).g = s.g) ∧
    (∀ w, w ≠ "lent" → w ≠ "back" → (step RunQueue3.prog s j v).g w = s.g w) := by
  unfold LRET at hne
  have hb : (3 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 6) ∨ (63 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 71) ∨
      (74 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 77) ∨ (146 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 148) := by
    unfold LQuiet at h; omega
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · pc_cases (s.cpu j).pc : 3 .. 7 with hp
    all_goals first
      | omega
      | (refine ⟨?_, ?_, ?_⟩ <;> step_simp hp RunQueue3.prog_eq <;> qclose)
  · pc_cases (s.cpu j).pc : 63 .. 72 with hp
    all_goals first
      | omega
      | (refine ⟨?_, ?_, ?_⟩ <;> step_simp hp RunQueue3.prog_eq <;> qclose)
  · pc_cases (s.cpu j).pc : 74 .. 78 with hp
    all_goals first
      | omega
      | (have hq' := hq
         refine ⟨?_, ?_, ?_⟩ <;> step_simp hp RunQueue3.prog_eq <;> qclose)
  · pc_cases (s.cpu j).pc : 146 .. 149 with hp
    all_goals first
      | omega
      | (refine ⟨?_, ?_, ?_⟩ <;> step_simp hp RunQueue3.prog_eq <;> qclose)

/-- info: 'Scheduler.Whole4.lender_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lender_mask

/-- info: 'Scheduler.Whole4.loop_mask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms loop_mask

/-- info: 'Scheduler.Whole4.lquiet_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lquiet_step

/-- info: 'Scheduler.Whole4.boot_jreach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boot_jreach

end Scheduler.Whole4
