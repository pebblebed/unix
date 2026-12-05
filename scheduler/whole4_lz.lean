-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_ly

/-!
# scheduler/whole4_lz.lean

Three theorems of every state the loop reaches with lenders beside it
(Linear PEB-1171), each an instance of scheduler/whole4_ly.lean's
typing of thread ids. Neither needs the lists to be lists.

    no_idle_listed    NO LIST WORD, NO WAKE WORD AND NO HAND NAMES
                      AN IDLE THREAD: not qhead, qtail, qnext,
                      qprev, whead or wnext at any index; `qof` of
                      an idle thread is 0; not an enqueue's `et`,
                      the pick's `next` (148 to 206), the finish's
                      `p` past its test (229 to 274), nor a lender's
                      `t` past its look under the lock (94 to 145)
    switch_prepared   THE CONTEXT SWITCHED TO IS PREPARED: at the
                      switch (216) the context of `next` is at the
                      entry; `switch_lands`: so the CPU lands there
                      and does not run the boot again

    workers_listed    every list word and wake word holds NONE, a
                      worker's id (5 to 12) or, a wake link, the
                      pending mark; and a drain's enqueue is of a
                      worker (a third instance, "NONE or a worker's
                      id", of no state; its source is the woken
                      thread's range at 28)

and from the first, the two hypotheses scheduler/whole4_li.lean
left owed, discharged: `loop_live_reach` (the idle threads' mask is
seen by no step of the loop at 72, 132, 269, 180, 274) and
`lender_idle_reads_zero` (a lender that chose an idle thread reads
its `qof` as 0, so `lquiet_step` applies to it).

## The first instance: not an idle thread's id

`P τ := ¬ Idle τ`, of no state. True of 0; never becomes false;
and the woken thread at 28 is 5 to 12 (scheduler/whole4_lo.lean,
`more_jreach`), above the idle ids at MAX_CPUS CPUs. The pending
link (65) is no idle id, so the W-typed `wnext` names none either.
A lender's `t` BEFORE its look may be an idle thread and the
theorem says nothing against it: it says that such a lender's two
reads of `qof[t]` return 0, so it never reaches 94.

## The second instance: none, or its context is at the entry

`Prep x τ := τ = 0 ∨ (x.p.ctx τ).pc = ENTRY`. It never becomes
false (`Prep.step`): a step of the loop writes a context only by
the switch or `ctxinit`, each at the entry (`entry_stays`, by a
decided table of the loop's listing, the fact scheduler/whole4_r's
`SavedAt` rests on); a lender's step and its next call write no
context (`lstep` and `lcall` leave `x.p.ctx` as it was, by their
definitions). At 28 the `ctxinit` itself makes it true of the woken
thread.

The typing gives `next` at the switch type C: prepared, or the
CPU's own idle thread. For the idle thread a second invariant
(`prep_jreach`), of the CPU's locals and that one context:

    kA   196..200   `cur = idl → keep = 1`
    kB   206        `cur ≠ idl` (the pass that switches to the idle
                    thread is not running it)
    pI   207..216   `next = k + 1 →` the idle thread's context is
                    at the entry
    iA   5..216 and 283   the idle thread is `current[k]`, or its
                    context is at the entry
    iB   217..282   its context is at the entry (the CPU has
                    switched, and the first switch away saved it)

`next` is not 0 at the switch (whole4_lo.lean). Edges taken by
hand there: 4, 28, 192, 194, 195, 198, 200, 205, 206, 216, 282;
the rest by one decided table (`prep_tbl`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## No idle thread -/

theorem idle_zero : ¬ Idle 0 := by simp [Idle]

/-- The typing, for "not an idle thread's id". -/
theorem notIdle_typed (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) :
    Typed (fun τ => ¬ Idle τ) x :=
  typed_jreach (P := fun _ τ => ¬ Idle τ) (fun _ => idle_zero) (fun _ _ _ _ _ h => h)
    (fun x k _ hr hp => by
      have := ((more_jreach hn hr) k).t25 (by rw [hp]; decide)
      simp only [Idle, Scheduler.Loop.NCPU]; omega) h

/-- **No list word, no wake word and no hand names an idle thread**,
in any state the loop reaches with lenders beside it. -/
theorem no_idle_listed (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) :
    (∀ w i, w ∈ ["qhead", "qtail", "qnext", "qprev", "whead", "wnext"] → ¬ Idle (x.p.g w i)) ∧
    (∀ τ, Idle τ → x.p.g "qof" τ = 0) ∧
    (∀ k, (35 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 73) ∨
        (95 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 133) ∨
        (232 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 270) → ¬ Idle ((x.p.cpu k).l "et")) ∧
    (∀ k, 148 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 206 → ¬ Idle ((x.p.cpu k).l "next")) ∧
    (∀ k, 229 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 274 → ¬ Idle ((x.p.cpu k).l "p")) ∧
    (∀ j, 94 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 145 → ¬ Idle ((x.ag j).l "t")) := by
  have t := notIdle_typed hn h
  refine ⟨fun w i hw => ?_, fun τ hi => ?_, fun k hp => ?_, fun k hp => ?_, fun k hp => ?_,
    fun j hp => ?_⟩
  · have hv := t.words.1 w i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hv
      | (rcases hv with hv | hv
         · exact hv
         · rw [hv]; simp [Idle, WPENDING, Scheduler.Loop.NCPU])
  · exact Classical.byContradiction fun hne => t.words.2 τ hne hi
  · have := t.loop k "et"; rw [envW_et hp] at this; exact this
  · have := t.loop k "next"; rw [envW_next hp] at this; exact this
  · have := t.loop k "p"; rw [envW_p hp] at this; exact this
  · have := t.lend j "t"; rw [envR_t hp] at this; exact this

/-- info: 'Scheduler.Whole4.no_idle_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_idle_listed

/-- **The idle threads' mask is seen by no step of the loop but the
boot's own write**: whole4_li.lean's `loop_live` with its hypothesis
discharged. -/
theorem loop_live_reach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x)
    (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 72 ∨ (x.p.cpu k).pc = 132 ∨ (x.p.cpu k).pc = 269 ∨
      (x.p.cpu k).pc = 180 ∨ (x.p.cpu k).pc = 274) :
    step prog (masked x.p) k v = masked (step prog x.p k v) := by
  obtain ⟨_, _, het, hnx, hpv, _⟩ := no_idle_listed hn h
  exact loop_live x.p k v hp (fun h' => het k (by omega)) (fun h' => hnx k (by omega))
    (fun h' => hpv k (by omega))

/-- **A lender that chose an idle thread reads its `qof` as 0**: the
hypothesis of whole4_li.lean's `lquiet_step`, for such a lender. -/
theorem lender_idle_reads_zero (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x)
    (j : Fin m) (hi : Idle ((x.ag j).l "t")) : x.p.g "qof" ((x.ag j).l "t") = 0 :=
  (no_idle_listed hn h).2.1 _ hi

/-! ## A worker's id -/

/-- NONE, or a worker thread's id. -/
def WorkerOr0 (τ : Nat) : Prop := τ = 0 ∨ (5 ≤ τ ∧ τ ≤ 12)

/-- The typing, for "none, or a worker's id". -/
theorem worker_typed (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) :
    Typed WorkerOr0 x :=
  typed_jreach (P := fun _ => WorkerOr0) (fun _ => Or.inl rfl) (fun _ _ _ _ _ h => h)
    (fun x k _ hr hp => Or.inr (((more_jreach hn hr) k).t25 (by rw [hp]; decide))) h

/-- **Every list word and wake word holds NONE, a worker's id or (a
wake link) the pending mark; and a drain's enqueue is of a
worker**: its `et` is 5 to 12 through 95 to 133, as the arrival's is
through 35 to 73 (scheduler/whole4_lo.lean). -/
theorem workers_listed (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) :
    (∀ w i, w ∈ ["qhead", "qtail", "qnext", "qprev", "whead"] → WorkerOr0 (x.p.g w i)) ∧
    (∀ i, WorkerOr0 (x.p.g "wnext" i) ∨ x.p.g "wnext" i = WPENDING) ∧
    (∀ τ, x.p.g "qof" τ ≠ 0 → WorkerOr0 τ) ∧
    (∀ k, 95 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 133 →
      5 ≤ (x.p.cpu k).l "et" ∧ (x.p.cpu k).l "et" ≤ 12) := by
  have t := worker_typed hn h
  refine ⟨fun w i hw => ?_, fun i => t.words.1 "wnext" i, t.words.2, fun k hp => ?_⟩
  · have hv := t.words.1 w i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact hv
  · have hv := t.loop k "et"
    rw [envW_et (Or.inr (Or.inl hp))] at hv
    have hne := ((more_jreach hn h) k).etB (by
      simp only [rEtB, Bool.and_eq_true, decide_eq_true_eq]; exact hp)
    rcases hv with e | e
    · exact absurd e hne
    · exact e

/-- info: 'Scheduler.Whole4.workers_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms workers_listed

/-! ## The prepared context -/

private def savesE (p : Nat) : Instr → Bool
  | .switch _ _ => p + 1 == ENTRY
  | .ctxinit _ pc => pc == ENTRY
  | _ => true

private theorem savesE_tbl : allPcs prog 284 (fun _ => false) savesE = true := by decide +kernel

/-- A context at the entry stays there: only the switch and
`ctxinit` write contexts, each at the entry. -/
theorem entry_stays {s : Sys n} (k : Fin n) (v : Nat) {τ : Nat} (h : (s.ctx τ).pc = ENTRY) :
    ((step prog s k v).ctx τ).pc = ENTRY := by
  by_cases bound : (s.cpu k).pc < 284
  · obtain ⟨i, hi, check⟩ := allPcs_get savesE_tbl bound rfl
    by_cases pl : i.plain = true
    · rw [step_ctx_plain hi pl]; exact h
    · cases i with
      | switch a b =>
        simp only [savesE, beq_iff_eq] at check
        simp only [step, hi, upd_apply]
        split <;> first | exact check | exact h
      | ctxinit a pc =>
        simp only [savesE, beq_iff_eq] at check
        simp only [step, hi, upd_apply]
        split <;> first | exact check | exact h
      | _ => exact absurd rfl pl
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]; exact h

/-- Thread `τ` is none, or its context is at the entry. -/
def Prep (x : Joint n m) (τ : Nat) : Prop := τ = 0 ∨ (x.p.ctx τ).pc = ENTRY

theorem Prep.step {x y : Joint n m} {τ : Nat} (h : Prep x τ) (hs : JStep x y) : Prep y τ := by
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    cases hs with
    | prog k v => exact entry_stays k v h
    | lender j v _ => exact h
    | call j _ => exact h

/-- The typing, for "none, or its context is at the entry". -/
theorem prep_typed {x : Joint n m} (h : JReach x) : Typed (Prep x) x :=
  typed_jreach (P := Prep) (fun _ => Or.inl rfl) (fun _ _ _ _ hs hp => hp.step hs)
    (fun x k v _ hp => by
      refine Or.inr ?_
      have hins : prog[(x.p.cpu k).pc]? = some (.ctxinit (.var "t") ENTRY) := by
        rw [hp]; exact entry_is.2
      simp [step, hins, Expr.eval]) h

/-! ## The idle thread's own context -/

def rKA (p : Nat) : Bool := 196 ≤ p && p ≤ 200
def rKB (p : Nat) : Bool := p == 206
def rPI (p : Nat) : Bool := 207 ≤ p && p ≤ 216
def rIA (p : Nat) : Bool := (5 ≤ p && p ≤ 216) || p == 283
def rIB (p : Nat) : Bool := 217 ≤ p && p ≤ 282

/-- What a CPU's locals and its idle thread's context satisfy, by
pc. -/
structure PrepCpu (s : Sys n) (c : Cpu) : Prop where
  /-- Past the test of `cur == idl`: the idle thread is kept. -/
  kA : rKA c.pc = true → c.l "cur" = c.l "idl" → c.l "keep" = 1
  /-- About to switch to the idle thread: it is not the one running. -/
  kB : rKB c.pc = true → c.l "cur" ≠ c.l "idl"
  /-- A switch to the CPU's idle thread finds its context made. -/
  pI : rPI c.pc = true → c.l "next" = c.id + 1 → (s.ctx (c.id + 1)).pc = ENTRY
  /-- The idle thread is the one running, or its context is made. -/
  iA : rIA c.pc = true → s.g "current" c.id = c.id + 1 ∨ (s.ctx (c.id + 1)).pc = ENTRY
  /-- After a switch its context is made. -/
  iB : rIB c.pc = true → (s.ctx (c.id + 1)).pc = ENTRY

def PrepInv (s : Sys n) : Prop := ∀ k, PrepCpu s (s.cpu k)

/-- It reads one word of the store and one context, which only
grows. -/
theorem PrepCpu.of {s s' : Sys n} {c : Cpu} (h : PrepCpu s c)
    (e1 : s'.g "current" c.id = s.g "current" c.id)
    (e2 : (s.ctx (c.id + 1)).pc = ENTRY → (s'.ctx (c.id + 1)).pc = ENTRY) : PrepCpu s' c :=
  ⟨h.kA, h.kB, fun hr hn => e2 (h.pI hr hn),
   fun hr => by rw [e1]; exact (h.iA hr).imp id e2, fun hr => e2 (h.iB hr)⟩

private def prepEdge : List Nat := [4, 28, 192, 194, 195, 198, 200, 205, 206, 216, 282]

private def prepChk (p : Nat) (i : Instr) : Bool :=
  i.plain &&
  (i.succs p).all (fun q =>
    [rKA, rKB, rPI, rIA, rIB].all (fun r => !r q || r p) &&
    (!(rKA q || rKB q) ||
      (i.def? != some "cur" && i.def? != some "idl" && i.def? != some "keep")) &&
    (!rPI q || i.def? != some "next") &&
    (!rIA q || i.keepsW "current"))

private theorem prep_tbl : allPcs prog 284 prepEdge.contains prepChk = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem prep_self {s : Sys n} (own : OwnWords s) (h : PrepInv s) (hs : SavedAt s)
    (k : Fin n) (v : Nat)
    (hnext : 148 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 206 →
      (s.cpu k).l "next" = 0 ∨ (s.ctx ((s.cpu k).l "next")).pc = ENTRY) :
    PrepCpu (step prog s k v) ((step prog s k v).cpu k) := by
  have hk := h k
  have ho := own k
  have stay : ∀ τ, (s.ctx τ).pc = ENTRY → ((step prog s k v).ctx τ).pc = ENTRY :=
    fun τ => entry_stays k v
  by_cases bound : (s.cpu k).pc < 284
  · by_cases h216 : (s.cpu k).pc = 216
    · have hsw : prog[(s.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
        rw [h216]; exact entry_is.1
      have hpc : ((step prog s k v).cpu k).pc = 0 ∨ ((step prog s k v).cpu k).pc = ENTRY := by
        have := savedAt_step hs k v ((s.cpu k).l "next")
        simpa [step, hsw, Expr.eval] using this
      have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by simp [step, hsw]
      have hsaved : ((step prog s k v).ctx ((s.cpu k).l "cur")).pc = ENTRY := by
        simp only [step, hsw, Expr.eval, upd_same]
        rw [h216]; rfl
      have hprep : ((step prog s k v).ctx ((s.cpu k).id + 1)).pc = ENTRY := by
        rcases hk.iA (by rw [h216]; decide) with e | e
        · have ec := ho.cur (by rw [h216]; decide)
          rw [← e, ← ec]; exact hsaved
        · exact stay _ e
      refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
      case refine_5 => rw [hid]; exact hprep
      all_goals
        rcases hpc with e | e <;> rw [e] at hr <;> simp [rKA, rKB, rPI, rIA, ENTRY] at hr
    by_cases h28 : (s.cpu k).pc = 28
    · have hins : prog[(s.cpu k).pc]? = some (.ctxinit (.var "t") ENTRY) := by
        rw [h28]; exact entry_is.2
      have hg : (step prog s k v).g = s.g := by simp only [step, hins]
      have hcpu : (step prog s k v).cpu k = { s.cpu k with pc := (s.cpu k).pc + 1 } := by
        simp only [step, hins, upd_same]
      refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
      case refine_4 =>
        rw [hcpu, hg]
        exact (hk.iA (by rw [h28]; decide)).imp id (stay _)
      all_goals
        rw [hcpu] at hr
        simp only [h28] at hr
        exact absurd hr (by decide)
    by_cases ex : prepEdge.contains (s.cpu k).pc = true
    · simp only [prepEdge, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ex
      have hme : meR (s.cpu k).pc = true → (s.cpu k).l "me" = (s.cpu k).id := ho.me
      have hself : selfR (s.cpu k).pc = true → (s.cpu k).l "self" = (s.cpu k).id + 1 := ho.self
      have hcur : curR (s.cpu k).pc = true → (s.cpu k).l "cur" = s.g "current" (s.cpu k).id :=
        ho.cur
      have hidl : idlR (s.cpu k).pc = true → (s.cpu k).l "idl" = (s.cpu k).id + 1 := ho.idl
      obtain ⟨f_kA, f_kB, f_pI, f_iA, f_iB⟩ := hk
      rcases ex with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      all_goals first
        | exact absurd hp h216
        | exact absurd hp h28
        | (rw [hp] at hme hself hcur hidl f_kA f_kB f_pI f_iA f_iB hnext
           simp only [meR, selfR, curR, idlR, rKA, rKB, rPI, rIA, rIB, Bool.or_eq_true,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hme hself hcur hidl f_kA f_kB f_pI f_iA f_iB
           step_simp hp prog_eq with [progL]
           try simp only [upd_same]
           (try split) <;> constructor <;> intro hr <;> (try simp only [hp] at hr) <;>
             first
             | exact absurd hr (by decide)
             | (intros; simp_all [upd_apply]; done)
             | (intros; simp_all [upd_apply] <;> omega))
    · obtain ⟨i, hi, chk⟩ := allPcs_get prep_tbl bound (by simpa using ex)
      simp only [prepChk, Bool.and_eq_true, List.all_eq_true] at chk
      obtain ⟨pl, hall⟩ := chk
      have hq := hall _ (step_pc_succs (v := v) hi pl)
      obtain ⟨⟨⟨hin, h1⟩, h2⟩, h3⟩ := hq
      have hid : ((step prog s k v).cpu k).id = (s.cpu k).id := by rw [step_cpu hi pl, exec_id]
      have hl : ∀ y, i.def? ≠ some y →
          ((step prog s k v).cpu k).l y = (s.cpu k).l y := fun y hy =>
        step_keeps_local prog s k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) hy
      have hg : ∀ w, i.keepsW w = true → ∀ x, (step prog s k v).g w x = s.g w x := fun w hw x =>
        step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) x
      have back : ∀ r, r ∈ [rKA, rKB, rPI, rIA, rIB] →
          r ((step prog s k v).cpu k).pc = true → r (s.cpu k).pc = true := fun r hr hq' => by
        have := hin r hr
        simpa [hq'] using this
      have lk : (rKA ((step prog s k v).cpu k).pc || rKB ((step prog s k v).cpu k).pc) = true →
          ((step prog s k v).cpu k).l "cur" = (s.cpu k).l "cur" ∧
          ((step prog s k v).cpu k).l "idl" = (s.cpu k).l "idl" ∧
          ((step prog s k v).cpu k).l "keep" = (s.cpu k).l "keep" := fun hq' => by
        rw [hq'] at h1
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
        exact ⟨hl _ h1.1.1, hl _ h1.1.2, hl _ h1.2⟩
      refine ⟨fun hr => ?_, fun hr => ?_, fun hr hn => ?_, fun hr => ?_, fun hr => ?_⟩
      · obtain ⟨e1, e2, e3⟩ := lk (by rw [hr]; rfl)
        rw [e1, e2, e3]; exact hk.kA (back rKA (by simp) hr)
      · obtain ⟨e1, e2, _⟩ := lk (by rw [hr]; simp)
        rw [e1, e2]; exact hk.kB (back rKB (by simp) hr)
      · rw [hr] at h2
        simp only [Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at h2
        rw [hl _ h2, hid] at hn
        rw [hid]; exact stay _ (hk.pI (back rPI (by simp) hr) hn)
      · rw [hr] at h3
        simp only [Bool.not_true, Bool.false_or] at h3
        rw [hid, hg _ h3]
        exact (hk.iA (back rIA (by simp) hr)).imp id (stay _)
      · rw [hid]; exact stay _ (hk.iB (back rIB (by simp) hr))
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]; exact hk

/-- **A step of the loop keeps it.** -/
theorem prepInv_step {s : Sys n} (ids : IdsOK s) (own : OwnWords s) (h : PrepInv s)
    (hs : SavedAt s) (k : Fin n) (v : Nat)
    (hnext : 148 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 206 →
      (s.cpu k).l "next" = 0 ∨ (s.ctx ((s.cpu k).l "next")).pc = ENTRY) :
    PrepInv (step prog s k v) := by
  intro j
  by_cases hj : j = k
  · subst hj; exact prep_self own h hs j v hnext
  · rw [step_cpu_other prog s k j v hj]
    have ne : (s.cpu j).id ≠ k.val := by
      rw [ids j]; exact fun e => hj (Fin.ext e)
    exact (h j).of (own_frame ids own k v rfl ne) (entry_stays k v)

/-- **Of every state the joined system reaches.** -/
theorem prep_jreach {x : Joint n m} (h : JReach x) : PrepInv x.p := by
  induction h with
  | init =>
    intro k
    constructor <;> intro hr <;> simp [jinit, init, rKA, rKB, rPI, rIA, rIB] at hr
  | step hr hs ih =>
    obtain ⟨ids, _, saved⟩ := boot_jreach hr
    cases hs with
    | prog k v =>
      refine prepInv_step ids (own_jreach hr) ih saved k v fun hp => ?_
      have := (prep_typed hr).loop k "next"
      rw [envW_next hp] at this
      exact this
    | lender j v hne =>
      intro k
      obtain ⟨i, hi, chk⟩ := allPcs_get lender_own (lpath_pc (lpath_reach hr j)).2
        (by simp [(lpath_pc (lpath_reach hr j)).1])
      simp only [Bool.and_eq_true] at chk
      refine (ih k).of ?_ (fun e => e)
      exact step_keepsW (s := _root_.Scheduler.Whole4.Joint.sa _) (fun ins h' => by
        have h'' : RunQueue3.prog[(Joint.ag _ j).pc]? = some ins := h'
        rw [hi] at h''; cases h''; exact chk.1.1.1) _
    | call j _ => exact ih

/-- **THE CONTEXT SWITCHED TO IS PREPARED**: in every state the loop
reaches with lenders beside it, at most MAX_CPUS CPUs, a CPU at the
switch has the context of the thread it switches to at the entry. -/
theorem switch_prepared (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x)
    (k : Fin n) (hp : (x.p.cpu k).pc = 216) :
    (x.p.ctx ((x.p.cpu k).l "next")).pc = ENTRY := by
  have hty := (prep_typed h).loop k "next"
  rw [envW_nextC (by omega)] at hty
  have hnz := ((more_jreach hn h) k).nx (by rw [hp]; decide)
  rcases hty with (e | e) | e
  · exact absurd e hnz
  · exact e
  · rw [e]; exact (prep_jreach h k).pI (by rw [hp]; decide) e

/-- **So the switch lands at the entry**, and the CPU does not run
the boot again. -/
theorem switch_lands (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x)
    (k : Fin n) (v : Nat) (hp : (x.p.cpu k).pc = 216) :
    ((step prog x.p k v).cpu k).pc = ENTRY := by
  have hsw : prog[(x.p.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hp]; exact entry_is.1
  have e := switch_prepared hn h k hp
  simp only [step, hsw, Expr.eval, upd_same, upd_apply]
  split
  · simp [hp, ENTRY]
  · exact e

/-- info: 'Scheduler.Whole4.switch_prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms switch_prepared

end Scheduler.Whole4
