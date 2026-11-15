-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_r
import scheduler.whole3_jf

/-!
# scheduler/whole3_rf.lean

The third family's twin of scheduler/whole2_rf.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

scheduler/whole3_r.lean's simulation relation and its step theorem
beside a second source, as scheduler/whole3_jf.lean is whole3_j.lean's
invariant beside one: something that is not one of this program's CPUs
works on the run queues under their locks while the program steps (a
requeue called from a thread's own code, PLAN.md, "Lending", (d)).

`Rel` says the abstract membership word of a thread is set exactly
when the thread is on a real FIFO, popped, or on a wake list. A
requeue takes a thread off one level's list and puts it at the tail of
another's, and between the two stores the thread is on no list while
loop.lean's program, to which a requeue is no step, has it queued as
before. So the relation takes one more excuse from the source,
`Src.moving`, the threads it has off their lists in mid-move:

* `J2F`: the membership word of a thread is non-zero exactly when the
  thread is on a FIFO, popped and not yet claimed, on a wake list or a
  drainer's chain, or in mid-move.
* `MV`: a thread in mid-move is on no FIFO, popped by no CPU and on no
  wake list or chain. This is the excuse that had to be found: without
  it the claim cannot clear the word of the thread it pops (it must
  not be one in mid-move), and it is kept only because no enqueue
  links such a thread (its word is set, and an arrival's or a yield's
  thread has it clear; the drain's is on a chain) and no push takes
  one.
* `RelF c a F`: `Rel` with `JQF` (whole3_jf.lean) for `JQ`, `J2F` for
  `J2`, and `MV`.

    rel_stepF     a step of the program at a fixed source is answered
                  by steps of loop.lean's program that keep `RelF`
    rel_stepW     the same with the witnesses named: how the FIFOs and
                  the wake lists changed (`Qrel`, `Lrel`), for a module
                  that carries more of them (whole3_d.lean's `JD`)
    RelF_none     with no source it is `Rel`

What a step of the source itself keeps is the source's module to
prove: it is no step of loop.lean's program, and it changes `F` with
the store.

The definitions of the relation's other parts (`E`, `S`, `O`, `LQ`),
the map, the tables and every lemma that does not read the membership
clause or the queue invariant are whole3_r.lean's, imported; that
module is not changed and nothing over it rebuilds. The answers
(`ansF_*`) are its `ans_*` with the fourth case carried beside the
wake list's (`L.mem τ ∨ F.moving τ` is one disjunct, so a proof that
passes the wake list's case along passes this one with it); `MV` is
kept by one lemma for all instructions (`MV.step`), from how a step
changes the witnesses and the popped thread (`popped_step`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {c a : Sys n}

/-! ## The relation beside a source -/

/-- The membership word against the real queues and lists, and the
source's threads in mid-move. -/
def J2F (c a : Sys n) (Q : Nat → List Nat) (L : Lists n) (F : Src) : Prop :=
  ∀ τ, a.g "inq" τ ≠ 0 ↔ (onQ Q τ ∨ (∃ k, popped (c.cpu k) τ) ∨ (L.mem τ ∨ F.moving τ))

/-- A thread the source has in mid-move is on no FIFO, popped by no
CPU, and on no wake list or chain. -/
def MV (c : Sys n) (Q : Nat → List Nat) (L : Lists n) (F : Src) : Prop :=
  ∀ τ, F.moving τ → ¬ onQ Q τ ∧ (∀ k, ¬ popped (c.cpu k) τ) ∧ ¬ L.mem τ

/-- The simulation relation beside a source. -/
def RelF (c a : Sys n) (F : Src) : Prop :=
  E c a ∧ O c a ∧ ∃ Q L, JQF c Q F ∧ JW c L ∧ S c a L ∧ J2F c a Q L F ∧ LQ c Q L ∧ MV c Q L F

/-- With no source it is `Rel`. -/
theorem RelF_none : RelF c a Src.none ↔ Rel c a := by
  constructor
  · rintro ⟨he, hO, Q, L, hJ, hW, hS, h2, hLQ, -⟩
    exact ⟨he, hO, Q, L, JQF_none.1 hJ, hW, hS, fun τ => by simpa [Src.none] using h2 τ, hLQ⟩
  · rintro ⟨he, hO, Q, L, hJ, hW, hS, h2, hLQ⟩
    exact ⟨he, hO, Q, L, JQF_none.2 hJ, hW, hS, fun τ => by simpa [Src.none] using h2 τ, hLQ,
      fun τ hm => hm.elim⟩

/-! ## The frames of the membership clause -/

theorem J2F.frame {c' a' : Sys n} {Q : Nat → List Nat} {L L' : Lists n} {F : Src}
    (h : J2F c a Q L F)
    (hinq : a'.g "inq" = a.g "inq")
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ)
    (hL : ∀ τ, L'.mem τ ↔ L.mem τ) : J2F c' a' Q L' F := by
  intro τ
  rw [hinq, h τ, hL τ]
  constructor
  · rintro (hq | ⟨j, hj⟩ | hm)
    · exact Or.inl hq
    · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
    · exact Or.inr (Or.inr hm)
  · rintro (hq | ⟨j, hj⟩ | hm)
    · exact Or.inl hq
    · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
    · exact Or.inr (Or.inr hm)

/-- What a real step needs of the abstract side: abstract steps of the
same CPU after which every part of the relation that speaks of the
abstract state holds again. -/
def AnsF (c a : Sys n) (k : Fin n) (v : Nat) (Q' : Nat → List Nat) (L' : Lists n)
    (F : Src) : Prop :=
  ∃ vs, E (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) ∧
        O (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) ∧
        S (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) L' ∧
        J2F (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) Q' L' F ∧
        LQ (step prog c k v) Q' L'

variable {k : Fin n} {v : Nat} {Q Q' : Nat → List Nat} {L L' : Lists n} {F : Src}

/-- A real instruction of the queue's or the list's own, changing no
witness: no abstract step. -/
theorem ansF_Sp (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hmem : (c.cpu k).pc ∈ SpurePcs)
    (hmemS : (c.cpu k).pc ∈ Spcs) : AnsF c a k v Q' L' F := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblS hmemS
  obtain ⟨ins', hins', hpure⟩ := allAt_mem tblSp hmem
  have e := Option.some.inj (hins.symm.trans hins')
  subst e
  obtain ⟨he', h1, h2', h26⟩ := E_stutter he k v hins hchk
  simp only [pureS, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hpure
  obtain ⟨⟨hnst, hlb1⟩, hlb2⟩ := hpure
  have hpl : ins.plain = true := by
    simp only [chkS, stutterOK, Bool.and_eq_true] at hchk
    exact effectFree_plain hchk.1.1.1
  have h3 : ¬ lbP (c.cpu k).pc := fun h => by
    rw [(lbB_iff _).2 h] at hlb1; exact absurd hlb1 (by decide)
  have h4 : ¬ lbP ((step prog c k v).cpu k).pc := fun h => by
    have := hlb2 _ (step_pc_succs (v := v) hins hpl)
    rw [(lbB_iff _).2 h] at this; exact absurd this (by decide)
  have hne := Spure_ne _ hmem
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlbs := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
  exact ⟨[], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun _ _ => rfl) h26,
    hS.frame (step_word_frame hins (noState_ne hnst)) rfl hL, h2.frame rfl hpop hL,
    hLQ.frame hpop hlbs hL⟩

/-- A real instruction that is the loop's, neither side writing the
state word: the same abstract instruction. -/
theorem ansF_Mp (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hmem : (c.cpu k).pc ∈ MpurePcs)
    (hmemM : (c.cpu k).pc ∈ Mpcs) : AnsF c a k v Q' L' F := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblM hmemM
  obtain ⟨ins', hins', hpure⟩ := allAt_mem tblMp hmem
  have e := Option.some.inj (hins.symm.trans hins')
  subst e
  obtain ⟨he', hinq, h1, h2', h3, h4⟩ := E_match he k v hins hchk
  simp only [pureM, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hpure
  obtain ⟨⟨hnst, h26⟩, hnA⟩ := hpure
  have hpl : ins.plain = true := by
    simp only [chkM, Bool.and_eq_true] at hchk
    exact hchk.1.1.1.1.2
  cases hA : Scheduler.Loop.prog[phi (c.cpu k).pc]? with
  | none => rw [hA] at hnA; simp at hnA
  | some insA =>
    rw [hA] at hnA
    have hA' : Scheduler.Loop.prog[(a.cpu k).pc]? = some insA := by rw [he.pc k]; exact hA
    have hne := Mpcs_ne _ hmemM
    have hQ := hq.same (by omega)
    subst hQ
    have hL := hl.mem_same (by omega)
    have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
    have hlbs := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
    exact ⟨[v], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
        (fun j hj => step_cpu_other _ _ _ _ _ hj) (h26 _ (step_pc_succs (v := v) hins hpl)),
      hS.frame (step_word_frame hins (noState_ne hnst)) (step_word_frame hA' (noState_ne hnA)) hL,
      h2.frame hinq hpop hL, hLQ.frame hpop hlbs hL⟩

/-! ## Assembling an answer from frames -/

/-- A real step that changes no witness and writes no state word,
answered by abstract steps that write neither the state nor the
membership word. -/
theorem ansF_frame {vs : List Nat} (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hne : (c.cpu k).pc ≠ 51 ∧ (c.cpu k).pc ≠ 55 ∧ (c.cpu k).pc ≠ 100 ∧ (c.cpu k).pc ≠ 104 ∧
           (c.cpu k).pc ≠ 226 ∧ (c.cpu k).pc ≠ 230 ∧ (c.cpu k).pc ≠ 149 ∧ (c.cpu k).pc ≠ 65 ∧
           (c.cpu k).pc ≠ 108)
    (hE : E (step prog c k v) (stepsK Scheduler.Loop.prog k a vs))
    (h26 : ((step prog c k v).cpu k).pc ≠ 26)
    (hpop : ∀ τ, popped ((step prog c k v).cpu k) τ ↔ popped (c.cpu k) τ)
    (hlb : ∀ τ, linkedB ((step prog c k v).cpu k) τ ↔ linkedB (c.cpu k) τ)
    (hst : (step prog c k v).g "state" = c.g "state")
    (hsta : (stepsK Scheduler.Loop.prog k a vs).g "state" = a.g "state")
    (hinq : (stepsK Scheduler.Loop.prog k a vs).g "inq" = a.g "inq") : AnsF c a k v Q' L' F := by
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop' := same_step (R := popped) c k v hpop
  have hlb' := same_step (R := linkedB) c k v hlb
  exact ⟨vs, hE, hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => stepsK_cpu_other _ _ _ hj _ _) h26,
    hS.frame hst hsta hL, h2.frame hinq hpop' hL, hLQ.frame hpop' hlb' hL⟩

/-! ## What the queue and the list need of their callers -/

/-- A thread being enqueued is on no FIFO and not popped. From an
arrival or a yield: the abstract enqueue is at its first store, where
the loop's invariant has the membership word 0. From the drain: the
thread is on the drainer's chain, and a thread on a chain is on a
FIFO only once its drainer has linked it. -/
theorem freshF_of (he : E c a) (hJ : JQF c Q F) (hW : JW c L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) : Fresh c Q := by
  intro k hw
  have hns : ¬ inScan (c.cpu k).pc := by unfold siteWin at hw; unfold inScan; omega
  by_cases hA : (c.cpu k).pc ≤ 61
  · have hpa : (a.cpu k).pc = 30 := by
      rw [he.pc k]; exact phi_siteA (by unfold siteWin at hw; omega)
    obtain ⟨hwk, h0⟩ := hI.fresh_t k hpa
    have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
      rw [(hJ.cpu k).etA (by unfold siteWin at hw; omega)]
      exact (he.locOut k hns (by decide)).symm
    rw [het]
    refine ⟨by unfold Scheduler.Loop.isWorker at hwk; omega, fun i hi => ?_, fun j hj => ?_⟩
    · exact (h2 _).2 (Or.inl ⟨i, hi⟩) h0
    · exact (h2 _).2 (Or.inr (Or.inl ⟨j, hj⟩)) h0
  · by_cases hB : (c.cpu k).pc ≤ 110
    · have hr : 77 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 108 := by unfold siteWin at hw; omega
      have het : (c.cpu k).l "et" = (c.cpu k).l "wc" :=
        (hJ.cpu k).etB (by unfold siteWin at hw; omega)
      have hm : L.mem ((c.cpu k).l "wc") := Or.inr ⟨k, hW.wc_mem k hr⟩
      obtain ⟨-, hnp, hon⟩ := hLQ _ hm
      rw [het]
      refine ⟨(hW.cpu k).wcNZ hr, fun i hi => ?_, hnp⟩
      obtain ⟨j, hj⟩ := hon ⟨i, hi⟩
      have hjp : (c.cpu j).pc = 101 ∨ (105 ≤ (c.cpu j).pc ∧ (c.cpu j).pc ≤ 108) := hj.2
      have hjw : (c.cpu j).l "wc" = (c.cpu k).l "wc" := by
        rw [← (hJ.cpu j).etB (by omega)]; exact hj.1
      have hjk : j = k := hW.DD j k _ (hjw ▸ hW.wc_mem j (by omega)) (hW.wc_mem k hr)
      subst hjk
      unfold siteWin at hw; omega
    · have hpa : (a.cpu k).pc = 105 := by
        rw [he.pc k]; exact phi_siteC (by unfold siteWin at hw; omega)
      obtain ⟨hwk, h0⟩ := hI.fresh_p k hpa
      have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
        rw [(hJ.cpu k).etC (by unfold siteWin at hw; omega)]
        exact (he.locOut k hns (by decide)).symm
      rw [het]
      refine ⟨by unfold Scheduler.Loop.isWorker at hwk; omega, fun i hi => ?_, fun j hj => ?_⟩
      · exact (h2 _).2 (Or.inl ⟨i, hi⟩) h0
      · exact (h2 _).2 (Or.inr (Or.inl ⟨j, hj⟩)) h0

/-- A thread being pushed is a thread id on no list: the abstract
enqueue is at its first store. -/
theorem freshWF_of (he : E c a) (h2 : J2F c a Q L F) (hI : Scheduler.Loop.Inv a)
    (hB : Scheduler.Loop.Bound a) : FreshW c L := by
  refine ⟨fun k => (he.id k).symm.trans (hI.ids k), ?_⟩
  intro k hp
  have hns : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hpa : (a.cpu k).pc = 30 := by rw [he.pc k]; exact phi_siteA (by omega)
  obtain ⟨hwk, h0⟩ := hI.fresh_t k hpa
  have ht : (c.cpu k).l "t" = (a.cpu k).l "t" := (he.locOut k hns (by decide)).symm
  rw [ht]
  refine ⟨by unfold Scheduler.Loop.isWorker at hwk; omega, (hB.t k).1, fun hm => ?_⟩
  exact (h2 _).2 (Or.inr (Or.inr (Or.inl hm))) h0

/-! ## The steps argued one by one -/

/-- The test of the wake's compare-and-swap: the two programs read
different values where the thread was on a wake list, and take the
same branch. -/
theorem ansF_26 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 26) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 26 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hins : prog[(c.cpu k).pc]? = some (.br (.eq (.var "old") (.lit 0)) 68) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.br (.eq (.var "old") (.lit 0)) 33) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step prog c k v).cpu k).pc = 27 ∨ ((step prog c k v).cpu k).pc = 68 := by
    have := step_pc_succs (v := v) hins rfl
    simpa [Instr.succs, hp] using this
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by unfold inScan; omega
  have hE : E (step prog c k v) (step Scheduler.Loop.prog a k v) := by
    unfold E
    rw [mask_step c k v h1 h2']
    refine br_rel rm he (by rw [mask_pc]; exact hins) hA ?_ (by rw [mask_pc, hp]; decide) (by decide)
    have e : (mask c).cpu k = c.cpu k := maskC_out h1
    rw [e]
    simp only [Cond.eval, Expr.eval]
    rw [Bool.eq_iff_iff]
    simpa using hO k hp
  exact ansF_frame (vs := [v]) hO hS h2 hLQ hq hl (by omega) hE (by omega)
    (popped_out_iff h1 h2') (linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; omega))
    (step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))

/-- The context's preparation, made by both. -/
theorem ansF_28 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 28) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 28 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hins : prog[(c.cpu k).pc]? = some (.ctxinit (.var "t") 193) := by rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.ctxinit (.var "t") 91) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step prog c k v).cpu k).pc = 29 := by
    step_simp hp prog_eq with [progL]
    simp
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by unfold inScan; omega
  have hE : E (step prog c k v) (step Scheduler.Loop.prog a k v) := by
    unfold E
    rw [mask_step c k v h1 h2']
    exact ctxinit_rel rm he (by rw [mask_pc]; exact hins) hA (by decide) (by decide)
      (by rw [mask_pc, hp]; decide)
  exact ansF_frame (vs := [v]) hO hS h2 hLQ hq hl (by omega) hE (by omega)
    (popped_out_iff h1 h2') (linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; omega))
    (step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))

/-- The switch, made by both. -/
theorem ansF_180 (he : E c a) (hO : O c a) (hJ : JQF c Q F) (hS : S c a L) (h2 : J2F c a Q L F)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 192) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 90 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hins : prog[(c.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hjr : ¬ jreg ((step prog c k v).cpu k).pc := by
    step_simp hp prog_eq with [progL]
    simp only [upd_same]
    by_cases e : (c.cpu k).l "next" = (c.cpu k).l "cur"
    · simp [e, jreg]
    · simp only [upd_ne _ _ _ _ e]
      exact hJ.ctx ((c.cpu k).l "next")
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := fun hs =>
    hjr (by unfold jreg; unfold inScan at hs; omega)
  have hE : E (step prog c k v) (step Scheduler.Loop.prog a k v) := by
    unfold E
    rw [mask_step c k v h1 h2']
    exact switch_rel rm he (by rw [mask_pc]; exact hins) hA (by decide) (by decide)
      (by rw [mask_pc, hp]; decide)
  have h26 : ((step prog c k v).cpu k).pc ≠ 26 := by
    intro h26
    have := hE.pc k
    rw [h26, hI.switch_lands k v hpa] at this
    exact absurd this (by decide)
  exact ansF_frame (vs := [v]) hO hS h2 hLQ hq hl (by omega) hE h26
    (popped_out_iff h1 h2') (linkedB_out_iff (by unfold lbP; omega)
      (fun hh => hjr (by unfold jreg; unfold lbP at hh; omega)))
    (step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))

/-- The membership word after a link store's abstract answer. -/
theorem J2F.link {c' a' : Sys n} (h : J2F c a Q L F) {x m : Nat} (hm : m ≠ 0)
    (hg : ∀ τ, a'.g "inq" τ = if τ = x then m else a.g "inq" τ)
    (hQ : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = x))
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ)
    (hL : ∀ τ, L'.mem τ ↔ L.mem τ) : J2F c' a' Q' L' F := by
  intro τ
  rw [hg τ, hQ τ, hL τ]
  by_cases e : τ = x
  · simp [e, hm]
  · simp only [e, ↓reduceIte, or_false]
    rw [h τ]
    constructor
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
      · exact Or.inr (Or.inr hm)
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
      · exact Or.inr (Or.inr hm)

/-- The arrival's link store is the abstract membership store. -/
theorem ansF_linkA (he : E c a) (hO : O c a) (hJ : JQF c Q F) (hS : S c a L) (h2 : J2F c a Q L F)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 55) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 30 := by rw [he.pc k]; exact phi_siteA (by omega)
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
    rw [(hJ.cpu k).etA (by omega)]; exact (he.locOut k h1 (by decide)).symm
  obtain ⟨-, h0⟩ := hI.fresh_t k hpa
  have hnm : ¬ L.mem ((a.cpu k).l "t") := fun hm => (h2 _).2 (Or.inr (Or.inr (Or.inl hm))) h0
  have hc : (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 55 ∨ (c.cpu k).pc = 100 ∨ (c.cpu k).pc = 104 ∨
      (c.cpu k).pc = 226 ∨ (c.cpu k).pc = 230 := by omega
  have hQ' : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = (a.cpu k).l "t") := by
    unfold Qrel at hq
    simp only [hc, ↓reduceIte] at hq
    intro τ; rw [← het]; exact hq τ
  have hL := hl.mem_same (by omega)
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "inq" (.var "t")) (.add (.var "me") (.lit 1))) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hga : ∀ τ, (step Scheduler.Loop.prog a k v).g "inq" τ =
      if τ = (a.cpu k).l "t" then (a.cpu k).l "me" + 1 else a.g "inq" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.inqOf]
    simp [Store.set_def]
  have hpc' : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by
    rcases hp with hp | hp <;> (step_simp hp prog_eq with [progL]; simp [hp])
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by rw [hpc']; unfold inScan; omega
  have hst : (step prog c k v).g "state" = c.g "state" := by
    rcases hp with hp | hp <;>
      (funext τ; step_simp hp prog_eq with [progL]; simp [Store.set_def])
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[v], ?_, ?_, ?_, ?_, ?_⟩
  · show rm.absS (mask (step prog c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    rcases hp with hp | hp
    · exact invis_rel rm he (ins := .store (Ref.at "qhead" (.var "ei")) (.var "et"))
        (by rw [mask_pc, hp, prog_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
    · exact invis_rel rm he (ins := .store (Ref.at "qnext" (.var "el")) (.var "et"))
        (by rw [mask_pc, hp, prog_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega)
  · exact hS.frame hst
      (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr; subst hr; decide)) hL
  · exact h2.link (Nat.succ_ne_zero _) hga hQ' hpop hL
  · exact hLQ.link hnm hQ' hpop hlb hL

/-- The yielder's link store is the abstract membership store. -/
theorem ansF_linkC (he : E c a) (hO : O c a) (hJ : JQF c Q F) (hS : S c a L) (h2 : J2F c a Q L F)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 226 ∨ (c.cpu k).pc = 230) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 105 := by rw [he.pc k]; exact phi_siteC (by omega)
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
    rw [(hJ.cpu k).etC (by omega)]; exact (he.locOut k h1 (by decide)).symm
  obtain ⟨-, h0⟩ := hI.fresh_p k hpa
  have hnm : ¬ L.mem ((a.cpu k).l "p") := fun hm => (h2 _).2 (Or.inr (Or.inr (Or.inl hm))) h0
  have hc : (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 55 ∨ (c.cpu k).pc = 100 ∨ (c.cpu k).pc = 104 ∨
      (c.cpu k).pc = 226 ∨ (c.cpu k).pc = 230 := by omega
  have hQ' : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = (a.cpu k).l "p") := by
    unfold Qrel at hq
    simp only [hc, ↓reduceIte] at hq
    intro τ; rw [← het]; exact hq τ
  have hL := hl.mem_same (by omega)
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "inq" (.var "p")) (.add (.var "me") (.lit 1))) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hga : ∀ τ, (step Scheduler.Loop.prog a k v).g "inq" τ =
      if τ = (a.cpu k).l "p" then (a.cpu k).l "me" + 1 else a.g "inq" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.inqOf]
    simp [Store.set_def]
  have hpc' : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by
    rcases hp with hp | hp <;> (step_simp hp prog_eq with [progL]; simp [hp])
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by rw [hpc']; unfold inScan; omega
  have hst : (step prog c k v).g "state" = c.g "state" := by
    rcases hp with hp | hp <;>
      (funext τ; step_simp hp prog_eq with [progL]; simp [Store.set_def])
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[v], ?_, ?_, ?_, ?_, ?_⟩
  · show rm.absS (mask (step prog c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    rcases hp with hp | hp
    · exact invis_rel rm he (ins := .store (Ref.at "qhead" (.var "ei")) (.var "et"))
        (by rw [mask_pc, hp, prog_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
    · exact invis_rel rm he (ins := .store (Ref.at "qnext" (.var "el")) (.var "et"))
        (by rw [mask_pc, hp, prog_eq]; rfl) (by decide) hA (by decide)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega)
  · exact hS.frame hst
      (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr; subst hr; decide)) hL
  · exact h2.link (Nat.succ_ne_zero _) hga hQ' hpop hL
  · exact hLQ.link hnm hQ' hpop hlb hL

/-- The arrival's state store, made by both: neither is of a thread on
a wake list (that thread is WAKING there, and would be RUNNABLE). -/
theorem ansF_stateA (he : E c a) (hO : O c a) (hJ : JQF c Q F) (hS : S c a L) (h2 : J2F c a Q L F)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 59) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 31 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
    rw [(hJ.cpu k).etA (by omega)]; exact (he.locOut k h1 (by decide)).symm
  have hnm : ¬ L.mem ((a.cpu k).l "t") := by
    intro hm
    have hw := hI.crS k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
    rw [((hS _).1 hm).2] at hw
    simp [RUNNABLE, WAKING] at hw
  have hins : prog[(c.cpu k).pc]? = some (.store (Ref.at "state" (.var "et")) (.lit 2)) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "state" (.var "t")) (.lit 2)) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step prog c k v).cpu k).pc = 59 + 1 := by
    step_simp hp prog_eq with [progL]
    simp
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by rw [hpc']; unfold inScan; omega
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (a.cpu k).l "t" then 2 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, het]
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if τ = (a.cpu k).l "t" then 2 else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    simp [Store.set_def]
  have hL := hl.mem_same (by omega)
  have hQ := hq.same (by omega)
  subst hQ
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[v], ?_, ?_, ?_, ?_, ?_⟩
  · show rm.absS (mask (step prog c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    exact invis_rel rm he (ins := .store (Ref.at "state" (.var "et")) (.lit 2))
      (by rw [mask_pc]; exact hins) (by decide) hA (by decide)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
      (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega)
  · exact hS.store hcs has hnm hL
  · exact h2.frame
      (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr; subst hr; decide)) hpop hL
  · exact hLQ.frame hpop hlb hL

/-- The yielder's state store, made by both. -/
theorem ansF_stateC (he : E c a) (hO : O c a) (hJ : JQF c Q F) (hS : S c a L) (h2 : J2F c a Q L F)
    (hLQ : LQ c Q L) (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 234) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 106 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
    rw [(hJ.cpu k).etC (by omega)]; exact (he.locOut k h1 (by decide)).symm
  have hnm : ¬ L.mem ((a.cpu k).l "p") := by
    intro hm
    have hpl := (hI.cpu k).pLoc (by omega)
    have hw := (hI.cpu k).prevWorker (by omega)
    have hrun := hI.ownS k _ (hpl ▸ hw) (Or.inr (Or.inr ⟨hpl.symm, by omega, by omega, by omega⟩))
    rw [((hS _).1 hm).2] at hrun
    simp [RUNNABLE, RUNNING] at hrun
  have hins : prog[(c.cpu k).pc]? = some (.store (Ref.at "state" (.var "et")) (.lit 2)) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "state" (.var "p")) (.lit 2)) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step prog c k v).cpu k).pc = 234 + 1 := by
    step_simp hp prog_eq with [progL]
    simp
  have h2' : ¬ inScan ((step prog c k v).cpu k).pc := by rw [hpc']; unfold inScan; omega
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (a.cpu k).l "p" then 2 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, het]
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if τ = (a.cpu k).l "p" then 2 else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    simp [Store.set_def]
  have hL := hl.mem_same (by omega)
  have hQ := hq.same (by omega)
  subst hQ
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[v], ?_, ?_, ?_, ?_, ?_⟩
  · show rm.absS (mask (step prog c k v)) = rm.projS (step Scheduler.Loop.prog a k v)
    rw [mask_step c k v h1 h2']
    exact invis_rel rm he (ins := .store (Ref.at "state" (.var "et")) (.lit 2))
      (by rw [mask_pc]; exact hins) (by decide) hA (by decide)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
      (by rw [mask_pc, hp]; intro q hq; simp [Instr.succs] at hq; subst hq; decide)
  · exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega)
  · exact hS.store hcs has hnm hL
  · exact h2.frame
      (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr; subst hr; decide)) hpop hL
  · exact hLQ.frame hpop hlb hL

/-- The pick's `next = THREAD_NONE` is the abstract pick's, and the
scan begins: from here the real `next` is the cursor. -/
theorem ansF_129 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 137) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 46 := by rw [he.pc k, hp]; rfl
  have hins : prog[(c.cpu k).pc]? = some (.assign "next" (.sym "THREAD_NONE" 0)) := by
    rw [hp, prog_eq]; rfl
  have hm : matchOK rm Scheduler.Loop.prog (c.cpu k).pc (.assign "next" (.sym "THREAD_NONE" 0)) =
      true := by rw [hp]; decide +kernel
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? =
      some (.assign "next" (.sym "THREAD_NONE" 0)) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hpc' : ((step prog c k v).cpu k).pc = 138 := by
    step_simp hp prog_eq with [progL]
    simp
  have hcomm : mask (step prog c k v) = step prog (mask c) k v := by
    refine step_mapCpu maskC prog c k v (maskC_out (by unfold inScan; omega)) ?_
    step_simp hp prog_eq with [progL]
    simp [maskC, inScan, upd_twice]
  have hE : E (step prog c k v) (step Scheduler.Loop.prog a k v) := by
    unfold E
    rw [hcomm]
    exact match_rel rm he (by rw [mask_pc]; exact hins) (by rw [mask_pc]; exact hm) hA (by decide)
  exact ansF_frame (vs := [v]) hO hS h2 hLQ hq hl (by omega) hE (by omega)
    (fun τ => by constructor <;> intro h <;> unfold popped at h <;> omega)
    (linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; omega))
    (step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))
    (step_word_frame hA (fun r hr => by simp [Instr.wref?] at hr))

/-! ## The drain's enqueue -/

/-- The drain's link store: no abstract step. The thread was queued
abstractly at its push; it is now on a real FIFO as well, linked by
its drainer. -/
theorem ansF_linkB (he : E c a) (hO : O c a) (hJ : JQF c Q F) (hW : JW c L) (hS : S c a L)
    (h2 : J2F c a Q L F) (hLQ : LQ c Q L) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 100 ∨ (c.cpu k).pc = 104) : AnsF c a k v Q' L' F := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblS (p := (c.cpu k).pc)
    (by rcases hp with hp | hp <;> rw [hp] <;> decide)
  obtain ⟨he', h1, h2', h26⟩ := E_stutter he k v hins hchk
  have het : (c.cpu k).l "et" = (c.cpu k).l "wc" := (hJ.cpu k).etB (by omega)
  have hwm : L.mem ((c.cpu k).l "wc") := Or.inr ⟨k, hW.wc_mem k (by omega)⟩
  have hc : (c.cpu k).pc = 51 ∨ (c.cpu k).pc = 55 ∨ (c.cpu k).pc = 100 ∨ (c.cpu k).pc = 104 ∨
      (c.cpu k).pc = 226 ∨ (c.cpu k).pc = 230 := by omega
  have hQ' : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = (c.cpu k).l "wc") := by
    unfold Qrel at hq
    simp only [hc, ↓reduceIte] at hq
    intro τ; rw [← het]; exact hq τ
  have hL := hl.mem_same (by omega)
  have hpc' : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by
    rcases hp with hp | hp <;> (step_simp hp prog_eq with [progL]; simp [hp])
  have hetk : ((step prog c k v).cpu k).l "et" = (c.cpu k).l "et" := by
    rcases hp with hp | hp <;> (step_simp hp prog_eq with [progL]; simp)
  have hst : (step prog c k v).g "state" = c.g "state" := by
    rcases hp with hp | hp <;>
      (funext τ; step_simp hp prog_eq with [progL]; simp [Store.set_def])
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  refine ⟨[], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun _ _ => rfl) h26,
    hS.frame hst rfl hL, ?_, ?_⟩
  · intro τ
    show a.g "inq" τ ≠ 0 ↔ _
    rw [h2 τ, hQ' τ, hL τ]
    constructor
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl (Or.inl hq)
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
      · exact Or.inr (Or.inr hm)
    · rintro ((hq | e) | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inr (Or.inl (e ▸ hwm)))
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
      · exact Or.inr (Or.inr hm)
  · intro τ hm
    have hm0 := (hL τ).1 hm
    obtain ⟨hw, hnp, hq0⟩ := hLQ τ hm0
    refine ⟨hw, fun j hj => hnp j ((hpop j τ).1 hj), fun hon => ?_⟩
    rcases (hQ' τ).1 hon with hon | e
    · obtain ⟨j, hj⟩ := hq0 hon
      have hjp : (c.cpu j).pc = 101 ∨ (105 ≤ (c.cpu j).pc ∧ (c.cpu j).pc ≤ 108) := hj.2
      have hjk : j ≠ k := by rintro rfl; omega
      exact ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩
    · exact ⟨k, by rw [e]; exact ⟨hetk.trans het, by rw [hpc']; omega⟩⟩

/-- Between the drain's link store and its state store. -/
theorem ansF_midB (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 101 ∨ (c.cpu k).pc = 105 ∨ (c.cpu k).pc = 106 ∨ (c.cpu k).pc = 107) :
    AnsF c a k v Q' L' F := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblS (p := (c.cpu k).pc)
    (by rcases hp with hp | hp | hp | hp <;> rw [hp] <;> decide)
  obtain ⟨he', h1, h2', h26⟩ := E_stutter he k v hins hchk
  have hlbk : ∀ τ, linkedB ((step prog c k v).cpu k) τ ↔ linkedB (c.cpu k) τ := by
    rcases hp with hp | hp | hp | hp <;>
      (intro τ; step_simp hp prog_eq with [progL]; simp [linkedB, hp])
  have hst : (step prog c k v).g "state" = c.g "state" := by
    rcases hp with hp | hp | hp | hp <;>
      (funext τ; step_simp hp prog_eq with [progL]; try simp [Store.set_def])
  exact ansF_frame (vs := []) hO hS h2 hLQ hq hl (by omega) he' h26 (popped_out_iff h1 h2') hlbk
    hst rfl rfl

/-- The drain's state store: no abstract step. The thread leaves the
drainer's chain RUNNABLE, which is what it has been abstractly since
its push. -/
theorem ansF_stateB (he : E c a) (hO : O c a) (hJ : JQF c Q F) (hW : JW c L) (hS : S c a L)
    (h2 : J2F c a Q L F) (hLQ : LQ c Q L) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 108) : AnsF c a k v Q' L' F := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblS (p := (c.cpu k).pc) (by rw [hp]; decide)
  obtain ⟨he', h1, h2', h26⟩ := E_stutter he k v hins hchk
  have het : (c.cpu k).l "et" = (c.cpu k).l "wc" := (hJ.cpu k).etB (by omega)
  have hwm : L.mem ((c.cpu k).l "wc") := Or.inr ⟨k, hW.wc_mem k (by omega)⟩
  have hlast := (hJ.cpu k).last (by omega)
  have honq : onQ Q ((c.cpu k).l "wc") := ⟨_, het ▸ mem_of_getLast? hlast⟩
  have hQ := hq.same (by omega)
  subst hQ
  have hL' : ∀ τ, L'.mem τ ↔ (L.mem τ ∧ τ ≠ (c.cpu k).l "wc") := by
    have h' := hl
    unfold Lrel at h'
    simp only [hp, show ¬ (108 : Nat) = 65 from by decide, ↓reduceIte] at h'
    exact h'
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (c.cpu k).l "wc" then 2 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, het]
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  refine ⟨[], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun _ _ => rfl) h26,
    ?_, ?_, ?_⟩
  · intro τ
    by_cases e : τ = (c.cpu k).l "wc"
    · have hc1 : (step prog c k v).g "state" τ = 2 := by rw [hcs τ]; simp [e]
      rw [hc1]
      exact ⟨fun hm => absurd e ((hL' τ).1 hm).2, fun _ => by rw [e]; exact ((hS _).1 hwm).2⟩
    · have hc1 : (step prog c k v).g "state" τ = c.g "state" τ := by rw [hcs τ]; simp [e]
      rw [hc1]
      exact ⟨fun hm => (hS τ).1 ((hL' τ).1 hm).1,
        fun hm => (hS τ).2 (fun hm' => hm ((hL' τ).2 ⟨hm', e⟩))⟩
  · intro τ
    show a.g "inq" τ ≠ 0 ↔ _
    rw [h2 τ, hL' τ]
    constructor
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
      · rcases hm with hm | hm
        · by_cases e : τ = (c.cpu k).l "wc"
          · exact Or.inl (e ▸ honq)
          · exact Or.inr (Or.inr (Or.inl ⟨hm, e⟩))
        · exact Or.inr (Or.inr (Or.inr hm))
    · rintro (hq | ⟨j, hj⟩ | ⟨hm, -⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr hm))
  · intro τ hm
    obtain ⟨hm0, hne⟩ := (hL' τ).1 hm
    obtain ⟨hw, hnp, hq0⟩ := hLQ τ hm0
    refine ⟨hw, fun j hj => hnp j ((hpop j τ).1 hj), fun hon => ?_⟩
    obtain ⟨j, hj⟩ := hq0 hon
    have hjk : j ≠ k := by rintro rfl; exact hne (hj.1.symm.trans het)
    exact ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩

/-! ## The push -/

theorem J2F.push {c' a' : Sys n} (h : J2F c a Q L F) {x m : Nat} (hm : m ≠ 0)
    (hg : ∀ τ, a'.g "inq" τ = if τ = x then m else a.g "inq" τ)
    (hpop : ∀ j τ, popped (c'.cpu j) τ ↔ popped (c.cpu j) τ)
    (hL : ∀ τ, L'.mem τ ↔ (L.mem τ ∨ τ = x)) : J2F c' a' Q L' F := by
  intro τ
  rw [hg τ, hL τ]
  by_cases e : τ = x
  · simp [e, hm]
  · simp only [e, ↓reduceIte, or_false]
    rw [h τ]
    constructor
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).2 hj⟩)
      · exact Or.inr (Or.inr hm)
    · rintro (hq | ⟨j, hj⟩ | hm)
      · exact Or.inl hq
      · exact Or.inr (Or.inl ⟨j, (hpop j τ).1 hj⟩)
      · exact Or.inr (Or.inr hm)

/-- The push's exchange is the abstract enqueue, both stores: from
here the thread is queued and RUNNABLE to the abstract loop, WAKING
and on a wake list here. -/
theorem ansF_61 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 65) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 30 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have ht : (c.cpu k).l "t" = (a.cpu k).l "t" := (he.locOut k h1 (by decide)).symm
  obtain ⟨hwk, h0⟩ := hI.fresh_t k hpa
  have hnq : ¬ onQ Q ((a.cpu k).l "t") := fun hon => (h2 _).2 (Or.inl hon) h0
  have hnp : ∀ j, ¬ popped (c.cpu j) ((a.cpu k).l "t") := fun j hj =>
    (h2 _).2 (Or.inr (Or.inl ⟨j, hj⟩)) h0
  have hnm : ¬ L.mem ((a.cpu k).l "t") := fun hm => (h2 _).2 (Or.inr (Or.inr (Or.inl hm))) h0
  have hwak : a.g "state" ((a.cpu k).l "t") = WAKING := hI.crS k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hcw : c.g "state" ((a.cpu k).l "t") = WAKING := by rw [← (hS _).2 hnm]; exact hwak
  have hQ := hq.same (by omega)
  subst hQ
  have hL' : ∀ τ, L'.mem τ ↔ (L.mem τ ∨ τ = (a.cpu k).l "t") := by
    unfold Lrel at hl
    simp only [hp, ↓reduceIte] at hl
    intro τ; rw [← ht]; exact hl τ
  have hrun := abs_push a k hpa
  have hpc' : ((step prog c k v).cpu k).pc = 66 := by
    step_simp hp prog_eq with [progL]
    simp
  have hpopk : ∀ τ, popped ((step prog c k v).cpu k) τ ↔ popped (c.cpu k) τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [popped, hp]
  have hlbk : ∀ τ, linkedB ((step prog c k v).cpu k) τ ↔ linkedB (c.cpu k) τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [linkedB, hp]
  have hpop := same_step (R := popped) c k v hpopk
  have hlb := same_step (R := linkedB) c k v hlbk
  have hcst : (step prog c k v).g "state" = c.g "state" := by
    funext τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def]
  refine ⟨[0, 0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun]
    step_simp hp prog_eq with [progL]
    refine he.step_k k _ _ _ _ ?_ rfl (he.id k) ?_
    · intro w hw i
      have e1 : w ≠ "whead" := by rintro rfl; exact absurd hw (by decide)
      have e2 : w ≠ "inq" := by rintro rfl; exact absurd hw (by decide)
      have e3 : w ≠ "state" := by rintro rfl; exact absurd hw (by decide)
      simp [Store.set_def, e1, e2, e3, he.word hw i]
    · intro x hx
      have hwp : x ≠ "wp" := by rintro rfl; exact absurd hx (by decide)
      rw [maskC_out (by simp [inScan])]
      simp only [upd_apply, hwp, ↓reduceIte]
      exact he.locOut k h1 hx
  · rw [hrun]
    exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun j hj => by simp [upd_ne _ _ _ _ hj])
      (by rw [hpc']; omega)
  · rw [hrun]
    exact hS.push hcst (fun τ => by simp [Store.set_def, RUNNABLE]) hcw hL'
  · rw [hrun]
    exact h2.push (m := (a.cpu k).l "me" + 1) (Nat.succ_ne_zero _) (fun τ => by simp [Store.set_def])
      hpop hL'
  · exact hLQ.push hwk hnp hnq hpop hlb hL'

/-! ## The loop's own stores to the state word -/

/-- Init's store of RUNNING to this CPU's idle thread, made by both;
an idle thread is on no wake list. -/
theorem ansF_3 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 3) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 3 := by rw [he.pc k, hp]; rfl
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblM (p := (c.cpu k).pc) (by rw [hp]; decide)
  obtain ⟨he', hinq, h1, h2', h3, h4⟩ := E_match he k v hins hchk
  have hself : (c.cpu k).l "self" = (a.cpu k).l "self" := (he.locOut k h1 (by decide)).symm
  have hnm : ¬ L.mem ((a.cpu k).l "self") := by
    intro hm
    have hw := (hLQ _ hm).1
    have hs := (hI.cpu k).initSelf (by omega)
    have := hI.small; have := hI.ids k; have := k.isLt
    unfold Scheduler.Loop.isWorker Scheduler.Loop.NCPU at *
    omega
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (a.cpu k).l "self" then 1 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, hself]
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if τ = (a.cpu k).l "self" then 1 else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    simp [Store.set_def]
  have hpc' : ((step prog c k v).cpu k).pc = 4 := by
    step_simp hp prog_eq with [progL]
    simp
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
  exact ⟨[v], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega),
    hS.store hcs has hnm hL, h2.frame hinq hpop hL, hLQ.frame hpop hlb hL⟩

/-- The block's store of BLOCKED to the thread switched from, made by
both; that thread is RUNNING, so on no wake list. -/
theorem ansF_223 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 239) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 109 := by rw [he.pc k, hp]; rfl
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblM (p := (c.cpu k).pc) (by rw [hp]; decide)
  obtain ⟨he', hinq, h1, h2', h3, h4⟩ := E_match he k v hins hchk
  have hpl' : (c.cpu k).l "p" = (a.cpu k).l "p" := (he.locOut k h1 (by decide)).symm
  have hnm : ¬ L.mem ((a.cpu k).l "p") := by
    intro hm
    have hpl := (hI.cpu k).pLoc (by omega)
    have hw := (hI.cpu k).prevWorker (by omega)
    have hrun := hI.ownS k _ (hpl ▸ hw) (Or.inr (Or.inr ⟨hpl.symm, by omega, by omega, by omega⟩))
    rw [((hS _).1 hm).2] at hrun
    simp [RUNNABLE, RUNNING] at hrun
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if τ = (a.cpu k).l "p" then 0 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, hpl']
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if τ = (a.cpu k).l "p" then 0 else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf, Scheduler.Loop.cBLOCKED]
    simp [Store.set_def]
  have hpc' : ((step prog c k v).cpu k).pc = 240 := by
    step_simp hp prog_eq with [progL]
    simp
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
  exact ⟨[v], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj)
      (fun j hj => step_cpu_other _ _ _ _ _ hj) (by rw [hpc']; omega),
    hS.store hcs has hnm hL, h2.frame hinq hpop hL, hLQ.frame hpop hlb hL⟩

/-- The wake's compare-and-swap, made by both. Of a thread on a wake
list it fails on both sides, reading WAKING here and RUNNABLE there;
of any other thread the two state words are equal and so are the
outcomes. -/
theorem ansF_25 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 25) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 25 := by rw [he.pc k, hp]; rfl
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblM (p := (c.cpu k).pc) (by rw [hp]; decide)
  obtain ⟨he', hinq, h1, h2', h3, h4⟩ := E_match he k v hins hchk
  have ht : (c.cpu k).l "t" = (a.cpu k).l "t" := (he.locOut k h1 (by decide)).symm
  have hcs : ∀ τ, (step prog c k v).g "state" τ =
      if c.g "state" ((a.cpu k).l "t") = 0 then (if τ = (a.cpu k).l "t" then 3 else c.g "state" τ)
      else c.g "state" τ := by
    intro τ
    rw [← ht]
    step_simp hp prog_eq with [progL]
    by_cases hz : c.g "state" ((c.cpu k).l "t") = 0 <;> simp [hz, Store.set_def]
  have hco : ((step prog c k v).cpu k).l "old" = c.g "state" ((a.cpu k).l "t") := by
    step_simp hp prog_eq with [progL]
    simp [upd_apply, ht]
  have has : ∀ τ, (step Scheduler.Loop.prog a k v).g "state" τ =
      if a.g "state" ((a.cpu k).l "t") = 0 then (if τ = (a.cpu k).l "t" then 3 else a.g "state" τ)
      else a.g "state" τ := by
    intro τ
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    by_cases hz : a.g "state" ((a.cpu k).l "t") = 0 <;> simp [hz, Store.set_def]
  have hao : ((step Scheduler.Loop.prog a k v).cpu k).l "old" = a.g "state" ((a.cpu k).l "t") := by
    step_simp hpa Scheduler.Loop.prog_eq with [Scheduler.Loop.stateOf]
    simp [upd_apply]
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hpop := same_step (R := popped) c k v (popped_out_iff h1 h2')
  have hlb := same_step (R := linkedB) c k v (linkedB_out_iff h3 h4)
  refine ⟨[v], he', ?_, ?_, h2.frame hinq hpop hL, hLQ.frame hpop hlb hL⟩
  · intro j hj
    show _ ↔ ((step Scheduler.Loop.prog a k v).cpu j).l "old" = 0
    by_cases e : j = k
    · rw [e, hco, hao]
      by_cases hm : L.mem ((a.cpu k).l "t")
      · have := (hS _).1 hm
        rw [this.1, this.2]; simp [WAKING, RUNNABLE]
      · rw [(hS _).2 hm]
    · rw [step_cpu_other _ _ _ _ _ e] at hj ⊢
      rw [step_cpu_other _ _ _ _ _ e]
      exact hO j hj
  · by_cases hm : L.mem ((a.cpu k).l "t")
    · have hw := (hS _).1 hm
      refine hS.frame ?_ ?_ hL
      · funext τ; rw [hcs τ, hw.1]; simp [WAKING]
      · funext τ
        show (step Scheduler.Loop.prog a k v).g "state" τ = _
        rw [has τ, hw.2]; simp [RUNNABLE]
    · have heq := (hS _).2 hm
      by_cases hz : c.g "state" ((a.cpu k).l "t") = 0
      · exact hS.store (i := (a.cpu k).l "t") (x := 3) (fun τ => by rw [hcs τ]; simp [hz])
          (fun τ => by
            show (step Scheduler.Loop.prog a k v).g "state" τ = _
            rw [has τ, heq]; simp [hz]) hm hL
      · refine hS.frame ?_ ?_ hL
        · funext τ; rw [hcs τ]; simp [hz]
        · funext τ
          show (step Scheduler.Loop.prog a k v).g "state" τ = _
          rw [has τ, heq]; simp [hz]

/-! ## The scan -/

/-- The scan: no abstract step. At the pop the thread leaves its FIFO
and is this CPU's popped thread, so the membership word still stands
for it; it was on no wake list, for a thread on both is one its
drainer has linked and still holds the queue's lock for. -/
theorem ansF_Sc (he : E c a) (hO : O c a) (hJ : JQF c Q F) (hS : S c a L) (h2 : J2F c a Q L F)
    (hLQ : LQ c Q L) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hmem : (c.cpu k).pc ∈ Scpcs) : AnsF c a k v Q' L' F := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblSc hmem
  obtain ⟨he', hsc', hst⟩ := E_scan he k v hins hchk
  have hr : 138 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 154 := by simp [Scpcs] at hmem; omega
  have h26 : ((step prog c k v).cpu k).pc ≠ 26 := by unfold inScan at hsc'; omega
  have hlbk : ∀ τ, linkedB ((step prog c k v).cpu k) τ ↔ linkedB (c.cpu k) τ :=
    linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; unfold inScan at hsc'; omega)
  by_cases h131 : (c.cpu k).pc = 149
  · have hL := hl.mem_same (by omega)
    have hqr : ∀ τ, onQ Q' τ ↔ (onQ Q τ ∧ τ ≠ (c.cpu k).l "next") := by
      have h' := hq
      unfold Qrel at h'
      rw [h131] at h'
      simpa using h'
    have hfn := (hJ.cpu k).fnd (Or.inr (Or.inr h131))
    have hk' : ∀ τ, popped ((step prog c k v).cpu k) τ ↔ τ = (c.cpu k).l "next" := by
      intro τ
      have hnz := hfn.1
      step_simp h131 prog_eq with [progL]
      simp only [upd_same, popped]
      constructor
      · rintro ⟨e, -, -⟩; exact e.symm
      · rintro rfl; exact ⟨rfl, hnz, by omega⟩
    have hnl : ¬ L.mem ((c.cpu k).l "next") := by
      intro hm
      obtain ⟨-, -, hon⟩ := hLQ _ hm
      obtain ⟨j, hj⟩ := hon ⟨_, hJ.found_mem hfn⟩
      have hjp : (c.cpu j).pc = 101 ∨ (105 ≤ (c.cpu j).pc ∧ (c.cpu j).pc ≤ 108) := hj.2
      have hjk : j ≠ k := by rintro rfl; omega
      have hla := (hJ.cpu j).last (by omega)
      rw [hj.1] at hla
      exact hJ.cr_ne hjk ((hJ.cpu j).cr_ei (by omega)) (hfn.cr (by omega))
        (hJ.qs.disj _ _ _ (mem_of_getLast? hla) (hJ.found_mem hfn))
    refine ⟨[], he', hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun _ _ => rfl) h26,
      hS.frame hst rfl hL, ?_, ?_⟩
    · intro τ
      show a.g "inq" τ ≠ 0 ↔ _
      rw [h2 τ, hqr τ, hL τ]
      constructor
      · rintro (hon | ⟨j, hj⟩ | hm)
        · by_cases e : τ = (c.cpu k).l "next"
          · exact Or.inr (Or.inl ⟨k, (hk' τ).2 e⟩)
          · exact Or.inl ⟨hon, e⟩
        · have hjk : j ≠ k := by rintro rfl; unfold popped at hj; omega
          exact Or.inr (Or.inl ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩)
        · exact Or.inr (Or.inr hm)
      · rintro (⟨hon, -⟩ | ⟨j, hj⟩ | hm)
        · exact Or.inl hon
        · by_cases hjk : j = k
          · rw [hjk] at hj
            rw [(hk' τ).1 hj]
            exact Or.inl ⟨_, hJ.found_mem hfn⟩
          · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact Or.inr (Or.inl ⟨j, hj⟩)
        · exact Or.inr (Or.inr hm)
    · intro τ hm
      have hm0 := (hL τ).1 hm
      obtain ⟨hw, hnp, hq0⟩ := hLQ τ hm0
      refine ⟨hw, fun j hj => ?_, fun hon => ?_⟩
      · by_cases hjk : j = k
        · rw [hjk] at hj
          exact hnl ((hk' τ).1 hj ▸ hm0)
        · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact hnp j hj
      · obtain ⟨j, hj⟩ := hq0 ((hqr τ).1 hon).1
        have hjp : (c.cpu j).pc = 101 ∨ (105 ≤ (c.cpu j).pc ∧ (c.cpu j).pc ≤ 108) := hj.2
        have hjk : j ≠ k := by rintro rfl; omega
        exact ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩
  · exact ansF_frame (vs := []) hO hS h2 hLQ hq hl (by omega) he' h26
      (popped_scan_k c k v (by omega)) hlbk hst rfl rfl

/-- After the pop, the test before the claim: a thread was popped and
the claim is next, or nothing was found and the abstract pick runs to
its end having chosen an idle thread. -/
theorem ansF_143 (he : E c a) (hO : O c a) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L)
    (hI : Scheduler.Loop.Inv a) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hp : (c.cpu k).pc = 155) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 47 := by rw [he.pc k, hp]; rfl
  have hs : inScan (c.cpu k).pc := by unfold inScan; omega
  have hins : prog[(c.cpu k).pc]? = some (.br (.ne (.var "next") (.sym "THREAD_NONE" 0)) 158) := by
    rw [hp, prog_eq]; rfl
  have hst : (step prog c k v).g "state" = c.g "state" :=
    step_word_frame hins (fun r hr => by simp [Instr.wref?] at hr)
  by_cases hc : (c.cpu k).l "next" = 0
  · have hrun := abs_none a k hpa (hI.inqIdle 1 (by decide))
    have hpc' : ((step prog c k v).cpu k).pc = 158 := by
      step_simp hp prog_eq with [progL]
      simp [hc]
    refine ansF_frame (vs := [0, 0, 0, 0, 0]) hO hS h2 hLQ hq hl (by omega) ?_ (by omega) ?_
      (linkedB_out_iff (by unfold lbP; omega) (by unfold lbP; omega)) hst (by rw [hrun])
      (by rw [hrun])
    · rw [hrun]
      step_simp hp prog_eq with [progL]
      simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine he.step_k k _ _ _ _ (fun w hw i => (he.word hw i).symm) rfl (he.id k) ?_
      intro x hx
      have e1 : x ≠ "pt" := by rintro rfl; exact absurd hx (by decide)
      have e2 : x ≠ "pq" := by rintro rfl; exact absurd hx (by decide)
      have e3 : x ≠ "mem" := by rintro rfl; exact absurd hx (by decide)
      simp only [upd_apply, e1, e2, e3, ↓reduceIte]
      rw [maskC_out (by simp [inScan]), he.loc k hx]
      by_cases e : x = "next"
      · subst e; rw [maskC_next hs]; exact hc.symm
      · exact maskC_l e
    · intro τ
      step_simp hp prog_eq with [progL]
      simp [popped, hp, hc]
      omega
  · refine ansF_frame (vs := []) hO hS h2 hLQ hq hl (by omega) ?_ ?_ ?_
      (linkedB_out_iff (by unfold lbP; omega) ?_) hst rfl rfl
    · show E (step prog c k v) a
      step_simp hp prog_eq with [progL]
      simp only [hc, bne_iff_ne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      refine he.stay_k k _ _ (fun _ _ _ => rfl) (by rw [hp]; rfl) rfl ?_
      intro x _
      simp [maskC, inScan, hp]
    · step_simp hp prog_eq with [progL]
      simp [hc]
    · intro τ
      step_simp hp prog_eq with [progL]
      simp [popped, hp, hc]
    · step_simp hp prog_eq with [progL]
      simp [hc, lbP]

/-! ## The claim -/

/-- The claim's compare-and-swap is the abstract pick, whole: it
chooses the popped thread and the queue its membership word names,
passes its test, wins its compare-and-swap and clears the word. The
real compare-and-swap wins because the thread is RUNNABLE: it is on
no wake list, so its state word is the abstract one; its membership
word is set, and every window in which a set word goes with another
state is an enqueue that has linked the thread and not yet stored
its state, which would have the thread on a FIFO; it is popped, so
on none. -/
theorem ansF_144 (he : E c a) (hO : O c a) (hJ : JQF c Q F) (hS : S c a L) (h2 : J2F c a Q L F)
    (hLQ : LQ c Q L) (hM : MV c Q L F) (hI : Scheduler.Loop.Inv a) (hB : Scheduler.Loop.Bound a)
    (hq : Qrel c k Q Q') (hl : Lrel c k L L') (hp : (c.cpu k).pc = 156) : AnsF c a k v Q' L' F := by
  have hpa : (a.cpu k).pc = 47 := by rw [he.pc k, hp]; rfl
  have hQ := hq.same (by omega)
  subst hQ
  have hL := hl.mem_same (by omega)
  have hnz : (c.cpu k).l "next" ≠ 0 := (hJ.cpu k).nz (by omega)
  have hpk : popped (c.cpu k) ((c.cpu k).l "next") := ⟨rfl, hnz, by omega⟩
  have hinq : a.g "inq" ((c.cpu k).l "next") ≠ 0 := (h2 _).2 (Or.inr (Or.inl ⟨k, hpk⟩))
  have hnl : ¬ L.mem ((c.cpu k).l "next") := fun hm => (hLQ _ hm).2.1 k hpk
  have hw : Scheduler.Loop.isWorker ((c.cpu k).l "next") := by
    unfold Scheduler.Loop.isWorker
    exact Nat.lt_of_not_le fun hle => hinq (hI.inqIdle _ hle)
  have hrun : a.g "state" ((c.cpu k).l "next") = RUNNABLE := by
    rcases hI.inqS _ hw hinq with h | ⟨j, (⟨ht, hpc⟩ | ⟨ht, hpc⟩) | ⟨hpp, hpc⟩⟩
    · exact h
    · exfalso
      have hjp := phi_eq_31 ((he.pc j).symm.trans hpc)
      have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
      have het : (c.cpu j).l "et" = (c.cpu k).l "next" := by
        rw [(hJ.cpu j).etA (by omega), ← he.locOut j hns (by decide)]; exact ht
      have hla := (hJ.cpu j).last (by omega)
      rw [het] at hla
      exact hJ.off k _ hpk _ (mem_of_getLast? hla)
    · exfalso
      have := phi_ne_53 (c.cpu j).pc
      rw [← he.pc j] at this
      rcases hpc with h | ⟨h, -⟩ <;> omega
    · exfalso
      have hjp := phi_eq_106 ((he.pc j).symm.trans hpc)
      have hns : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
      have het : (c.cpu j).l "et" = (c.cpu k).l "next" := by
        rw [(hJ.cpu j).etC (by omega), ← he.locOut j hns (by decide)]; exact hpp
      have hla := (hJ.cpu j).last (by omega)
      rw [het] at hla
      exact hJ.off k _ hpk _ (mem_of_getLast? hla)
  have hstc : c.g "state" ((c.cpu k).l "next") = 2 := by
    rw [← (hS _).2 hnl]; exact hrun
  have hτ : (c.cpu k).l "next" ≤ 12 := hB.st _ (by rw [hrun]; decide)
  have hm : a.g "inq" ((c.cpu k).l "next") ≤ 4 := hB.inq _
  obtain ⟨t', ht'⟩ : ∃ t', (c.cpu k).l "next" = t' + 1 := ⟨(c.cpu k).l "next" - 1, by omega⟩
  rw [ht'] at hinq hrun hstc hτ hm hpk hnl
  obtain ⟨m', hm'⟩ : ∃ m', a.g "inq" (t' + 1) = m' + 1 := ⟨a.g "inq" (t' + 1) - 1, by omega⟩
  have hrunA : stepsK Scheduler.Loop.prog k a [t', 0, m', 0, 0, 0, 0, 0, 0, 0, 0] = _ :=
    abs_claim a k t' m' hpa (by omega) (by omega) hm' hrun
  have hpc' : ((step prog c k v).cpu k).pc = 157 := by
    step_simp hp prog_eq with [progL]
    simp
  have hk' : ∀ τ, ¬ popped ((step prog c k v).cpu k) τ := by
    intro τ hh; unfold popped at hh; omega
  have hcs : ∀ τ, (step prog c k v).g "state" τ = if τ = t' + 1 then 1 else c.g "state" τ := by
    intro τ
    step_simp hp prog_eq with [progL]
    simp only [ht', hstc, ↓reduceIte]
    simp [Store.set_def]
  have hlb := same_step (R := linkedB) c k v
    (linkedB_out_iff (by unfold lbP; omega) (by rw [hpc']; unfold lbP; omega))
  refine ⟨[t', 0, m', 0, 0, 0, 0, 0, 0, 0, 0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrunA]
    step_simp hp prog_eq with [progL]
    simp only [ht', hstc, ↓reduceIte]
    refine he.step_k k _ _ _ _ ?_ rfl (he.id k) ?_
    · intro w hw i
      have e1 : w ≠ "inq" := by rintro rfl; exact absurd hw (by decide)
      have e2 : w ≠ "state" := by rintro rfl; exact absurd hw (by decide)
      simp [Store.set_def, e1, e2, he.word hw i]
    · intro x hx
      have h1 : x ≠ "pt" := by rintro rfl; exact absurd hx (by decide)
      have h3 : x ≠ "pq" := by rintro rfl; exact absurd hx (by decide)
      have h4 : x ≠ "mem" := by rintro rfl; exact absurd hx (by decide)
      have h5 : x ≠ "old" := by rintro rfl; exact absurd hx (by decide)
      rw [maskC_out (by simp [inScan])]
      by_cases e1 : x = "next"
      · subst e1; simp [upd_apply, ht']
      · simp only [upd_apply, e1, h1, h3, h4, h5, ↓reduceIte]
        exact he.locNe k hx e1
  · rw [hrunA]
    exact hO.frame (fun j hj => step_cpu_other _ _ _ _ _ hj) (fun j hj => by simp [upd_ne _ _ _ _ hj])
      (by rw [hpc']; omega)
  · rw [hrunA]
    exact hS.store (i := t' + 1) (x := 1) hcs (fun τ => by simp [Store.set_def]) hnl hL
  · rw [hrunA]
    intro τ
    show ((a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0) "inq" τ ≠ 0 ↔ _
    rw [hL τ]
    by_cases e : τ = t' + 1
    · rw [e]
      have e0 : ((a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0) "inq" (t' + 1) = 0 := by
        simp [Store.set_def]
      rw [e0]
      constructor
      · intro h; exact absurd rfl h
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩ | hm)
        · exact absurd hi (hJ.off k _ hpk i)
        · exfalso
          by_cases hjk : j = k
          · rw [hjk] at hj; exact hk' _ hj
          · rw [step_cpu_other _ _ _ _ _ hjk] at hj
            exact hjk (hJ.one j k _ hj hpk)
        · exact hm.elim (fun h => absurd h hnl) fun h => absurd hpk ((hM _ h).2.1 k)
    · have e' : ((a.g.set "state" (t' + 1) 1).set "inq" (t' + 1) 0) "inq" τ = a.g "inq" τ := by
        simp [Store.set_def, e]
      rw [e', h2 τ]
      constructor
      · rintro (hon | ⟨j, hj⟩ | hm)
        · exact Or.inl hon
        · have hjk : j ≠ k := by rintro rfl; exact e (hj.1.symm.trans ht')
          exact Or.inr (Or.inl ⟨j, by rw [step_cpu_other _ _ _ _ _ hjk]; exact hj⟩)
        · exact Or.inr (Or.inr hm)
      · rintro (hon | ⟨j, hj⟩ | hm)
        · exact Or.inl hon
        · by_cases hjk : j = k
          · rw [hjk] at hj; exact absurd hj (hk' _)
          · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact Or.inr (Or.inl ⟨j, hj⟩)
        · exact Or.inr (Or.inr hm)
  · intro τ hm
    obtain ⟨hw', hnp, hq0⟩ := hLQ τ ((hL τ).1 hm)
    refine ⟨hw', fun j hj => ?_, fun hon => ?_⟩
    · by_cases hjk : j = k
      · rw [hjk] at hj; exact hk' _ hj
      · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact hnp j hj
    · obtain ⟨j, hj⟩ := hq0 hon
      exact ⟨j, (hlb j τ).2 hj⟩

/-! ## The source's threads in mid-move -/

/-- An enqueue's thread is not one the source has in mid-move: from an
arrival or a yield its membership word is clear, and from the drain it
is on the drainer's chain. -/
theorem nomoveQ (he : E c a) (hJ : JQF c Q F) (hW : JW c L) (h2 : J2F c a Q L F) (hM : MV c Q L F)
    (hI : Scheduler.Loop.Inv a) (k : Fin n) (hw : siteWin (c.cpu k)) :
    ¬ F.moving ((c.cpu k).l "et") := by
  intro hmv
  have hns : ¬ inScan (c.cpu k).pc := by unfold siteWin at hw; unfold inScan; omega
  by_cases hA : (c.cpu k).pc ≤ 61
  · have hpa : (a.cpu k).pc = 30 := by
      rw [he.pc k]; exact phi_siteA (by unfold siteWin at hw; omega)
    obtain ⟨-, h0⟩ := hI.fresh_t k hpa
    have het : (c.cpu k).l "et" = (a.cpu k).l "t" := by
      rw [(hJ.cpu k).etA (by unfold siteWin at hw; omega)]
      exact (he.locOut k hns (by decide)).symm
    rw [het] at hmv
    exact (h2 _).2 (Or.inr (Or.inr (Or.inr hmv))) h0
  · by_cases hB : (c.cpu k).pc ≤ 110
    · have hr : 77 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 108 := by unfold siteWin at hw; omega
      have het : (c.cpu k).l "et" = (c.cpu k).l "wc" :=
        (hJ.cpu k).etB (by unfold siteWin at hw; omega)
      rw [het] at hmv
      exact (hM _ hmv).2.2 (Or.inr ⟨k, hW.wc_mem k hr⟩)
    · have hpa : (a.cpu k).pc = 105 := by
        rw [he.pc k]; exact phi_siteC (by unfold siteWin at hw; omega)
      obtain ⟨-, h0⟩ := hI.fresh_p k hpa
      have het : (c.cpu k).l "et" = (a.cpu k).l "p" := by
        rw [(hJ.cpu k).etC (by unfold siteWin at hw; omega)]
        exact (he.locOut k hns (by decide)).symm
      rw [het] at hmv
      exact (h2 _).2 (Or.inr (Or.inr (Or.inr hmv))) h0

/-- Nor is a thread being pushed: its membership word is clear. -/
theorem nomoveL (he : E c a) (h2 : J2F c a Q L F) (hI : Scheduler.Loop.Inv a) (k : Fin n)
    (hp : (c.cpu k).pc = 65) : ¬ F.moving ((c.cpu k).l "t") := by
  intro hmv
  have hns : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hpa : (a.cpu k).pc = 30 := by rw [he.pc k]; exact phi_siteA (by omega)
  obtain ⟨-, h0⟩ := hI.fresh_t k hpa
  have ht : (c.cpu k).l "t" = (a.cpu k).l "t" := (he.locOut k hns (by decide)).symm
  rw [ht] at hmv
  exact (h2 _).2 (Or.inr (Or.inr (Or.inr hmv))) h0

/-- A plain instruction none of whose successors is a pc with a
popped thread. -/
def chkP (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all fun q => !(decide (150 ≤ q) && decide (q ≤ 156))

/-- The pcs outside the scan, but the switch and the context's
preparation. -/
def Ppcs : List Nat :=
  (List.range 249).filter fun p => (decide (p < 138) || decide (156 < p)) && p != 192 && p != 28

set_option maxRecDepth 100000 in
theorem tblP : allAt chkP Ppcs = true := by decide +kernel

/-- A step gives its CPU a popped thread only at the pop, and the
thread it pops was on a FIFO. -/
theorem popped_step (hJ : JQF c Q F) (k : Fin n) (v : Nat) (τ : Nat)
    (h : popped ((step prog c k v).cpu k) τ) : popped (c.cpu k) τ ∨ onQ Q τ := by
  by_cases hlt : (c.cpu k).pc < 249
  · by_cases hsc : (138 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 148) ∨ (150 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 154)
    · exact Or.inl ((popped_scan_k c k v hsc τ).1 h)
    by_cases h149 : (c.cpu k).pc = 149
    · have hfn := (hJ.cpu k).fnd (Or.inr (Or.inr h149))
      have hk' : popped ((step prog c k v).cpu k) τ → τ = (c.cpu k).l "next" := by
        step_simp h149 prog_eq with [progL]
        simp only [upd_same, popped]
        rintro ⟨e, -, -⟩; exact e.symm
      rw [hk' h]
      exact Or.inr ⟨_, hJ.found_mem hfn⟩
    by_cases h155 : (c.cpu k).pc = 155
    · have hk' : popped ((step prog c k v).cpu k) τ → popped (c.cpu k) τ := by
        by_cases hc : (c.cpu k).l "next" = 0 <;>
          (step_simp h155 prog_eq with [progL]; simp [popped, h155, hc])
      exact Or.inl (hk' h)
    by_cases h156 : (c.cpu k).pc = 156
    · have hpc' : ((step prog c k v).cpu k).pc = 157 := by
        step_simp h156 prog_eq with [progL]
        simp
      unfold popped at h; omega
    by_cases h192 : (c.cpu k).pc = 192
    · have hjr : ¬ jreg ((step prog c k v).cpu k).pc := by
        step_simp h192 prog_eq with [progL]
        simp only [upd_same]
        by_cases e : (c.cpu k).l "next" = (c.cpu k).l "cur"
        · simp [e, jreg]
        · simp only [upd_ne _ _ _ _ e]
          exact hJ.ctx ((c.cpu k).l "next")
      exact absurd (by unfold jreg; unfold popped at h; omega) hjr
    by_cases h28 : (c.cpu k).pc = 28
    · have hpc' : ((step prog c k v).cpu k).pc = 29 := by
        step_simp h28 prog_eq with [progL]
        simp
      unfold popped at h; omega
    · have hmem : (c.cpu k).pc ∈ Ppcs := by
        simp only [Ppcs, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, bne_iff_ne, ne_eq]
        omega
      obtain ⟨ins, hins, hchk⟩ := allAt_mem tblP hmem
      simp only [chkP, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
      have := hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
      unfold popped at h; omega
  · have hnone : prog[(c.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have hs : step prog c k v = c := by simp only [step, hnone]
    rw [hs] at h; exact Or.inl h

/-- A step of the program keeps the source's threads in mid-move off
the FIFOs, unpopped and off the wake lists: what it links or pushes is
not one of them, and what it pops was on a FIFO. -/
theorem MV.step (hM : MV c Q L F) (hq : Qrel c k Q Q') (hl : Lrel c k L L')
    (hnq : siteWin (c.cpu k) → ¬ F.moving ((c.cpu k).l "et"))
    (hnl : (c.cpu k).pc = 65 → ¬ F.moving ((c.cpu k).l "t"))
    (hpop : ∀ τ, popped ((step prog c k v).cpu k) τ → popped (c.cpu k) τ ∨ onQ Q τ) :
    MV (step prog c k v) Q' L' F := by
  intro τ hmv
  obtain ⟨h1, h2, h3⟩ := hM τ hmv
  refine ⟨fun hon => ?_, fun j hj => ?_, fun hm => ?_⟩
  · unfold Qrel at hq
    split at hq
    · rename_i hpc
      rcases (hq τ).1 hon with h | h
      · exact h1 h
      · exact hnq (by unfold siteWin; omega) (h ▸ hmv)
    · split at hq
      · exact h1 ((hq τ).1 hon).1
      · subst hq; exact h1 hon
  · by_cases hjk : j = k
    · rw [hjk] at hj
      rcases hpop τ hj with h | h
      · exact h2 _ h
      · exact h1 h
    · rw [step_cpu_other _ _ _ _ _ hjk] at hj; exact h2 j hj
  · unfold Lrel at hl
    split at hl
    · rename_i hpc
      rcases (hl τ).1 hm with h | h
      · exact h3 h
      · exact hnl hpc (h ▸ hmv)
    · split at hl
      · exact h3 ((hl τ).1 hm).1
      · exact h3 ((hl τ).1 hm)

/-! ## The simulation -/

/-- Every real step is answered by abstract steps of the same CPU that
keep every part of the relation at the same source, with the witnesses
named: `Q'` and `L'` are the FIFOs and wake lists after the step, and
`Qrel` and `Lrel` say how they came from those before. -/
theorem rel_stepW (hn : n ≤ Scheduler.Loop.NCPU) (c a : Sys n) (k : Fin n) (v : Nat)
    (ha : Reach Scheduler.Loop.prog (init n) a) (he : E c a) (hO : O c a) (hJ : JQF c Q F)
    (hW : JW c L) (hS : S c a L) (h2 : J2F c a Q L F) (hLQ : LQ c Q L) (hM : MV c Q L F) :
    ∃ vs Q' L', JQF (step prog c k v) Q' F ∧ Qrel c k Q Q' ∧ JW (step prog c k v) L' ∧
      Lrel c k L L' ∧ E (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) ∧
      O (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) ∧
      S (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) L' ∧
      J2F (step prog c k v) (stepsK Scheduler.Loop.prog k a vs) Q' L' F ∧
      LQ (step prog c k v) Q' L' ∧ MV (step prog c k v) Q' L' F := by
  obtain ⟨hI, hB⟩ := Scheduler.Loop.bound_reach hn ha
  obtain ⟨Q', hJ', hq⟩ := JQF_step hJ (freshF_of he hJ hW h2 hLQ hI) k v
  obtain ⟨L', hW', hl⟩ := JW_step hW (freshWF_of he h2 hI hB) k v
  have hM' : MV (step prog c k v) Q' L' F :=
    hM.step hq hl (nomoveQ he hJ hW h2 hM hI k) (nomoveL he h2 hI k) (popped_step hJ k v)
  have key : AnsF c a k v Q' L' F := by
    by_cases hlt : (c.cpu k).pc < 249
    · rcases cover _ hlt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rcases Spcs_sub _ h with hs | hs | hs | hs | hs | hs
        · exact ansF_Sp he hO hS h2 hLQ hq hl hs h
        · exact ansF_linkB he hO hJ hW hS h2 hLQ hq hl (Or.inl hs)
        · exact ansF_midB he hO hS h2 hLQ hq hl (Or.inl hs)
        · exact ansF_linkB he hO hJ hW hS h2 hLQ hq hl (Or.inr hs)
        · exact ansF_midB he hO hS h2 hLQ hq hl (Or.inr hs)
        · exact ansF_stateB he hO hJ hW hS h2 hLQ hq hl hs
      · rcases Mpcs_sub _ h with hs | hs | hs | hs
        · exact ansF_Mp he hO hS h2 hLQ hq hl hs h
        · exact ansF_3 he hO hS h2 hLQ hI hq hl hs
        · exact ansF_25 he hO hS h2 hLQ hq hl hs
        · exact ansF_223 he hO hS h2 hLQ hI hq hl hs
      · exact ansF_Sc he hO hJ hS h2 hLQ hq hl h
      · exact ansF_26 he hO hS h2 hLQ hq hl h
      · exact ansF_28 he hO hS h2 hLQ hq hl h
      · exact ansF_180 he hO hJ hS h2 hLQ hI hq hl h
      · exact ansF_linkA he hO hJ hS h2 hLQ hI hq hl (Or.inl h)
      · exact ansF_linkA he hO hJ hS h2 hLQ hI hq hl (Or.inr h)
      · exact ansF_linkC he hO hJ hS h2 hLQ hI hq hl (Or.inl h)
      · exact ansF_linkC he hO hJ hS h2 hLQ hI hq hl (Or.inr h)
      · exact ansF_stateA he hO hJ hS h2 hLQ hI hq hl h
      · exact ansF_stateC he hO hJ hS h2 hLQ hI hq hl h
      · exact ansF_61 he hO hS h2 hLQ hI hq hl h
      · exact ansF_129 he hO hS h2 hLQ hq hl h
      · exact ansF_143 he hO hS h2 hLQ hI hq hl h
      · exact ansF_144 he hO hJ hS h2 hLQ hM hI hB hq hl h
    · have hnone : prog[(c.cpu k).pc]? = none := by
        apply List.getElem?_eq_none; rw [prog_length]; omega
      have hs : step prog c k v = c := by simp only [step, hnone]
      have hQ := hq.same (by omega)
      subst hQ
      have hL := hl.mem_same (by omega)
      unfold AnsF
      rw [hs]
      exact ⟨[], he, hO, hS.frame rfl rfl hL, h2.frame rfl (fun _ _ => Iff.rfl) hL,
        hLQ.frame (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) hL⟩
  obtain ⟨vs, he', hO', hS', h2', hLQ'⟩ := key
  exact ⟨vs, Q', L', hJ', hq, hW', hl, he', hO', hS', h2', hLQ', hM'⟩

/-- A step of the program at a fixed source is answered by abstract
steps of the same CPU that keep the relation. -/
theorem rel_stepF (hn : n ≤ Scheduler.Loop.NCPU) (c a : Sys n) (k : Fin n) (v : Nat)
    (ha : Reach Scheduler.Loop.prog (init n) a) (hr : RelF c a F) :
    ∃ a', Reach Scheduler.Loop.prog (init n) a' ∧ RelF (step prog c k v) a' F := by
  obtain ⟨he, hO, Q, L, hJ, hW, hS, h2, hLQ, hM⟩ := hr
  obtain ⟨vs, Q', L', hJ', -, hW', -, he', hO', hS', h2', hLQ', hM'⟩ :=
    rel_stepW hn c a k v ha he hO hJ hW hS h2 hLQ hM
  exact ⟨stepsK Scheduler.Loop.prog k a vs, ha.stepsK k vs, he', hO', Q', L', hJ', hW', hS', h2',
    hLQ', hM'⟩

/-- whole3_r.lean's `rel_step`, as the instance with no source. -/
theorem rel_step_none (hn : n ≤ Scheduler.Loop.NCPU) (c a : Sys n) (k : Fin n) (v : Nat)
    (ha : Reach Scheduler.Loop.prog (init n) a) (hr : Rel c a) :
    ∃ a', Reach Scheduler.Loop.prog (init n) a' ∧ Rel (step prog c k v) a' := by
  obtain ⟨a', ha', hr'⟩ := rel_stepF hn c a k v ha (RelF_none.2 hr)
  exact ⟨a', ha', RelF_none.1 hr'⟩

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3.rel_stepF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rel_stepF

/-- info: 'Scheduler.Whole3.rel_stepW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rel_stepW

end Scheduler.Whole3
