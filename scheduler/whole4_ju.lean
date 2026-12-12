-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jt
import scheduler.whole4_js
import scheduler.whole4_lm

/-!
# scheduler/whole4_ju.lean

ROOT LIVENESS WITH LENDERS BESIDE THE LOOP: THE GROUND (Linear
PEB-1179). What scheduler/root_live4.lean reads of the loop alone
across scheduler/whole4_r.lean's refinement, here of every state the
joined system reaches (scheduler/whole4_la.lean), read through the
relation to runqueue3's own program (scheduler/whole4_lj.lean,
`rel_jreach`):

    jqfacts    root_live4's `QFacts` of the loop's half of the
               state: what the pick's scan and the enqueues' link
               hold in their locals inside a section. The pick's
               from its seat's clauses in runqueue3's invariant
               (`CpuOK.s21` to `s32`, `tPop`); an enqueue's index
               from `iIns` and `pIns`.

One clause is NOT read off the relation: `QFacts.cr_ei` at an
enqueue's release (pcs 73, 133, 285), where the seat stands at
runqueue3's 186 and that program's invariant has no clause. The
index there is the local it was one instruction earlier
(`idx_rel_reach`: by induction over the joined system's steps; the
release's predecessor is the only instruction that leads there).

NOTHING HERE IS ONE OF scheduler/whole4_jt.lean's SIX STATEMENTS.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model Scheduler.Whole

variable {n m : Nat}

/-! ## The heads through the relation -/

theorem rel_qhead {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    (i : Nat) : S.g "qhead" i = x.p.g "qhead" i := by
  rw [h.store]
  exact viewG_read (fun e => by
    rcases e with e | e
    · revert e; decide
    · exact absurd e.1 (by decide)) _

/-- runqueue3's `found` at the pick's seat is the loop's. -/
theorem found_of_seat {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (h : R Wk x S)
    {lc O : Cpu} (cr : Corr renP PV lc O) (hf : RunQueue3.found S.g O) : found x.p.g lc := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hf
  have et : lc.l "next" = O.l "t" := cr "t" (by decide)
  have ep : lc.l "pp" = O.l "p" := cr "p" (by decide)
  have ei : lc.l "pi" = O.l "i" := cr "i" (by decide)
  have el : lc.l "lvl" = O.l "lvl" := cr "lvl" (by decide)
  have eq : lc.l "q" = O.l "q" := cr "q" (by decide)
  have hN : RunQueue3.NPRIO = 4 := rfl
  refine ⟨by rw [et]; exact h1, by rw [ep, h2, hN], by rw [el]; omega, by rw [ei, eq, el, h4, hN], ?_⟩
  rw [ei, et, ← rel_qhead h]; exact h5

/-! ## The enqueue's index at its release -/

/-- At an enqueue's release the index local names a list of the
enqueue's queue. -/
def IdxRel (c : Cpu) : Prop :=
  (c.pc = 73 ∨ c.pc = 133 ∨ c.pc = 285) → ∃ j, j < 4 ∧ c.l "ei" = c.l "eq" * 4 + j

/-- The same before the release, read off the enqueue's seat. -/
theorem idx_seat (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) (k : Fin n)
    (hp : (61 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 72) ∨
      (121 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 132) ∨
      (273 ≤ (x.p.cpu k).pc ∧ (x.p.cpu k).pc ≤ 284)) :
    ∃ j, j < 4 ∧ (x.p.cpu k).l "ei" = (x.p.cpu k).l "eq" * 4 + j := by
  obtain ⟨L, S, _, _, inv, hR⟩ := rel_jreach hn hr
  obtain ⟨Q, hQ⟩ := inv.q
  obtain ⟨b, hb⟩ := hR.loop k
  have hN : RunQueue3.NPRIO = 4 := rfl
  have key : ∀ O : Cpu, RunQueue3.CpuOK S.g Q O → Corr enqueueLocal EV (x.p.cpu k) O →
      174 ≤ O.pc → O.pc ≤ 185 →
      ∃ j, j < 4 ∧ (x.p.cpu k).l "ei" = (x.p.cpu k).l "eq" * 4 + j := fun O ok cr h1 h2 => by
    have ei : (x.p.cpu k).l "ei" = O.l "i" := cr "i" (by decide)
    have eq : (x.p.cpu k).l "eq" = O.l "q" := cr "q" (by decide)
    have hi := ok.iIns (Or.inl ⟨h1, h2⟩)
    have hpN := ok.pIns (Or.inr ⟨by omega, h2⟩)
    exact ⟨O.l "p", by omega, by rw [ei, eq, hi, hN]⟩
  rcases hp with hp | hp | hp
  · obtain ⟨opc, cr⟩ := hb.oArr ⟨by omega, by omega⟩
    exact key _ (hQ.cpus _) cr (by omega) (by omega)
  · obtain ⟨opc, cr⟩ := hb.oDrn ⟨by omega, by omega⟩
    exact key _ (hQ.cpus _) cr (by omega) (by omega)
  · obtain ⟨opc, cr⟩ := hb.oEnq ⟨by omega, by omega⟩
    exact key _ (hQ.cpus _) cr (by omega) (by omega)

private def relPred (p : Nat) : Bool := p == 72 || p == 132 || p == 284 || p == 28 || p == 231

private def relAvoid (p : Nat) (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun q => q != 73 && q != 133 && q != 285)

private theorem rel_tbl : allPcs prog 299 relPred relAvoid = true := by decide +kernel

/-- **The index at the release, of every reachable state.** -/
theorem idx_rel_reach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) (k : Fin n) :
    IdxRel (x.p.cpu k) := by
  induction hr with
  | init => intro h; simp [jinit, init] at h
  | @step x y hr hs ih =>
    cases hs with
    | prog j v =>
      by_cases hjk : k = j
      · subst hjk
        intro hp'
        have hp1 : ((step prog x.p k v).cpu k).pc = 73 ∨ ((step prog x.p k v).cpu k).pc = 133 ∨
            ((step prog x.p k v).cpu k).pc = 285 := hp'
        show ∃ j, j < 4 ∧ ((step prog x.p k v).cpu k).l "ei" =
          ((step prog x.p k v).cpu k).l "eq" * 4 + j
        have hlt := jpc_lt hn hr k
        by_cases hpr : relPred (x.p.cpu k).pc = true
        · simp only [relPred, Bool.or_eq_true, beq_iff_eq] at hpr
          rcases hpr with (((h72 | h132) | h284) | h28) | h231
          · obtain ⟨j, hj, e⟩ := idx_seat hn hr k (Or.inl ⟨by omega, by omega⟩)
            refine ⟨j, hj, ?_⟩
            step_simp h72 prog_eq with [progL]
            simpa [upd_apply] using e
          · obtain ⟨j, hj, e⟩ := idx_seat hn hr k (Or.inr (Or.inl ⟨by omega, by omega⟩))
            refine ⟨j, hj, ?_⟩
            step_simp h132 prog_eq with [progL]
            simpa [upd_apply] using e
          · obtain ⟨j, hj, e⟩ := idx_seat hn hr k (Or.inr (Or.inr ⟨by omega, by omega⟩))
            refine ⟨j, hj, ?_⟩
            step_simp h284 prog_eq with [progL]
            simpa [upd_apply] using e
          · exfalso
            have : ((step prog x.p k v).cpu k).pc = 29 := by
              step_simp h28 prog_eq with [progL]; simp [upd_apply]
            omega
          · exfalso
            have := (jlink hn hr).land k v h231
            omega
        · obtain ⟨i, hi, chk⟩ := allPcs_get rel_tbl hlt (by simpa using hpr)
          simp only [relAvoid, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at chk
          have := chk.2 _ (step_pc_succs (v := v) hi chk.1)
          omega
      · show IdxRel ((step prog x.p j v).cpu k)
        rw [step_cpu_other prog x.p j k v hjk]; exact ih
    | lender j v _ => exact ih
    | call j _ => exact ih

/-! ## `QFacts`, of the joined system -/

/-- **What the pick's and the enqueues' locals hold inside a section,
of every state the joined system reaches.** -/
theorem jqfacts (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) : QFacts x.p := by
  obtain ⟨L, S, _, _, inv, hR⟩ := rel_jreach hn hr
  obtain ⟨Q, hQ⟩ := inv.q
  have hN : RunQueue3.NPRIO = 4 := rfl
  -- the pick's seat
  have pk : ∀ k, 168 ≤ (x.p.cpu k).pc → (x.p.cpu k).pc ≤ 197 →
      ∃ O : Cpu, RunQueue3.CpuOK S.g Q O ∧ O.pc + 149 = (x.p.cpu k).pc ∧
        Corr renP PV (x.p.cpu k) O := fun k h1 h2 => by
    obtain ⟨b, hb⟩ := hR.loop k
    obtain ⟨opc, cr⟩ := hb.oPick ⟨h1, h2⟩
    exact ⟨_, hQ.cpus _, opc, cr⟩
  refine ⟨fun k hp => ?_, fun k hp => ?_, fun k hp => ?_, fun k hp => ?_, fun k hp => ?_,
    fun k hp => ?_, fun k hp => ?_, fun k hp => ?_⟩
  · -- cr_ei
    have hsec : inSec (x.p.cpu k).pc := by unfold inSec; omega
    have hlq : lq (x.p.cpu k) = (x.p.cpu k).l "eq" := by
      unfold lq; rw [ite_eq_right (by omega)]
    refine ⟨hsec, ?_⟩
    rw [hlq]
    by_cases hrel : (x.p.cpu k).pc = 73 ∨ (x.p.cpu k).pc = 133 ∨ (x.p.cpu k).pc = 285
    · exact idx_rel_reach hn hr k hrel
    · exact idx_seat hn hr k (by omega)
  · -- scan
    obtain ⟨O, ok, opc, cr⟩ := pk k (by omega) (by omega)
    have et : (x.p.cpu k).l "next" = O.l "t" := cr "t" (by decide)
    rcases hp with hp | hp | hp
    · rcases ok.s21 (Or.inl (by omega)) with hnf | hf
      · exact Or.inl (Or.inl (by rw [et]; exact hnf.1))
      · exact Or.inl (Or.inr (found_of_seat hR cr hf))
    · rcases ok.s21 (Or.inr (by omega)) with hnf | hf
      · exact Or.inl (Or.inl (by rw [et]; exact hnf.1))
      · exact Or.inl (Or.inr (found_of_seat hR cr hf))
    · rcases ok.s30 (by omega) with h0 | hf
      · exact Or.inl (Or.inl (by rw [et]; exact h0))
      · exact Or.inl (Or.inr (found_of_seat hR cr hf))
  · -- piEq
    obtain ⟨O, ok, opc, cr⟩ := pk k (by omega) (by omega)
    have ep : (x.p.cpu k).l "pp" = O.l "p" := cr "p" (by decide)
    have ei : (x.p.cpu k).l "pi" = O.l "i" := cr "i" (by decide)
    have eq : (x.p.cpu k).l "q" = O.l "q" := cr "q" (by decide)
    rw [ei, eq, ep]
    rcases hp with hp | hp | hp | hp
    · have := (ok.s23 (by omega)).2.2; rw [this, hN]
    · have := (ok.s24 (Or.inl (by omega))).2.1; rw [this, hN]
    · have := (ok.s24 (Or.inr (by omega))).2.1; rw [this, hN]
    · obtain ⟨-, h2, -, h4, -⟩ := ok.s26 (by omega)
      rw [h4, h2, hN]
  · -- hdEq
    obtain ⟨O, ok, opc, cr⟩ := pk k (by omega) (by omega)
    have ei : (x.p.cpu k).l "pi" = O.l "i" := cr "i" (by decide)
    have et : (x.p.cpu k).l "next" = O.l "t" := cr "t" (by decide)
    rw [ei, et, ← rel_qhead hR]
    rcases hp with hp | hp | hp
    · exact (ok.s24 (Or.inl (by omega))).2.2.1
    · exact (ok.s24 (Or.inr (by omega))).2.2.1
    · exact (ok.s26 (by omega)).2.2.2.2.1
  · -- nz
    obtain ⟨O, ok, opc, cr⟩ := pk k (by omega) (by omega)
    have et : (x.p.cpu k).l "next" = O.l "t" := cr "t" (by decide)
    rw [et]
    rcases hp with hp | hp | hp | hp | hp
    · exact ok.s25 (by omega)
    · exact (ok.s26 (by omega)).1
    · exact (ok.s27 (by omega)).1
    · by_cases h38 : O.pc = 38
      · exact (ok.s31 h38).1
      · by_cases h39 : O.pc = 39
        · exact (ok.s32 h39).1.1
        · exact ok.tPop (Or.inl ⟨by omega, by omega⟩)
    · exact ok.tPop (Or.inr (by omega))
  · -- z
    obtain ⟨O, ok, opc, cr⟩ := pk k (by omega) (by omega)
    have et : (x.p.cpu k).l "next" = O.l "t" := cr "t" (by decide)
    rw [et]
    exact (ok.s28 (by omega)).1
  · -- lv
    obtain ⟨O, ok, opc, cr⟩ := pk k (by omega) (by omega)
    have ep : (x.p.cpu k).l "pp" = O.l "p" := cr "p" (by decide)
    have el : (x.p.cpu k).l "lvl" = O.l "lvl" := cr "lvl" (by decide)
    rw [el, ep]; exact (ok.s26 (by omega)).2.1
  · -- fnd
    obtain ⟨O, ok, opc, cr⟩ := pk k (by omega) (by omega)
    rcases hp with hp | hp | hp
    · exact found_of_seat hR cr (ok.s27 (by omega))
    · exact found_of_seat hR cr (ok.s31 (by omega))
    · exact found_of_seat hR cr (ok.s32 (by omega)).1

/-! ## The scan: what it has read as empty stays empty -/

section scan
variable {x : Joint n m}

/-- Two CPUs inside lock sections are at different lists: the lock's
invariant of the joined system. -/
theorem jcr_ne (hr : JReach x) {c k : Fin n} (hck : c ≠ k) {i i' : Nat}
    (hc : crIdx (x.p.cpu c) i) (hk : crIdx (x.p.cpu k) i') : i ≠ i' := by
  obtain ⟨hci, j, hj, rfl⟩ := hc
  obtain ⟨hki, j', hj', rfl⟩ := hk
  intro e
  have safe := tsafe_cpus (jsafe_reach hr)
  have t1 : inTenure (x.p.cpu c).pc := by unfold inSec at hci; unfold inTenure; omega
  have t2 : inTenure (x.p.cpu k).pc := by unfold inSec at hki; unfold inTenure; omega
  have s1 := section_served_of safe c hci
  have s2 := section_served_of safe k hki
  have hq : lq (x.p.cpu c) = lq (x.p.cpu k) := by omega
  exact hck (holders_distinct_of safe (holds_tenure.2 ⟨t1, rfl, rfl⟩)
    (holds_tenure.2 ⟨t2, hq.symm, by rw [s2, ← hq, ← s1]⟩))

/-- Another CPU's step writes none of the heads a scan has read. -/
theorem jscan_other (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (c k : Fin n) (hck : c ≠ k)
    (v : Nat) (h : ScanOK x.p.g (x.p.cpu c)) : ScanOK (step prog x.p k v).g (x.p.cpu c) := by
  refine ⟨fun j hj4 hjl => ?_, h.p0⟩
  have hpc : 177 ≤ (x.p.cpu c).pc ∧ (x.p.cpu c).pc ≤ 194 := by
    apply Classical.byContradiction
    intro hno
    rw [low_out hno] at hjl
    omega
  have hcr : crIdx (x.p.cpu c) ((x.p.cpu c).l "q" * 4 + j) := by
    refine ⟨by unfold inSec; omega, j, hj4, ?_⟩
    have e : lq (x.p.cpu c) = (x.p.cpu c).l "q" := by unfold lq; split <;> first | rfl | omega
    rw [e]
  rw [qhead_frame (jqfacts hn hr) k v _ (fun i' hk => jcr_ne hr hck hcr hk)]
  exact h.emp j hj4 hjl

/-- Off its two stores of a head no instruction on the lender's path
writes one. -/
theorem lqheadChecked :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p || p == 118 || p == 130)
      (fun _ i => i.keepsW "qhead") = true := by
  decide +kernel

/-- **A lender writes a head only inside its section, at a list of
its own queue.** -/
theorem lstep_qhead (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (j : Fin m) (v : Nat) (i : Nat)
    (hi : ¬ (lph (x.ag j).pc = 46 ∧ ∃ a, a < 4 ∧ i = (x.ag j).l "q" * 4 + a)) :
    (lstep x j v).p.g "qhead" i = x.p.g "qhead" i := by
  have hp := lpath_pc (lpath_reach hr j)
  have hN : RunQueue3.NPRIO = 4 := rfl
  obtain ⟨L, S, _, _, inv, hR⟩ := rel_jreach hn hr
  obtain ⟨Q, hQ⟩ := inv.q
  obtain ⟨spc, _, si, _, sq⟩ := lseat_eq hR j
  have ok := hQ.cpus (seatL j)
  by_cases h118 : (x.ag j).pc = 118
  · have hne : (x.ag j).l "i" ≠ i := fun e => hi ⟨by rw [h118]; decide, by
      obtain ⟨h1, h2⟩ := ok.iRm ⟨by omega, by omega⟩
      exact ⟨(S.cpu (seatL j)).l "lv", by omega, by rw [← e, ← si, h1, sq, hN]⟩⟩
    show (step RunQueue3.prog x.sa j v).g "qhead" i = x.p.g "qhead" i
    have hpc : (x.sa.cpu j).pc = 118 := h118
    step_simp hpc RunQueue3.prog_eq
    simp [Store.set, Joint.sa, hne, Ne.symm hne]
  · by_cases h130 : (x.ag j).pc = 130
    · have hne : (x.ag j).l "i" ≠ i := fun e => hi ⟨by rw [h130]; decide, by
        have h1 := ok.iIns (Or.inr ⟨by omega, by omega⟩)
        have h2 := ok.pRq (Or.inr ⟨by omega, by omega⟩)
        exact ⟨(S.cpu (seatL j)).l "p", by omega, by rw [← e, ← si, h1, sq, hN]⟩⟩
      show (step RunQueue3.prog x.sa j v).g "qhead" i = x.p.g "qhead" i
      have hpc : (x.sa.cpu j).pc = 130 := h130
      step_simp hpc RunQueue3.prog_eq
      simp [Store.set, Joint.sa, hne, Ne.symm hne]
    · obtain ⟨ins, hins, chk⟩ := allPcs_get lqheadChecked hp.2 (by simp [hp.1, h118, h130])
      exact step_keepsW (prog := RunQueue3.prog) (s := x.sa) (k := j) (v := v)
        (fun ins' h => by
          have h' : RunQueue3.prog[(x.ag j).pc]? = some ins' := h
          rw [hins] at h'; cases h'; exact chk) i

/-- A lender's step writes none of the heads a scan has read: the
scan holds its queue's lock, and a lender inside a section of that
queue would hold the same ticket. -/
theorem jscan_lender (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (c : Fin n) (j : Fin m)
    (v : Nat) (h : ScanOK x.p.g (x.p.cpu c)) : ScanOK (lstep x j v).p.g (x.p.cpu c) := by
  refine ⟨fun a ha4 hal => ?_, h.p0⟩
  have hpc : 177 ≤ (x.p.cpu c).pc ∧ (x.p.cpu c).pc ≤ 194 := by
    apply Classical.byContradiction
    intro hno
    rw [low_out hno] at hal
    omega
  have js := jsafe_reach hr
  rw [lstep_qhead hn hr j v _ (fun hcon => by
    obtain ⟨h46, b, hb, e⟩ := hcon
    have hq : (x.p.cpu c).l "q" = (x.ag j).l "q" := by omega
    have hsec : inSec (x.p.cpu c).pc := by unfold inSec; omega
    have hten : inTenure (x.p.cpu c).pc := by unfold inTenure; omega
    have elq : lq (x.p.cpu c) = (x.p.cpu c).l "q" := by
      unfold lq; split <;> first | rfl | omega
    have s1 := section_served_of (tsafe_cpus js) c hsec
    have hk : HoldsTicket (x.p.cpu c) ((x.ag j).l "q") (x.p.g "lk_owner" ((x.ag j).l "q")) :=
      holds_tenure.2 ⟨hten, by rw [elq, hq], by rw [s1, elq, hq]⟩
    have hl : lholds (x.ag j) ((x.ag j).l "q") (x.p.g "lk_owner" ((x.ag j).l "q")) :=
      ⟨by rw [h46]; decide, rfl, (lender_lock js j).2 h46⟩
    exact cpu_lender_distinct js c j hk hl)]
  exact h.emp a ha4 hal

/-- **What the scan has read as empty is empty**, in every state the
joined system reaches, for as long as it holds the queue's lock. -/
theorem jscan_reach (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (c : Fin n) :
    ScanOK x.p.g (x.p.cpu c) := by
  induction hr with
  | init => exact ScanOK.out (by simp [jinit, init])
  | @step x y hr hs ih =>
    cases hs with
    | prog k v =>
      show ScanOK (step prog x.p k v).g ((step prog x.p k v).cpu c)
      by_cases hkc : c = k
      · subst hkc
        exact scan_own (jlink hn hr) (jqfacts hn hr) c v (jpc_lt hn hr c) ih
      · rw [step_cpu_other prog x.p k c v hkc]
        exact jscan_other hn hr c k hkc v ih
    | lender j v _ => exact jscan_lender hn hr c j v ih
    | call j _ => exact ih

/-- **The level a pick finds a thread at is within its pass's limit**,
in every state the joined system reaches: root_live4's `LvOK`, a
fact of the CPU's own locals, which no lender writes. -/
theorem jlv_reach (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (c : Fin n) :
    LvOK (x.p.cpu c) := by
  induction hr with
  | init => exact LvOK.out (by simp [jinit, init])
  | @step x y hr hs ih =>
    cases hs with
    | prog k v =>
      show LvOK ((step prog x.p k v).cpu c)
      by_cases hkc : c = k
      · subst hkc
        exact lv_own (jlink hn hr) (jqfacts hn hr) c v (jpc_lt hn hr c) ih
      · rw [step_cpu_other prog x.p k c v hkc]
        exact ih
    | lender j v _ => exact ih
    | call j _ => exact ih

end scan

/-! ## The CPU's own locals -/

section locals
variable {x : Joint n m}

theorem jid_reach (hr : JReach x) (k : Fin n) : (x.p.cpu k).id = k.val := by
  induction hr with
  | init => rfl
  | @step x y hr hs ih =>
    cases hs with
    | prog j v => show ((step prog x.p j v).cpu k).id = k.val; rw [step_id]; exact ih
    | lender j v _ => exact ih
    | call j _ => exact ih

theorem jme_reach (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (k : Fin n) :
    MeOK (x.p.cpu k) := by
  induction hr with
  | init => intro h; simp [jinit, init] at h
  | @step x y hr hs ih =>
    cases hs with
    | prog j v =>
      show MeOK ((step prog x.p j v).cpu k)
      by_cases hjk : k = j
      · subst hjk
        exact me_step (jlink hn hr) k v (jpc_lt hn hr k) ih
      · rw [step_cpu_other prog x.p j k v hjk]; exact ih
    | lender j v _ => exact ih
    | call j _ => exact ih

/-- The pick loop's locals, on the schedules `jsched TS` allows. -/
theorem jpick_reach (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {c0 c : Clock n}
    (h : Actors.PReach jact (jsched TS) c0 (jinit n m) c x) (k : Fin n) : PickOK (x.p.cpu k) := by
  induction h with
  | refl => exact PickOK.out (by simp [jinit, init])
  | @next c c' y a v hr hok _ ih =>
    have hR : JReach y := jreach_of_actors .init hr.reach
    cases a with
    | inl j =>
      show PickOK ((step prog y.p j v).cpu k)
      by_cases hjk : k = j
      · subst hjk
        exact pick_step (jlink hn hR) k v (jpc_lt hn hR k) (jme_reach hn hR k) (hok.2 k rfl) ih
      · rw [step_cpu_other prog y.p j k v hjk]; exact ih
    | inr j =>
      show PickOK ((if (y.ag j).pc = LRET then lcall y j else lstep y j v).p.cpu k)
      split <;> exact ih

end locals

/-! ## L5 and L6 -/

/-- **L6, THE PICK TAKES THE BEST LIST'S HEAD, WITH LENDERS BESIDE
THE LOOP** (scheduler/whole4_jt.lean's `JointPickBest`). -/
theorem joint_pick_best : JointPickBest n m := by
  intro hn d x hr hp
  have hf := (jqfacts hn hr).fnd d (Or.inr (Or.inr hp))
  have hs := (jscan_reach hn hr d).emp
  simp [low, hp] at hs
  exact ⟨hf.1, hf.2.2.1, by rw [← hf.2.2.2.1]; exact hf.2.2.2.2,
    fun j hj => hs j (by have := hf.2.2.1; omega) hj⟩

/-- **L7, THE PICK TAKES WITHIN ITS PASS'S LIMIT, WITH LENDERS BESIDE
THE LOOP** (`JointPickWithin`). -/
theorem joint_pick_within : JointPickWithin n m := by
  intro hn d x hr hp
  exact (jlv_reach hn hr d).lv (Or.inl (Or.inr (Or.inr (Or.inr hp))))

/-- **L8, A PICK THAT TAKES NOTHING FOUND EVERY LEVEL WITHIN THE LIMIT
EMPTY, WITH LENDERS BESIDE THE LOOP** (`JointPickNone`). -/
theorem joint_pick_none : JointPickNone n m := by
  intro hn d x hr hp h0 j hj hjl
  have hlow : low (x.p.cpu d) = min 4 ((x.p.cpu d).l "lw" + 1) := by simp [low, hp, h0]
  exact (jscan_reach hn hr d).emp j hj (by rw [hlow]; exact Nat.lt_min.2 ⟨hj, by omega⟩)

/-- **L5, A THREAD JUST CLAIMED IS RUNNING, WITH LENDERS BESIDE THE
LOOP** (`JointClaimedRunning`): the pick's seat is past runqueue3's
claim, where that program's invariant has the thread RUNNING, and
the state word of a thread that is not idle is the loop's. -/
theorem joint_claimed_running : JointClaimedRunning n m := by
  intro hn d x hr hc
  obtain ⟨hp, hnz⟩ := hc
  obtain ⟨L, S, _, _, inv, hR⟩ := rel_jreach hn hr
  obtain ⟨b, hb⟩ := hR.loop d
  obtain ⟨opc, cr⟩ := hb.oPick ⟨by omega, by omega⟩
  have et : (x.p.cpu d).l "next" = (S.cpu (if b then seatB d else seatA d)).l "t" :=
    cr "t" (by decide)
  have hrun := (inv.roles (if b then seatB d else seatA d)).2.2.1 ((x.p.cpu d).l "next")
    ⟨et.symm, hnz, Or.inl ⟨by omega, by omega⟩⟩
  by_cases hi : Idle ((x.p.cpu d).l "next")
  · rw [rel_state_idle hR hi] at hrun
    exact absurd hrun (by decide)
  · rw [rel_state hR hi] at hrun
    exact hrun

/-- info: 'Scheduler.Whole4.joint_pick_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_pick_best

/-- info: 'Scheduler.Whole4.joint_claimed_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_claimed_running

/-- info: 'Scheduler.Whole4.joint_pick_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_pick_within

/-- info: 'Scheduler.Whole4.joint_pick_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_pick_none

end Scheduler.Whole4
