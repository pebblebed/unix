-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jx
import scheduler.whole4_jv

/-!
# scheduler/whole4_jz.lean

THE RESCHEDULE INTERRUPT WITH LENDERS BESIDE THE LOOP: THE PROOFS
(Linear PEB-1179) of scheduler/whole4_jx.lean's five statements:
`joint_listed_sent`, `joint_wake_enter_bounded`,
`joint_wake_work_bounded`, `joint_listed_enter_bounded`,
`joint_wake_enter_fair`. At most NCPU = 4 CPUs, NWORK = 8, NPRIO =
4, any number of lenders, SC.

How. scheduler/loop_ipi4.lean's account of the clock (`KI`: a
listed CPU's clock is running, or the CPU is in its drain) and its
ranking, with two changes.

* loop_ipi4's three step lemmas for `KI` ask for a reachable state
  of the loop ALONE, and use of it three facts: a CPU's id is its
  index, a pusher's destination is below 4, a switch lands at 217
  (`KFacts`). They are restated here over those three facts
  (`ki_other_of`, `ki_out_of`, `ki_own_of`: loop_ipi4's proofs, the
  hypothesis changed and nothing else), and the joined system has
  the three (`jkfacts`: scheduler/whole4_ju.lean's `jid_reach`, the
  wake words' witness of scheduler/whole4_lj.lean's `rel_jreach`,
  scheduler/whole4_jf.lean's `jlink`).
* A lender's step: it writes no `whead` (`lwheadChecked`, decided
  of its path), moves no CPU's pc or locals, and by the discipline
  stops no clock; so it keeps `KI`.

The ranking is scheduler/whole4_js.lean's `JEMeas`, which is stated
of any clock, against the clock a push started.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## loop_ipi4's step lemmas, over three facts -/

/-- What loop_ipi4's step lemmas use of a reachable state. -/
structure KFacts (s : Sys n) : Prop where
  ids : ∀ k : Fin n, (s.cpu k).id = k.val
  dlt : ∀ k : Fin n, (s.cpu k).pc = 78 → (s.cpu k).l "d" < 4
  land : ∀ (k : Fin n) (v : Nat), (s.cpu k).pc = 216 → ((step prog s k v).cpu k).pc = 217

section port
variable {s : Sys n}

/-- A step of another CPU. -/
theorem ki_other_of (hn : n ≤ Scheduler.Loop.NCPU) {IPI : Nat} {m m' : Sent n}
    (hF : KFacts s) (k : Fin n) (v : Nat)
    (hnx : (resched IPI : Pace n (Sent n)).next m s k v m') (c : Fin n) (hck : c ≠ k)
    (h : KI m s c) : KI m' (step prog s k v) c := by
  have hid := hF.ids k
  have hcl := c.isLt
  have hkl := k.isLt
  have hN : Scheduler.Loop.NCPU = 4 := rfl
  have hv : c.val ≠ k.val := fun e => hck (Fin.ext e)
  have hne : ¬ (c = k ∧ (s.cpu k).pc = 83) := fun hh => hck hh.1
  have hc : (step prog s k v).cpu c = s.cpu c := step_cpu_other prog s k c v hck
  have hdl : (s.cpu k).pc = 78 → (s.cpu k).l "d" < 4 := fun hp => hF.dlt k hp
  have h1 : (step prog s k v).g "whead" c.val = s.g "whead" c.val ∨ m' c ≠ none := by
    rcases whead_step (s := s) k v c.val hid with e | hp | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    · exact Or.inl e
    · exact Or.inr ((hnx c hne).2.1 hp)
    · omega
    · exact absurd e hv
    · omega
  have h2 : (step prog s k v).g "whead" (c.val + 8) = s.g "whead" (c.val + 8) := by
    rcases whead_step (s := s) k v (c.val + 8) hid with e | hp | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    · exact e
    · have := hdl hp.1; have := hp.2; omega
    · omega
    · omega
    · omega
  refine ⟨fun hcov hl => ?_, fun hp hw hl => ?_, fun hp => ?_⟩
  · rw [hc] at hcov
    rcases h1 with e | e
    · rw [e, h2] at hl; exact sent_keep hnx c hne (h.out hcov hl)
    · exact e
  · rw [hc] at hp hw
    rcases h1 with e | e
    · rw [e] at hl; exact sent_keep hnx c hne (h.took hp hw hl)
    · exact e
  · rw [hc] at hp ⊢
    rw [h2]; exact h.left hp

/-- A step of the CPU itself that starts and ends outside its drain
(but for ending at the pass's entry). -/
theorem ki_out_of {IPI : Nat} {m m' : Sent n}
    (hF : KFacts s) (c : Fin n) (v : Nat)
    (hnx : (resched IPI : Pace n (Sent n)).next m s c v m')
    (hp : (s.cpu c).pc < 83 ∨ 140 < (s.cpu c).pc)
    (hp' : ¬ covered ((step prog s c v).cpu c)) (h : KI m s c) : KI m' (step prog s c v) c := by
  have hid := hF.ids c
  have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
  have hcov : ¬ covered (s.cpu c) := fun hh => by unfold covered at hh; omega
  have hdl : (s.cpu c).pc = 78 → (s.cpu c).l "d" < 4 := fun hq => hF.dlt c hq
  have hcl := c.isLt
  have h1 : (step prog s c v).g "whead" c.val = s.g "whead" c.val ∨ m' c ≠ none := by
    rcases whead_step (s := s) c v c.val hid with e | hq | ⟨hq, -, -⟩ | ⟨hq, -, -⟩ | ⟨hq, -, -⟩
    · exact Or.inl e
    · exact Or.inr ((hnx c hne).2.1 hq)
    · omega
    · omega
    · omega
  have h2 : (step prog s c v).g "whead" (c.val + 8) = s.g "whead" (c.val + 8) := by
    rcases whead_step (s := s) c v (c.val + 8) hid with e | hq | ⟨hq, -, -⟩ | ⟨hq, -, -⟩ | ⟨hq, -, -⟩
    · exact e
    · have := hdl hq.1; have := hq.2
      have hN : Scheduler.Loop.NCPU = 4 := rfl
      omega
    · omega
    · omega
    · omega
  refine ⟨fun _ hl => ?_, fun hq => ?_, fun hq => ?_⟩
  · rcases h1 with e | e
    · rw [e, h2] at hl; exact sent_keep hnx c hne (h.out hcov hl)
    · exact e
  · exact absurd ⟨by omega, hq.2⟩ hp'
  · exact absurd ⟨by omega, by omega⟩ hp'

/-- A step of the CPU itself. -/
theorem ki_own_of {IPI : Nat} {m m' : Sent n}
    (hF : KFacts s) (c : Fin n) (v : Nat)
    (hnx : (resched IPI : Pace n (Sent n)).next m s c v m') (hlt : (s.cpu c).pc < 284)
    (h : KI m s c) : KI m' (step prog s c v) c := by
  have hid := hF.ids c
  rcases coverDr _ hlt with hm | hp | hp | hp | hp | hp | hp | hp | hp
  · -- by the table
    obtain ⟨ins, hins, hchk⟩ := allAt_mem tblDr hm
    simp only [chkDr, Bool.and_eq_true] at hchk
    obtain ⟨hpl, hrest⟩ := hchk
    have hpc := step_pc_succs (v := v) hins hpl
    by_cases hin : 86 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 137
    · have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
        rw [e] at hpl; simp [Instr.plain] at hpl
      have hcnd : decide (86 ≤ (s.cpu c).pc) = true ∧ decide ((s.cpu c).pc ≤ 137) = true := by
        simp only [decide_eq_true_eq]; exact hin
      simp only [hcnd, and_self, ↓reduceIte] at hrest
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
        ne_eq] at hrest
      have hq := hrest.1 _ hpc
      have hwr := step_keeps_local prog s c v hins hsw hrest.2
      have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
      have h1 : (step prog s c v).g "whead" c.val = s.g "whead" c.val := by
        rcases whead_step (s := s) c v c.val hid with e | hq' | ⟨hq', -, -⟩ | ⟨hq', -, -⟩ | ⟨hq', -, -⟩
        · exact e
        · have := hq'.1; omega
        · omega
        · omega
        · omega
      refine ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ hw hl => ?_, fun hq' => by omega⟩
      rw [hwr] at hw
      rw [h1] at hl
      exact sent_keep hnx c hne (h.took ⟨hin.1, by omega⟩ hw hl)
    · have hout := drPcs_out _ hm hin
      have hcnd : ¬ (decide (86 ≤ (s.cpu c).pc) = true ∧
          decide ((s.cpu c).pc ≤ 137) = true) := by
        simp only [decide_eq_true_eq]; exact hin
      simp only [hcnd, ↓reduceIte] at hrest
      simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hrest
      have hq := hrest _ hpc
      exact ki_out_of hF c v hnx hout (fun hcov => by unfold covered at hcov; omega) h
  · -- 28: the context's preparation
    have : ((step prog s c v).cpu c).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ki_out_of hF c v hnx (by omega) (fun hcov => by unfold covered at hcov; omega) h
  · -- 216: the switch
    have := hF.land c v hp
    exact ki_out_of hF c v hnx (by omega) (fun hcov => by unfold covered at hcov; omega) h
  · -- 83: the pass's entry; the clock may stop
    have hpc : ((step prog s c v).cpu c).pc = 84 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun hq => by omega, fun hq => by omega⟩
  · -- 84: a remainder found, or not
    have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
    by_cases hw : (s.cpu c).l "wr" = 0
    · have hpc : ((step prog s c v).cpu c).pc = 85 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hw]
      exact ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun hq => by omega, fun hq => by omega⟩
    · have hpc : ((step prog s c v).cpu c).pc = 87 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hw]
      have hwr : ((step prog s c v).cpu c).l "wr" = (s.cpu c).l "wr" := by
        step_simp hp prog_eq with [progL]; simp [upd_apply]
      exact ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ hw' => absurd (hwr ▸ hw') hw,
        fun hq => by omega⟩
  · -- 85: the list taken
    have hpc : ((step prog s c v).cpu c).pc = 86 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have h0 : (step prog s c v).g "whead" c.val = 0 := by
      step_simp hp prog_eq with [progL]; simp [Store.set_def, hid]
    exact ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ _ hl => absurd h0 hl,
      fun hq => by omega⟩
  · -- 138: the remainder left
    have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
    have hpc : ((step prog s c v).cpu c).pc = 139 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hwr : ((step prog s c v).cpu c).l "wr" = (s.cpu c).l "wr" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hwc : ((step prog s c v).cpu c).l "wc" = (s.cpu c).l "wc" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have h1 : (step prog s c v).g "whead" c.val = s.g "whead" c.val := by
      step_simp hp prog_eq with [progL]; simp [Store.set_def, hid]
    have h2 : (step prog s c v).g "whead" (c.val + 8) = (s.cpu c).l "wc" := by
      step_simp hp prog_eq with [progL]; simp [Store.set_def, hid]
    refine ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ hw hl => ?_, fun _ => ?_⟩
    · rw [hwr] at hw; rw [h1] at hl
      exact sent_keep hnx c hne (h.took ⟨by omega, by omega⟩ hw hl)
    · rw [h2, hwc]
  · -- 139: the test for another pass
    have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
    have hg : (step prog s c v).g = s.g := by
      step_simp hp prog_eq with [progL]
    have hwr : ((step prog s c v).cpu c).l "wr" = (s.cpu c).l "wr" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hwc : ((step prog s c v).cpu c).l "wc" = (s.cpu c).l "wc" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hl0 := h.left (Or.inl hp)
    by_cases hz : (s.cpu c).l "wc" = 0 ∧ (s.cpu c).l "wr" = 0
    · have hpc : ((step prog s c v).cpu c).pc = 142 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hz.1, hz.2]
      refine ⟨fun _ hl => ?_, fun hq => by omega, fun hq => by omega⟩
      rw [hg] at hl
      rcases hl with hl | hl
      · exact sent_keep hnx c hne (h.took ⟨by omega, by omega⟩ hz.2 hl)
      · rw [hl0] at hl; exact absurd hz.1 hl
    · have hpc : ((step prog s c v).cpu c).pc = 140 := by
        step_simp hp prog_eq with [progL]
        by_cases a : (s.cpu c).l "wc" = 0 <;> by_cases b : (s.cpu c).l "wr" = 0 <;>
          simp_all [upd_apply]
      refine ⟨fun hcov => absurd ⟨by omega, by omega⟩ hcov, fun _ hw hl => ?_, fun _ => ?_⟩
      · rw [hwr] at hw; rw [hg] at hl
        exact sent_keep hnx c hne (h.took ⟨by omega, by omega⟩ hw hl)
      · rw [hg, hwc]; exact hl0
  · -- 140: the call for another pass starts the clock
    have hne : ¬ (c = c ∧ (s.cpu c).pc = 83) := fun hh => by omega
    have hpc : ((step prog s c v).cpu c).pc = 141 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ⟨fun _ _ => (hnx c hne).2.2 rfl hp, fun hq => by omega, fun hq => by omega⟩

end port

/-! ## The joined system -/

section joint
variable {x : Joint n m}

theorem jkfacts (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) : KFacts x.p := by
  obtain ⟨L, S, jw, _, _, _⟩ := rel_jreach hn hr
  exact ⟨jid_reach hr, fun k hp => (jw.cpu k).dlt (Or.inr hp), (jlink hn hr).land⟩

/-- No instruction on the lender's path writes a wake list's head. -/
theorem lwheadChecked :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p) (fun _ i => i.keepsW "whead") = true := by
  decide +kernel

theorem lstep_whead (hr : JReach x) (j : Fin m) (v : Nat) (i : Nat) :
    (lstep x j v).p.g "whead" i = x.p.g "whead" i := by
  have hp := lpath_pc (lpath_reach hr j)
  obtain ⟨ins, hins, chk⟩ := allPcs_get lwheadChecked hp.2 (by simp [hp.1])
  exact step_keepsW (prog := RunQueue3.prog) (s := x.sa) (k := j) (v := v)
    (fun ins' h => by
      have h' : RunQueue3.prog[(x.ag j).pc]? = some ins' := h
      rw [hins] at h'; cases h'; exact chk) i

/-- A lender's step or next call writes no wake list's head. -/
theorem jact_lender_whead (hr : JReach x) (j : Fin m) (v : Nat) (i : Nat) :
    (jact x (.inr j) v).p.g "whead" i = x.p.g "whead" i := by
  show (if (x.ag j).pc = LRET then lcall x j else lstep x j v).p.g "whead" i = _
  split
  · rfl
  · exact lstep_whead hr j v i

/-- A CPU's step of the joined system's discipline is one of the
loop's own. -/
theorem jresched_cpu {IPI : Nat} {c c' : Sent n} {k : Fin n} {v : Nat}
    (hnx : (jresched IPI : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Sent n)).next c x (.inl k) v c') :
    (resched IPI : Pace n (Sent n)).next c x.p k v c' := by
  intro d hne
  obtain ⟨h1, h2, h3⟩ := hnx d (fun h => hne ⟨(Sum.inl.inj h.1).symm, by
    have e := Sum.inl.inj h.1; rw [e]; exact h.2⟩)
  exact ⟨h1, h2 k rfl, fun e => by subst e; exact h3 rfl⟩

/-- **The clock's account holds of every CPU on every schedule the
discipline allows from no clock running**, with lenders beside the
loop. -/
theorem jki_reach (hn : n ≤ Scheduler.Loop.NCPU) {IPI : Nat} {c : Sent n}
    (h : Actors.PReach jact (jresched IPI) (fun _ => none) (jinit n m) c x) (d : Fin n) :
    KI c x.p d := by
  induction h with
  | refl =>
    exact ⟨fun _ hl => by simp [jinit, init] at hl, fun hp => by simp [jinit, init] at hp,
      fun hp => by simp [jinit, init] at hp⟩
  | @next c c' y a v hr _ hnx ih =>
    have hR : JReach y := jreach_of_actors .init hr.reach
    cases a with
    | inl k =>
      have hnx' := jresched_cpu hnx
      show KI c' (step prog y.p k v) d
      by_cases hdk : d = k
      · subst hdk
        exact ki_own_of (jkfacts hn hR) d v hnx' (jpc_lt hn hR d) ih
      · exact ki_other_of hn (jkfacts hn hR) k v hnx' d hdk ih
    | inr j =>
      have hcpu : (jact y (.inr j) v).p.cpu d = y.p.cpu d := jact_cpu_other v (by simp)
      have hw := jact_lender_whead hR j v
      have keep : c d ≠ none → c' d ≠ none := fun hne => by
        rcases hcd : c d with _ | t
        · exact absurd hcd hne
        · obtain ⟨t', ht', -⟩ := (hnx d (by simp)).1 t hcd
          rw [ht']; simp
      refine ⟨fun hc hl => ?_, fun hp hwr hl => ?_, fun hp => ?_⟩
      · rw [hcpu] at hc; rw [hw, hw] at hl
        exact keep (ih.out hc hl)
      · rw [hcpu] at hp hwr; rw [hw] at hl
        exact keep (ih.took hp hwr hl)
      · rw [hcpu] at hp ⊢; rw [hw]
        exact ih.left hp

/-! ## The ranking -/

/-- whole4_js's ranking, against the clock a push started. -/
def JIMeas (IPI : Nat) (d : Fin n) (c : Sent n) (y : Joint n m) (r : Nat) : Prop :=
  ∃ t, c d = some t ∧ JEMeas IPI d t y r

theorem jipi_ranked (hn : n ≤ Scheduler.Loop.NCPU) (IPI : Nat) (c0 : Sent n) (d : Fin n) :
    Actors.PRanked jact (jresched IPI) c0 (jinit n m) (OutJ d) (JAw d) (JIMeas IPI d) where
  pos := fun _ _ hm => by
    obtain ⟨t, -, hE⟩ := hm
    exact jemeas_pos hE
  step := by
    intro c c' y r a v _ hP hm hok hnx hP'
    obtain ⟨t, ht, hE⟩ := hm
    have hne : ¬ (a = .inl d ∧ (y.p.cpu d).pc = 83) := fun h => hP h.2
    obtain ⟨t', ht', hle, hlt⟩ := (hnx d hne).1 t ht
    obtain ⟨r', hE', h1, h2⟩ := jemeas_step hn a v hP hP' hE (fun _ => ⟨hle, hlt⟩)
      (fun had ha hb => hok d had ha t ht hb)
    exact ⟨r', ⟨t', ht', hE'⟩, h1, h2⟩

end joint

/-! ## The theorems -/

/-- **I1, A LISTED CPU HAS ITS CLOCK RUNNING OR IS IN ITS DRAIN,
WITH LENDERS BESIDE THE LOOP** (scheduler/whole4_jx.lean's
`JointListedSent`). -/
theorem joint_listed_sent : JointListedSent n m := by
  intro hn IPI c x h d hl
  by_cases hc : covered (x.p.cpu d)
  · exact Or.inr hc
  · exact Or.inl ((jki_reach hn h d).out hc hl)

/-- **I2, THE RESCHEDULE INTERRUPT BRINGS A CPU TO ITS DRAIN**
(`JointWakeEnterBounded`). -/
theorem joint_wake_enter_bounded : JointWakeEnterBounded n m := by
  intro hn d IPI c0 c x hr t ht σ k hd ha
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, hle, -⟩ := jemeas_any hn hR IPI d t
  exact Nat.le_trans ((jipi_ranked hn IPI c0 d).bound hr ⟨t, ht, hm⟩ hd ha) hle

/-- **I3, FROM A THREAD'S OWN WORK** (`JointWakeWorkBounded`). -/
theorem joint_wake_work_bounded : JointWakeWorkBounded n m := by
  intro hn d IPI c0 c x hr t ht hS σ k hd ha
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, -, hle⟩ := jemeas_any hn hR IPI d t
  exact Nat.le_trans ((jipi_ranked hn IPI c0 d).bound hr ⟨t, ht, hm⟩ hd ha) (hle hS)

/-- **I4, A LISTED THREAD'S CPU COMES TO ITS NEXT PASS**
(`JointListedEnterBounded`). -/
theorem joint_listed_enter_bounded : JointListedEnterBounded n m := by
  intro hn d IPI c x hr hl hc σ k hd ha
  rcases ht : c d with _ | t
  · exact absurd ht ((joint_listed_sent hn IPI c x hr d hl).resolve_right hc)
  · exact joint_wake_enter_bounded hn d IPI _ c x hr t ht σ k hd ha

/-- **I5, UNDER A SCHEDULER** (`JointWakeEnterFair`). -/
theorem joint_wake_enter_fair : JointWakeEnterFair n m := by
  intro hn d IPI F c0 c x hr t ht hP σ hd hF hlen
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, hle, -⟩ := jemeas_any hn hR IPI d t
  exact (jipi_ranked hn IPI c0 d).fair_exit (jwaits hn .init d _) r c x σ hr hP ⟨t, ht, hm⟩ hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F hle) hlen)

/-- info: 'Scheduler.Whole4.joint_listed_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_listed_sent

/-- info: 'Scheduler.Whole4.joint_wake_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_wake_enter_bounded

/-- info: 'Scheduler.Whole4.joint_wake_work_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_wake_work_bounded

/-- info: 'Scheduler.Whole4.joint_listed_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_listed_enter_bounded

/-- info: 'Scheduler.Whole4.joint_wake_enter_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_wake_enter_fair

end Scheduler.Whole4
