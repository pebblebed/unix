-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_warr_step

/-!
# concurrency/lendlock_exact.lean

The other direction, of concurrency/lendlock.lean's listing (PLAN.md,
"G8h"): lend_walk2_exact.lean's E1 carried to the program with the
lock's flag, its spin and the queue by level. Everything else proved
of the listing's lending says a level is at least as good as
something (`level_covers`, `cover_whole`). `E1` says a level is no
better than something standing warrants:

  `E1`   a thread enrolled on a lock and past the store of its level
         (78 to 223) is queued at its own base level or at a level
         some record lends it now, outside two windows: `counting`, a
         lender between its count of a loan to the thread and its
         record's words (117, 118, 123, 146, 147, 152, 323, 324,
         329); and `hopping`, a walker that lent to the thread and has
         not yet raised it (124 to 212), which excuses only a level
         no better than every warrant.

Of every thread it is FALSE of this listing, as of the family's
program and for the same cause, the walk's waive on a stale read of
the owner (lend_walk2_exact.lean's header has the schedule; the
owner's ruling of 2026-11-15 leaves the waive as it is). What is
proved is the statement that ruling asks for, of every state the
listing reaches on at most four CPUs (`n + n ≤ 8`, the view's
bound), under SC:

  `e1_run`       **E1 holds of every thread no waive has taken a
                 loan from since it enrolled.** `Run s W` is a run of
                 the listing to `s` with `W` the threads so marked: a
                 waive (134) marks the thread its record lent to; a
                 thread's own enrolment (38) clears its mark, unless
                 a walker stands between a waive of a loan to it and
                 the count of that waive (135), and then sets it.
                 `E1W s W` is E1 of the threads not in `W`.
  `e1_unwaived`  So on a run with no thread marked at its end, E1.

WHAT A WAIVED THREAD IS, AND IS AND IS NOT PROMISED. A thread is
waived, in a state of a run, when a walker's lend_waive (134) has
cleared a record that lent to it since the thread last stored its
`on` word (38), or when it stored that word while a walker stood at
135 with the thread in `i`: concurrency/lendlock_sim.py keeps exactly
this set beside a run (`mark_waived`, `s['W']`). Of such a thread
nothing here says its queued level is warranted: it may sleep at a
level better than its base and than every level a record lends it,
with no lender counting for it and no walker hopping for it, until
it is popped or raised (the simulator's `X:` checks `owed`, `stands`,
`bk`, `warr` and `E1` skip a thread in `W`, and none of them is
promised of it). It is promised everything that is not of E1: the
cover (`cover_whole`: with no chain lock held on a lock and no
releaser of it clearing, the lock's record lends at least as well as
every sleeper's level, a waived sleeper's too), mutual exclusion,
the queue's order, and that the mark is gone when it next enrols
with no waive's count owed to it.

The enrolment count. `ep` is a natural number in the listing and a
64-bit word in the C; that it does not wrap is assumed
(concurrency/INVARIANTS.md, "Priority is lent"). The assumption is
needed exactly here: `XH.lv` at the count's step (39) concludes from
`e0 ≤ ep` (lendlock_hopn.lean's `e0le`) that a walker's reading taken
before the count is not the count after it, which a count that wraps
to the reading would refute; `WHop`'s and `Stands`' freshness
(`FreshC`, `XLive`) are that equality. No theorem under these three
modules reads the count otherwise.

Under x86-TSO (`e1_run_tso`, `e1_unwaived_tso`): the drained view of
every state the listing reaches under x86-TSO is a state it reaches
under SC (lendlock_tso.lean's `sc_to_tso`), so it is the end of an SC
run whose marks give E1 of its unmarked threads. NOT the family's
form: the family's program has no plain store, so its x86-TSO run is
its SC run and the marks are that run's own; here the queue's words
are stored plainly, and the marks are those of the SC run the
footprint theorem gives, not read off the x86-TSO run.

NOT as the family has it otherwise: the windows' pcs (the raise is a
move of twenty-four instructions, so `hopping` runs to 212; the
thread's sleep ends at 223 and the release that pops it clears its
`on` word, so `Queued` ends there); and `XCounted` is one pc (39),
the count being the instruction after the exchange. The spin and the
release's fast path do not enter: no statement here excuses or
mentions them.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-! ## E1, as the simulator's `E1` check states it -/

/-- Thread `w + 1` is enrolled on a lock and its level is written. -/
def Queued (s : Sys n) (w : Fin n) : Prop :=
  s.g "on" (w.val + 1) ≠ 0 ∧ 78 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 223

/-- Thread `t` is queued better than every warrant. -/
def Better (g : Store) (t : Nat) : Prop :=
  g "tpri" t < g "base" t ∧
  ∀ b, 1 ≤ b → b ≤ NLOCKS → g "inh" b = t → g "tpri" t < g "tepri" b

/-- A walker that lent to `t` and has not yet raised it. -/
def hopping (c : Cpu) (t : Nat) : Prop := 124 ≤ c.pc ∧ c.pc ≤ 212 ∧ c.l "o" = t

/-- A lender that has counted a loan to `t` and not yet shown it in
its record. -/
def counting (c : Cpu) (t : Nat) : Prop := wjA c.pc ∧ c.l "t" = t

/-- What E1 says of thread `w + 1`: queued at its base level or at a
level some record lends it now (`Warranted`), unless a lender is
`counting` for it, or a walker is `hopping` for it and it is queued
no better than every warrant. -/
def E1At (s : Sys n) (w : Fin n) : Prop :=
  Warranted s.g (w.val + 1) (s.g "tpri" (w.val + 1)) ∨
  (∃ c : Fin n, counting (s.cpu c) (w.val + 1)) ∨
  ((∃ c : Fin n, hopping (s.cpu c) (w.val + 1)) ∧ ¬ Better s.g (w.val + 1))

/-- **E1**, of every enrolled thread. False of the listing (the
header). -/
def E1 (s : Sys n) : Prop := ∀ w : Fin n, Queued s w → E1At s w

/-! ## The waive, as a run's history -/

/-- The threads a waive has taken a loan from since they enrolled,
after a step of CPU `k` from `s`: a waive (134) marks the thread its
record lends to; a thread's enrolment (38) clears its mark, unless a
walker stands at 135 owing it the count of a waive; every other mark
stays. -/
def waived (s : Sys n) (k : Fin n) (W : Nat → Prop) (t : Nat) : Prop :=
  ((s.cpu k).pc = 134 ∧ s.g "inh" ((s.cpu k).l "x") = t) ∨
  ((s.cpu k).pc = 38 ∧ t = k.val + 1 ∧ ∃ c : Fin n, (s.cpu c).pc = 135 ∧ (s.cpu c).l "i" = t) ∨
  (W t ∧ ¬ ((s.cpu k).pc = 38 ∧ t = k.val + 1))

/-- A run of the listing to `s`, with the threads a waive has taken a
loan from since they enrolled. -/
inductive Run : Sys n → (Nat → Prop) → Prop
  | start : Run (init n) (fun _ => False)
  | next {s : Sys n} {W : Nat → Prop} (k : Fin n) (v : Nat) :
      Run s W → Run (step prog s k v) (waived s k W)

/-- E1 of the threads not marked. -/
def E1W (s : Sys n) (W : Nat → Prop) : Prop :=
  ∀ w : Fin n, Queued s w → ¬ W (w.val + 1) → E1At s w

theorem Run.reach {W : Nat → Prop} (h : Run s W) : Reach prog (Model.init n) s := by
  induction h with
  | start => exact Reach.refl
  | next k v _ ih => exact Reach.next k v ih

theorem run_of_reach (h : Reach prog (init n) s) : ∃ W, Run s W := by
  induction h with
  | refl => exact ⟨_, Run.start⟩
  | next k v _ ih => obtain ⟨W, hW⟩ := ih; exact ⟨_, Run.next k v hW⟩

/-! ## The parameters of `Xa`, of this listing -/

/-- The hop's condition: the count of `o` is as walker `c` read it. -/
def Fr (s : Sys n) (c : Fin n) (o : Nat) : Prop := FreshC (s.g "ep") (s.cpu c) o

/-- Thread `o` has counted its last enrolment: its CPU is not between
its `on` word (38) and its count (39). -/
def XCounted (s : Sys n) (o : Nat) : Prop := ∀ j : Fin n, j.val + 1 = o → (s.cpu j).pc ≠ 39

/-- Walker `c` is live for thread `o`: o's count is as `c` read it,
and counts o's last enrolment. -/
def XLive (s : Sys n) (c : Fin n) (o : Nat) : Prop :=
  (s.cpu c).l "e0" = s.g "ep" o ∧ XCounted s o

/-- What a step does to a count and to a walker's reading of one, by
the instruction's text: only 39 writes a count, only 158 assigns the
reading, and the pcs at which a reading stands are entered only from
158 and themselves. -/
def frOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (p == 39 || ins.keepsW "ep") && (p == 158 || ins.def? != some "e0") &&
  (ins.nextPcs p).all fun q => (p == 158 || !reB q || reB p) && (!decide (p ≤ 157) || !reB q)

set_option maxRecDepth 100000 in
theorem tblFr : allPcs progL.1 351 (fun p => p == 182) frOK = true := by
  decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem fr_step (hI : Inv s) (k : Fin n) (v : Nat) (hN : (s.cpu k).pc < 351) :
    ((s.cpu k).pc ≠ 39 → (step prog s k v).g "ep" = s.g "ep") ∧
    ((s.cpu k).pc ≠ 158 → ((step prog s k v).cpu k).l "e0" = (s.cpu k).l "e0" ∧
      (wReadE0 ((step prog s k v).cpu k).pc → wReadE0 (s.cpu k).pc)) ∧
    ((s.cpu k).pc ≤ 157 → ¬ wReadE0 ((step prog s k v).cpu k).pc) := by
  have h182 : (s.cpu k).pc ≠ 182 := fun e => (hI.cpu k).dead (Or.inr e)
  obtain ⟨ins, hi, hk⟩ := allPcs_get tblFr hN (by simpa using h182)
  rw [← progL.2] at hi
  simp only [frOK, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩ := hk
  obtain ⟨q1, q2⟩ := k3 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hc := step_cpu (v := v) hi hpl
  refine ⟨fun h39 => ?_, fun h158 => ?_, fun h157 => ?_⟩
  · rw [step_plain hi hpl]
    have k1' : (s.cpu k).pc = 39 ∨ ins.keepsW "ep" = true := by simpa using k1
    exact exec_keepsW (k1'.resolve_left h39) s.g (s.cpu k) v
  · rw [hc]
    have k2' : (s.cpu k).pc = 158 ∨ ins.def? ≠ some "e0" := by simpa using k2
    refine ⟨Wait.exec_keeps _ _ _ (k2'.resolve_left h158), fun a => ?_⟩
    have hb := reB_iff.2 a
    have q1' : (s.cpu k).pc = 158 ∨ reB (s.cpu k).pc = true := by simpa [hb] using q1
    exact reB_iff.1 (q1'.resolve_left h158)
  · rw [hc]
    intro a
    have hb := reB_iff.2 a
    have q2' : ¬ (s.cpu k).pc ≤ 157 := by simpa [hb] using q2
    exact q2' h157

/-- **What the listing keeps of the parameters across a step.** -/
theorem xh_of {W : Nat → Prop} (P : XPre s) (k : Fin n) (v : Nat) (hN : (s.cpu k).pc < 351) :
    XH (Fr s) (Fr (step prog s k v)) W (waived s k W) (XLive s) (XLive (step prog s k v)) s k := by
  obtain ⟨hep, he0, h157⟩ := fr_step P.inv k v hN
  have hid := P.inv.ids k
  have hself : (s.cpu k).pc = 39 → (s.cpu k).l "self" = k.val + 1 := fun e => by
    rw [(P.inv.cpu k).selfId (by omega), hid]
  -- the count's own step, of another thread
  have hep39 : (s.cpu k).pc = 39 → ∀ w : Fin n, w ≠ k →
      (step prog s k v).g "ep" (w.val + 1) = s.g "ep" (w.val + 1) := fun h39 w hw => by
    have hs := hself h39
    have hne : w.val ≠ k.val := fun e => hw (Fin.ext e)
    step_simp h39 prog_eq
    simp [Store.set_def, hs, hne]
  have hep39k : (s.cpu k).pc = 39 →
      (step prog s k v).g "ep" (k.val + 1) = s.g "ep" (k.val + 1) + 1 := fun h39 => by
    have hs := hself h39
    step_simp h39 prog_eq
    simp [Store.set_def, hs]
  refine ⟨fun c w hc hw f a => ?_, fun o ho f a => ?_, fun hp o a => absurd a (h157 hp),
    fun c o hc hp a => ?_, fun c o f => f, fun t a => ?_, fun hp => Or.inl ⟨hp, rfl⟩,
    fun hp c hc hi => Or.inr (Or.inl ⟨hp, rfl, c, hc, hi⟩), fun c j a r => ?_, fun hp c a => ?_,
    fun hp => ?_, fun hp hc b o w f => ?_⟩
  · -- fa
    rw [step_cpu_other prog s k c v hc] at a ⊢
    by_cases h39 : (s.cpu k).pc = 39
    · rw [hep39 h39 w (hw h39)]; exact f a
    · rw [hep h39]; exact f a
  · -- fk
    by_cases h158 : (s.cpu k).pc = 158
    · revert a
      step_simp h158 prog_eq
      intro _
      simp [upd_apply, ho]
    · have h39 : (s.cpu k).pc ≠ 39 := fun e => by
        have := (he0 h158).2 a; rw [e] at this; simp [wReadE0] at this
      rw [(he0 h158).1, hep h39]
      exact f ((he0 h158).2 a)
  · -- fo
    rw [step_cpu_other prog s k c v hc] at a
    exfalso; simp only [wReadE0] at a; omega
  · -- tk
    by_cases e : (s.cpu k).pc = 38 ∧ t = k.val + 1
    · exact Or.inr e
    · exact Or.inl (Or.inr (Or.inr ⟨a, e⟩))
  · -- lv
    obtain ⟨a1, a2⟩ := a
    have hrp := r.pc
    by_cases h39 : (s.cpu k).pc = 39
    · have hck : c ≠ k := fun e => by rw [e] at hrp; omega
      rw [step_cpu_other prog s k c v hck] at a1
      by_cases ej : j = k
      · exfalso
        rw [ej, hep39k h39] at a1
        have hr := (P.ep c).e0le (by have h3 := r.2.2; unfold wLate at h3; simp only [wReadE0]; omega)
        rw [r.1, ej] at hr
        omega
      · rw [hep39 h39 j ej] at a1
        refine ⟨a1, fun j' hj' => ?_⟩
        have hjj : j' = j := Fin.ext (by omega)
        have := a2 j' hj'
        rw [step_cpu_other prog s k j' v (by rw [hjj]; exact ej)] at this; exact this
    · rw [hep h39] at a1
      refine ⟨?_, fun j' hj' => ?_⟩
      · by_cases e : c = k
        · rw [e] at a1 hrp ⊢
          rw [(he0 (by omega)).1] at a1; exact a1
        · rw [step_cpu_other prog s k c v e] at a1; exact a1
      · by_cases e : j' = k
        · rw [e]; exact h39
        · have := a2 j' hj'
          rw [step_cpu_other prog s k j' v e] at this; exact this
  · -- l38
    have hpc : ((step prog s k v).cpu k).pc = 39 := by
      step_simp hp prog_eq
      simp [upd_same]
    exact (a.2 k rfl) hpc
  · -- l212
    refine ⟨(P.ep k).passed (Or.inr ⟨by omega, by omega⟩), fun j hj a => ?_⟩
    by_cases e : j = k
    · rw [e] at a; omega
    · exact walker_ne P.inv P.asl P.won (fun e' => e e'.symm) (Or.inr (Or.inr ⟨by omega, by omega⟩))
        (by omega) hj.symm
  · -- n178
    obtain ⟨w1, w2, w3, w4⟩ := w
    have hx : (s.cpu k).l "l2" = s.g "on" o ∧ (s.cpu k).l "ml" = (s.cpu k).l "l2" := by
      rcases w4 with a | a | a <;> omega
    have e1 := (P.ep k).e1rd hp hx.2
    have e0 := f (by simp only [wReadE0]; omega)
    rw [w2] at e1
    omega

/-! ## Every run -/

/-- The invariant of a run: lendlock_warr.lean's, its parameters the
count's and the run's marks. -/
def Ex (s : Sys n) (W : Nat → Prop) : Prop := Xa (Fr s) W (XLive s) s

/-- The invariant is of fewer threads for more marks. -/
theorem Xa.marks {F : Fin n → Nat → Prop} {T T' : Nat → Prop} {Lv : Fin n → Nat → Prop}
    (h : Xa F T Lv s) (hT : ∀ t, T t → T' t) : Xa F T' Lv s :=
  ⟨h.pe, fun c j a b d => hT _ (h.owed c j a b d),
    fun c j a b d r => h.stands c j a (fun x => b (hT _ x)) d r,
    fun w a b => h.ex w a (fun x => b (hT _ x))⟩

theorem ex_step (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) {W : Nat → Prop}
    (hr : Reach prog (init n) s) (h : Ex s W) (k : Fin n) (v : Nat) :
    Ex (step prog s k v) (waived s k W) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
    exact Xa.marks h (fun t a => Or.inr (Or.inr ⟨a, fun b => by omega⟩))
  · have hN : (s.cpu k).pc < 351 := by omega
    have P := xpre hn hr
    exact xa_step P h k (xh_of P k v hN) v hN

/-- **The invariant, of every run of the listing.** -/
theorem ex_run (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) {W : Nat → Prop} (h : Run s W) :
    Ex s W := by
  induction h with
  | start => exact xa_init
  | next k v hr ih => exact ex_step hn hr.reach ih k v

/-- The invariant gives E1 of the threads not marked: a warrant is
the base, a record's level, a lender counting, or a walker hopping
with a record that lends better than the thread is queued. -/
theorem e1_of_ex {W : Nat → Prop} (h : Ex s W) : E1W s W := by
  intro w ⟨hon, hlo, hhi⟩ hW
  have hwq : wants (s.cpu w) (s.g "tpri" (w.val + 1)) (s.g "tpri" (w.val + 1)) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨hlo, hhi, rfl⟩)))
  rcases (h.ex w hon hW).warr _ hwq with a | ⟨c, ca, ct, _⟩ | ⟨b, c, b1, b2, bi, bt, wt, _, p124⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl ⟨c, ca, ct⟩)
  · refine Or.inr (Or.inr ⟨⟨c, p124, wt.pc.2, wt.2.1⟩, fun hb => ?_⟩)
    have := hb.2 b b1 b2 bi
    omega

/-- **E1 of every thread no waive has taken a loan from since it
enrolled**, of every run of the listing on at most four CPUs. -/
theorem e1_run (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) {W : Nat → Prop} (h : Run s W) :
    E1W s W :=
  e1_of_ex (ex_run hn h)

/-- So, at the end of a run that leaves no thread marked, E1. -/
theorem e1_unwaived (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) {W : Nat → Prop} (h : Run s W)
    (hW : ∀ t, ¬ W t) : E1 s :=
  fun w hq => e1_run hn h w hq (hW _)

/-! ## Under x86-TSO

The drained view of a state the listing reaches under x86-TSO is a
state it reaches under SC (`sc_to_tso`): the end of an SC run, whose
marks give E1 of its unmarked threads. -/

/-- Of every state SC reaches: it is the end of a run, and E1 holds
of that run's unmarked threads. -/
theorem e1_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    ∃ W, Run s W ∧ E1W s W := by
  obtain ⟨W, hW⟩ := run_of_reach h
  exact ⟨W, hW, e1_run hn hW⟩

theorem e1_run_tso {T : SysT n} (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) : ∃ W, Run T.view W ∧ E1W T.view W :=
  sc_to_tso hn (fun _ hs => e1_reach hn hs) h

/-- So, if the SC run the view ends leaves no thread marked, E1 of
the view. -/
theorem e1_unwaived_tso {T : SysT n} (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) :
    ∃ W, Run T.view W ∧ ((∀ t, ¬ W t) → E1 T.view) := by
  obtain ⟨W, hW, hE⟩ := e1_run_tso hn h
  exact ⟨W, hW, fun hno w hq => hE w hq (hno _)⟩

/-- info: 'Concurrency.LendLock.ex_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ex_run
/-- info: 'Concurrency.LendLock.e1_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1_run
/-- info: 'Concurrency.LendLock.e1_unwaived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1_unwaived
/-- info: 'Concurrency.LendLock.e1_run_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1_run_tso
/-- info: 'Concurrency.LendLock.e1_unwaived_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1_unwaived_tso

end Concurrency.LendLock
