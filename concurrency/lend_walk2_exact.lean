-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_epoch
import concurrency.lend_walk2_warr_step

/-!
# concurrency/lend_walk2_exact.lean

The other direction (PLAN.md, B1's w9 to w13). Everything else
proved of the walk says a level is at least as good as something
(`level_covers`, `quiet_covers`, `lent_queued`). `E1` says a level is
no better than something standing warrants:

  `E1`   a thread enrolled on a lock is queued at its own base level
         or at a level some turnstile lends it now, outside two
         windows: `counting`, a lender between its count of a loan to
         the thread and its turnstile's words; and `hopping`, a
         walker that lent to the thread and has not yet raised it,
         which excuses only a level no better than every warrant.

It is concurrency/lend_walk2_sim.py's `exact` check, clause E1, word
for word. Of the walk without the count it is false (`noepoch`: seed
2125, step 32162), which is why the walk counts enrolments.

**Of the walk with the count it is FALSE too** (found 2026-11-15,
proving it; no random run of the simulator reaches it). The walk's
waive is the cause. A walker reads the owner of the lock it stands
at (60) and, finding the turnstile lending to another thread, takes
that loan away (109) and lends to the owner it read. The owner word
changes without the chain lock (183, 11). So between 60 and 109 the
owner may release and the inheritor, a thread in transit, take the
lock, block on a second lock, read its counts, find the loan
standing and queue at its level; the waive then removes the loan and
the thread stays queued at a level nothing lends it, with no lender
counting for it and no walker hopping for it. The schedule, four
threads and two locks, every other check of the simulator holding at
each of its 907 steps:

    python3 concurrency/lend_walk2_sim.py waive
    python3 concurrency/lend_walk2_sim.py waive=owed

(the second with the waive made before the thread enrols and the
count of it, 110, after the thread has read `back`: the thread reads
the loan as standing). The comment above `waive_schedule` there is
the schedule in words.

What is proved is the strongest statement the waive leaves:

  `e1_run`   **E1 holds of every thread no waive has taken a loan
             from since it enrolled.** `Run s W` is a run of the walk
             to `s` with `W` the threads so marked: a waive (109)
             marks the thread its turnstile lent to; a thread's own
             enrolment (33) clears its mark, unless a walker stands
             between a waive of a loan to it and the count of that
             waive (110), and then sets it. `E1W s W` is E1 of the
             threads not in `W`.
  `e1_unwaived`  So on a run with no thread marked at its end, E1.

Under x86-TSO the same (`e1_run_tso`, `e1_unwaived_tso`): the walk
has no plain store, so a TSO run is the SC run of its instructions.

So the waive is the only way a queued level outruns its warrants.
Whether that matters is the owner's to weigh (PLAN.md, w13): the
level is one that the lock did lend, to the thread that now owns it,
while a thread at that level waits for it still.

The proof is a seventh invariant, `Ex`: the six of
lend_walk2_epoch.lean (`Ep`, with the hop's witness narrowed,
lend_walk2_hopn.lean), and lend_walk2_warr.lean's `Xa`, of the state
seen as one of `prog0`, with its three parameters: the hop's
condition is `Fresh`, the taint is `W`, and a walker is live for a
thread (`Live`) when the thread's enrolment count is as the walker
read it and the thread has counted its last enrolment. Two small
facts of the count make that enough: a walker's reading is never
ahead of the count (`E0Le`), and a walker past the comparison holds
the count itself (`Passed`).
-/

set_option warningAsError true

namespace Concurrency.LendWalk2
open Model

variable {n : Nat} {s : Sys n}

/-! ## E1, as the simulator's `exact` check states it -/

/-- Thread `w + 1` is enrolled on a lock and its level is written
(the simulator's `queued`). -/
def Queued (s : Sys n) (w : Fin n) : Prop :=
  s.g "on" (w.val + 1) ≠ 0 ∧ 58 ≤ seenPc (s.cpu w).pc ∧ seenPc (s.cpu w).pc ≤ 174

/-- Thread `t` is queued better than every warrant (the simulator's
`better`). -/
def Better (g : Store) (t : Nat) : Prop :=
  g "tpri" t < g "base" t ∧
  ∀ b, 1 ≤ b → b ≤ NLOCKS → g "inh" b = t → g "tpri" t < g "tepri" b

/-- A walker that lent to `t` and has not yet raised it. -/
def hopping (c : Cpu) (t : Nat) : Prop :=
  99 ≤ seenPc c.pc ∧ seenPc c.pc ≤ 162 ∧ c.l "o" = t

/-- A lender that has counted a loan to `t` and not yet shown it in
its turnstile. -/
def counting (c : Cpu) (t : Nat) : Prop :=
  (c.pc = 92 ∨ c.pc = 93 ∨ c.pc = 98 ∨ c.pc = 121 ∨ c.pc = 122 ∨ c.pc = 127 ∨ c.pc = 241 ∨
    c.pc = 242 ∨ c.pc = 247) ∧ c.l "t" = t

/-- What E1 says of thread `w + 1`: queued at its base level or at a
level some turnstile lends it now (`Base.Warranted`), unless a lender
is `counting` for it, or a walker is `hopping` for it and it is
queued no better than every warrant. -/
def E1At (s : Sys n) (w : Fin n) : Prop :=
  Base.Warranted s.g (w.val + 1) (s.g "tpri" (w.val + 1)) ∨
  (∃ c : Fin n, counting (s.cpu c) (w.val + 1)) ∨
  ((∃ c : Fin n, hopping (s.cpu c) (w.val + 1)) ∧ ¬ Better s.g (w.val + 1))

/-- **E1**, as first stated: of every enrolled thread. False of the
walk (the header). -/
def E1 (s : Sys n) : Prop := ∀ w : Fin n, Queued s w → E1At s w

/-! ## The waive, as a run's history -/

/-- The threads a waive has taken a loan from since they enrolled,
after a step of CPU `k` from `s`: a waive (109) marks the thread its
turnstile lends to; a thread's enrolment (33) clears its mark, unless
a walker stands at 110 owing it the count of a waive; every other
mark stays. -/
def waived (s : Sys n) (k : Fin n) (W : Nat → Prop) (t : Nat) : Prop :=
  ((s.cpu k).pc = 109 ∧ s.g "inh" ((s.cpu k).l "x") = t) ∨
  ((s.cpu k).pc = 33 ∧ t = k.val + 1 ∧ ∃ c : Fin n, (s.cpu c).pc = 110 ∧ (s.cpu c).l "i" = t) ∨
  (W t ∧ ¬ ((s.cpu k).pc = 33 ∧ t = k.val + 1))

/-- A run of the walk to `s`, with the threads a waive has taken a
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

theorem Reach.run (h : Reach prog (init n) s) : ∃ W, Run s W := by
  induction h with
  | refl => exact ⟨_, Run.start⟩
  | next k v _ ih => obtain ⟨W, hW⟩ := ih; exact ⟨_, Run.next k v hW⟩

/-! ## The invariant -/

/-- Thread `o` has counted its last enrolment: its CPU is not between
its `on` word (33) and its count (259). -/
def Counted (s : Sys n) (o : Nat) : Prop :=
  ∀ j : Fin n, j.val + 1 = o → (s.cpu j).pc ≠ 34 ∧ (s.cpu j).pc ≠ 259

/-- Walker `c` is live for thread `o`: o's count is as `c` read it,
and counts o's last enrolment. -/
def Live (s : Sys n) (c : Fin n) (o : Nat) : Prop :=
  (s.cpu c).l "e0" = s.g "ep" o ∧ Counted s o

/-- A walker's reading of a count is not ahead of the count. -/
def E0Le (s : Sys n) : Prop :=
  ∀ c : Fin n, readE0 (s.cpu c).pc → (s.cpu c).l "e0" ≤ s.g "ep" ((s.cpu c).l "o")

/-- The pcs past the comparison, on the way to the raise. -/
abbrev pastCmp (p : Nat) : Prop := (156 ≤ p ∧ p ≤ 158) ∨ p = 162

/-- A walker past the comparison, or at its last test with `m` found
to be `l2`, holds the count of its thread. -/
def Passed (s : Sys n) : Prop :=
  ∀ c : Fin n, (((s.cpu c).pc = 266 ∧ (s.cpu c).l "m" = (s.cpu c).l "l2") ∨ pastCmp (s.cpu c).pc) →
    (s.cpu c).l "e0" = s.g "ep" ((s.cpu c).l "o")

/-- The seventh invariant: lend_walk2_epoch.lean's, the hop's with
its narrower witness, the two facts of the count, and
lend_walk2_warr.lean's `Xa`. -/
structure Ex (s : Sys n) (W : Nat → Prop) : Prop where
  ep : Ep s
  hopn : Base.HopN (Fresh s) (seen s)
  e0le : E0Le s
  passed : Passed s
  xa : Base.Xa (Fresh s) W (Live s) (seen s)

/-! ### Reading `seen` -/

@[simp] theorem seen_base (s : Sys n) : (seen s).g "base" = s.g "base" := seen_g s (by decide)
@[simp] theorem seenC_x (c : Cpu) : (seenC c).l "x" = c.l "x" :=
  seenC_l c (by decide) (by decide) (by decide)
@[simp] theorem seenC_i (c : Cpu) : (seenC c).l "i" = c.l "i" :=
  seenC_l c (by decide) (by decide) (by decide)
@[simp] theorem seenC_t (c : Cpu) : (seenC c).l "t" = c.l "t" :=
  seenC_l c (by decide) (by decide) (by decide)

/-- A pc of `prog0` that no appended pc stands for is seen only as
itself. -/
theorem seenPc_inj {p q : Nat} (h : seenPc p = q)
    (hn : q ≠ 34 ∧ q ≠ 35 ∧ q ≠ 133 ∧ q ≠ 151 ∧ q ≠ 152) : p = q := by
  unfold seenPc at h; (repeat' split at h) <;> omega

theorem seenPc_jA {p : Nat} (h : Base.jA (seenPc p)) : Base.jA p := by
  unfold seenPc at h; (repeat' split at h) <;> omega

/-- A walker seen past its read of its thread's lock has read the
thread's count. -/
theorem rshape_read {on : Nat → Nat} {c : Cpu} {o : Nat} (h : Base.RShape on (seenC c) o) :
    readE0 c.pc := by
  have hp := h.2.2
  rw [seenC_pc] at hp
  unfold seenPc at hp; (repeat' split at hp) <;> omega

/-! ### Four checks of `prog`'s text -/

/-- The pcs of `prog` at which a step changes nothing `prog0` has. -/
def stutPc (p : Nat) : Bool :=
  p == 34 || p == 151 || p == 259 || p == 261 || p == 262 || p == 263 || p == 264 || p == 267

set_option maxRecDepth 100000 in
theorem st_tbl : allPcs prog 268 (fun p => !stutPc p) (fun p ins => stutterOK cm p ins) = true := by
  rw [prog_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem mt_tbl : allPcs prog 268 (fun p => stutPc p || p == 4 || p == 265)
    (fun p ins => matchOK cm prog0 p ins) = true := by
  rw [prog_eq, prog0_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- Inside `readE0` neither `e0` nor `o` is assigned, and control
enters it only from 262. -/
theorem eo_tbl : allPcs prog 268 (fun p => p == 262 || p == 155)
    (fun p ins => ins.plain && decide (ins.def? ≠ some "e0") &&
      (ins.nextPcs p).all fun q => decide (readE0 q → readE0 p ∧ ins.def? ≠ some "o")) = true := by
  rw [prog_eq]; decide +kernel

set_option maxRecDepth 100000 in
/-- Control reaches the last test and the pcs past the comparison
only from 265, 266 and those pcs. -/
theorem ps_tbl : allPcs prog 268
    (fun p => p == 155 || p == 156 || p == 157 || p == 158 || p == 265 || p == 266)
    (fun p ins => ins.plain && (ins.nextPcs p).all fun q => decide (q ≠ 266 ∧ ¬ pastCmp q)) = true := by
  rw [prog_eq]; decide +kernel

theorem seen_stut (s : Sys n) (k : Fin n) (v : Nat) (hp : stutPc (s.cpu k).pc = true) :
    seen (step prog s k v) = seen s := by
  have hlt : (s.cpu k).pc < 268 := by
    simp only [stutPc, Bool.or_eq_true, beq_iff_eq] at hp; omega
  obtain ⟨ins, hi, hok⟩ := allPcs_get st_tbl hlt (by simp [hp])
  exact stutter_sound cm hi hok

set_option maxRecDepth 100000 in
/-- At every other pc but the comparison, a step of `prog` is, seen,
the step of `prog0`. -/
theorem seen_match (s : Sys n) (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 268)
    (hp : stutPc (s.cpu k).pc = false) (h5 : (s.cpu k).pc ≠ 265) :
    seen (step prog s k v) = step prog0 (seen s) k v := by
  by_cases hp4 : (s.cpu k).pc = 4
  · have hp' : ((seen s).cpu k).pc = 4 := by rw [seen_cpu, seenC_pc, hp4]; rfl
    step_simp hp4 prog_eq
    step_simp hp' prog0_eq
    refine Sys.ext' rfl ?_ rfl
    funext i
    by_cases e : i = k
    · subst e
      simp [seen, RMap.absS, RMap.abs, upd_same, hp4, cm, seenPc]
    · simp [seen, RMap.absS, upd_ne _ _ _ _ e]
  · obtain ⟨ins, hi, hm⟩ := allPcs_get mt_tbl hlt (by simp [hp, hp4, h5])
    have := match_sound cm (v := v) hi hm
    rw [show cm.absS s = seen s from rfl, proj_fix] at this
    exact this

/-! ### The count -/

set_option maxRecDepth 100000 in
/-- A count only grows. -/
theorem ep_mono (k : Fin n) (v : Nat) (x : Nat) : s.g "ep" x ≤ (step prog s k v).g "ep" x := by
  by_cases h9 : (s.cpu k).pc = 259
  · step_simp h9 prog_eq
    by_cases e : x = (s.cpu k).l "self" <;> simp [Store.set_def, e]
  · rw [ep_keep k v h9]; exact Nat.le_refl _

theorem pc_dead (h : Four (seen s)) (k : Fin n) : (s.cpu k).pc ≠ 155 := fun e => by
  have hd := (h.inv.cpu k).dead
  have : ((seen s).cpu k).pc = 155 := by rw [seen_cpu, seenC_pc, e]; rfl
  omega

set_option maxRecDepth 100000 in
theorem E0Le.step (h : E0Le s) (F4 : Four (seen s)) (k : Fin n) (v : Nat) :
    E0Le (step prog s k v) := by
  intro c hr
  by_cases e : c = k
  · subst e
    by_cases h2 : (s.cpu c).pc = 262
    · revert hr
      step_simp h2 prog_eq
      simp [upd_same]
    · have hlt := pc_lt F4 c
      obtain ⟨ins, hi, hk⟩ := allPcs_get eo_tbl hlt (by simp [h2, pc_dead F4 c])
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hpl, hd⟩, hn⟩ := hk
      rw [step_cpu hi hpl] at hr ⊢
      obtain ⟨r0, ho⟩ := hn _ (Wait.exec_pc_mem _ _ _ _) hr
      rw [Wait.exec_keeps _ _ _ hd, Wait.exec_keeps _ _ _ ho]
      exact Nat.le_trans (h c r0) (ep_mono c v _)
  · rw [step_cpu_other prog s k c v e] at hr ⊢
    exact Nat.le_trans (h c hr) (ep_mono k v _)

set_option maxRecDepth 100000 in
theorem Passed.step (h : Passed s) (hE : E1Rd s) (F4 : Four (seen s)) (k : Fin n) (v : Nat) :
    Passed (step prog s k v) := by
  intro c hq
  by_cases e : c = k
  · subst e
    have hlt := pc_lt F4 c
    by_cases h9 : (s.cpu c).pc = 259
    · exfalso; revert hq
      step_simp h9 prog_eq
      simp [upd_same]
    have hep := ep_keep (s := s) c v h9
    by_cases h5 : (s.cpu c).pc = 265
    · revert hq
      rw [hep]
      have hrd := hE c h5
      step_simp h5 prog_eq
      by_cases he : (s.cpu c).l "e1" = (s.cpu c).l "e0"
      · simp only [beq_iff_eq, he, ite_true]
        simp only [upd_same]
        intro hq
        rcases hq with ⟨_, hm⟩ | hq
        · rw [← he]; exact hrd hm
        · exfalso; revert hq; simp [pastCmp]
      · simp only [beq_iff_eq, he, ite_false]
        simp [upd_same, pastCmp]
    by_cases h6 : (s.cpu c).pc = 266
    · revert hq
      rw [hep]
      have old := h c
      step_simp h6 prog_eq
      by_cases hm : (s.cpu c).l "m" = (s.cpu c).l "l2"
      · simp [upd_same, hm, pastCmp]
        exact old (Or.inl ⟨h6, hm⟩)
      · simp [upd_same, hm, pastCmp]
    by_cases h56 : (s.cpu c).pc = 156
    · revert hq
      rw [hep]
      have old := h c (Or.inr (by omega))
      step_simp h56 prog_eq
      simp [upd_same, pastCmp]; exact old
    by_cases h57 : (s.cpu c).pc = 157
    · revert hq
      rw [hep]
      have old := h c (Or.inr (by omega))
      step_simp h57 prog_eq
      split <;> simp [upd_same, pastCmp] <;> exact old
    by_cases h58 : (s.cpu c).pc = 158
    · revert hq
      rw [hep]
      have old := h c (Or.inr (by omega))
      step_simp h58 prog_eq
      simp [upd_same, pastCmp]; exact old
    · exfalso
      obtain ⟨ins, hi, hk⟩ := allPcs_get ps_tbl hlt (by simp [h5, h6, h56, h57, h58, pc_dead F4 c])
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
      rw [step_cpu hi hk.1] at hq
      have := hk.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
      rcases hq with ⟨a, _⟩ | a
      · exact this.1 a
      · exact this.2 a
  · rw [step_cpu_other prog s k c v e] at hq ⊢
    have old := h c hq
    by_cases h9 : (s.cpu k).pc = 259
    · -- the count of another thread: the walker holds the chain its thread sleeps under
      have hne : (s.cpu c).l "o" ≠ k.val + 1 := fun ho => by
        have hpc : seenPc (s.cpu c).pc = 151 ∨ pastCmp (seenPc (s.cpu c).pc) := by
          rcases hq with ⟨a, _⟩ | a
          · left; rw [a]; rfl
          · right; rw [seenPc_lt (by omega)]; exact a
        have hsc : ((seen s).cpu c).pc = seenPc (s.cpu c).pc := rfl
        have hm' : seenPc (s.cpu c).pc = 151 → ((seen s).cpu c).l "m" = ((seen s).cpu c).l "l2" := by
          intro a
          rw [seen_cpu, seenC_m, seenC_l2]
          rcases hq with ⟨_, b⟩ | b
          · exact b
          · rw [seenPc_lt (by omega)] at a; omega
        have hoo := (F4.lvl.cpu c).oOn (by
          rcases hpc with a | a
          · exact Or.inl ⟨by rw [hsc]; exact a, hm' a⟩
          · rcases a with a | a
            · exact Or.inr (Or.inl (by rw [hsc]; exact a))
            · exact Or.inr (Or.inr (by rw [hsc]; exact a)))
        have hl2 := (F4.inv.cpu c).l2Pos (by rw [hsc]; omega)
        have ho' : ((seen s).cpu c).l "o" = k.val + 1 := by rw [seen_cpu, seenC_o]; exact ho
        rw [ho'] at hoo
        have hpk : ((seen s).cpu k).pc = 34 := by rw [seen_cpu, seenC_pc, h9]; rfl
        have ha := (F4.inv.cpu k).asleepAbove
        rw [F4.inv.ids k] at ha
        have hl := (ha (by rw [hoo]; exact hl2)).2
        have hk1 : Base.Holds ((seen s).cpu k) (((seen s).cpu k).l "l") :=
          Base.holds_l ⟨by omega, by omega⟩
        have hc1 : Base.Holds ((seen s).cpu c) (((seen s).cpu c).l "l2") :=
          Base.holds_l2 (by rw [hsc]; omega)
        rw [← hoo, hl] at hc1
        exact e (F4.inv.chains.one c k _ hc1 hk1)
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        have hpk : ((seen s).cpu k).pc = 34 := by rw [seen_cpu, seenC_pc, h9]; rfl
        have := (F4.inv.cpu k).self (by omega)
        rw [F4.inv.ids k, seen_cpu, seenC_self] at this; exact this
      have hep : (Model.step prog s k v).g "ep" ((s.cpu c).l "o") = s.g "ep" ((s.cpu c).l "o") := by
        step_simp h9 prog_eq
        simp [Store.set_def, hself, hne]
      rw [hep]; exact old
    · rw [ep_keep k v h9]; exact old

/-! ### The hop's invariant with the narrower witness, of `prog` -/

theorem hopn_stut (h : Base.HopN (Fresh s) (seen s)) {s' : Sys n} (hs : seen s' = seen s)
    (hF : ∀ b (j c : Fin n),
      Base.HopWitN ((seen s).g "on") ((seen s).g "tepri") ((seen s).cpu c) b (j.val + 1) →
      Fresh s c (j.val + 1) →
      Fresh s' c (j.val + 1) ∨
      Base.Direct ((seen s).g "tpri") ((seen s).g "lent") ((seen s).cpu j) (j.val + 1)
        ((seen s).g "tepri" b)) :
    Base.HopN (Fresh s') (seen s') := by
  rw [hs]
  intro b j hi hon
  rcases h b j hi hon with d | ⟨c, w, hf⟩
  · exact Or.inl d
  · rcases hF b j c w hf with a | a
    · exact Or.inr ⟨c, w, a⟩
    · exact Or.inl a

set_option maxRecDepth 100000 in
/-- lend_walk2_epoch.lean's argument for the hop's invariant, of the
narrower witness. -/
theorem hopn_next (he : Ep s) (h : Base.HopN (Fresh s) (seen s)) (k : Fin n) (v : Nat) :
    Base.HopN (Fresh (step prog s k v)) (seen (step prog s k v)) := by
  have F := he.four
  have hlt := pc_lt F k
  by_cases h9 : (s.cpu k).pc = 259
  · have hs := seen_count s k v (Or.inl h9)
    have hpk : ((seen s).cpu k).pc = 34 := by rw [seen_cpu, seenC_pc, h9]; rfl
    have hself : (s.cpu k).l "self" = k.val + 1 := by
      have := (F.inv.cpu k).self (by omega)
      rw [F.inv.ids k, seen_cpu, seenC_self] at this; exact this
    refine hopn_stut h hs (fun b j c w hf => ?_)
    by_cases ej : j = k
    · right
      rw [ej]
      exact Base.Direct.of_out (by omega) (fun hq => by omega)
    · left
      by_cases e : c = k
      · rw [e]
        intro hq
        exfalso
        revert hq
        step_simp h9 prog_eq
        simp
      · have hne : j.val ≠ k.val := fun e' => ej (Fin.ext e')
        unfold Fresh
        rw [step_cpu_other prog s k c v e]
        have hep : (step prog s k v).g "ep" (j.val + 1) = s.g "ep" (j.val + 1) := by
          step_simp h9 prog_eq
          simp [Store.set_def, hself, hne]
        rw [hep]; exact hf
  by_cases h2 : (s.cpu k).pc = 262
  · have hs := seen_count s k v (Or.inr h2)
    refine hopn_stut h hs (fun b j c w hf => Or.inl ?_)
    by_cases e : c = k
    · rw [e] at w ⊢
      have ho : (s.cpu k).l "o" = j.val + 1 := by
        have := w.2.1
        rw [seen_cpu, seenC_o] at this; exact this
      intro _
      step_simp h2 prog_eq
      simp [ho]
    · exact hf.other v e (by omega)
  have h5 := pc_dead F k
  have hFa : ∀ c o, c ≠ k → Fresh s c o → Fresh (step prog s k v) c o :=
    fun c o hck hf => hf.other v hck h9
  have hFk : ∀ o, Fresh s k o → Fresh (step prog s k v) k o :=
    fun o hf => hf.self v hlt h9 h2 h5
  rcases seen_step s k v with e | e | ⟨hp, he', e⟩
  · refine hopn_stut h e (fun b j c w hf => Or.inl ?_)
    by_cases ec : c = k
    · rw [ec] at hf ⊢; exact hFk _ hf
    · exact hFa c _ ec hf
  · rw [e]
    refine Base.hopn_step F.inv F.cov F.lvl F.cnt F.ts h k v hFa hFk (fun hle o hq => ?_)
    exfalso
    have h1 := readE0_seen ((e0_keep k v hlt h2 h5).1 hq)
    have h3 : ((seen s).cpu k).pc = seenPc (s.cpu k).pc := rfl
    omega
  · rw [e]
    have hpk : ((seen s).cpu k).pc = 151 := by rw [seen_cpu, seenC_pc, hp]; rfl
    refine Base.hopn_leave h k hpk hFa (fun b o w hf => he' ?_)
    obtain ⟨_, w2, _, w4⟩ := w
    have hm : (s.cpu k).l "m" = (s.cpu k).l "l2" := by
      rcases w4 with a | a | a
      · omega
      · omega
      · have := a.2.2
        rw [seen_cpu, seenC_m, seenC_l2] at this; exact this
    have ho : (s.cpu k).l "o" = o := by
      rw [seen_cpu, seenC_o] at w2; exact w2
    rw [he.rd k hp hm, ho]
    exact (hf (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))).symm

/-! ### `Xa`, of `prog` -/

/-- `Xa` across a step that changes nothing `prog0` has: the state is
the same and the parameters have moved. -/
theorem xa_stut {F F' : Fin n → Nat → Prop} {T T' : Nat → Prop} {Lv Lv' : Fin n → Nat → Prop}
    {t : Sys n} (h : Base.Xa F T Lv t) (hT : ∀ x, T x → T' x)
    (hLv : ∀ c (j : Fin n), Lv' c (j.val + 1) → Base.RShape (t.g "on") (t.cpu c) (j.val + 1) →
      Lv c (j.val + 1))
    (hF : ∀ c (w : Fin n) b, Base.HopWit (t.g "on") (t.g "tepri") (t.cpu c) b (w.val + 1) →
      ((∃ q, Base.wants (t.cpu w) (t.g "tpri" (w.val + 1)) q) ∨ (t.cpu w).pc = 48) →
      F c (w.val + 1) → F' c (w.val + 1)) :
    Base.Xa F' T' Lv' t := by
  have hT' : ∀ x, ¬ T' x → ¬ T x := fun x a b => a (hT x b)
  refine ⟨h.pe, fun c j a b d => hT _ (h.owed c j a b d),
    fun c j a b d r => h.stands c j a (hT' _ b) (hLv c j d r) r, fun w a b => ?_⟩
  have old := h.ex w a (hT' _ b)
  have hop : ∀ q, ((∃ q, Base.wants (t.cpu w) (t.g "tpri" (w.val + 1)) q) ∨ (t.cpu w).pc = 48) →
      Base.Hopw F t (w.val + 1) q → Base.Hopw F' t (w.val + 1) q :=
    fun q hint ⟨b0, c, b1, b2, bi, bt, wt, f, p99⟩ =>
      ⟨b0, c, b1, b2, bi, bt, wt, hF c w b0 wt hint f, p99⟩
  exact ⟨old.bs, fun hp => (old.bk hp).imp id (hop _ (Or.inr hp)),
    fun q hq => (old.warr q hq).imp id (fun x => x.imp id (hop q (Or.inl ⟨q, hq⟩)))⟩

/-- A walker live after a step was live before it, at any pc but the
count's own, the walker's read of it, and the jump to the count. -/
theorem Live.back {c : Fin n} {o : Nat} (k : Fin n) (v : Nat) (F4 : Four (seen s))
    (h9 : (s.cpu k).pc ≠ 259) (h2 : (s.cpu k).pc ≠ 262) (h34 : (s.cpu k).pc ≠ 34)
    (h : Live (step prog s k v) c o) : Live s c o := by
  obtain ⟨h1, hc⟩ := h
  rw [ep_keep k v h9] at h1
  refine ⟨?_, fun j hj => ?_⟩
  · by_cases e : c = k
    · rw [e] at h1 ⊢
      rw [(e0_keep k v (pc_lt F4 k) h2 (pc_dead F4 k)).2] at h1; exact h1
    · rw [step_cpu_other prog s k c v e] at h1; exact h1
  · by_cases e : j = k
    · rw [e]; exact ⟨h34, h9⟩
    · have := hc j hj
      rw [step_cpu_other prog s k j v e] at this; exact this

set_option maxRecDepth 100000 in
/-- What the caller of `Base.xa_step` keeps, for a step of `prog`
that is, seen, a step of `prog0`. -/
theorem xh_of {W : Nat → Prop} (h : Ex s W) (k : Fin n) (v : Nat)
    (hns : stutPc (s.cpu k).pc = false) :
    Base.XH (Fresh s) (Fresh (step prog s k v)) W (waived s k W) (Live s) (Live (step prog s k v))
      (seen s) k := by
  have F4 := h.ep.four
  have hlt := pc_lt F4 k
  have hns' : (s.cpu k).pc ≠ 34 ∧ (s.cpu k).pc ≠ 259 ∧ (s.cpu k).pc ≠ 262 := by
    simp only [stutPc, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hns; omega
  have h5 := pc_dead F4 k
  have hsk : ((seen s).cpu k).pc = seenPc (s.cpu k).pc := rfl
  refine ⟨fun c o hck hf => hf.other v hck hns'.2.1, fun o hf => hf.self v hlt hns'.2.1 hns'.2.2 h5,
    fun hle o hq => ?_, fun c o hck hle hq => ?_, fun t a => ?_, fun hp => ?_, fun hp c hc hi => ?_,
    fun c o a => a.back k v F4 hns'.2.1 hns'.2.2 hns'.1, fun hp c a => ?_, fun hp => ?_⟩
  · exfalso
    have h1 := readE0_seen ((e0_keep k v hlt hns'.2.2 h5).1 hq)
    omega
  · exfalso
    rw [step_cpu_other prog s k c v hck] at hq
    have h1 := readE0_seen hq
    have h3 : ((seen s).cpu c).pc = seenPc (s.cpu c).pc := rfl
    omega
  · by_cases e : (s.cpu k).pc = 33 ∧ t = k.val + 1
    · exact Or.inr ⟨by rw [hsk, e.1]; rfl, e.2⟩
    · exact Or.inl (Or.inr (Or.inr ⟨a, e⟩))
  · have hp' : (s.cpu k).pc = 109 := seenPc_inj (by rw [← hsk]; exact hp) (by omega)
    rw [seen_inh, seen_cpu, seenC_x]
    exact Or.inl ⟨hp', rfl⟩
  · have hp' : (s.cpu k).pc = 33 := seenPc_inj (by rw [← hsk]; exact hp) (by omega)
    have hc' : (s.cpu c).pc = 110 := seenPc_inj (p := (s.cpu c).pc) hc (by omega)
    rw [seen_cpu, seenC_i] at hi
    exact Or.inr (Or.inl ⟨hp', rfl, c, hc', hi⟩)
  · have hp' : (s.cpu k).pc = 33 := seenPc_inj (by rw [← hsk]; exact hp) (by omega)
    have hpc : ((step prog s k v).cpu k).pc = 34 := by
      step_simp hp' prog_eq
      simp [upd_same]
    exact (a.2 k rfl).1 hpc
  · have hp' : (s.cpu k).pc = 162 := seenPc_inj (by rw [← hsk]; exact hp) (by omega)
    rw [seen_cpu, seenC_o]
    refine ⟨h.passed k (Or.inr (Or.inr hp')), fun j hj => ?_⟩
    have hoo := (F4.lvl.cpu k).oOn (Or.inr (Or.inr hp))
    have hl2 := (F4.inv.cpu k).l2Pos (by omega)
    have ho' : ((seen s).cpu k).l "o" = j.val + 1 := by rw [seen_cpu, seenC_o]; exact hj.symm
    rw [ho'] at hoo
    have hsj : ((seen s).cpu j).pc = seenPc (s.cpu j).pc := rfl
    have hnot : seenPc (s.cpu j).pc ≠ 34 := fun a => by
      have ha := (F4.inv.cpu j).asleepAbove
      rw [F4.inv.ids j] at ha
      have hl := (ha (by rw [hoo]; exact hl2)).2
      have hj1 : Base.Holds ((seen s).cpu j) (((seen s).cpu j).l "l") :=
        Base.holds_l ⟨by omega, by omega⟩
      have hk1 : Base.Holds ((seen s).cpu k) (((seen s).cpu k).l "l2") :=
        Base.holds_l2 (Or.inr (Or.inr (Or.inl hp)))
      rw [← hoo, hl] at hk1
      have := F4.inv.chains.one k j _ hk1 hj1
      rw [this] at hp; omega
    exact ⟨fun a => hnot (by rw [a]; rfl), fun a => hnot (by rw [a]; rfl)⟩

set_option maxRecDepth 100000 in
theorem xa_next {W : Nat → Prop} (h : Ex s W) (k : Fin n) (v : Nat) :
    Base.Xa (Fresh (step prog s k v)) (waived s k W) (Live (step prog s k v))
      (seen (step prog s k v)) := by
  have F4 := h.ep.four
  have hlt := pc_lt F4 k
  have h5 := pc_dead F4 k
  have hsk : ((seen s).cpu k).pc = seenPc (s.cpu k).pc := rfl
  have hW : (s.cpu k).pc ≠ 33 → ∀ x, W x → waived s k W x :=
    fun h33 x a => Or.inr (Or.inr ⟨a, fun b => h33 b.1⟩)
  by_cases hst : stutPc (s.cpu k).pc = true
  · rw [seen_stut s k v hst]
    have hst' : (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 151 ∨ (s.cpu k).pc = 259 ∨ (s.cpu k).pc = 261 ∨
        (s.cpu k).pc = 262 ∨ (s.cpu k).pc = 263 ∨ (s.cpu k).pc = 264 ∨ (s.cpu k).pc = 267 := by
      simp only [stutPc, Bool.or_eq_true, beq_iff_eq] at hst; omega
    by_cases h9 : (s.cpu k).pc = 259
    · -- the count: every walker's reading of this thread's count goes stale
      have hpk : ((seen s).cpu k).pc = 34 := by rw [hsk, h9]; rfl
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        have := (F4.inv.cpu k).self (by omega)
        rw [F4.inv.ids k, seen_cpu, seenC_self] at this; exact this
      have hepk : (step prog s k v).g "ep" (k.val + 1) = s.g "ep" (k.val + 1) + 1 := by
        step_simp h9 prog_eq
        simp [Store.set_def, hself]
      have hepo : ∀ j : Fin n, j ≠ k → (step prog s k v).g "ep" (j.val + 1) = s.g "ep" (j.val + 1) := by
        intro j ej
        have hne : j.val ≠ k.val := fun e' => ej (Fin.ext e')
        step_simp h9 prog_eq
        simp [Store.set_def, hself, hne]
      refine xa_stut h.xa (hW (by omega)) (fun c j a r => ?_) (fun c w b wt hint f => ?_)
      · have hck : c ≠ k := fun e => by
          rw [e] at r; have := r.pc; omega
        obtain ⟨a1, a2⟩ := a
        rw [step_cpu_other prog s k c v hck] at a1
        by_cases ej : j = k
        · exfalso
          rw [ej, hepk] at a1
          have hr := h.e0le c (rshape_read r)
          have ho : (s.cpu c).l "o" = k.val + 1 := by
            have := r.1; rw [seen_cpu, seenC_o, ej] at this; exact this
          rw [ho] at hr; omega
        · rw [hepo j ej] at a1
          refine ⟨a1, fun j' hj' => ?_⟩
          have hjj : j' = j := Fin.ext (by omega)
          have := a2 j' hj'
          rw [step_cpu_other prog s k j' v (by rw [hjj]; exact ej)] at this; exact this
      · by_cases ew : w = k
        · exfalso
          rw [ew] at hint
          rcases hint with ⟨q, hq⟩ | hq
          · unfold Base.wants at hq; omega
          · omega
        · by_cases e : c = k
          · rw [e]
            intro hq
            exfalso
            revert hq
            step_simp h9 prog_eq
            simp
          · unfold Fresh
            rw [step_cpu_other prog s k c v e, hepo w ew]; exact f
    by_cases h2 : (s.cpu k).pc = 262
    · -- the walker's read of the count
      have hpk : ((seen s).cpu k).pc = 133 := by rw [hsk, h2]; rfl
      refine xa_stut h.xa (hW (by omega)) (fun c j a r => ?_) (fun c w b wt hint f => ?_)
      · have hck : c ≠ k := fun e => by
          rw [e] at r; have := r.pc; omega
        obtain ⟨a1, a2⟩ := a
        rw [step_cpu_other prog s k c v hck, ep_keep k v h9] at a1
        refine ⟨a1, fun j' hj' => ?_⟩
        by_cases e : j' = k
        · rw [e]; omega
        · have := a2 j' hj'
          rw [step_cpu_other prog s k j' v e] at this; exact this
      · by_cases e : c = k
        · rw [e] at wt ⊢
          have ho : (s.cpu k).l "o" = w.val + 1 := by
            have := wt.2.1
            rw [seen_cpu, seenC_o] at this; exact this
          intro _
          step_simp h2 prog_eq
          simp [ho]
        · exact f.other v e h9
    by_cases h34 : (s.cpu k).pc = 34
    · -- the jump to the count: the thread has not counted
      have hpc : ((step prog s k v).cpu k).pc = 259 := by
        step_simp h34 prog_eq
        simp [upd_same]
      refine xa_stut h.xa (hW (by omega)) (fun c j a r => ?_)
        (fun c w b wt hint f => ?_)
      · obtain ⟨a1, a2⟩ := a
        have hjk : j ≠ k := fun e => (a2 j rfl).2 (by rw [e]; exact hpc)
        rw [ep_keep k v h9] at a1
        refine ⟨?_, fun j' hj' => ?_⟩
        · by_cases e : c = k
          · rw [e] at a1 ⊢
            rw [(e0_keep k v hlt h2 h5).2] at a1; exact a1
          · rw [step_cpu_other prog s k c v e] at a1; exact a1
        · have hjj : j' = j := Fin.ext (by omega)
          have := a2 j' hj'
          rw [step_cpu_other prog s k j' v (by rw [hjj]; exact hjk)] at this; exact this
      · by_cases e : c = k
        · rw [e] at f ⊢; exact f.self v hlt h9 h2 h5
        · exact f.other v e h9
    · refine xa_stut h.xa (hW (by omega)) (fun c j a _ => a.back k v F4 h9 h2 h34)
        (fun c w b wt hint f => ?_)
      by_cases e : c = k
      · rw [e] at f ⊢; exact f.self v hlt h9 h2 h5
      · exact f.other v e h9
  · have hns : stutPc (s.cpu k).pc = false := by simpa using hst
    have hns' : (s.cpu k).pc ≠ 34 ∧ (s.cpu k).pc ≠ 259 ∧ (s.cpu k).pc ≠ 262 := by
      simp only [stutPc, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hns; omega
    have hP : Base.Pre (Fresh s) (seen s) := ⟨F4.inv, F4.cov, F4.lvl, F4.cnt, F4.ts, h.hopn⟩
    by_cases h65 : (s.cpu k).pc = 265
    · rcases seen_step s k v with e | e | ⟨hp, he', e⟩
      · rw [e]
        refine xa_stut h.xa (hW (by omega)) (fun c j a _ => a.back k v F4 hns'.2.1 hns'.2.2 hns'.1)
          (fun c w b wt hint f => ?_)
        by_cases ec : c = k
        · rw [ec] at f ⊢; exact f.self v hlt hns'.2.1 hns'.2.2 h5
        · exact f.other v ec hns'.2.1
      · rw [e]; exact Base.xa_step hP h.xa k (xh_of h k v hns) v
      · rw [e]
        have hpk : ((seen s).cpu k).pc = 151 := by rw [hsk, hp]; rfl
        refine Base.xa_leave h.xa k hpk (fun c o hck hf => hf.other v hck hns'.2.1) (hW (by omega))
          (fun c o a => a.back k v F4 hns'.2.1 hns'.2.2 hns'.1) (fun b o w hf => he' ?_)
        obtain ⟨_, w2, _, w4⟩ := w
        have hm : (s.cpu k).l "m" = (s.cpu k).l "l2" := by
          rcases w4 with a | a | a
          · omega
          · omega
          · have := a.2.2
            rw [seen_cpu, seenC_m, seenC_l2] at this; exact this
        have ho : (s.cpu k).l "o" = o := by
          rw [seen_cpu, seenC_o] at w2; exact w2
        rw [h.ep.rd k hp hm, ho]
        exact (hf (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))).symm
    · rw [seen_match s k v hlt hns h65]
      exact Base.xa_step hP h.xa k (xh_of h k v hns) v

/-! ## Every run -/

theorem ex_init (hn : n ≤ NTHREADS) : Ex (init n) (fun _ => False) :=
  ⟨ep_init hn, by rw [seen_init]; exact Base.hopn_init, fun c hc => by simp [init, readE0] at hc,
    fun c hc => by simp [init, pastCmp] at hc, by rw [seen_init]; exact Base.xa_init⟩

theorem ex_step {W : Nat → Prop} (h : Ex s W) (k : Fin n) (v : Nat) :
    Ex (step prog s k v) (waived s k W) :=
  ⟨ep_step h.ep k v, hopn_next h.ep h.hopn k v, h.e0le.step h.ep.four k v,
    h.passed.step h.ep.rd h.ep.four k v, xa_next h k v⟩

/-- **The seventh invariant**, of every run of the walk. -/
theorem ex_run {W : Nat → Prop} (hn : n ≤ NTHREADS) (h : Run s W) : Ex s W := by
  induction h with
  | start => exact ex_init hn
  | next k v _ ih => exact ex_step ih k v

/-- The invariant gives E1 of the threads not marked: a warrant is
the base, a turnstile's level, a lender counting, or a walker hopping
with a turnstile that lends better than the thread is queued. -/
theorem e1_of_ex {W : Nat → Prop} (h : Ex s W) : E1W s W := by
  intro w ⟨hon, hlo, hhi⟩ hW
  have hwq : Base.wants ((seen s).cpu w) ((seen s).g "tpri" (w.val + 1)) (s.g "tpri" (w.val + 1)) := by
    rw [seen_tpri]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hlo, hhi, rfl⟩)))
  rcases (h.xa.ex w (by rw [seen_on]; exact hon) hW).warr _ hwq with
    a | ⟨c, ca, ct, _⟩ | ⟨b, c, b1, b2, bi, bt, wt, _, p99⟩
  · refine Or.inl ?_
    unfold Base.Warranted at a ⊢
    rw [seen_base, seen_inh, seen_tepri] at a; exact a
  · refine Or.inr (Or.inl ⟨c, ?_, ?_⟩)
    · have := seenPc_jA (p := (s.cpu c).pc) ca
      omega
    · rw [seen_cpu, seenC_t] at ct; exact ct
  · refine Or.inr (Or.inr ⟨⟨c, p99, ?_, ?_⟩, fun hb => ?_⟩)
    · have := wt.win.2.1
      rw [seen_cpu, seenC_pc] at this; exact this
    · have := wt.2.1
      rw [seen_cpu, seenC_o] at this; exact this
    · rw [seen_inh] at bi
      rw [seen_tepri] at bt
      have := hb.2 b b1 b2 bi
      omega

/-- **E1 of every thread no waive has taken a loan from since it
enrolled**, of every run of the walk. -/
theorem e1_run {W : Nat → Prop} (hn : n ≤ NTHREADS) (h : Run s W) : E1W s W :=
  e1_of_ex (ex_run hn h)

/-- So, at the end of a run that leaves no thread marked, E1. -/
theorem e1_unwaived {W : Nat → Prop} (hn : n ≤ NTHREADS) (h : Run s W) (hW : ∀ t, ¬ W t) : E1 s :=
  fun w hq => e1_run hn h w hq (hW _)

/-! ## Under x86-TSO

The walk has no plain store (`prog_storeFree`), so a state x86-TSO
reaches has empty buffers and is the state SC reaches by the same
instructions: the marks are those of that run. -/

/-- A run under x86-TSO, with its marks. A flush marks nothing. -/
inductive RunT : SysT n → (Nat → Prop) → Prop
  | start : RunT (initT n) (fun _ => False)
  | exec {T : SysT n} {W : Nat → Prop} (k : Fin n) (v : Nat) :
      RunT T W → RunT (stepT prog T k v) (waived T.toSC k W)
  | flush {T : SysT n} {W : Nat → Prop} (k : Fin n) : RunT T W → RunT (flushT T k) W

theorem RunT.run {T : SysT n} {W : Nat → Prop} (h : RunT T W) :
    Run T.toSC W ∧ ∀ j, T.buf j = [] := by
  induction h with
  | start => exact ⟨Run.start, fun _ => rfl⟩
  | exec k v _ ih =>
    obtain ⟨hr, hb⟩ := ih
    obtain ⟨he, hb'⟩ := stepT_nil prog_storeFree _ k v hb
    exact ⟨by rw [he]; exact Run.next k v hr, hb'⟩
  | @flush T' W' k _ ih =>
    obtain ⟨hr, hb⟩ := ih
    rw [flushT_nil T' k (hb k)]
    exact ⟨hr, hb⟩

theorem e1_run_tso {T : SysT n} {W : Nat → Prop} (hn : n ≤ NTHREADS) (h : RunT T W) :
    E1W T.toSC W :=
  e1_run hn h.run.1

theorem e1_unwaived_tso {T : SysT n} {W : Nat → Prop} (hn : n ≤ NTHREADS) (h : RunT T W)
    (hW : ∀ t, ¬ W t) : E1 T.toSC :=
  e1_unwaived hn h.run.1 hW

/-- info: 'Concurrency.LendWalk2.ex_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ex_run
/-- info: 'Concurrency.LendWalk2.e1_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1_run
/-- info: 'Concurrency.LendWalk2.e1_unwaived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1_unwaived
/-- info: 'Concurrency.LendWalk2.e1_run_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1_run_tso
/-- info: 'Concurrency.LendWalk2.e1_unwaived_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms e1_unwaived_tso

end Concurrency.LendWalk2
