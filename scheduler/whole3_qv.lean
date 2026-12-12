-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_qt
import scheduler.root_live3

/-!
# scheduler/whole3_qv.lean

The third family's twin of scheduler/whole2_qv.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

scheduler/root_live3.lean's root guarantee, of the loop with requeues
beside it (PLAN.md, row B1b, G7), on the joined system of scheduler/
whole3_qa.lean: a run queue is not left with a thread on it, its CPU
claiming none.

The schedules are scheduler/whole3_qt.lean's, with root_live3's one
clause more (`Whole3Q.sched TS`: an online count of at least 1). The
goal is root_live3's, of the loop's half of the state: `Starved d q`,
queue `q` has a head that is not 0 and CPU `d` is not just past its
claim. A requeue moves a thread from one level of its queue to
another, and between its unlink and its link the thread is on neither;
so a queue's only thread in mid-move leaves all four heads 0 for those
steps and the goal is then not pending, as it is not when another
CPU's pick has emptied the queue. While the goal is pending:

* `Whole3Q.claim_bounded`: those `d` waits on, CPUs and agents, take
  at most `LIVE_MAX (n + m) TS = 2 * SCHED_MAX (n + m) + TS + WORK (n +
  m) + 1` steps between them. `claim_from_work`, `claim_in_pass`: `TS
  + WORK (n + m) + 1 + SCHED_MAX (n + m)` from outside `schedule`,
  `SCHED_MAX (n + m)` from a pass that has the queue's round ahead.
* `Whole3Q.claim_fair`: `F` times as many steps of all, where every
  CPU and every agent moves in every `F`.
* `Whole3Q.claimed_running`, `Whole3Q.pick_best`: what a claim is, as
  in root_live3.

What is new beside root_live3's proofs (generated from its text, the
agents a parameter) is that an agent's step leaves standing what a
CPU's scan has read (`scan_agent`): a requeue stores a head only
inside the section of its own queue (whole3_ql's `AStep.qh`), and a
CPU and an agent are never inside sections of one queue (`QI.excl`).
So the scan of the queue's round still does not come back empty-handed
while the queue has a head.

## Of the loop before, with no limit (Linear PEB-726)

Since the pick is limited by level this module's theorems are of
scheduler/whole3.lean's loop under ONE MORE CLAUSE of the schedule's
discipline: the limit that loop chooses at its pick (pc 137, `choose
lw`) is the last level, 3 (scheduler/root_live3.lean, `sched`;
whole3_qv.lean's for the system with requeues). That clause is what
makes whole3 the old loop, whose pick scans every level; the
statements are word for word what they were. The kernel's loop is
scheduler/whole4.lean's, which computes the limit from its running
thread; its theorems are root_live4.lean's, whole4_prio.lean's and
the whole4_j family's, and nothing here is of it.
-/

set_option warningAsError true
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole3Q
open Model Scheduler.Whole3

variable {n m : Nat} {s : Sys n} {ag : Fin m → Cpu}
variable {x y : Joint n m} {a : Sys n} {Q : Nat → List Nat} {L : Lists n}

/-! ## The discipline -/

/-- The tick, and an online count of at least 1, of the joined
system; and scheduler/root_live3.lean's clause since the pick is
limited by level (Linear PEB-726): the limit this program chooses
(pc 137) is the last level, so its pick scans every level. -/
def sched (TS : Nat) : Actors.Pace (Joint n m) (Actor n m) (Clock n) where
  ok c x b v := (tick TS : Actors.Pace (Joint n m) (Actor n m) (Clock n)).ok c x b v ∧
    (∀ k, b = .inl k → (x.p.cpu k).pc = 118 → 1 ≤ v ∧ v < 5) ∧
    (∀ k, b = .inl k → (x.p.cpu k).pc = 137 → v = 3)
  next := (tick TS : Actors.Pace (Joint n m) (Actor n m) (Clock n)).next

/-- The discipline stops no CPU and no agent. -/
theorem sched_total (TS : Nat) (c : Clock n) (x : Joint n m) (b : Actor n m) :
    ∃ v c', (sched TS : Actors.Pace (Joint n m) (Actor n m) (Clock n)).ok c x b v ∧
      (sched TS : Actors.Pace (Joint n m) (Actor n m) (Clock n)).next c x b v c' :=
  by
  by_cases hp : ∃ k, b = .inl k ∧ (x.p.cpu k).pc = 137
  · obtain ⟨k, rfl, hk⟩ := hp
    exact ⟨3, fun d => c d + 1,
      ⟨fun _ _ _ _ => by decide, fun k' e h => by cases e; omega, fun _ _ _ => rfl⟩,
      fun d => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩
  · exact ⟨2, fun d => c d + 1,
      ⟨fun _ _ _ _ => by decide, fun _ _ _ => by decide, fun k e h => absurd ⟨k, e, h⟩ hp⟩,
      fun d => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩

/-- A run this discipline allows is one the tick's allows, so
scheduler/whole3_qt.lean's theorems hold of it. -/
theorem sched_reach {TS : Nat} {c0 c : Clock n}
    (hr : Actors.PReach jstep (sched TS) c0 (jinit n m) c x) :
    Actors.PReach jstep (tick TS) c0 (jinit n m) c x := by
  induction hr with
  | refl => exact .refl
  | next b v _ hok hnx ih => exact ih.next b v hok.1 hnx

/-! ## A CPU's index, its `me`, the pick's locals, what the scan has found empty -/
theorem id_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Actors.Reach jstep (jinit n m) x) (k : Fin n) :
    (x.p.cpu k).id = k.val := by
  induction h with
  | refl => rfl
  | @next x b v hr ih =>
    cases b with
    | inl j => show ((step prog x.p j v).cpu k).id = k.val; rw [step_id]; exact ih
    | inr j =>
      obtain ⟨a, Q, L, hq, -⟩ := good_reach hn hr
      rw [(agent_step hq j v).cpu]; exact ih

theorem me_step {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 249) (h : MeOK (s.cpu k)) : MeOK ((step prog s k v).cpu k) := by
  intro hr
  rw [step_id]
  rcases coverMe _ hlt with hm | hp | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblMe hm
    simp only [chkMe, Bool.and_eq_true] at hchk
    have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
      have := hchk.1; rw [e] at this; simp [Instr.plain] at this
    by_cases hin : 18 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 191
    · have hd := hchk.2
      simp only [hin, and_self, ↓reduceIte, bne_iff_ne, ne_eq] at hd
      rw [step_keeps_local prog s k v hins hsw hd]
      exact h ⟨hin.1, by omega⟩
    · have hd := hchk.2
      simp only [hin, ↓reduceIte, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hd
      have := hd _ (step_pc_succs (v := v) hins hchk.1)
      omega
  · step_simp hp prog_eq with [progL]; simp [upd_apply]
  · have hl : ((step prog s k v).cpu k).l "me" = (s.cpu k).l "me" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    rw [hl]; exact h (by omega)
  · have := hG.land k v hp; omega

theorem me_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Actors.Reach jstep (jinit n m) x) (k : Fin n) :
    MeOK (x.p.cpu k) := by
  induction h with
  | refl => intro hr; simp [jinit, init] at hr
  | @next x b v hr ih =>
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr
    cases b with
    | inl j =>
      show MeOK ((step prog x.p j v).cpu k)
      by_cases hjk : k = j
      · subst hjk
        exact me_step hG k v (pc_lt hn hr k) ih
      · rw [step_cpu_other prog x.p j k v hjk]; exact ih
    | inr j => rw [(agent_step hq j v).cpu]; exact ih

theorem pick_step {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 249) (hme : MeOK (s.cpu k))
    (hv : (s.cpu k).pc = 118 → 1 ≤ v ∧ v < 5) (h : PickOK (s.cpu k)) :
    PickOK ((step prog s k v).cpu k) := by
  rcases coverPick _ hlt with hm | hr | hr | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblPick hm
    simp only [chkPick, Bool.and_eq_true] at hchk
    have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
      have := hchk.1; rw [e] at this; simp [Instr.plain] at this
    have hpc := step_pc_succs (v := v) hins hchk.1
    by_cases hin : 129 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 160
    · have hd := hchk.2
      simp only [hin, and_self, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
        List.all_eq_true, decide_eq_true_eq] at hd
      obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hd
      have e1 := step_keeps_local prog s k v hins hsw d1
      have e2 := step_keeps_local prog s k v hins hsw d2
      have e3 := step_keeps_local prog s k v hins hsw d3
      have hr' := d4 _ hpc
      have hid := step_id s k k v
      exact ⟨fun _ => by omega, fun _ => by rw [e3]; exact h.lim (by omega), fun _ => by omega,
        fun _ hh => by rw [e1, hid]; exact h.q0 (by omega) (Or.inr (by rw [← e2]; omega)),
        fun _ hh => by rw [e1, hid]; exact h.q1 (Or.inl (by omega)) (by rw [← e2]; exact hh),
        fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hd := hchk.2
      simp only [hin, ↓reduceIte, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hd
      have := hd _ hpc
      exact PickOK.out (by omega)
  · pc_cases (s.cpu k).pc : 118 .. 129 with hp
    · omega
    · have hv' := hv hp   -- 118
      have hv2 := hv'.2
      pk2_k hp
    · pk2_k hp   -- 119
    · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- 120
      · pk2_k hp
      · pk2_k hp
    · pk2_k hp   -- 121
    · pk2_k hp   -- 122
    · pk2_k hp   -- 123
    · have hm6 := hme (by omega)   -- 124
      pk2_k hp
    · pk2_k hp   -- 125
    · pk2_k hp   -- 126
    · by_cases hc : (s.cpu k).l "rnd" < (s.cpu k).l "lim"   -- 127
      · pk2_k hp
      · have : ((step prog s k v).cpu k).pc = 168 := by
          step_simp hp prog_eq with [progL]; simp [upd_apply, hc]
        exact PickOK.out (by omega)
    · by_cases hc : (s.cpu k).l "next" = 0   -- 128
      · pk2_k hp
      · pk2_k hp
    · omega
  · pc_cases (s.cpu k).pc : 161 .. 168 with hp
    · omega
    · pk2_k hp   -- 161
    · by_cases hc : (s.cpu k).l "rnd" = 1   -- 162
      · pk2_k hp
      · pk2_k hp
    · have hm6 := hme (by omega)   -- 163
      pk2_k hp
    · pk2_k hp   -- 164
    · pk2_k hp   -- 165
    · pk2_k hp   -- 166
    · pk2_k hp   -- 167
    · omega
  · have : ((step prog s k v).cpu k).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact PickOK.out (by omega)
  · have := hG.land k v hp
    exact PickOK.out (by omega)

/-- The loop's locals, on every schedule the discipline allows. -/
theorem pick_reach (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {c0 c : Clock n}
    (h : Actors.PReach jstep (sched TS) c0 (jinit n m) c x) (k : Fin n) : PickOK (x.p.cpu k) := by
  induction h with
  | refl => exact PickOK.out (by simp [jinit, init])
  | @next c c' x b v hr hok _ ih =>
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr.reach
    cases b with
    | inl j =>
      show PickOK ((step prog x.p j v).cpu k)
      by_cases hjk : k = j
      · subst hjk
        exact pick_step hG k v (pc_lt hn hr.reach k) (me_reach hn hr.reach k) (hok.2.1 k rfl) ih
      · rw [step_cpu_other prog x.p j k v hjk]; exact ih
    | inr j => rw [(agent_step hq j v).cpu]; exact ih

/-- root_live3's `lw_step`, of this system's `Good`. -/
theorem lw_step {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 249) (hv : (s.cpu k).pc = 137 → v = 3) (h : Lw3 (s.cpu k)) :
    Lw3 ((step prog s k v).cpu k) := by
  rcases coverLw _ hlt with hm | hp | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblLw hm
    simp only [chkLw, Bool.and_eq_true] at hchk
    have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
      have := hchk.1; rw [e] at this; simp [Instr.plain] at this
    have hpc := step_pc_succs (v := v) hins hchk.1
    by_cases hin : 138 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 154
    · have hd := hchk.2
      simp only [hin, and_self, ↓reduceIte, bne_iff_ne, ne_eq] at hd
      intro _
      rw [step_keeps_local prog s k v hins hsw hd]
      exact h (by omega)
    · have hd := hchk.2
      simp only [hin, ↓reduceIte, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hd
      have := hd _ hpc
      intro hh; omega
  · have hv3 := hv hp
    subst hv3
    step_simp hp prog_eq with [progL]
    intro _
    simp [upd_apply]
  · have : ((step prog s k v).cpu k).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    intro hh; omega
  · have := hG.land k v hp
    intro hh; omega

/-- The limit is the last level, on every schedule the discipline
allows. -/
theorem lw_reach (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {c0 c : Clock n}
    (h : Actors.PReach jstep (sched TS) c0 (jinit n m) c x) (k : Fin n) : Lw3 (x.p.cpu k) := by
  induction h with
  | refl => intro hh; simp [jinit, init] at hh
  | @next c c' x b v hr hok _ ih =>
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr.reach
    cases b with
    | inl j =>
      show Lw3 ((step prog x.p j v).cpu k)
      by_cases hjk : k = j
      · subst hjk
        exact lw_step hG k v (pc_lt hn hr.reach k) (hok.2.2 k rfl) ih
      · rw [step_cpu_other prog x.p j k v hjk]; exact ih
    | inr j => rw [(agent_step hq j v).cpu]; exact ih

/-- A head is written only by a CPU inside its queue's lock section. -/
theorem qhead_frame {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (k : Fin n) (v : Nat) (i : Nat)
    (hi : ∀ i', crIdx (s.cpu k) i' → i ≠ i') :
    (step prog s k v).g "qhead" i = s.g "qhead" i := by
  by_cases hlt : (s.cpu k).pc < 249
  · have hq := hJ.cpu k
    rcases coverQh _ hlt with hm | hp | hp | hp | hp
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblQh hm
      refine step_g_frame prog s k v hins (fun r hr hrx => ?_)
      simp only [chkQh, hr, bne_iff_ne, ne_eq] at hchk
      exact hchk hrx.1.symm
    · have hne := hi _ (hq.cr_ei (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
    · have hne := hi _ (hq.cr_ei (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
    · have hne := hi _ ((hq.fnd (by omega)).cr (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
    · have hne := hi _ (hq.cr_ei (by omega))
      step_simp hp prog_eq with [progL]
      simp [Store.set_def, hne]
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    simp only [step, hnone]

/-- The scan's own steps. -/
theorem scan_own {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 249) (h : ScanOK s.g (s.cpu k)) :
    ScanOK (step prog s k v).g ((step prog s k v).cpu k) := by
  have hq := hG.jq.cpu k
  rcases coverScan _ hlt with hm | hr | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblScan hm
    simp only [chkScan, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
    have := hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
    exact ScanOK.out (by omega)
  · pc_cases (s.cpu k).pc : 136 .. 156 with hp
    · omega
    · step_simp hp prog_eq with [progL]   -- 136
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun _ => by simp [upd_apply]⟩
    · have h0 := h.p0 hp   -- 137
      step_simp hp prog_eq with [progL]
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply, h0] at hj, fun h1 => by simp [hp] at h1⟩
    · have hs := hq.scan (Or.inr (Or.inl hp))   -- 138
      have he := h.emp
      simp [low, hp] at he
      by_cases hc : (s.cpu k).l "pp" < 4
      · by_cases hw : (s.cpu k).l "pp" < (s.cpu k).l "lw" + 1
        · -- on: nothing found yet, or the scan's first test
          step_simp hp prog_eq with [progL]
          refine ⟨fun j hj4 hjl => ?_, ?_⟩
          · simp [low, hp, upd_apply, hc, hw] at hjl ⊢
            have hpp : (s.cpu k).l "pp" ≠ 0 := by omega
            have hn0 : (s.cpu k).l "next" = 0 := by
              rcases hs with (h1 | h1) | h1
              · exact h1
              · have := h1.2.1; omega
              · exact absurd h1.2 hpp
            have := he j hj4; simp [hpp, hn0] at this; exact this hjl
          · simp [upd_apply, hp, hc, hw]
        · -- out at the limit: the levels read are those up to it
          have hpp : (s.cpu k).l "pp" ≠ 0 := by omega
          step_simp hp prog_eq with [progL]
          refine ⟨fun j hj4 hjl => ?_, ?_⟩
          · simp [low, hp, upd_apply, hc, hw] at hjl ⊢
            have := he j hj4
            by_cases hn0 : (s.cpu k).l "next" = 0
            · simp [hpp, hn0] at this hjl; exact this (by omega)
            · simp [hpp, hn0] at this hjl; exact this hjl
          · simp [upd_apply, hp, hc, hw]
      · have hpp : (s.cpu k).l "pp" ≠ 0 := by omega
        step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          have := he j hj4
          by_cases hn0 : (s.cpu k).l "next" = 0
          · simp [hpp, hn0] at this hjl; exact this (by omega)
          · simp [hpp, hn0] at this hjl; exact this hjl
        · simp [upd_apply, hp, hc]
    · sc2_k hp   -- 139
    · sc2_k hp   -- 140
    · have h1 := hq.piEq (Or.inr (Or.inl hp))   -- 141
      have h2 := hq.hdEq (Or.inl hp)
      have he := h.emp
      simp [low, hp] at he
      by_cases hc : (s.cpu k).l "next" = 0
      · step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          by_cases hj : j < (s.cpu k).l "pp"
          · exact he j hj4 hj
          · have e : j = (s.cpu k).l "pp" := by omega
            rw [e, ← h1, h2, hc]
        · simp [upd_apply, hp, hc]
      · step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          exact he j hj4 hjl
        · simp [upd_apply, hp, hc]
    · sc2_k hp   -- 142
    · have h1 := hq.lv hp   -- 143
      sc2_k hp
    · have h1 := hq.nz (Or.inr (Or.inr (Or.inl hp)))   -- 144
      sc2_k hp
    · have h1 := hq.z hp   -- 145
      sc2_k hp
    · have he := h.emp   -- 146
      simp [low, hp] at he
      step_simp hp prog_eq with [progL]
      refine ⟨fun j hj4 hjl => ?_, ?_⟩
      · simp [low, hp, upd_apply] at hjl ⊢
        refine he j hj4 ?_
        by_cases h0 : (s.cpu k).l "pp" = 0 <;> simp [h0] at hjl <;> exact hjl
      · simp [upd_apply, hp]
    · have he := h.emp   -- 147
      simp [low, hp] at he
      by_cases hc : (s.cpu k).l "next" = 0
      · step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          have := he j hj4; simp [hc] at this; exact this (by omega)
        · simp [upd_apply, hp, hc]
      · step_simp hp prog_eq with [progL]
        refine ⟨fun j hj4 hjl => ?_, ?_⟩
        · simp [low, hp, upd_apply, hc] at hjl ⊢
          have := he j hj4; simp [hc] at this; exact this hjl
        · simp [upd_apply, hp, hc]
    · sc2_k hp   -- 148
    · step_simp hp prog_eq with [progL]   -- 149
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · by_cases hc : (s.cpu k).l "nx" = 0   -- 150
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
    · step_simp hp prog_eq with [progL]   -- 151
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · step_simp hp prog_eq with [progL]   -- 152
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · step_simp hp prog_eq with [progL]   -- 153
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply] at hj, fun h1 => by simp [hp] at h1⟩
    · have h1 := hq.nz (by omega)   -- 154
      step_simp hp prog_eq with [progL]
      exact ⟨fun j _ hj => by simp [low, hp, upd_apply, h1] at hj, fun h1 => by simp [hp] at h1⟩
    · by_cases hc : (s.cpu k).l "next" = 0   -- 155
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
      · step_simp hp prog_eq with [progL]
        exact ⟨fun j _ hj => by simp [low, hp, upd_apply, hc] at hj,
          fun h1 => by simp [hp, upd_apply, hc] at h1⟩
    · omega
  · have : ((step prog s k v).cpu k).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    exact ScanOK.out (by omega)
  · have := hG.land k v hp
    exact ScanOK.out (by omega)

/-- Another CPU's step: it is not in this queue's lock section, so it
writes none of this queue's heads. -/
theorem scan_other {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (c k : Fin n) (hck : c ≠ k) (v : Nat)
    (h : ScanOK s.g (s.cpu c)) : ScanOK (step prog s k v).g (s.cpu c) := by
  refine ⟨fun j hj4 hjl => ?_, h.p0⟩
  have hpc : 138 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 155 := by
    apply Classical.byContradiction
    intro hn
    rw [low_out hn] at hjl
    omega
  have hcr : crIdx (s.cpu c) ((s.cpu c).l "q" * 4 + j) := by
    refine ⟨by unfold inCrit; omega, j, hj4, ?_⟩
    have e : lq (s.cpu c) = (s.cpu c).l "q" := by unfold lq; split <;> first | rfl | omega
    rw [e]
  rw [qhead_frame hJ k v _ (fun i' hk => hJ.cr_ne hck hcr hk)]
  exact h.emp j hj4 hjl

/-- An agent's step: it stores a head only inside the section of its
own queue, where no CPU's scan is. -/
theorem scan_agent (hq : QI x a Q L) {j : Fin m} (hA : AStep x j y) (c : Fin n)
    (h : ScanOK x.p.g (x.p.cpu c)) : ScanOK y.p.g (x.p.cpu c) := by
  refine ⟨fun i hi4 hil => ?_, h.p0⟩
  have hpc : 138 ≤ (x.p.cpu c).pc ∧ (x.p.cpu c).pc ≤ 155 := by
    apply Classical.byContradiction
    intro hn
    rw [low_out hn] at hil
    omega
  have hcr : inCrit (x.p.cpu c) := by unfold inCrit; omega
  have e : lq (x.p.cpu c) = (x.p.cpu c).l "q" := by unfold lq; split <;> first | rfl | omega
  rcases hA.qh ((x.p.cpu c).l "q" * 4 + i) with hsame | ⟨hjc, p', hp', hidx⟩
  · rw [hsame]; exact h.emp i hi4 hil
  · exact absurd (e.trans (idx_inj hi4 hp' hidx).1) (hq.excl hcr hjc)

/-- **What the scan has read as empty is empty**, in every reachable
state, for as long as it holds the queue's lock. -/
theorem scan_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Actors.Reach jstep (jinit n m) x)
    (c : Fin n) : ScanOK x.p.g (x.p.cpu c) := by
  induction h with
  | refl => exact ScanOK.out (by simp [jinit, init])
  | @next x b v hr ih =>
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr
    cases b with
    | inl j =>
      show ScanOK (step prog x.p j v).g ((step prog x.p j v).cpu c)
      by_cases hjc : c = j
      · subst hjc
        exact scan_own hG c v (pc_lt hn hr c) ih
      · rw [step_cpu_other prog x.p j c v hjc]
        exact scan_other hG.jq c j hjc v ih
    | inr j =>
      have hA := agent_step hq j v
      have hc : (jstep x (.inr j) v).p.cpu c = x.p.cpu c := by rw [hA.cpu]
      rw [hc]
      exact scan_agent hq hA c ih

/-- **A pass that has the queue's round ahead claims.** While the queue
has a thread, a step of `d` from such a state leads to another, or to
the claim: the round is not skipped (two rounds at least), and its
scan, under the queue's lock, does not come back empty-handed. -/
theorem will_step {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (d : Fin n) (v : Nat) (pin : Bool)
    (hid : (s.cpu d).id = d.val) (hpk : PickOK (s.cpu d)) (hsc : ScanOK s.g (s.cpu d))
    (hlw : Lw3 (s.cpu d))
    (hB : Busy (qOf d pin) s) (hA : willClaim pin (s.cpu d)) :
    ((s.cpu d).pc = 156 ∧ Claimed d (step prog s d v)) ∨
      willClaim pin ((step prog s d v).cpu d) := by
  have hq := hJ.cpu d
  have hr : 70 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 167 := by unfold willClaim at hA; omega
  rcases coverWill _ (by omega) hr.1 with hm | hw | hw
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblWill hm
    simp only [chkWill, Bool.and_eq_true] at hchk
    have hpc := step_pc_succs (v := v) hins hchk.1
    refine Or.inr ?_
    by_cases h113 : (s.cpu d).pc ≤ 125
    · have hd := hchk.2
      simp only [h113, ↓reduceIte, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
      exact Or.inl (hd _ hpc)
    · have hd := hchk.2
      simp only [h113, ↓reduceIte, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne, ne_eq] at hd
      have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
        have := hchk.1; rw [e] at this; simp [Instr.plain] at this
      have e := step_keeps_local prog s d v hins hsw hd.1
      have hp' := hd.2 _ hpc
      have hin : 129 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 154 := by
        have := List.mem_filter.1 hm
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
        omega
      unfold willClaim at hA ⊢
      rw [e]
      refine Or.inr ⟨by omega, by omega, Or.inl hp', ?_⟩
      rcases hA with hA | ⟨-, -, -, hA⟩
      · omega
      · rcases hA with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2, hp'.2⟩
        · refine Or.inr ⟨h1, ?_⟩
          rcases h2 with h2 | ⟨h2, -⟩
          · exact Or.inl h2
          · exact Or.inr ⟨h2, Or.inl hp'.2⟩
  · pc_cases (s.cpu d).pc : 126 .. 129 with hp
    · omega
    · have h0 := hpk.nx0 (by omega)   -- 126
      wl2_k hp
    · have hl := hpk.lim (by omega)   -- 127
      have hlt : (s.cpu d).l "rnd" < (s.cpu d).l "lim" := by
        unfold willClaim at hA; omega
      wl2_k hp
    · have h0 : (s.cpu d).l "next" = 0 := by   -- 128
        unfold willClaim at hA; omega
      wl2_k hp
    · omega
  · pc_cases (s.cpu d).pc : 155 .. 168 with hp
    · omega
    · by_cases hc : (s.cpu d).l "next" = 0   -- 155
      · -- the scan found nothing: then this was not the queue's round
        have hl := hlw (by omega)
        have hlow : low (s.cpu d) = 4 := by simp [low, hp, hc, hl]
        have hnq : (s.cpu d).l "q" ≠ qOf d pin := fun e => by
          obtain ⟨j, hj, hne⟩ := hB
          rw [← e] at hne
          exact hne (hsc.emp j hj (by rw [hlow]; exact hj))
        have hq0 := hpk.q0 (by omega)
        have hq1 := hpk.q1 (Or.inl (by omega))
        have hpin : pin = false ∧ (s.cpu d).l "rnd" = 0 := by
          unfold willClaim at hA
          unfold qOf at hnq
          cases pin
          · simp at hnq
            refine ⟨rfl, ?_⟩
            rcases hA with hA | ⟨-, -, -, hA⟩
            · omega
            · simp at hA
              rcases hA with h0 | ⟨h1, -⟩
              · exact h0
              · exact absurd (by rw [hq1 h1, hid]) hnq
          · simp at hnq
            rcases hA with hA | ⟨-, -, -, hA⟩
            · omega
            · simp at hA
              exact absurd (by rw [hq0 (Or.inr hA.1), hid]) hnq
        obtain ⟨hp1, hr0⟩ := hpin
        subst hp1
        refine Or.inr ?_
        step_simp hp prog_eq with [progL]
        simp [willClaim, hp, upd_apply, hc, hr0]
      · wl2_k hp
    · have hnz := hq.nz (by omega)   -- 156
      refine Or.inl ⟨hp, ?_⟩
      unfold Claimed
      step_simp hp prog_eq with [progL]
      simp [upd_apply, hp, hnz]
    · wl2_k hp   -- 157
    · wl2_k hp   -- 158
    · wl2_k hp   -- 159
    · wl2_k hp   -- 160
    · wl2_k hp   -- 161
    · have hrp := hpk.rp (by omega)   -- 162
      have h1 : (s.cpu d).l "rnd" = 1 := by unfold willClaim at hA; omega
      wl2_k hp
    · wl2_k hp   -- 163
    · wl2_k hp   -- 164
    · have hrp := hpk.rp (by omega)   -- 165
      have h1 := hpk.r165 (Or.inl hp)
      exfalso; unfold willClaim at hA; omega
    · have hrp := hpk.rp (by omega)   -- 166
      have h1 := hpk.r165 (Or.inr hp)
      exfalso; unfold willClaim at hA; omega
    · wl2_k hp   -- 167
    · omega

/-! ## What a claim is -/

open Threads (RUNNING) in
/-- **A claimed thread is RUNNING.** Past the pick's compare-and-swap
with a thread in hand, that thread's state is RUNNING: the claim did
not fail, and the CPU owns the thread until it has switched to it. -/
theorem claimed_running (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (d : Fin n)
    (hc : Claimed d x.p) : x.p.g "state" ((x.p.cpu d).l "next") = RUNNING := by
  obtain ⟨hp, hnz⟩ := hc
  obtain ⟨a, Q, L, hq⟩ := qi_reach hn h
  have he := hq.e
  have hS := hq.s
  have hI := (Scheduler.Loop.bound_reach hn hq.ra).1
  have hns : ¬ inScan (x.p.cpu d).pc := by unfold inScan; omega
  have hr := (phi_roles _ (by omega)).2.2.2.1 (Or.inr ⟨by omega, by omega⟩ :
    (124 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 137) ∨ (157 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 192))
  have hnext : (a.cpu d).l "next" = (x.p.cpu d).l "next" := he.locOut d hns (by decide)
  have hpa : 41 ≤ (a.cpu d).pc ∧ (a.cpu d).pc ≤ 90 := by rw [he.pc d]; exact hr
  rcases (hI.cpu d).nextKind hpa with h0 | h1 | hw
  · exact absurd (hnext ▸ h0) hnz
  · have := (hI.cpu d).idleRun (by omega)
    rw [← hnext, h1]
    exact state_of_abs hS this (by decide)
  · have := hI.ownS d _ hw (Or.inr (Or.inl (Or.inr ⟨rfl, hpa⟩)))
    rw [← hnext]
    exact state_of_abs hS this (by decide)

/-- **The pick takes the best list's head.** At its pop the pick
holds the head of the best level's list that is not empty, the lists
read under the queue's lock at the pop. Not "the oldest thread of
the best level": an agent's requeue moves a thread to another
level's tail, so a list's head need not be the thread longest in
the queue. -/
theorem pick_best (hn : n ≤ Scheduler.Loop.NCPU) (h : JReach x) (d : Fin n)
    (hp : (x.p.cpu d).pc = 149) :
    (x.p.cpu d).l "next" ≠ 0 ∧ (x.p.cpu d).l "lvl" < 4 ∧
    x.p.g "qhead" ((x.p.cpu d).l "q" * 4 + (x.p.cpu d).l "lvl") = (x.p.cpu d).l "next" ∧
    ∀ j, j < (x.p.cpu d).l "lvl" → x.p.g "qhead" ((x.p.cpu d).l "q" * 4 + j) = 0 := by
  obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn (jreach_iff.1 h)
  have hf := (hG.jq.cpu d).fnd (Or.inr (Or.inr hp))
  have hs := (scan_reach hn (jreach_iff.1 h) d).emp
  simp [low, hp] at hs
  exact ⟨hf.1, hf.2.2.1, by rw [← hf.2.2.2.1]; exact hf.2.2.2.2,
    fun j hj => hs j (by have := hf.2.2.1; omega) hj⟩

/-! ## The ranking -/

/-- The goal pending, of the joined system: the queue has a thread and
`d` has claimed none. -/
def StarvedJ (d : Fin n) (q : Nat) (x : Joint n m) : Prop := Starved d q x.p

/-- `r` is `d`'s ranking for claiming from its queue: the pass's own
where the queue's round is ahead; elsewhere in `schedule` that, the
way back to the drain and a whole pass; outside, the way to the drain
and a whole pass. -/
def LMeas (TS : Nat) (d : Fin n) (pin : Bool) (c : Clock n) (x : Joint n m) (r : Nat) : Prop :=
  (willClaim pin (x.p.cpu d) → Meas d x r) ∧
  (inSched (x.p.cpu d).pc → ¬ willClaim pin (x.p.cpu d) →
    ∃ r0, Meas d x r0 ∧ r = r0 + (TS + WORK (n + m) + 1) + SCHED_MAX (n + m)) ∧
  (¬ inSched (x.p.cpu d).pc →
    r = (if c d < TS then TS - c d + (WORK (n + m) + 1) else wrk x.ag x.p (x.p.cpu d)) +
      SCHED_MAX (n + m))

theorem lmeas_pos (hn : n ≤ Scheduler.Loop.NCPU) (hR : Actors.Reach jstep (jinit n m) x)
    {TS : Nat} {d : Fin n} {pin : Bool} {c : Clock n} {r : Nat} (hm : LMeas TS d pin c x r) :
    0 < r := by
  by_cases hS : inSched (x.p.cpu d).pc
  · by_cases hA : willClaim pin (x.p.cpu d)
    · exact (ranked hn d).pos (Actors.Reach.free hR) hS (hm.1 hA)
    · obtain ⟨r0, -, e⟩ := hm.2.1 hS hA
      have := (SCHED_MAX (n + m)).zero_le
      omega
  · have e := hm.2.2 hS
    have hlt := pc_lt hn hR d
    have h65 : (x.p.cpu d).pc ≤ 69 := by unfold inSched at hS; omega
    have := wrk_pos (s := x.p) (ag := x.ag) h65
    rw [e]; split <;> omega

/-- One step and the ranking, the queue busy: no allowed step raises
it and a step of whoever is waited on lowers it, but for the claim
itself, the step of `d`'s compare-and-swap in a pass that had the
queue's round ahead. -/
theorem lmeas_step (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {c0 c c' : Clock n} {d : Fin n}
    {pin : Bool} {r : Nat} (hr : Actors.PReach jstep (sched TS) c0 (jinit n m) c x)
    (b : Actor n m) (v : Nat)
    (hok : (sched TS : Actors.Pace (Joint n m) (Actor n m) (Clock n)).ok c x b v)
    (hnx : (sched TS : Actors.Pace (Joint n m) (Actor n m) (Clock n)).next c x b v c')
    (hB : Busy (qOf d pin) x.p) (hm : LMeas TS d pin c x r) :
    (b = .inl d ∧ (x.p.cpu d).pc = 156 ∧ willClaim pin (x.p.cpu d) ∧
        Claimed d (jstep x b v).p) ∨
    ∃ r', LMeas TS d pin c' (jstep x b v) r' ∧ r' ≤ r ∧ (AwJ d x b → r' < r) := by
  have hR := hr.reach
  obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hR
  have hrng : ∀ j, (x.ag j).pc ≤ 62 := fun j => (hG.rng j).2
  have hlt := pc_lt hn hR d
  have hR' : Actors.Reach jstep (jinit n m) (jstep x b v) := hR.next b v
  obtain ⟨a', Q', L', hq', hG'⟩ := good_reach hn hR'
  have hrng' : ∀ j, ((jstep x b v).ag j).pc ≤ 62 := fun j => (hG'.rng j).2
  -- `d`'s record after a step that is not its own
  have hsame : b ≠ .inl d → (jstep x b v).p.cpu d = x.p.cpu d := by
    intro hne
    cases b with
    | inl k => exact step_cpu_other prog x.p k d v (fun e => hne (by rw [e]))
    | inr j => rw [(agent_step hq j v).cpu]
  by_cases hS : inSched (x.p.cpu d).pc
  · -- in `schedule`
    have hstep : ∀ r0, Meas d x r0 → inSched ((jstep x b v).p.cpu d).pc →
        ∃ r1, Meas d (jstep x b v) r1 ∧ r1 ≤ r0 ∧ (AwJ d x b → r1 < r0) :=
      fun r0 hM hS' => meas_step hn d hR b v hS hM hS'
    by_cases hA : willClaim pin (x.p.cpu d)
    · -- the queue's round is ahead: it stays so until the claim
      have hM := hm.1 hA
      have hA' : (b = .inl d ∧ (x.p.cpu d).pc = 156 ∧ Claimed d (jstep x b v).p) ∨
          willClaim pin ((jstep x b v).p.cpu d) := by
        by_cases hbd : b = .inl d
        · subst hbd
          rcases will_step hG.jq d v pin (id_reach hn hR d)
              (pick_reach hn hr d) (scan_reach hn hR d) (lw_reach hn hr d) hB hA with
              ⟨h144, hc⟩ | hw
          · exact Or.inl ⟨rfl, h144, hc⟩
          · exact Or.inr hw
        · rw [hsame hbd]; exact Or.inr hA
      rcases hA' with ⟨hkd, h144, hc⟩ | hA'
      · exact Or.inl ⟨hkd, h144, hA, hc⟩
      · obtain ⟨r1, hM1, hle, hlt1⟩ := hstep r hM hA'.sched
        exact Or.inr ⟨r1, ⟨fun _ => hM1, fun _ h => absurd hA' h, fun h => absurd hA'.sched h⟩,
          hle, hlt1⟩
    · refine Or.inr ?_
      obtain ⟨r0, hM, e⟩ := hm.2.1 hS hA
      by_cases hS' : inSched ((jstep x b v).p.cpu d).pc
      · obtain ⟨r1, hM1, hle, hlt1⟩ := hstep r0 hM hS'
        by_cases hA' : willClaim pin ((jstep x b v).p.cpu d)
        · exact ⟨r1, ⟨fun _ => hM1, fun _ h => absurd hA' h, fun h => absurd hS' h⟩, by omega,
            fun ha => by have := hlt1 ha; omega⟩
        · exact ⟨r1 + (TS + WORK (n + m) + 1) + SCHED_MAX (n + m),
            ⟨fun h => absurd h hA', fun _ _ => ⟨r1, hM1, rfl⟩, fun h => absurd hS' h⟩, by omega,
            fun ha => by have := hlt1 ha; omega⟩
      · have hbd : b = .inl d := by
          apply Classical.byContradiction
          intro hne
          rw [hsame hne] at hS'
          exact hS' hS
        subst hbd
        have h65' : ((jstep x (.inl d) v).p.cpu d).pc ≤ 69 := by
          rcases (flow hG d v hlt).2 (by unfold inSched at hS; omega) with h1 | h1
          · exact absurd h1 hS'
          · show ((step prog x.p d v).cpu d).pc ≤ 69; omega
        have hpos := (ranked hn d).pos (Actors.Reach.free hR) hS hM
        have hw : wrk (jstep x (.inl d) v).ag (jstep x (.inl d) v).p ((jstep x (.inl d) v).p.cpu d) ≤
            WORK (n + m) := wrk_le (s := (jstep x (.inl d) v).p) hrng' h65'
        refine ⟨_, ⟨fun h => absurd h.sched hS', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
        refine lt_both ?_
        split <;> omega
  · -- outside it
    refine Or.inr ?_
    have h65 : (x.p.cpu d).pc ≤ 69 := by unfold inSched at hS; omega
    have e := hm.2.2 hS
    have hclk : c d ≤ c' d ∧ (AwJ d x b → c d < c' d) := by
      rcases hnx d with ⟨hdk, hrs⟩ | h
      · unfold atReset at hrs; omega
      · exact h
    -- the ranking after, given that `d` is still outside and what `wrk` did
    have fin : ¬ inSched ((jstep x b v).p.cpu d).pc →
        (¬ c d < TS → wrk (jstep x b v).ag (jstep x b v).p ((jstep x b v).p.cpu d) ≤
            wrk x.ag x.p (x.p.cpu d) ∧
          (AwJ d x b → wrk (jstep x b v).ag (jstep x b v).p ((jstep x b v).p.cpu d) <
            wrk x.ag x.p (x.p.cpu d))) →
        wrk (jstep x b v).ag (jstep x b v).p ((jstep x b v).p.cpu d) ≤ WORK (n + m) →
        ∃ r', LMeas TS d pin c' (jstep x b v) r' ∧ r' ≤ r ∧ (AwJ d x b → r' < r) := by
      intro hS' hwk hw
      refine ⟨_, ⟨fun h => absurd h.sched hS', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
      rw [e]
      by_cases hm1 : c d < TS
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : c' d < TS
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun ha => by have := hclk.2 ha; omega⟩
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun _ => by omega⟩
      · have hm2 : ¬ c' d < TS := by omega
        simp only [hm1, hm2, ↓reduceIte]
        have := hwk hm1
        exact ⟨by omega, fun ha => by have := this.2 ha; omega⟩
    cases b with
    | inl k =>
      by_cases hkd : k = d
      · subst hkd
        have hpc' := (flow hG k v hlt).1 h65
        have hwp := wrk_pos (s := x.p) (ag := x.ag) h65
        by_cases h66 : ((step prog x.p k v).cpu k).pc = 70
        · -- the drain's exchange: the pass that claims begins
          have hA' : willClaim pin ((jstep x (.inl k) v).p.cpu k) := Or.inl (by
            show 70 ≤ ((step prog x.p k v).cpu k).pc ∧ ((step prog x.p k v).cpu k).pc ≤ 126
            omega)
          have hM := meas_entry hn k hR' h66
          refine ⟨_, ⟨fun _ => hM, fun _ h => absurd hA' h, fun h => absurd hA'.sched h⟩, ?_⟩
          refine lt_both ?_
          rw [e]; split <;> omega
        · have h65' : ((jstep x (.inl k) v).p.cpu k).pc ≤ 69 := by
            show ((step prog x.p k v).cpu k).pc ≤ 69; omega
          have hS' : ¬ inSched ((jstep x (.inl k) v).p.cpu k).pc := by unfold inSched; omega
          exact fin hS'
            (fun hm1 => wrk_own hG.jq hrng k v h65 (fun ha => hok.1 k rfl ha (by omega)) h66)
            (wrk_le (s := (jstep x (.inl k) v).p) hrng' h65')
      · have hc : (step prog x.p k v).cpu d = x.p.cpu d :=
          step_cpu_other prog x.p k d v (Ne.symm hkd)
        have hS' : ¬ inSched ((jstep x (.inl k) v).p.cpu d).pc := by
          show ¬ inSched ((step prog x.p k v).cpu d).pc; rw [hc]; exact hS
        have h65' : ((jstep x (.inl k) v).p.cpu d).pc ≤ 69 := by
          show ((step prog x.p k v).cpu d).pc ≤ 69; rw [hc]; exact h65
        refine fin hS' (fun _ => ?_) (wrk_le (s := (jstep x (.inl k) v).p) hrng' h65')
        show wrk x.ag (step prog x.p k v) ((step prog x.p k v).cpu d) ≤ _ ∧
          (Aw d x.p k → wrk x.ag (step prog x.p k v) ((step prog x.p k v).cpu d) < _)
        rw [hc]
        exact wrk_other hG.jq hrng d k hkd v h65
    | inr j =>
      have hA := agent_step hq j v
      have hc : (jstep x (.inr j) v).p.cpu d = x.p.cpu d := by rw [hA.cpu]
      have hS' : ¬ inSched ((jstep x (.inr j) v).p.cpu d).pc := by rw [hc]; exact hS
      have h65' : ((jstep x (.inr j) v).p.cpu d).pc ≤ 69 := by rw [hc]; exact h65
      refine fin hS' (fun _ => ?_) (wrk_le (s := (jstep x (.inr j) v).p) hrng' h65')
      rw [hc]
      exact wrk_agent hG hA d

theorem live_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (c0 : Clock n) (d : Fin n)
    (pin : Bool) :
    Actors.PRanked jstep (sched TS) c0 (jinit n m) (StarvedJ d (qOf d pin)) (AwJ d)
      (LMeas TS d pin) where
  pos := fun hr _ hm => lmeas_pos hn hr.reach hm
  step := by
    intro c c' x r b v hr hP hm hok hnx hP'
    rcases lmeas_step hn hr b v hok hnx hP.1 hm with ⟨-, -, -, hc⟩ | h
    · exact absurd hc hP'.2
    · exact h

/-- Every state a paced run reaches has a ranking, within the bound;
within a pass's own where the queue's round is ahead. -/
theorem lmeas_reach (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS : Nat}
    {c0 c : Clock n} (hr : Actors.PReach jstep (sched TS) c0 (jinit n m) c x) :
    ∃ r, LMeas TS d pin c x r ∧ r ≤ LIVE_MAX (n + m) TS ∧
      (willClaim pin (x.p.cpu d) → r ≤ SCHED_MAX (n + m)) ∧
      (¬ inSched (x.p.cpu d).pc → r ≤ TS + WORK (n + m) + 1 + SCHED_MAX (n + m)) := by
  have hR := hr.reach
  obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hR
  by_cases hS : inSched (x.p.cpu d).pc
  · have hle := mu_le hn hR d hS L hG.jw
    have hM : Meas d x (mu x.ag x.p d (L.LD d).length) := ⟨L, hG.jw, local_reach hn hR d, rfl⟩
    by_cases hA : willClaim pin (x.p.cpu d)
    · exact ⟨_, ⟨fun _ => hM, fun _ h => absurd hA h, fun h => absurd hS h⟩,
        by unfold LIVE_MAX; omega, fun _ => hle, fun h => absurd hS h⟩
    · exact ⟨_, ⟨fun h => absurd h hA, fun _ _ => ⟨_, hM, rfl⟩, fun h => absurd hS h⟩,
        by unfold LIVE_MAX; omega, fun h => absurd h hA, fun h => absurd hS h⟩
  · have h65 : (x.p.cpu d).pc ≤ 69 := by
      have := pc_lt hn hR d; unfold inSched at hS; omega
    have hw := wrk_le (s := x.p) (fun j => (hG.rng j).2) h65
    have hb : (if c d < TS then TS - c d + (WORK (n + m) + 1) else wrk x.ag x.p (x.p.cpu d)) ≤
        TS + WORK (n + m) + 1 := by
      split <;> omega
    exact ⟨_, ⟨fun h => absurd h.sched hS, fun h => absurd h hS, fun _ => rfl⟩,
      by unfold LIVE_MAX; omega, fun h => absurd h.sched hS, fun _ => by omega⟩

/-! ## The theorems -/

/-- **The root guarantee, requeues beside the loop.** On every
schedule of the joined system the tick allows, with an online count of
at least 1: while one of CPU `d`'s run queues has a thread on it and
`d` has claimed none, those `d` waits on, CPUs and agents, take at
most `LIVE_MAX (n + m) TS = 2 * SCHED_MAX (n + m) + TS + WORK (n + m)
+ 1` steps between them. So within that many `d` has claimed a thread,
which is then RUNNING and its to switch to (`claimed_running`), the
head of the best level of the queue it took it from (`pick_best`); or
the queue has no head: every thread that was on it taken by another
CPU's pick, or its one thread in mid-move by a requeue, off its level
and not yet on the level asked. -/
theorem claim_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS : Nat}
    {c0 c : Clock n} (hr : Actors.PReach jstep (sched TS) c0 (jinit n m) c x)
    {σ : Actors.Trace (Actor n m)} {k : Nat} (hd : Actors.Paced jstep (sched TS) c x σ)
    (ha : Actors.Awaited jstep (StarvedJ d (qOf d pin)) (AwJ d) x σ k) :
    k ≤ LIVE_MAX (n + m) TS := by
  obtain ⟨r, hm, hle, -⟩ := lmeas_reach hn d pin hr
  exact Nat.le_trans ((live_ranked hn TS c0 d pin).bound hr hm hd ha) hle

/-- **From a thread's own work**: the slice, the work the tick finds,
and one pass. -/
theorem claim_from_work (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS : Nat}
    {c0 c : Clock n} (hr : Actors.PReach jstep (sched TS) c0 (jinit n m) c x)
    (hS : ¬ inSched (x.p.cpu d).pc) {σ : Actors.Trace (Actor n m)} {k : Nat}
    (hd : Actors.Paced jstep (sched TS) c x σ)
    (ha : Actors.Awaited jstep (StarvedJ d (qOf d pin)) (AwJ d) x σ k) :
    k ≤ TS + WORK (n + m) + 1 + SCHED_MAX (n + m) := by
  obtain ⟨r, hm, -, -, hle⟩ := lmeas_reach hn d pin hr
  exact Nat.le_trans ((live_ranked hn TS c0 d pin).bound hr hm hd ha) (hle hS)

/-- **From a pass with the queue's round ahead**: the pass. -/
theorem claim_in_pass (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS : Nat}
    {c0 c : Clock n} (hr : Actors.PReach jstep (sched TS) c0 (jinit n m) c x)
    (hA : willClaim pin (x.p.cpu d)) {σ : Actors.Trace (Actor n m)} {k : Nat}
    (hd : Actors.Paced jstep (sched TS) c x σ)
    (ha : Actors.Awaited jstep (StarvedJ d (qOf d pin)) (AwJ d) x σ k) :
    k ≤ SCHED_MAX (n + m) := by
  obtain ⟨r, hm, -, hle, -⟩ := lmeas_reach hn d pin hr
  exact Nat.le_trans ((live_ranked hn TS c0 d pin).bound hr hm hd ha) (hle hA)

/-- **Under a scheduler.** If every CPU and every agent moves in every
`F` consecutive steps of such a schedule, then within `F * LIVE_MAX (n
+ m) TS` steps `d` has claimed a thread or its queue has no head. -/
theorem claim_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) {TS F : Nat}
    {c0 c : Clock n} (hr : Actors.PReach jstep (sched TS) c0 (jinit n m) c x)
    (hP : StarvedJ d (qOf d pin) x) {σ : Actors.Trace (Actor n m)}
    (hd : Actors.Paced jstep (sched TS) c x σ) (hF : Actors.Fair F σ)
    (hlen : F * LIVE_MAX (n + m) TS ≤ σ.length) :
    ∃ τ ρ, σ = τ ++ ρ ∧ ¬ StarvedJ d (qOf d pin) (Actors.runTrace jstep x τ) := by
  obtain ⟨r, hm, hle, -⟩ := lmeas_reach hn d pin hr
  exact (live_ranked hn TS c0 d pin).fair_exit (waits_of hn d _) r c x σ hr hP hm hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F hle) hlen)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3Q.claim_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_bounded

/-- info: 'Scheduler.Whole3Q.claim_from_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_from_work

/-- info: 'Scheduler.Whole3Q.claim_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_fair

/-- info: 'Scheduler.Whole3Q.claimed_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claimed_running

/-- info: 'Scheduler.Whole3Q.pick_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pick_best

end Scheduler.Whole3Q
