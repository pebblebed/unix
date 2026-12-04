-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_thm

/-!
# scheduler/runqueue3_lent.lean

Queued at the level lent (PLAN.md, G8's list (c), G8o): a thread
whose `qof` names a queue stands at the level its base and its
lending counts say, whenever no CPU is inside a requeue or an
enqueue of it. A layer over scheduler/runqueue3_inv.lean's invariant,
of the same program; scheduler/runqueue3_sim.py checks each
definition here under its name after every step (`level_layer`), and
was run first.

## The level

`Lvl g τ r`: `r` is the effective level of thread `τ` in memory `g`:
at most its base `prio[τ]`, the two counts equal at every level
below `r`, and different at `r` unless `r` is the base. It is what
concurrency/lend.lean's scan returns of a memory that stands still
(`Lvl.unique`, `Lvl.exists`), and what the scan here returns of the
memory at its last read if no count of `τ` moved under it (`Sound`).

## The invariant

The counts move with no run queue lock held, so a level read under
the lock can be stale the instant after. What holds is that
staleness is owed:

    LL s     for every thread τ: if τ is stale (its `qof` names a
             queue and its `qlv` is not its level), or a CPU inside
             a section with τ has read what memory no longer says
             (`BadC`), then some CPU is pending on τ (`PendC`): a
             lender past its add that will look (`Owing`), or the
             CPU inside the section whose reads still stand
             (`phase` and `Sound`).

A CPU is in `phase` from its entry to the section with the thread to
its store of `qlv`: the requeue's 94 to 107 and 113 to 136, the
enqueue's 161 to 175. `Owing`: past the add and before the first
read of `qof` (68 to 74); with a read of `qof` that is not 0 and is
still the word (75, 79); spinning for the lock of the queue the word
still names (80 to 87); under it with the second read naming it (88).

Why each step keeps it. A count's add makes its CPU `Owing` (a
lender), or is of the CPU's own running thread, whose `qof` is 0. A
lender that reads `qof` as 0 stops owing, and then nothing is owed:
no thread with `qof` 0 is stale, and no CPU is in `phase` with it,
because the enqueue names its queue by an exchange before it scans
and the requeue never clears the word. That is the mend: with the
second family's text the enqueue scanned first and a requeue's move
cleared `qof`, and both let a lender walk away from a level about to
be stored stale (runqueue3_sim.py, schedules 2 and 3). A CPU whose
store of `qlv` ends its `phase` stores the level if it was `Sound`,
and otherwise somebody else was pending and still is. The lock keeps
two CPUs out of `phase` with one thread.

## The theorems

    lent_queued   of a reachable state: `qof[τ] ≠ 0` and no CPU
                  `inside` a requeue or an enqueue of τ: then
                  `Lvl s.g τ (qlv[τ])`
    lent_on_list  the same of the list the thread is on: its index
                  is its queue's at its level
    requeue_level a requeue at a release that returns 1 with its
                  reads standing has its thread on the list of its
                  level

`inside c τ`: `c` has `τ` in hand and is a lender from its add to
its return's last store (68 to 136), or an enqueue from its exchange
to its store of the level (161 to 184). x86-TSO:
scheduler/runqueue3_tso.lean.
-/

set_option warningAsError true
set_option maxRecDepth 4000

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

/-! ## The level -/

/-- The two counts of `τ` at level `q` are equal: nothing lends `q`. -/
def eqAt (g : Store) (τ q : Nat) : Prop := g "back" (τ * NPRIO + q) = g "lent" (τ * NPRIO + q)

/-- `r` is the effective level of thread `τ`. -/
def Lvl (g : Store) (τ r : Nat) : Prop :=
  r ≤ g "prio" τ ∧ (∀ q, q < r → eqAt g τ q) ∧ (r < g "prio" τ → ¬ eqAt g τ r)

theorem Lvl.unique {g : Store} {τ r r' : Nat} (h : Lvl g τ r) (h' : Lvl g τ r') : r = r' := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := h'
  rcases Nat.lt_trichotomy r r' with lt | e | gt
  · exact absurd (b2 r lt) (a3 (by omega))
  · exact e
  · exact absurd (a2 r' gt) (b3 (by omega))

/-- Every thread has a level. -/
theorem Lvl.exists (g : Store) (τ : Nat) : ∃ r, Lvl g τ r := by
  have key : ∀ b, ∃ r, r ≤ b ∧ (∀ q, q < r → eqAt g τ q) ∧ (r < b → ¬ eqAt g τ r) := by
    intro b
    induction b with
    | zero => exact ⟨0, Nat.le_refl _, fun q hq => absurd hq (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩
    | succ b ih =>
      obtain ⟨r, h1, h2, h3⟩ := ih
      by_cases hr : r < b
      · exact ⟨r, by omega, h2, fun _ => h3 hr⟩
      · have e : r = b := by omega
        subst e
        by_cases he : eqAt g τ r
        · refine ⟨r + 1, Nat.le_refl _, fun q hq => ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
          by_cases hq' : q = r
          · subst hq'; exact he
          · exact h2 q (by omega)
        · exact ⟨r, by omega, h2, fun _ => he⟩
  exact key (g "prio" τ)

/-- Two memories that agree on what `Lvl`, `Sound` and `Owing` read
of thread `τ`: its `qof`, its base and its counts. -/
def SameL (g g' : Store) (τ : Nat) : Prop :=
  g' "qof" τ = g "qof" τ ∧ g' "prio" τ = g "prio" τ ∧
  ∀ q, q < NPRIO → g' "back" (τ * NPRIO + q) = g "back" (τ * NPRIO + q) ∧
    g' "lent" (τ * NPRIO + q) = g "lent" (τ * NPRIO + q)

theorem SameL.refl (g : Store) (τ : Nat) : SameL g g τ := ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem eqAt_congr {g g' : Store} {τ q : Nat} (h : SameL g g' τ) (hq : q < NPRIO) :
    eqAt g' τ q ↔ eqAt g τ q := by
  unfold eqAt; rw [(h.2.2 q hq).1, (h.2.2 q hq).2]

theorem Lvl.congr {g g' : Store} {τ r : Nat} (h : SameL g g' τ) (hp : g "prio" τ < NPRIO) :
    Lvl g' τ r ↔ Lvl g τ r := by
  unfold Lvl; rw [h.2.1]
  constructor
  · rintro ⟨a1, a2, a3⟩
    exact ⟨a1, fun q hq => (eqAt_congr h (by omega)).1 (a2 q hq),
           fun hr he => a3 hr ((eqAt_congr h (by omega)).2 he)⟩
  · rintro ⟨a1, a2, a3⟩
    exact ⟨a1, fun q hq => (eqAt_congr h (by omega)).2 (a2 q hq),
           fun hr he => a3 hr ((eqAt_congr h (by omega)).1 he)⟩

/-! ## The roles of the layer -/

/-- Inside a section with thread `t`, from the entry to the store of
`qlv`. -/
def phase (c : Cpu) : Prop :=
  (94 ≤ c.pc ∧ c.pc ≤ 107) ∨ (113 ≤ c.pc ∧ c.pc ≤ 136) ∨ (161 ≤ c.pc ∧ c.pc ≤ 184)

/-- What the CPU's scan has read is what memory says now. -/
def Sound (g : Store) (c : Cpu) : Prop :=
  (((95 ≤ c.pc ∧ c.pc ≤ 105) ∨ (162 ≤ c.pc ∧ c.pc ≤ 172)) → c.l "bs" = g "prio" (c.l "t")) ∧
  (((96 ≤ c.pc ∧ c.pc ≤ 100) ∨ (103 ≤ c.pc ∧ c.pc ≤ 105) ∨ (163 ≤ c.pc ∧ c.pc ≤ 167) ∨
      (170 ≤ c.pc ∧ c.pc ≤ 172)) →
     c.l "sq" ≤ c.l "bs" ∧ ∀ q, q < c.l "sq" → eqAt g (c.l "t") q) ∧
  ((c.pc = 98 ∨ c.pc = 99 ∨ c.pc = 165 ∨ c.pc = 166) →
     c.l "bk" = g "back" (c.l "t" * NPRIO + c.l "sq")) ∧
  ((c.pc = 99 ∨ c.pc = 166) → c.l "ln" = g "lent" (c.l "t" * NPRIO + c.l "sq")) ∧
  ((c.pc = 100 ∨ c.pc = 167) → ¬ eqAt g (c.l "t") (c.l "sq")) ∧
  ((c.pc = 103 ∨ c.pc = 170) → c.l "sq" < c.l "bs" ∧ eqAt g (c.l "t") (c.l "sq")) ∧
  ((c.pc = 105 ∨ c.pc = 172) → c.l "sq" = c.l "bs") ∧
  ((c.pc = 101 ∨ c.pc = 106 ∨ c.pc = 107 ∨ (113 ≤ c.pc ∧ c.pc ≤ 136) ∨ c.pc = 168 ∨
      (173 ≤ c.pc ∧ c.pc ≤ 184)) → Lvl g (c.l "t") (c.l "p"))

/-- A lender that will look at its thread's level again. -/
def Owing (g : Store) (c : Cpu) : Prop :=
  ((c.pc = 68 ∨ c.pc = 70 ∨ c.pc = 71) ∧ c.l "mode" = 2) ∨ c.pc = 74 ∨
  ((c.pc = 75 ∨ c.pc = 79) ∧ c.l "on" ≠ 0 ∧ c.l "on" = g "qof" (c.l "t")) ∨
  ((80 ≤ c.pc ∧ c.pc ≤ 87) ∧ g "qof" (c.l "t") = c.l "q" + 1) ∨
  (c.pc = 88 ∧ c.l "on" = c.l "q" + 1)

/-- `c` is pending on `τ`: it will bring `τ` to its level, or see
that it is there. -/
def PendC (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (Owing g c ∨ (phase c ∧ Sound g c))

/-- `c` is inside a section with `τ` and has read what memory no
longer says. -/
def BadC (g : Store) (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ phase c ∧ ¬ Sound g c

/-- `τ` names a queue and does not stand at its level. -/
def Stale (g : Store) (τ : Nat) : Prop := g "qof" τ ≠ 0 ∧ ¬ Lvl g τ (g "qlv" τ)

/-- The layer: what is stale is owed. -/
def LL (s : Sys n) : Prop :=
  ∀ τ, (Stale s.g τ ∨ ∃ c, BadC s.g (s.cpu c) τ) → ∃ c, PendC s.g (s.cpu c) τ

/-- A lender from its add, or an enqueue from its exchange, to the
store of the level. -/
def inside (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (((c.pc = 68 ∨ c.pc = 70 ∨ c.pc = 71) ∧ c.l "mode" = 2) ∨
    (74 ≤ c.pc ∧ c.pc ≤ 136) ∨ (161 ≤ c.pc ∧ c.pc ≤ 184))

theorem PendC.inside {g : Store} {c : Cpu} {τ : Nat} (h : PendC g c τ) : inside c τ := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ho | ⟨hp, _⟩
  · unfold Owing at ho; omega
  · unfold phase at hp; omega

/-! ## Across a change of memory -/

theorem phase_inCrit {c : Cpu} (h : phase c) : inCrit c := by
  unfold phase at h; unfold inCrit; omega

/-- A CPU in `phase` has its thread's `qof` naming its queue. -/
theorem phase_qof {g : Store} {Q : Nat → List Nat} {c : Cpu} (hc : CpuOK g Q c) (h : phase c) :
    g "qof" (c.l "t") = c.l "q" + 1 := by
  unfold phase at h
  rcases h with h | h | h
  · exact hc.ofRq (by omega)
  · exact hc.ofRq (by omega)
  · exact hc.ofEnq (by omega)

theorem Sound.congr {g g' : Store} {Q : Nat → List Nat} {c : Cpu} (hc : CpuOK g Q c)
    (h : SameL g g' (c.l "t")) (hp : g "prio" (c.l "t") < NPRIO) : Sound g' c ↔ Sound g c := by
  have hbs : ((95 ≤ c.pc ∧ c.pc ≤ 105) ∨ (162 ≤ c.pc ∧ c.pc ≤ 172)) → c.l "bs" < NPRIO := hc.bsB
  have hsq : ((97 ≤ c.pc ∧ c.pc ≤ 100) ∨ (164 ≤ c.pc ∧ c.pc ≤ 167)) → c.l "sq" < c.l "bs" :=
    fun hpc => hc.sqB (by omega)
  have e1 : ∀ q, q < NPRIO → (eqAt g' (c.l "t") q ↔ eqAt g (c.l "t") q) := fun q hq => eqAt_congr h hq
  have e2 : ∀ r, Lvl g' (c.l "t") r ↔ Lvl g (c.l "t") r := fun r => Lvl.congr h hp
  unfold Sound
  rw [h.2.1]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    refine ⟨a1, fun hpc => ?_, fun hpc => ?_, fun hpc => ?_, fun hpc => ?_, fun hpc => ?_, a7,
            fun hpc => (e2 _).1 (a8 hpc)⟩
    · have hb := hbs (by omega)
      exact ⟨(a2 hpc).1, fun q hq => (e1 q (by have := (a2 hpc).1; omega)).1 ((a2 hpc).2 q hq)⟩
    · rw [a3 hpc]; exact (h.2.2 _ (by have := hbs (by omega); have := hsq (by omega); omega)).1
    · rw [a4 hpc]; exact (h.2.2 _ (by have := hbs (by omega); have := hsq (by omega); omega)).2
    · exact fun he => a5 hpc ((e1 _ (by have := hbs (by omega); have := hsq (by omega); omega)).2 he)
    · exact ⟨(a6 hpc).1, (e1 _ (by have := hbs (by omega); have := (a6 hpc).1; omega)).1 (a6 hpc).2⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    refine ⟨a1, fun hpc => ?_, fun hpc => ?_, fun hpc => ?_, fun hpc => ?_, fun hpc => ?_, a7,
            fun hpc => (e2 _).2 (a8 hpc)⟩
    · have hb := hbs (by omega)
      exact ⟨(a2 hpc).1, fun q hq => (e1 q (by have := (a2 hpc).1; omega)).2 ((a2 hpc).2 q hq)⟩
    · rw [a3 hpc]; exact (h.2.2 _ (by have := hbs (by omega); have := hsq (by omega); omega)).1.symm
    · rw [a4 hpc]; exact (h.2.2 _ (by have := hbs (by omega); have := hsq (by omega); omega)).2.symm
    · exact fun he => a5 hpc ((e1 _ (by have := hbs (by omega); have := hsq (by omega); omega)).1 he)
    · exact ⟨(a6 hpc).1, (e1 _ (by have := hbs (by omega); have := (a6 hpc).1; omega)).2 (a6 hpc).2⟩

theorem Owing.congr {g g' : Store} {c : Cpu} (h : g' "qof" (c.l "t") = g "qof" (c.l "t")) :
    Owing g' c ↔ Owing g c := by
  unfold Owing; rw [h]

theorem PendC.congr {g g' : Store} {Q : Nat → List Nat} {c : Cpu} {τ : Nat} (hc : CpuOK g Q c)
    (h : SameL g g' τ) (hp : g "prio" τ < NPRIO) : PendC g' c τ ↔ PendC g c τ := by
  unfold PendC
  constructor
  · rintro ⟨e, hh⟩; subst e
    exact ⟨rfl, hh.imp (Owing.congr h.1).1 (fun x => ⟨x.1, (Sound.congr hc h hp).1 x.2⟩)⟩
  · rintro ⟨e, hh⟩; subst e
    exact ⟨rfl, hh.imp (Owing.congr h.1).2 (fun x => ⟨x.1, (Sound.congr hc h hp).2 x.2⟩)⟩

theorem BadC.congr {g g' : Store} {Q : Nat → List Nat} {c : Cpu} {τ : Nat} (hc : CpuOK g Q c)
    (h : SameL g g' τ) (hp : g "prio" τ < NPRIO) : BadC g' c τ ↔ BadC g c τ := by
  unfold BadC
  constructor
  · rintro ⟨e, h1, h2⟩; subst e
    exact ⟨rfl, h1, fun x => h2 ((Sound.congr hc h hp).2 x)⟩
  · rintro ⟨e, h1, h2⟩; subst e
    exact ⟨rfl, h1, fun x => h2 ((Sound.congr hc h hp).1 x)⟩

theorem Stale.congr {g g' : Store} {τ : Nat} (h : SameL g g' τ) (hlv : g' "qlv" τ = g "qlv" τ)
    (hp : g "prio" τ < NPRIO) : Stale g' τ ↔ Stale g τ := by
  unfold Stale; rw [h.1, hlv, Lvl.congr h hp]

/-- No CPU is pending and bad at once. -/
theorem PendC.not_bad {g : Store} {c : Cpu} {τ : Nat} (h : PendC g c τ) : ¬ BadC g c τ := by
  rintro ⟨_, hp, hns⟩
  rcases h.2 with ho | ⟨_, hs⟩
  · unfold Owing at ho; unfold phase at hp; omega
  · exact hns hs

/-- A thread whose `qof` is 0 needs nothing. -/
theorem no_need_of_qof0 {s : Sys n} (hi : Inv s) {τ : Nat} (h0 : s.g "qof" τ = 0) :
    ¬ (Stale s.g τ ∨ ∃ c, BadC s.g (s.cpu c) τ) := by
  obtain ⟨Q, hQ⟩ := hi.q
  rintro (hs | ⟨c, e, hp, _⟩)
  · exact hs.1 h0
  · have := phase_qof (hQ.cpus c) hp; rw [e, h0] at this; omega

/-- A thread at its level, its queue's lock held by a CPU that is not
bad on it, needs nothing. -/
theorem no_need_of_held {s : Sys n} (hi : Inv s) {k : Fin n} {τ : Nat}
    (hk : inCrit (s.cpu k)) (hof : s.g "qof" τ = (s.cpu k).l "q" + 1)
    (hl : Lvl s.g τ (s.g "qlv" τ)) (hnb : ¬ BadC s.g (s.cpu k) τ) :
    ¬ (Stale s.g τ ∨ ∃ c, BadC s.g (s.cpu c) τ) := by
  obtain ⟨Q, hQ⟩ := hi.q
  rintro (hs | ⟨c, hb⟩)
  · exact hs.2 hl
  · have hq := phase_qof (hQ.cpus c) hb.2.1
    rw [hb.1, hof] at hq
    have : c = k := hi.lock.mutex c k (phase_inCrit hb.2.1) hk (by omega)
    subst this; exact hnb hb

/-! ## A step of one CPU -/

/-- A step that leaves alone what the layer reads of every thread. -/
theorem LL.frame {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (hi : Inv s)
    (hi' : Inv { s with g := g', cpu := upd s.cpu k c' }) (hL : LL s)
    (hg : ∀ τ, SameL s.g g' τ ∧ g' "qlv" τ = s.g "qlv" τ)
    (hB : ∀ τ, BadC s.g c' τ → BadC s.g (s.cpu k) τ)
    (hP : ∀ τ, PendC s.g (s.cpu k) τ → PendC s.g c' τ ∨ s.g "qof" τ = 0 ∨
      (inCrit c' ∧ s.g "qof" τ = c'.l "q" + 1 ∧ Lvl s.g τ (s.g "qlv" τ))) :
    LL { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨Q, hQ⟩ := hi.q
  obtain ⟨Q', hQ'⟩ := hi'.q
  have hck' : CpuOK g' Q' c' := by have := hQ'.cpus k; simpa only [upd_same] using this
  have hgs : ∀ τ, SameL g' s.g τ := fun τ =>
    ⟨(hg τ).1.1.symm, (hg τ).1.2.1.symm, fun q hq => ⟨((hg τ).1.2.2 q hq).1.symm, ((hg τ).1.2.2 q hq).2.symm⟩⟩
  have hpr' : ∀ τ, g' "prio" τ < NPRIO := hi'.prio
  have hbad' : ∀ τ, BadC g' c' τ → BadC s.g c' τ := fun τ hb =>
    (BadC.congr hck' (hgs τ) (hpr' τ)).2 hb
  intro τ hN
  have hN0 : Stale s.g τ ∨ ∃ c, BadC s.g (s.cpu c) τ := by
    rcases hN with hs | ⟨c, hb⟩
    · exact Or.inl ((Stale.congr (hg τ).1 (hg τ).2 (hi.prio τ)).1 hs)
    · by_cases hck : c = k
      · subst hck; simp only [upd_same] at hb
        exact Or.inr ⟨c, hB τ (hbad' τ hb)⟩
      · simp only [upd_ne _ _ _ _ hck] at hb
        exact Or.inr ⟨c, (BadC.congr (hQ.cpus c) (hg τ).1 (hi.prio τ)).1 hb⟩
  obtain ⟨c, hc⟩ := hL τ hN0
  by_cases hck : c = k
  · subst hck
    rcases hP τ hc with h1 | h1 | ⟨h1, h2, h3⟩
    · exact ⟨c, by simp only [upd_same]; exact (PendC.congr hck' (hgs τ) (hpr' τ)).1 h1⟩
    · exact absurd hN (no_need_of_qof0 hi' (by show g' "qof" τ = 0; rw [(hg τ).1.1]; exact h1))
    · refine absurd hN (no_need_of_held hi' (k := c) (by simp only [upd_same]; exact h1)
        (by simp only [upd_same]; show g' "qof" τ = _; rw [(hg τ).1.1]; exact h2)
        (by show Lvl g' τ (g' "qlv" τ); rw [(hg τ).2]; exact (Lvl.congr (hg τ).1 (hi.prio τ)).2 h3)
        (fun hb => ?_))
      simp only [upd_same] at hb
      exact hc.not_bad (hB τ (hbad' τ hb))
  · exact ⟨c, by
      simp only [upd_ne _ _ _ _ hck]
      exact (PendC.congr (hQ.cpus c) (hg τ).1 (hi.prio τ)).2 hc⟩

theorem Owing.not_phase {g : Store} {c : Cpu} (h : Owing g c) : ¬ phase c := by
  unfold Owing at h; unfold phase; omega

/-- A step of a CPU that is in no role of the layer, before or after. -/
theorem LL.skip {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (hi : Inv s)
    (hi' : Inv { s with g := g', cpu := upd s.cpu k c' }) (hL : LL s)
    (hg : ∀ τ, SameL s.g g' τ ∧ g' "qlv" τ = s.g "qlv" τ)
    (h1 : ¬ phase (s.cpu k)) (h2 : ¬ phase c') (h3 : ¬ Owing s.g (s.cpu k)) :
    LL { s with g := g', cpu := upd s.cpu k c' } :=
  LL.frame k c' g' hi hi' hL hg (fun _ hb => absurd hb.2.1 h2) (fun _ hp => by
    rcases hp.2 with ho | ⟨hph, _⟩
    · exact absurd ho h3
    · exact absurd hph h1)

/-- A step of a lender outside the section: it owes still, or its
thread names no queue. -/
theorem LL.owe {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (hi : Inv s)
    (hi' : Inv { s with g := g', cpu := upd s.cpu k c' }) (hL : LL s)
    (hg : ∀ τ, SameL s.g g' τ ∧ g' "qlv" τ = s.g "qlv" τ)
    (ht : c'.l "t" = (s.cpu k).l "t") (h1 : ¬ phase (s.cpu k)) (h2 : ¬ phase c')
    (hO : Owing s.g (s.cpu k) → Owing s.g c' ∨ s.g "qof" ((s.cpu k).l "t") = 0) :
    LL { s with g := g', cpu := upd s.cpu k c' } :=
  LL.frame k c' g' hi hi' hL hg (fun _ hb => absurd hb.2.1 h2) (fun τ hp => by
    obtain ⟨e, hh⟩ := hp
    subst e
    rcases hh with ho | ⟨hph, _⟩
    · rcases hO ho with a | a
      · exact Or.inl ⟨ht, Or.inl a⟩
      · exact Or.inr (Or.inl a)
    · exact absurd hph h1)

/-- A step inside the section that keeps what the scan has read. -/
theorem LL.carry {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (hi : Inv s)
    (hi' : Inv { s with g := g', cpu := upd s.cpu k c' }) (hL : LL s)
    (hg : ∀ τ, SameL s.g g' τ ∧ g' "qlv" τ = s.g "qlv" τ)
    (ht : c'.l "t" = (s.cpu k).l "t") (h1 : phase (s.cpu k)) (h2 : phase c')
    (hS : Sound s.g (s.cpu k) → Sound s.g c') :
    LL { s with g := g', cpu := upd s.cpu k c' } :=
  LL.frame k c' g' hi hi' hL hg (fun _ hb => ⟨ht.symm.trans hb.1, h1, fun x => hb.2.2 (hS x)⟩)
    (fun τ hp => Or.inl ⟨ht.trans hp.1, by
      rcases hp.2 with ho | ⟨_, x⟩
      · exact absurd h1 ho.not_phase
      · exact Or.inr ⟨h2, hS x⟩⟩)

/-- A step that writes what the layer reads of one thread, the
stepping CPU's. -/
theorem LL.write {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (hi : Inv s)
    (hi' : Inv { s with g := g', cpu := upd s.cpu k c' }) (hL : LL s) (t0 : Nat)
    (ht0 : (s.cpu k).l "t" = t0) (ht0' : c'.l "t" = t0)
    (hg : ∀ τ, τ ≠ t0 → SameL s.g g' τ ∧ g' "qlv" τ = s.g "qlv" τ)
    (hT : (Stale g' t0 ∨ ∃ c, BadC g' (upd s.cpu k c' c) t0) →
      ∃ c, PendC g' (upd s.cpu k c' c) t0) :
    LL { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨Q, hQ⟩ := hi.q
  intro τ hN
  by_cases e : τ = t0
  · subst e; exact hT hN
  · have hN0 : Stale s.g τ ∨ ∃ c, BadC s.g (s.cpu c) τ := by
      rcases hN with hs | ⟨c, hb⟩
      · exact Or.inl ((Stale.congr (hg τ e).1 (hg τ e).2 (hi.prio τ)).1 hs)
      · by_cases hck : c = k
        · subst hck; simp only [upd_same] at hb
          exact absurd (ht0'.symm.trans hb.1).symm e
        · simp only [upd_ne _ _ _ _ hck] at hb
          exact Or.inr ⟨c, (BadC.congr (hQ.cpus c) (hg τ e).1 (hi.prio τ)).1 hb⟩
    obtain ⟨c, hc⟩ := hL τ hN0
    by_cases hck : c = k
    · subst hck; exact absurd (ht0.symm.trans hc.1).symm e
    · exact ⟨c, by
        simp only [upd_ne _ _ _ _ hck]
        exact (PendC.congr (hQ.cpus c) (hg τ e).1 (hi.prio τ)).2 hc⟩

end Scheduler.RunQueue3
