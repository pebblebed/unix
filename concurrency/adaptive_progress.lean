-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_bound

/-!
# concurrency/adaptive_progress.lean

What each lock promises a thread that acquires it (PLAN.md, proof
backlog, "progress properties for the locks"; concurrency/
INVARIANTS.md, "Spinning is bounded", "Release wakes one").
Proof-only, over concurrency/adaptive.lean's program, in which both
kinds of lock run: the adaptive lock, and under it the chain locks,
which are concurrency/corelock.lean's ticket lock inlined.

The two promises differ in kind, and the difference is the protocol's,
not the proof's.

The core lock is a ticket lock, and promises an acquirer its turn.
`chain_tenure_bounded`: from the fetch-add that takes a ticket to the
one that serves the next, the holders of the tickets ahead, one after
another, and then the CPU itself take at most `(n + 1) * CHAIN` steps
between them. It is a promise to that acquirer: nobody who comes
later is served first. scheduler/whole_live.lean's `tenure_bounded`
is the same of the run queue locks.

The adaptive lock barges, and promises an acquirer nothing of its
own. What it promises is to the lock:

* `acquire_bounded_from`: while any thread is in `adaptive_acquire(l)`
  (`Want`), a compare-and-swap takes `l` within `ACQ_MAX n S D = S + D
  + 38 + n * CHAIN` steps of the CPUs waited on: the holder, through
  its section, its stretch off its CPU and its release; then a
  thread awake in its acquire, to its compare-and-swap, or, when the threads that want the lock are
  asleep, the releaser to its wake (adaptive_bound.lean's ranking)
  and the woken thread to its own. `want_exit`: nothing but such a
  compare-and-swap ends the wait. `acq_awaited`: someone is waited
  on. The lock is never left idle for long while it is wanted.
* `barging_starves`: and that is all. On two CPUs there is a schedule
  from the initial state, every CPU stepping in every round of
  twenty-five steps for ever, in which one thread attempts the lock
  in every round and never holds it, the other releasing and retaking
  it each time while the first stands at its compare-and-swap with
  the lock free (`again_frees`). The taker in `acquire_bounded_from`
  need not be the thread that waited longest, or one that waited at
  all; a thread can be overtaken without bound, and a scheduler fair
  to CPUs does not make the lock fair to threads. A woken thread is
  no better placed: it returns to the same compare-and-swap, and
  losing, enrols again at the turnstile's tail
  (concurrency/turnstile_fifo.lean, `enrol_last`).

So the adaptive lock is free of deadlock and of idling, with a bound,
and is not free of starvation. Whether a thread that holds a lock
runs is the scheduler's, and whether one that waits for it gets it
ahead of later arrivals would be the lock's, by handing ownership to
the thread it wakes; concurrency/INVARIANTS.md says it does not
("Ownership is not handed off directly"). Lending (PLAN.md) changes
who runs, not who wins.

The candidates and the least rank are adaptive_bound.lean's
construction again, over a different goal: the next taking of the
lock rather than the next wake. While the lock is held only its
holder is waited on; once it is free, the threads awake in its
acquire and, while a wake is owed, the releasers.

Assumptions. As adaptive_bound.lean: the picks are good (`Want` and
the chain lock's goal hold only while no pick in flight is bad); the
holder's section is `S` steps and its stretch off its CPU `D`, both
parameters, the second the scheduler's to bound and assumed
(adaptive_bound.lean, "A holder off its CPU comes back"); sequential
consistency. The bounds are stated of every state the invariants
admit (`Sound`). The test reaches the slow paths: `block_reached` is
a run to a state in which a thread is asleep on a lock whose holder
is off its CPU, `sleeper_woken` its continuation through the release,
the wake and the sleeper's resume, and in that state a wake is
pending and the lock is wanted (`asleep_pend`, `asleep_want`), so
both bounds count something of the test's own states. Before
2026-11-11 they did not: the test's holder was always RUNNING and no
thread blocked. `barging_starves` lives on the fast paths, in the
runs where the holder is never taken off its CPU; the starvation is
of the two-CPU instance of the test, which is enough to refuse the
property.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Adaptive
open Model

variable {n : Nat} {s : Sys n}

/-! ## The chain lock: a ticket is served in turn

The chain locks are concurrency/corelock.lean's ticket lock, inlined.
What a ticket lock promises its acquirer is its place: the tenures
ahead of it, one after another, then its own. -/

/-- A chain ticket's tenure for its holder `c`: its own rank once its
ticket is served; until then its section and its spin's exit to come,
and the tenures ahead. -/
def tenure (s : Sys n) (c : Cpu) : Nat :=
  if s.g "lk_owner" (c.l "b") = c.l "tk" then rkOwner c else SEC c + 6 + wait s c

theorem tenure_le (s : Sys n) (c : Cpu) : tenure s c ≤ (n + 1) * CHAIN := by
  have h1 := rkOwner_le c
  have h2 := SEC_le c
  have h3 := wait_le s c
  rw [Nat.add_mul, Nat.one_mul]
  unfold tenure
  unfold CHAIN at *
  split <;> omega

theorem tenure_pos (s : Sys n) (c : Cpu) : 0 < tenure s c := by
  have := rkOwner_pos c
  unfold tenure; split <;> omega

theorem tenure_spin (s : Sys n) {c : Cpu} (hc : ¬ inCrit c) : tenure s c = SEC c + lp s c := by
  unfold tenure lp rkOwner
  simp only [hc, ↓reduceIte]
  split <;> omega

/-- A spinner's own steps cost its own wait nothing. -/
theorem wait_own (k : Fin n) (v : Nat) (hS : LockSame s k (step prog s k v))
    (hh : holding (s.cpu k)) :
    wait (step prog s k v) ((step prog s k v).cpu k) = wait s (s.cpu k) := by
  obtain ⟨e1, e2⟩ := hS.same hh
  unfold wait
  rw [e1, e2, hS.own]
  have hterm : ∀ j, costAhead (s.g "lk_owner" ((s.cpu k).l "b")) ((s.cpu k).l "b")
      ((s.cpu k).l "tk") ((step prog s k v).cpu j) =
      costAhead (s.g "lk_owner" ((s.cpu k).l "b")) ((s.cpu k).l "b") ((s.cpu k).l "tk")
        (s.cpu j) := by
    intro j
    by_cases hj : j = k
    · subst hj
      unfold costAhead
      rw [e2]
      simp
    · rw [step_cpu_other prog s k j v hj]
  exact Nat.le_antisymm (cpuSum_mono fun j => Nat.le_of_eq (hterm j))
    (cpuSum_mono fun j => Nat.le_of_eq (hterm j).symm)

/-- No step lengthens a ticket's tenure, and a step of the CPU its
holder waits on shortens it. -/
theorem tenure_step (hI : Inv s) (hg : GoodPick s) (d k : Fin n) (v : Nat)
    (hh : holding (s.cpu d)) (hh' : holding ((step prog s k v).cpu d)) :
    tenure (step prog s k v) ((step prog s k v).cpu d) ≤ tenure s (s.cpu d) ∧
    (aw s d k → tenure (step prog s k v) ((step prog s k v).cpu d) < tenure s (s.cpu d)) := by
  by_cases hkd : k = d
  · subst hkd
    rcases lock_cases s k v with hS | hT | hSv
    · obtain ⟨e1, e2⟩ := hS.same hh
      by_cases hsv : s.g "lk_owner" ((s.cpu k).l "b") = (s.cpu k).l "tk"
      · have hdec := rkOwner_dec hg k v hh hsv ⟨hS.ns.2.2.1, hS.ns.2.2.2.1, hS.ns.2.2.2.2⟩
        unfold tenure
        rw [e1, e2, hS.own]
        simp only [hsv, ↓reduceIte]
        exact ⟨Nat.le_of_lt hdec, fun _ => hdec⟩
      · have hw := wait_own k v hS hh
        have hsec : SEC ((step prog s k v).cpu k) = SEC (s.cpu k) := by
          unfold SEC; simp only [hS.side hh]
        have he : tenure (step prog s k v) ((step prog s k v).cpu k) = tenure s (s.cpu k) := by
          unfold tenure
          rw [e1, e2, hS.own]
          simp only [hsv, ↓reduceIte, hsec, hw]
        refine ⟨Nat.le_of_eq he, fun ha => ?_⟩
        unfold aw at ha
        simp only [hh, hsv, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at ha
        exact absurd ha.2.2.symm hsv
    · exact absurd hh hT.nh
    · exact absurd hh' hSv.nh'
  · have e := step_cpu_other prog s k d v (Ne.symm hkd)
    rw [e]
    by_cases hc : inCrit (s.cpu d)
    · have hsv := ((hI.lkCpu d).2.2 hc).symm
      have hsv' := ((inv_step s k v hI).lkCpu d).2.2 (by rw [e]; exact hc)
      rw [e] at hsv'
      have he : tenure (step prog s k v) (s.cpu d) = tenure s (s.cpu d) := by
        unfold tenure; simp only [hsv, hsv'.symm, ↓reduceIte]
      refine ⟨Nat.le_of_eq he, fun ha => ?_⟩
      unfold aw at ha
      simp only [hh, hsv, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at ha
      exact absurd ha hkd
    · obtain ⟨hle, hlt⟩ := lp_other hI hg d k hkd v hh
      rw [tenure_spin _ hc, tenure_spin _ hc]
      refine ⟨by omega, fun ha => ?_⟩
      unfold aw at ha
      split at ha
      · rename_i hu
        obtain ⟨a1, a2, a3⟩ := ha
        have := hlt hu.2 a1 a2 a3
        omega
      · exact absurd ha hkd

theorem ranked_tenure {s0 : Sys n} (h0 : Sound s0) (d : Fin n) :
    Ranked prog s0 (fun s => holding (s.cpu d) ∧ GoodPick s) (fun s k => aw s d k)
      (fun s m => tenure s (s.cpu d) = m) where
  pos := by
    intro s m _ _ hm
    rw [← hm]; exact tenure_pos s _
  step := by
    intro s m k v hr hP hm hP'
    obtain ⟨hle, hlt⟩ := tenure_step (sound_reach h0 hr).inv hP.2 d k v hP.1 hP'.1
    exact ⟨_, rfl, hm ▸ hle, fun ha => hm ▸ hlt ha⟩

/-- **A chain lock's ticket is served in turn.** From the fetch-add
that takes a ticket to the one that serves the next, the holders of
the tickets ahead, one after another, and then the CPU itself take at
most `(n + 1) * CHAIN` steps between them, the pops' picks good: a
tenure for each CPU that can be ahead, and its own. This is the
ticket lock's promise to an acquirer, and it is to that acquirer:
nobody who comes later is served first. -/
theorem chain_tenure_bounded {s0 s : Sys n} (h0 : Sound s0) (d : Fin n) {σ : Trace n} {c : Nat}
    (hr : Reach prog s0 s)
    (ha : Awaited prog (fun s => holding (s.cpu d) ∧ GoodPick s) (fun s k => aw s d k) s σ c) :
    c ≤ (n + 1) * CHAIN :=
  Nat.le_trans ((ranked_tenure h0 d).bound hr rfl ha) (tenure_le s _)

/-- A ticket's holder waits on someone: itself, or the holder of the
ticket being served. -/
theorem chain_awaited (hs : Sound s) (d : Fin n) (hh : holding (s.cpu d)) : ∃ k, aw s d k := by
  by_cases hu : s.g "lk_owner" ((s.cpu d).l "b") ≠ (s.cpu d).l "tk"
  · obtain ⟨hlo, hhi⟩ := (hs.inv.lkCpu d).1 hh
    obtain ⟨k, hk, hb, ht⟩ := hs.tick ((s.cpu d).l "b") (s.g "lk_owner" ((s.cpu d).l "b"))
      (Nat.le_refl _) (by omega)
    refine ⟨k, ?_⟩
    unfold aw
    simp only [hh, hu, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact ⟨hk, hb, ht⟩
  · refine ⟨d, ?_⟩
    unfold aw
    simp only [hu, and_false, ↓reduceIte]

/-! ## The adaptive lock: someone takes it

The adaptive lock promises no acquirer its turn ("Barging starves",
below). What it promises is that the lock is not left idle: while any
thread wants it, some thread takes it within a bound. -/

/-- In `adaptive_acquire(l)`, the lock not yet taken. -/
def wants (c : Cpu) (l : Nat) : Prop := c.l "l" = l ∧ 7 ≤ c.pc ∧ c.pc ≤ 42 ∧ ¬ holds c

/-- Lock `l` was just taken: a compare-and-swap of its owner word has
succeeded and its CPU is one step past it. -/
def acq (s : Sys n) (l : Nat) : Prop :=
  ∃ c, (s.cpu c).l "l" = l ∧ ((s.cpu c).pc = 9 ∨ (s.cpu c).pc = 26) ∧ (s.cpu c).l "old" = 0

/-- Lock `l` is wanted: some thread is acquiring it, no pick in flight
is bad, and it has not just been taken. -/
structure Want (s : Sys n) (l : Nat) : Prop where
  lock : 1 ≤ l
  good : GoodPick s
  some : ∃ c, wants (s.cpu c) l
  fresh : ¬ acq s l

/-- Awake in the acquire, short of a compare-and-swap: spinning, in
the slow path up to its second attempt, or woken. -/
def awake (g : Store) (c : Cpu) : Prop :=
  (7 ≤ c.pc ∧ c.pc ≤ 9) ∨ (12 ≤ c.pc ∧ c.pc ≤ 25) ∨ c.pc = 41 ∨ c.pc = 42 ∨
  (36 ≤ c.pc ∧ c.pc ≤ 40 ∧ g "state" (c.id + 1) = WAKING)

/-- On the way to the next taking of `l`: its holder, while it is
held; once it is free, a thread awake in its acquire, or, while a
wake is owed, a releaser on the way to that wake. -/
def acand (s : Sys n) (l : Nat) (c : Cpu) : Prop :=
  c.l "l" = l ∧ (holds c ∨ (s.g "owner" l = 0 ∧ (awake s.g c ∨ ((owes s l ∨ popped s l) ∧ rel c))))

/-- The bound: lock `l` wanted on `n` CPUs is taken within this many
steps of the CPUs waited on: the holder's section and release, then
the wake and the woken thread's way to the lock, or a spinner's. -/
def ACQ_MAX (n S D : Nat) : Nat := S + D + 38 + n * CHAIN

/-- A candidate's rank: the holder's steps to its release and the
worst of what follows; a releaser's steps to its wake and the woken
thread's to its compare-and-swap; an awake thread's to its own. -/
def ark (S D : Nat) (s : Sys n) (c : Cpu) : Nat :=
  if c.pc = 49 then 31 + n * CHAIN
  else if c.pc = 48 then 32 + n * CHAIN
  else if c.pc = 47 then D + 32 + n * CHAIN
  else if c.pc = 46 then D + 33 + n * CHAIN
  else if c.pc = 45 then D + 34 + n * CHAIN
  else if c.pc = 44 then D + 35 + n * CHAIN
  else if c.pc = 43 then S + D + 35 + n * CHAIN
  else if c.pc = 10 then S + D + 36 + n * CHAIN
  else if 26 ≤ c.pc ∧ c.pc ≤ 29 then S + D + 65 - c.pc + n * CHAIN
  else if 50 ≤ c.pc then rk S D s c + 10
  else if c.pc = 8 then 1
  else if c.pc = 7 then 2
  else if c.pc = 42 then 3
  else if c.pc = 41 then 4
  else if c.pc = 15 then 4
  else if c.pc = 14 then 5
  else if c.pc = 25 then 1
  else if c.pc = 24 then 2
  else if 19 ≤ c.pc ∧ c.pc ≤ 23 then 2 + lp s c
  else if 16 ≤ c.pc ∧ c.pc ≤ 18 then 27 - c.pc + n * CHAIN
  else if c.pc = 13 then 12 + n * CHAIN
  else if c.pc = 12 then 13 + n * CHAIN
  else if c.pc = 9 then 14 + n * CHAIN
  else if c.pc = 37 then (if c.l "st2" = 0 then 9 else 5)
  else if c.pc = 40 then (if c.l "st2" = 0 then 10 else 6)
  else if c.pc = 39 then 7
  else if c.pc = 38 then 8
  else 6

theorem ark_bd (S D : Nat) (s : Sys n) {l : Nat} {c : Cpu} (h : acand s l c)
    (hf : ¬ ((c.pc = 9 ∨ c.pc = 26) ∧ c.l "old" = 0)) :
    0 < ark S D s c ∧ ark S D s c ≤ ACQ_MAX n S D := by
  have hlp := lp_le s c
  obtain ⟨-, h⟩ := h
  unfold holds awake rel at h
  unfold ACQ_MAX
  pc_cases c.pc : 82 with hp <;>
    first
    | omega
    | (simp [ark, rk, hp] <;> omega)
    | (simp [ark, rk, hp]; split <;> omega)

theorem ark_awake_le (S D : Nat) (s : Sys n) {c : Cpu} (h : awake s.g c) :
    ark S D s c ≤ 14 + n * CHAIN := by
  have hlp := lp_le s c
  unfold awake at h
  pc_cases c.pc : 82 with hp <;>
    first
    | omega
    | (simp [ark, hp] <;> omega)
    | (simp [ark, hp]; split <;> omega)

theorem ark_sleep (S D : Nat) (s : Sys n) {c : Cpu} (h : 36 ≤ c.pc ∧ c.pc ≤ 40) :
    ark S D s c ≤ 10 := by
  obtain ⟨h1, h2⟩ := h
  pc_cases c.pc : 36 .. 41 with hp <;>
    first
    | omega
    | (simp [ark, hp]; done)
    | (simp [ark, hp]; split <;> omega)

theorem ark_rel (S D : Nat) (s : Sys n) {c : Cpu} (h : rel c) : ark S D s c = rk S D s c + 10 := by
  unfold rel at h
  have h1 : 50 ≤ c.pc := by omega
  unfold ark
  simp only [show ¬ c.pc = 49 from by omega, show ¬ c.pc = 48 from by omega,
    show ¬ c.pc = 47 from by omega, show ¬ c.pc = 46 from by omega, show ¬ c.pc = 45 from by omega,
    show ¬ c.pc = 44 from by omega, show ¬ c.pc = 43 from by omega,
    show ¬ c.pc = 10 from by omega, show ¬ (26 ≤ c.pc ∧ c.pc ≤ 29) from by omega, h1, ↓reduceIte]

theorem ark_aspin (S D : Nat) (s : Sys n) {c : Cpu} (h : 19 ≤ c.pc ∧ c.pc ≤ 23) :
    ark S D s c = 2 + lp s c := by
  obtain ⟨h1, h2⟩ := h
  pc_cases c.pc : 19 .. 24 with hp <;> first | omega | simp [ark, hp]

/-- Only a spinner's rank reads memory. -/
theorem ark_out (S D : Nat) (s s' : Sys n) {c : Cpu} (h1 : ¬ (19 ≤ c.pc ∧ c.pc ≤ 23))
    (h2 : ¬ (57 ≤ c.pc ∧ c.pc ≤ 61)) : ark S D s' c = ark S D s c := by
  unfold ark
  simp only [h1, ↓reduceIte, rk_out S D s s' h2]

/-- A releaser's rank is below every holder's and every comer's. -/
theorem rel_of_rk {S D : Nat} {l : Nat} {c : Cpu} (hc : cand s.g l c)
    (h : rk S D s c ≤ 20 + n * CHAIN) : rel c := by
  obtain ⟨-, hc⟩ := hc
  rcases hc with hc | hc | hc
  · exfalso
    unfold holds at hc
    revert h
    pc_cases c.pc : 82 with hp <;> first | omega | (simp [rk, hp] <;> omega)
  · exact hc
  · exfalso
    unfold com at hc
    revert h
    pc_cases c.pc : 82 with hp <;>
      first
      | omega
      | (simp [rk, hp] <;> omega)
      | (simp [rk, hp]; split <;> omega)

theorem rk_rel_le (S D : Nat) (s : Sys n) {c : Cpu} (h : rel c) : rk S D s c ≤ 20 + n * CHAIN := by
  have hlp := lp_le s c
  unfold rel at h
  pc_cases c.pc : 82 with hp <;> first | omega | (simp [rk, hp] <;> omega)

/-- A thread that wants a lock owing no wake is awake. -/
theorem want_awake (hs : Sound s) {l : Nat} {c : Fin n} (hw : wants (s.cpu c) l)
    (hno : ¬ owes s l) (hnp : ¬ popped s l) : awake s.g (s.cpu c) := by
  obtain ⟨hl, h1, h2, hnh⟩ := hw
  have hc := hs.inv.cpu c
  have hid := hs.inv.ids c
  unfold awake
  by_cases hA : (7 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 9) ∨ (12 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 25) ∨
      (s.cpu c).pc = 41 ∨ (s.cpu c).pc = 42
  · rcases hA with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hd := hc.dead
    by_cases h36 : 36 ≤ (s.cpu c).pc
    · -- asleep: enrolled, popped, or woken
      have hsp : spinning (s.cpu c) := by unfold spinning; omega
      rcases hc.spin hsp with ⟨e1, -⟩ | ⟨e1, e2 | e2⟩
      · exact absurd (Or.inl ⟨_, e1.trans hl⟩) hno
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h36, by omega, e2⟩)))
      · obtain ⟨c', hp', ht'⟩ := hs.inv.spinBlocked c hsp (by rw [← hid]; exact e1)
          (by rw [← hid]; exact e2)
        have := hs.live.wakeL c' c hp' ht'.symm
        exact absurd ⟨c', hp', this.symm.trans hl⟩ hnp
    · by_cases h32 : 32 ≤ (s.cpu c).pc
      · have := hc.ontsEnr (by unfold enrolled; omega)
        exact absurd (Or.inl ⟨_, this.trans hl⟩) hno
      · -- 10, 26 to 29, 31: a holder, or about to enrol
        have hent : ent (s.cpu c) := by
          unfold holds at hnh; unfold ent; omega
        exact absurd (Or.inr ⟨c, hent, hl⟩) hno

/-! ### Steps -/

set_option hygiene false in
macro "os_k " hp:ident : tactic => `(tactic| (
  revert hna
  step_simp $hp prog_eq
  intro hna
  first | exact h0 | (simp [Store.set_def]; first | exact h0 | (intro _; exact h0))))

set_option maxHeartbeats 4000000 in
/-- A free lock stays free until it is taken. -/
theorem owner_stays (k : Fin n) (v : Nat) {l : Nat} (hna : ¬ acq (step prog s k v) l)
    (h0 : s.g "owner" l = 0) : (step prog s k v).g "owner" l = 0 := by
  pc_cases (s.cpu k).pc : 82 with hp
  · os_k hp   -- 0
  · os_k hp   -- 1
  · os_k hp   -- 2
  · os_k hp   -- 3
  · os_k hp   -- 4
  · os_k hp   -- 5
  · os_k hp   -- 6
  · os_k hp   -- 7
  · by_cases h1 : s.g "owner" ((s.cpu k).l "l") = 0   -- 8
    · by_cases e : (s.cpu k).l "l" = l
      · exfalso
        refine hna ⟨k, ?_, ?_, ?_⟩
        · step_simp hp prog_eq; simp [upd_apply, e]
        · step_simp hp prog_eq; simp
        · step_simp hp prog_eq; simp [upd_apply, h1]
      · step_simp hp prog_eq
        simp only [h1, ↓reduceIte, Store.set_def]
        have e' : ¬ l = (s.cpu k).l "l" := fun x => e x.symm
        simp [e', h0]
    · step_simp hp prog_eq
      simp only [h1, ↓reduceIte]
      exact h0
  · os_k hp   -- 9
  · os_k hp   -- 10
  · os_k hp   -- 11
  · os_k hp   -- 12
  · os_k hp   -- 13
  · os_k hp   -- 14
  · os_k hp   -- 15
  · os_k hp   -- 16
  · os_k hp   -- 17
  · os_k hp   -- 18
  · os_k hp   -- 19
  · os_k hp   -- 20
  · os_k hp   -- 21
  · os_k hp   -- 22
  · os_k hp   -- 23
  · os_k hp   -- 24
  · by_cases h1 : s.g "owner" ((s.cpu k).l "l") = 0   -- 25
    · by_cases e : (s.cpu k).l "l" = l
      · exfalso
        refine hna ⟨k, ?_, ?_, ?_⟩
        · step_simp hp prog_eq; simp [upd_apply, e]
        · step_simp hp prog_eq; simp
        · step_simp hp prog_eq; simp [upd_apply, h1]
      · step_simp hp prog_eq
        simp only [h1, ↓reduceIte, Store.set_def]
        have e' : ¬ l = (s.cpu k).l "l" := fun x => e x.symm
        simp [e', h0]
    · step_simp hp prog_eq
      simp only [h1, ↓reduceIte]
      exact h0
  · os_k hp   -- 26
  · os_k hp   -- 27
  · os_k hp   -- 28
  · os_k hp   -- 29
  · os_k hp   -- 30
  · os_k hp   -- 31
  · os_k hp   -- 32
  · os_k hp   -- 33
  · os_k hp   -- 34
  · os_k hp   -- 35
  · os_k hp   -- 36
  · os_k hp   -- 37
  · os_k hp   -- 38
  · os_k hp   -- 39
  · os_k hp   -- 40
  · os_k hp   -- 41
  · os_k hp   -- 42
  · os_k hp   -- 43
  · os_k hp   -- 44
  · os_k hp   -- 45
  · os_k hp   -- 46
  · os_k hp   -- 47
  · os_k hp   -- 48
  · step_simp hp prog_eq   -- 49
    simp only [Store.set_def]
    split
    · rfl
    · exact h0
  · os_k hp   -- 50
  · os_k hp   -- 51
  · os_k hp   -- 52
  · os_k hp   -- 53
  · os_k hp   -- 54
  · os_k hp   -- 55
  · os_k hp   -- 56
  · os_k hp   -- 57
  · os_k hp   -- 58
  · os_k hp   -- 59
  · os_k hp   -- 60
  · os_k hp   -- 61
  · os_k hp   -- 62
  · os_k hp   -- 63
  · os_k hp   -- 64
  · os_k hp   -- 65
  · os_k hp   -- 66
  · os_k hp   -- 67
  · os_k hp   -- 68
  · os_k hp   -- 69
  · os_k hp   -- 70
  · os_k hp   -- 71
  · os_k hp   -- 72
  · os_k hp   -- 73
  · by_cases h1 : s.g "state" ((s.cpu k).l "t") = 0   -- 74
    · step_simp hp prog_eq
      simp only [h1, ↓reduceIte]
      simp [Store.set_def]; exact h0
    · step_simp hp prog_eq
      simp only [h1, ↓reduceIte]
      exact h0
  · os_k hp   -- 75
  · os_k hp   -- 76
  · os_k hp   -- 77
  · os_k hp   -- 78
  · os_k hp   -- 79
  · os_k hp   -- 80
  · os_k hp   -- 81
  · step_halted prog prog_eq h0 (s.cpu k).pc

set_option hygiene false in
macro "ws_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  first
  | (left; simp [wants, holds, $hp:ident, upd_apply, hl]; done)
  | (left; split <;> simp [wants, holds, $hp:ident, upd_apply, hl] <;> omega)))

set_option maxHeartbeats 4000000 in
/-- A thread that wants a lock wants it until it is taken. -/
theorem wants_step (hI : Inv s) (k : Fin n) (v : Nat) {l : Nat} (hw : wants (s.cpu k) l) :
    wants ((step prog s k v).cpu k) l ∨ acq (step prog s k v) l := by
  obtain ⟨hl, h1, h2, hnh⟩ := hw
  have hd := (hI.cpu k).dead
  unfold holds at hnh
  pc_cases (s.cpu k).pc : 7 .. 43 with hp
  · omega
  · ws_k hp   -- 7
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0   -- 8
    · right
      refine ⟨k, ?_, ?_, ?_⟩
      · step_simp hp prog_eq; simp [upd_apply, hl]
      · step_simp hp prog_eq; simp
      · step_simp hp prog_eq; simp [upd_apply, h0]
    · left
      have h0' : ¬ s.g "owner" l = 0 := hl ▸ h0
      step_simp hp prog_eq
      simp [wants, holds, upd_apply, hl, h0']
  · have ho : (s.cpu k).l "old" ≠ 0 := by omega   -- 9
    left
    step_simp hp prog_eq
    simp [wants, holds, upd_apply, hl, ho]
  · omega   -- 10
  · omega   -- 11
  · ws_k hp   -- 12
  · ws_k hp   -- 13
  · ws_k hp   -- 14
  · ws_k hp   -- 15
  · ws_k hp   -- 16
  · ws_k hp   -- 17
  · ws_k hp   -- 18
  · ws_k hp   -- 19
  · ws_k hp   -- 20
  · ws_k hp   -- 21
  · ws_k hp   -- 22
  · ws_k hp   -- 23
  · ws_k hp   -- 24
  · by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0   -- 25
    · right
      refine ⟨k, ?_, ?_, ?_⟩
      · step_simp hp prog_eq; simp [upd_apply, hl]
      · step_simp hp prog_eq; simp
      · step_simp hp prog_eq; simp [upd_apply, h0]
    · left
      have h0' : ¬ s.g "owner" l = 0 := hl ▸ h0
      step_simp hp prog_eq
      simp [wants, holds, upd_apply, hl, h0']
  · have ho : (s.cpu k).l "old" ≠ 0 := by omega   -- 26
    left
    step_simp hp prog_eq
    simp [wants, holds, upd_apply, hl, ho]
  · omega   -- 27
  · omega   -- 28
  · omega   -- 29
  · omega   -- 30
  · ws_k hp   -- 31
  · ws_k hp   -- 32
  · ws_k hp   -- 33
  · ws_k hp   -- 34
  · ws_k hp   -- 35
  · ws_k hp   -- 36
  · ws_k hp   -- 37
  · ws_k hp   -- 38
  · ws_k hp   -- 39
  · ws_k hp   -- 40
  · ws_k hp   -- 41
  · ws_k hp   -- 42
  · omega

set_option maxHeartbeats 4000000 in
/-- The holder's steps to its release. -/
theorem hold_step {S D : Nat} (hS : 0 < S) (hD : 0 < D) (k : Fin n) (v : Nat) (hh : holds (s.cpu k))
    (hna : ¬ (((s.cpu k).pc = 9 ∨ (s.cpu k).pc = 26) ∧ (s.cpu k).l "old" = 0))
    (hnr : (s.cpu k).pc ≠ 49) :
    holds ((step prog s k v).cpu k) ∧ ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" ∧
    ark S D (step prog s k v) ((step prog s k v).cpu k) < ark S D s (s.cpu k) := by
  unfold holds at hh
  pc_cases (s.cpu k).pc : 82 with hp <;>
    first
    | omega
    | (step_simp hp prog_eq
       refine ⟨by simp [holds], by simp [upd_apply], ?_⟩
       simp [ark, hp] <;> omega)
    | (step_simp hp prog_eq
       split <;> (refine ⟨by simp [holds], by simp [upd_apply], ?_⟩; simp [ark, hp] <;> omega))

set_option hygiene false in
macro "aw_k " hp:ident : tactic => `(tactic| (
  clear hna hI hsv h0
  (try simp [awake, $hp:ident] at haw)
  step_simp $hp prog_eq
  first
  | (refine ⟨?_, ?_, ?_⟩ <;>
       simp [awake, ark, lp, notice, CHAIN, WAKING, $hp:ident, upd_apply, *] <;> omega)
  | (split <;> rename_i hc <;> simp at hc <;> refine ⟨?_, ?_, ?_⟩ <;>
       simp [awake, ark, lp, notice, CHAIN, WAKING, $hp:ident, upd_apply, *] <;> omega)))

set_option maxHeartbeats 4000000 in
/-- A thread awake in its acquire of a free lock comes to its
compare-and-swap, which takes the lock. -/
theorem awake_step {S D : Nat} (hI : Inv s) (k : Fin n) (v : Nat) {l : Nat}
    (hl : (s.cpu k).l "l" = l) (h0 : s.g "owner" l = 0) (hna : ¬ acq (step prog s k v) l)
    (haw : awake s.g (s.cpu k))
    (hsv : holding (s.cpu k) → s.g "lk_owner" ((s.cpu k).l "b") = (s.cpu k).l "tk") :
    awake (step prog s k v).g ((step prog s k v).cpu k) ∧ ((step prog s k v).cpu k).l "l" = l ∧
    ark S D (step prog s k v) ((step prog s k v).cpu k) < ark S D s (s.cpu k) := by
  pc_cases (s.cpu k).pc : 82 with hp
  · exfalso; simp [awake, hp] at haw   -- 0
  · exfalso; simp [awake, hp] at haw   -- 1
  · exfalso; simp [awake, hp] at haw   -- 2
  · exfalso; simp [awake, hp] at haw   -- 3
  · exfalso; simp [awake, hp] at haw   -- 4
  · exfalso; simp [awake, hp] at haw   -- 5
  · exfalso; simp [awake, hp] at haw   -- 6
  · aw_k hp   -- 7
  · exfalso   -- 8: the lock is free, so this takes it
    rw [← hl] at h0
    refine hna ⟨k, ?_, ?_, ?_⟩
    · step_simp hp prog_eq; simp [upd_apply, hl]
    · step_simp hp prog_eq; simp
    · step_simp hp prog_eq; simp [upd_apply, h0]
  · have ho : (s.cpu k).l "old" ≠ 0 := fun e => by   -- 9
      have := (hI.cpu k).holdS (Or.inl ⟨hp, e⟩)
      rw [hl, h0] at this; omega
    aw_k hp
  · exfalso; simp [awake, hp] at haw   -- 10
  · exfalso; simp [awake, hp] at haw   -- 11
  · aw_k hp   -- 12
  · aw_k hp   -- 13
  · aw_k hp   -- 14
  · aw_k hp   -- 15
  · aw_k hp   -- 16
  · aw_k hp   -- 17
  · have hw := lp_le (step prog s k v) ((step prog s k v).cpu k)   -- 18
    have hpc : ((step prog s k v).cpu k).pc = 19 := by step_simp hp prog_eq; simp
    have hl' : ((step prog s k v).cpu k).l "l" = l := by
      step_simp hp prog_eq; simp [upd_apply, hl]
    refine ⟨Or.inr (Or.inl (by omega)), hl', ?_⟩
    have e1 := ark_aspin S D (step prog s k v) (c := (step prog s k v).cpu k) (by omega)
    have e2 : ark S D s (s.cpu k) = 9 + n * CHAIN := by simp [ark, hp]
    omega
  · have hs := hsv (by simp [holding, hp])   -- 19
    aw_k hp
  · have hs := hsv (by simp [holding, hp])   -- 20
    aw_k hp
  · have hs := hsv (by simp [holding, hp])   -- 21
    aw_k hp
  · have hs := hsv (by simp [holding, hp])   -- 22
    aw_k hp
  · have hs := hsv (by simp [holding, hp])   -- 23
    clear hna hI hsv h0
    step_simp hp prog_eq
    by_cases hx : (s.cpu k).l "sv" = (s.cpu k).l "tk" <;> refine ⟨?_, ?_, ?_⟩ <;>
      simp [awake, ark, lp, notice, hp, upd_apply, hl, hs, hx]
  · aw_k hp   -- 24
  · exfalso   -- 25: the lock is free, so this takes it
    rw [← hl] at h0
    refine hna ⟨k, ?_, ?_, ?_⟩
    · step_simp hp prog_eq; simp [upd_apply, hl]
    · step_simp hp prog_eq; simp
    · step_simp hp prog_eq; simp [upd_apply, h0]
  · exfalso; simp [awake, hp] at haw   -- 26
  · exfalso; simp [awake, hp] at haw   -- 27
  · exfalso; simp [awake, hp] at haw   -- 28
  · exfalso; simp [awake, hp] at haw   -- 29
  · exfalso; simp [awake, hp] at haw   -- 30
  · exfalso; simp [awake, hp] at haw   -- 31
  · exfalso; simp [awake, hp] at haw   -- 32
  · exfalso; simp [awake, hp] at haw   -- 33
  · exfalso; simp [awake, hp] at haw   -- 34
  · exfalso; simp [awake, hp] at haw   -- 35
  · have hself := (hI.cpu k).self (by omega)   -- 36
    aw_k hp
  · aw_k hp   -- 37
  · aw_k hp   -- 38
  · have hself := (hI.cpu k).self (by omega)   -- 39
    aw_k hp
  · clear hna hI hsv h0   -- 40
    simp [awake, hp] at haw
    step_simp hp prog_eq
    by_cases hx : (s.cpu k).l "st2" = 0 <;> refine ⟨?_, ?_, ?_⟩ <;>
      simp [awake, ark, hp, upd_apply, hl, hx, haw]
  · have hself := (hI.cpu k).self (by omega)   -- 41
    aw_k hp
  · aw_k hp   -- 42
  · exfalso; simp [awake, hp] at haw   -- 43
  · exfalso; simp [awake, hp] at haw   -- 44
  · exfalso; simp [awake, hp] at haw   -- 45
  · exfalso; simp [awake, hp] at haw   -- 46
  · exfalso; simp [awake, hp] at haw   -- 47
  · exfalso; simp [awake, hp] at haw   -- 48
  · exfalso; simp [awake, hp] at haw   -- 49
  · exfalso; simp [awake, hp] at haw   -- 50
  · exfalso; simp [awake, hp] at haw   -- 51
  · exfalso; simp [awake, hp] at haw   -- 52
  · exfalso; simp [awake, hp] at haw   -- 53
  · exfalso; simp [awake, hp] at haw   -- 54
  · exfalso; simp [awake, hp] at haw   -- 55
  · exfalso; simp [awake, hp] at haw   -- 56
  · exfalso; simp [awake, hp] at haw   -- 57
  · exfalso; simp [awake, hp] at haw   -- 58
  · exfalso; simp [awake, hp] at haw   -- 59
  · exfalso; simp [awake, hp] at haw   -- 60
  · exfalso; simp [awake, hp] at haw   -- 61
  · exfalso; simp [awake, hp] at haw   -- 62
  · exfalso; simp [awake, hp] at haw   -- 63
  · exfalso; simp [awake, hp] at haw   -- 64
  · exfalso; simp [awake, hp] at haw   -- 65
  · exfalso; simp [awake, hp] at haw   -- 66
  · exfalso; simp [awake, hp] at haw   -- 67
  · exfalso; simp [awake, hp] at haw   -- 68
  · exfalso; simp [awake, hp] at haw   -- 69
  · exfalso; simp [awake, hp] at haw   -- 70
  · exfalso; simp [awake, hp] at haw   -- 71
  · exfalso; simp [awake, hp] at haw   -- 72
  · exfalso; simp [awake, hp] at haw   -- 73
  · exfalso; simp [awake, hp] at haw   -- 74
  · exfalso; simp [awake, hp] at haw   -- 75
  · exfalso; simp [awake, hp] at haw   -- 76
  · exfalso; simp [awake, hp] at haw   -- 77
  · exfalso; simp [awake, hp] at haw   -- 78
  · exfalso; simp [awake, hp] at haw   -- 79
  · exfalso; simp [awake, hp] at haw   -- 80
  · exfalso; simp [awake, hp] at haw   -- 81
  · exfalso; have := (hI.cpu k).pcMax; omega

set_option hygiene false in
macro "asp_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine ⟨by simp [awake], by simp [upd_apply, hl], ?_⟩
  rw [ark_aspin S D _ (by simp), ark_aspin S D s (by omega)]
  unfold lp
  simp only [upd_same, upd_apply, String.reduceEq, ↓reduceIte, hu]
  exact congrArg (fun x => 2 + (6 + x)) (wait_upd rfl (by simp [upd_apply]) (by simp [upd_apply]))))

/-- An acquirer spinning behind an earlier ticket stays where it is. -/
theorem aspin_step {S D : Nat} (hI : Inv s) {l : Nat} (k : Fin n) (v : Nat)
    (hpc : 19 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 23)
    (hu : s.g "lk_owner" ((s.cpu k).l "b") ≠ (s.cpu k).l "tk") (hl : (s.cpu k).l "l" = l) :
    awake (step prog s k v).g ((step prog s k v).cpu k) ∧ ((step prog s k v).cpu k).l "l" = l ∧
    ark S D (step prog s k v) ((step prog s k v).cpu k) = ark S D s (s.cpu k) := by
  have hfr := (hI.lkCpu k).2.1
  have hho := (hI.lkCpu k).1 (by unfold holding; omega)
  pc_cases (s.cpu k).pc : 19 .. 24 with hp
  · omega
  · asp_k hp   -- 19
  · have hne : (s.cpu k).l "sv" ≠ (s.cpu k).l "tk" := by   -- 20
      have := hfr (by unfold freshSv; omega); omega
    step_simp hp prog_eq
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    refine ⟨by simp [awake], by simp [hl], ?_⟩
    rw [ark_aspin S D _ (by simp), ark_aspin S D s (by omega)]
    unfold lp
    simp only [upd_same, ↓reduceIte, hu]
    exact congrArg (fun x => 2 + (6 + x)) (wait_upd rfl rfl rfl)
  · asp_k hp   -- 21
  · asp_k hp   -- 22
  · asp_k hp   -- 23
  · omega

/-- The wake: the thread popped is asleep in its acquire of the
waker's lock, and now WAKING. -/
theorem wake_step (hs : Sound s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 74) :
    ∃ c2 : Fin n, c2 ≠ k ∧ (s.cpu c2).l "l" = (s.cpu k).l "l" ∧
      (36 ≤ (s.cpu c2).pc ∧ (s.cpu c2).pc ≤ 40) ∧
      (step prog s k v).g "state" ((s.cpu c2).id + 1) = WAKING := by
  obtain ⟨c2, e2, hs2⟩ := hs.inv.wakerSpin k hp
  have hl2 := hs.live.wakeL k c2 hp e2
  have hc2 : c2 ≠ k := by intro e; subst e; unfold spinning at hs2; omega
  have hb := (hs.inv.cpu k).wakeBlocked hp
  refine ⟨c2, hc2, hl2, hs2, ?_⟩
  simp only [BLOCKED] at hb
  step_simp hp prog_eq
  simp only [hb, ↓reduceIte]
  rw [hs.inv.ids c2, e2]
  simp [Store.set_def, WAKING]

/-- No step leaves a candidate without one at its rank or below, and a
step of the CPU it waits on leaves one strictly below. -/
theorem acand_step {S D : Nat} (hs : Sound s) (hS : 0 < S) (hD : 0 < D) {l : Nat} (k : Fin n) (v : Nat)
    (hP : Want s l) (hP' : Want (step prog s k v) l) (c : Fin n) (hc : acand s l (s.cpu c)) :
    ∃ c', acand (step prog s k v) l ((step prog s k v).cpu c') ∧
      ark S D (step prog s k v) ((step prog s k v).cpu c') ≤ ark S D s (s.cpu c) ∧
      (aw s c k → ark S D (step prog s k v) ((step prog s k v).cpu c') < ark S D s (s.cpu c)) := by
  have hI := hs.inv
  have hs' := sound_step hs k v
  have hother : ∀ j, j ≠ k → (step prog s k v).cpu j = s.cpu j :=
    fun j hj => step_cpu_other prog s k j v hj
  obtain ⟨hl, hrole⟩ := hc
  rcases hrole with hh | ⟨h0, hrole⟩
  · -- the lock is held: its holder is waited on
    have hnacq : ¬ (((s.cpu c).pc = 9 ∨ (s.cpu c).pc = 26) ∧ (s.cpu c).l "old" = 0) :=
      fun h => hP.fresh ⟨c, hl, h.1, h.2⟩
    by_cases hkc : k = c
    · subst hkc
      by_cases hnr : (s.cpu k).pc = 49
      · -- the release: the lock is free, and somebody is on the way
        have hown' : (step prog s k v).g "owner" l = 0 := by
          rw [← hl]; step_simp hnr prog_eq; simp [Store.set_def]
        have hpc' : ((step prog s k v).cpu k).pc = 50 := by step_simp hnr prog_eq; simp
        have hl' : ((step prog s k v).cpu k).l "l" = l := by
          step_simp hnr prog_eq; simp [upd_apply, hl]
        have hark : ark S D s (s.cpu k) = 31 + n * CHAIN := by simp [ark, hnr]
        by_cases ho' : owes (step prog s k v) l ∨ popped (step prog s k v) l
        · have hrel' : rel ((step prog s k v).cpu k) := by unfold rel; omega
          refine ⟨k, ⟨hl', Or.inr ⟨hown', Or.inr ⟨ho', hrel'⟩⟩⟩, ?_⟩
          have hrk := rk_rel_le S D (step prog s k v) hrel'
          rw [ark_rel S D _ hrel', hark]
          exact ⟨by omega, fun _ => by omega⟩
        · obtain ⟨c0, hw0⟩ := hP'.some
          have ha0 := want_awake hs' hw0 (fun h => ho' (Or.inl h)) (fun h => ho' (Or.inr h))
          have := ark_awake_le S D (step prog s k v) ha0
          exact ⟨c0, ⟨hw0.1, Or.inr ⟨hown', Or.inl ha0⟩⟩, by omega, fun _ => by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hold_step hS hD k v hh hnacq hnr
        exact ⟨k, ⟨h2.trans hl, Or.inl h1⟩, Nat.le_of_lt h3, fun _ => h3⟩
    · have e := hother c (Ne.symm hkc)
      refine ⟨c, by rw [e]; exact ⟨hl, Or.inl hh⟩, ?_⟩
      rw [e]
      have h1 : ¬ (19 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 23) := by unfold holds at hh; omega
      have h2 : ¬ (57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 61) := by unfold holds at hh; omega
      rw [ark_out S D s _ h1 h2]
      refine ⟨Nat.le_refl _, fun ha => ?_⟩
      unfold aw at ha
      split at ha
      · rename_i hu
        have hcr : inCrit (s.cpu c) := by
          have := hu.1; unfold holding at this; unfold holds at hh; unfold inCrit; omega
        exact absurd ((hI.lkCpu c).2.2 hcr).symm hu.2
      · exact absurd ha hkc
  · -- the lock is free
    have h0' : (step prog s k v).g "owner" l = 0 := owner_stays k v hP'.fresh h0
    rcases hrole with haw | ⟨ho, hrel⟩
    · -- a thread awake in its acquire
      by_cases hkc : k = c
      · subst hkc
        by_cases hu : holding (s.cpu k) ∧ s.g "lk_owner" ((s.cpu k).l "b") ≠ (s.cpu k).l "tk"
        · have hcr : ¬ inCrit (s.cpu k) := fun h => hu.2 ((hI.lkCpu k).2.2 h).symm
          have hpc : 19 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 23 := by
            have := hu.1; unfold holding at this; unfold awake at haw; unfold inCrit at hcr; omega
          obtain ⟨a1, a2, a3⟩ := aspin_step (S := S) (D := D) hI k v hpc hu.2 hl
          refine ⟨k, ⟨a2, Or.inr ⟨h0', Or.inl a1⟩⟩, Nat.le_of_eq a3, fun ha => ?_⟩
          unfold aw at ha
          simp only [hu, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at ha
          exact absurd ha.2.2.symm hu.2
        · obtain ⟨a1, a2, a3⟩ := awake_step (S := S) (D := D) hI k v hl h0 hP'.fresh haw
            (fun hh => Classical.byContradiction fun hne => hu ⟨hh, hne⟩)
          exact ⟨k, ⟨a2, Or.inr ⟨h0', Or.inl a1⟩⟩, Nat.le_of_lt a3, fun _ => a3⟩
      · have e := hother c (Ne.symm hkc)
        have hid : (s.cpu c).id + 1 ≠ (s.cpu k).id + 1 := by
          rw [hI.ids c, hI.ids k]; intro h; exact hkc (Fin.ext (by omega))
        have haw' : awake (step prog s k v).g (s.cpu c) := by
          rcases haw with h | h | h | h | ⟨h1, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, waking_step hI k v _ hid h3⟩)))
        refine ⟨c, by rw [e]; exact ⟨hl, Or.inr ⟨h0', Or.inl haw'⟩⟩, ?_⟩
        rw [e]
        by_cases hsp : 19 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 23
        · have hh : holding (s.cpu c) := by unfold holding; omega
          obtain ⟨hle, hlt⟩ := lp_other hI hP.good c k hkc v hh
          rw [ark_aspin S D _ hsp, ark_aspin S D s hsp]
          refine ⟨by omega, fun ha => ?_⟩
          unfold aw at ha
          split at ha
          · rename_i hu
            obtain ⟨a1, a2, a3⟩ := ha
            have := hlt hu.2 a1 a2 a3
            omega
          · exact absurd ha hkc
        · have hrs : ¬ (57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 61) := by unfold awake at haw; omega
          rw [ark_out S D s _ hsp hrs]
          refine ⟨Nat.le_refl _, fun ha => ?_⟩
          unfold aw at ha
          split at ha
          · rename_i hu
            have hcr : ¬ inCrit (s.cpu c) := fun h => hu.2 ((hI.lkCpu c).2.2 h).symm
            exfalso
            have := hu.1; unfold holding at this; unfold awake at haw; unfold inCrit at hcr; omega
          · exact absurd ha hkc
    · -- a releaser, with a wake owed
      have hcand : cand s.g l (s.cpu c) := ⟨hl, Or.inr (Or.inl hrel)⟩
      have hrkpos := (rk_bd S D s hcand).1
      have hark := ark_rel S D s hrel
      have hwake : (s.cpu k).pc = 74 → (s.cpu k).l "l" = l →
          ∃ c2, acand (step prog s k v) l ((step prog s k v).cpu c2) ∧
            ark S D (step prog s k v) ((step prog s k v).cpu c2) ≤ 10 := by
        intro hp hlk
        obtain ⟨c2, hc2, hl2, hs2, hst⟩ := wake_step hs k v hp
        have e2 := hother c2 hc2
        refine ⟨c2, ?_, ?_⟩
        · rw [e2]
          exact ⟨hl2.trans hlk, Or.inr ⟨h0', Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hs2.1, hs2.2, hst⟩))))⟩⟩
        · rw [e2]; exact ark_sleep S D _ hs2
      by_cases hkc : k = c
      · subst hkc
        by_cases hwk : (s.cpu k).pc = 74
        · obtain ⟨c2, a1, a2⟩ := hwake hwk hl
          have : rk S D s (s.cpu k) = 1 := by simp [rk, hwk]
          exact ⟨c2, a1, by omega, fun _ => by omega⟩
        · have ho' : owes (step prog s k v) l ∨ popped (step prog s k v) l := by
            rcases ho with ho | ⟨c2, hp2, hl2⟩
            · exact owes_fwd hI hP.lock k v ho
            · have : c2 ≠ k := fun e => hwk (e ▸ hp2)
              exact Or.inr ⟨c2, by rw [hother c2 this]; exact ⟨hp2, hl2⟩⟩
          by_cases hu : holding (s.cpu k) ∧ s.g "lk_owner" ((s.cpu k).l "b") ≠ (s.cpu k).l "tk"
          · have hpc := cand_spin hI hcand hu.1 hu.2
            obtain ⟨a1, a2, a3⟩ := spin_step (S := S) (D := D) hI k v hpc hu.2 hl
            refine ⟨k, ⟨a1, Or.inr ⟨h0', Or.inr ⟨ho', a2⟩⟩⟩, ?_, fun ha => ?_⟩
            · rw [ark_rel S D _ a2, hark, a3]; exact Nat.le_refl _
            · unfold aw at ha
              simp only [hu, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at ha
              exact absurd ha.2.2.symm hu.2
          · obtain ⟨c', a1, a2⟩ := own_step hI hs.held hS hD k v hP.lock hP.good ho hwk hcand
              (fun hh => Classical.byContradiction fun hne => hu ⟨hh, hne⟩)
            have hrk := rk_rel_le S D s hrel
            have hrel' := rel_of_rk (S := S) (D := D) a1 (by omega)
            refine ⟨c', ⟨a1.1, Or.inr ⟨h0', Or.inr ⟨ho', hrel'⟩⟩⟩, ?_⟩
            rw [ark_rel S D _ hrel', hark]
            exact ⟨by omega, fun _ => by omega⟩
      · have e := hother c (Ne.symm hkc)
        by_cases ho' : owes (step prog s k v) l ∨ popped (step prog s k v) l
        · refine ⟨c, by rw [e]; exact ⟨hl, Or.inr ⟨h0', Or.inr ⟨ho', hrel⟩⟩⟩, ?_⟩
          rw [e, ark_rel S D _ hrel, hark]
          by_cases hsp : 57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 61
          · have hh : holding (s.cpu c) := by unfold holding; omega
            obtain ⟨hle, hlt⟩ := lp_other hI hP.good c k hkc v hh
            rw [rk_spin S D _ hsp, rk_spin S D s hsp]
            refine ⟨by omega, fun ha => ?_⟩
            unfold aw at ha
            split at ha
            · rename_i hu
              obtain ⟨a1, a2, a3⟩ := ha
              have := hlt hu.2 a1 a2 a3
              omega
            · exact absurd ha hkc
          · rw [rk_out S D s _ hsp]
            refine ⟨Nat.le_refl _, fun ha => ?_⟩
            unfold aw at ha
            split at ha
            · rename_i hu; exact absurd (cand_spin hI hcand hu.1 hu.2) hsp
            · exact absurd ha hkc
        · -- the wake owed was just made, by this step
          have hkw : (s.cpu k).pc = 74 ∧ (s.cpu k).l "l" = l := by
            rcases ho with ho | ⟨c2, hp2, hl2⟩
            · exact absurd (owes_fwd hI hP.lock k v ho) ho'
            · by_cases e2 : c2 = k
              · subst e2; exact ⟨hp2, hl2⟩
              · exact absurd (Or.inr ⟨c2, by rw [hother c2 e2]; exact ⟨hp2, hl2⟩⟩) ho'
          obtain ⟨c2, a1, a2⟩ := hwake hkw.1 hkw.2
          exact ⟨c2, a1, by omega, fun _ => by omega⟩

/-- While a lock is wanted, someone is on the way to taking it. -/
theorem acand_exists (hs : Sound s) {l : Nat} (hP : Want s l) : ∃ c, acand s l (s.cpu c) := by
  by_cases h0 : s.g "owner" l = 0
  · by_cases ho : owes s l ∨ popped s l
    · rcases ho with ho | ⟨c, hp, hl⟩
      · rcases hs.live.cov l hP.lock ho with h | ⟨c, hc, hl⟩ | ⟨c, hc, hl⟩
        · exact absurd h0 h
        · exact ⟨c, hl, Or.inr ⟨h0, Or.inr ⟨Or.inl ho, hc⟩⟩⟩
        · refine ⟨c, hl, Or.inr ⟨h0, Or.inl ?_⟩⟩
          rcases hc with h | h | h | h | h
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact ⟨c, hl, Or.inr ⟨h0, Or.inr ⟨Or.inr ⟨c, hp, hl⟩, by unfold rel; omega⟩⟩⟩
    · obtain ⟨c, hw⟩ := hP.some
      exact ⟨c, hw.1, Or.inr ⟨h0, Or.inl (want_awake hs hw (fun h => ho (Or.inl h))
        (fun h => ho (Or.inr h)))⟩⟩
  · obtain ⟨c, hc, hl⟩ := hs.held l h0
    exact ⟨c, hl, Or.inl hc⟩

/-- The ranking of the next taking of `l`. -/
def AMeas (S D l : Nat) (s : Sys n) (m : Nat) : Prop :=
  ∃ c, acand s l (s.cpu c) ∧ ark S D s (s.cpu c) ≤ m

/-- The CPUs awaited for it: whom a candidate of least rank waits on. -/
def AAw (S D l : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ∃ c, acand s l (s.cpu c) ∧
    (∀ c', acand s l (s.cpu c') → ark S D s (s.cpu c) ≤ ark S D s (s.cpu c')) ∧ aw s c k

theorem ranked_acq {S D : Nat} {s0 : Sys n} (h0 : Sound s0) (hS : 0 < S) (hD : 0 < D) (l : Nat) :
    Ranked prog s0 (fun s => Want s l) (AAw S D l) (AMeas S D l) where
  pos := by
    intro s m _ hP hm
    obtain ⟨c, hc, hle⟩ := hm
    exact Nat.lt_of_lt_of_le (ark_bd S D s hc (fun h => hP.fresh ⟨c, hc.1, h.1, h.2⟩)).1 hle
  step := by
    intro s m k v hr hP hm hP'
    obtain ⟨c, hc, hle⟩ := hm
    have hs := sound_reach h0 hr
    by_cases ha : AAw S D l s k
    · obtain ⟨c0, hc0, hmin, haw⟩ := ha
      obtain ⟨c', h1, -, h3⟩ := acand_step hs hS hD k v hP hP' c0 hc0
      have := h3 haw
      have := hmin c hc
      exact ⟨_, ⟨c', h1, Nat.le_refl _⟩, by omega, fun _ => by omega⟩
    · obtain ⟨c', h1, h2, -⟩ := acand_step hs hS hD k v hP hP' c hc
      exact ⟨_, ⟨c', h1, Nat.le_refl _⟩, by omega, fun h => absurd h ha⟩

/-- **A wanted lock is taken within a bound.** From any state the
invariants admit, while some thread is in `adaptive_acquire(l)` the
CPUs awaited take at most `ACQ_MAX n S D` steps between them before a
compare-and-swap takes `l`: the holder through its section and
release; then a thread awake in its acquire to its compare-and-swap,
or the releaser to its wake and the woken thread to its own. The
taker is whoever gets there first, which need not be the thread that
waited longest, or any thread that was waiting at all. -/
theorem acquire_bounded_from {S D : Nat} {s0 s : Sys n} (h0 : Sound s0) (hS : 0 < S) (hD : 0 < D) (l : Nat)
    {σ : Trace n} {c : Nat} (hr : Reach prog s0 s)
    (ha : Awaited prog (fun s => Want s l) (AAw S D l) s σ c) : c ≤ ACQ_MAX n S D := by
  by_cases hP : Want s l
  · obtain ⟨c0, hc0⟩ := acand_exists (sound_reach h0 hr) hP
    exact (ranked_acq h0 hS hD l).bound hr
      ⟨c0, hc0, (ark_bd S D s hc0 (fun h => hP.fresh ⟨c0, hc0.1, h.1, h.2⟩)).2⟩ ha
  · have := ha.zero_of_done hP; omega

/-- **The wait ends by a taking.** A step that ends `Want` and leaves
no bad pick in flight is a compare-and-swap that takes `l`. -/
theorem want_exit (hs : Sound s) {l : Nat} (hP : Want s l) (k : Fin n) (v : Nat)
    (hg : GoodPick (step prog s k v)) (hn : ¬ Want (step prog s k v) l) :
    acq (step prog s k v) l := by
  refine Classical.byContradiction fun hna => hn ⟨hP.lock, hg, ?_, hna⟩
  obtain ⟨c, hw⟩ := hP.some
  by_cases hck : c = k
  · subst hck
    rcases wants_step hs.inv c v hw with h | h
    · exact ⟨c, h⟩
    · exact absurd h hna
  · exact ⟨c, by rw [step_cpu_other prog s k c v hck]; exact hw⟩

/-- Someone is awaited while a lock is wanted. -/
theorem acq_awaited {S D : Nat} (hs : Sound s) {l : Nat} (hP : Want s l) : ∃ k, AAw S D l s k := by
  have key : ∀ m, ∀ c, acand s l (s.cpu c) → ark S D s (s.cpu c) = m →
      ∃ c0, acand s l (s.cpu c0) ∧
        ∀ c', acand s l (s.cpu c') → ark S D s (s.cpu c0) ≤ ark S D s (s.cpu c') := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro c hc hm
      by_cases hmin : ∀ c', acand s l (s.cpu c') → ark S D s (s.cpu c) ≤ ark S D s (s.cpu c')
      · exact ⟨c, hc, hmin⟩
      · have : ∃ c', acand s l (s.cpu c') ∧ ark S D s (s.cpu c') < ark S D s (s.cpu c) :=
          Classical.byContradiction fun hne => hmin fun c' hc' =>
            Nat.le_of_not_lt fun h => hne ⟨c', hc', h⟩
        obtain ⟨c', hc', hlt⟩ := this
        exact ih _ (by omega) c' hc' rfl
  obtain ⟨c1, hc1⟩ := acand_exists hs hP
  obtain ⟨c, hc, hmin⟩ := key _ c1 hc1 rfl
  by_cases hh : holding (s.cpu c)
  · obtain ⟨k, hk⟩ := chain_awaited hs c hh
    exact ⟨k, c, hc, hmin, hk⟩
  · refine ⟨c, c, hc, hmin, ?_⟩
    unfold aw
    simp only [hh, false_and, ↓reduceIte]

/-! ## The test blocks, and the sleeper is woken

Until 2026-11-11 the test's holder was RUNNING whenever it held a
lock, a spinner's read of its state never said otherwise, and no
state reached from the initial one had a thread in a slow path: the
theorems about a wake were about states the invariants admit and the
test did not reach. A holder may now be off its CPU inside its
section (adaptive.lean, `offCpu`), and the slow paths are reached.
Here is a run, on two CPUs, as a schedule: thread 2 takes lock 1 and
is taken off its CPU; thread 1 finds the lock held by a thread that
is not RUNNING, enrols, publishes BLOCKED and sleeps (`block_reached`);
thread 2 is put back, releases, finds the flag set, pops thread 1 and
wakes it, and thread 1 runs again (`sleeper_woken`). In the state
between, a wake is pending and the lock is wanted (`asleep_pend`,
`asleep_want`), so `wake_bounded` and `acquire_bounded_from` are
statements about states the test reaches. -/

/-- Thread 2 takes lock 1, and in its section is taken off its CPU
(the `choose` at pc 44 says so). -/
def holderOff : Trace 2 := List.replicate 12 (1, 0) ++ [(1, 1), (1, 0), (1, 0)]
/-- Thread 1 wants lock 1: its compare-and-swap fails, the holder's
state reads RUNNABLE, and it takes the slow path to its sleep. -/
def sleeps : Trace 2 := List.replicate 25 (0, 0)
/-- Thread 2 is put back on a CPU, releases lock 1, reads the flag
set, takes the chain lock, pops thread 1 (the `choose` at pc 66; the
one at pc 62 answers 0) and makes the wake's compare-and-swap. -/
def wakes : Trace 2 := List.replicate 13 (1, 0) ++ [(1, 1)] ++ List.replicate 5 (1, 0)
/-- Thread 1 sees that it is no longer BLOCKED and runs again. -/
def resumes : Trace 2 := List.replicate 3 (0, 0)

/-- The state after `holderOff` and `sleeps`. -/
def sAsleep : Sys 2 := runTrace prog (init 2) (holderOff ++ sleeps)
/-- The state after the wake's compare-and-swap. -/
def sWoken : Sys 2 := runTrace prog sAsleep wakes
/-- The state after the sleeper's resume. -/
def sAwake : Sys 2 := runTrace prog sWoken resumes

/-- Thread 1 is asleep on lock 1, enrolled and BLOCKED, the chain lock
served; thread 2 holds lock 1 and is off its CPU. -/
structure Asleep (s : Sys 2) : Prop where
  pc0 : (s.cpu 0).pc = 36
  l0 : (s.cpu 0).l "l" = 1
  st1 : s.g "state" 1 = BLOCKED
  on1 : s.g "onts" 1 = 1
  cnt : s.g "nwait" 1 = 1
  flag : s.g "waiters" 1 = 1
  own : s.g "owner" 1 = 2
  pc1 : (s.cpu 1).pc = 47
  l1 : (s.cpu 1).l "l" = 1
  st2 : s.g "state" 2 = RUNNABLE
  served : s.g "lk_owner" 2 = s.g "lk_next" 2

/-- **A thread blocks on a held lock.** The test reaches a state in
which thread 1 is asleep on lock 1, BLOCKED and enrolled on its
turnstile with the flag set and the chain lock served, while thread 2
holds the lock off its CPU. -/
theorem block_reached : Reach prog (init 2) sAsleep ∧ Asleep sAsleep :=
  ⟨(Reach.refl : Reach prog (init 2) (init 2)).runTrace _,
   ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩⟩

/-- **The sleeper is woken, and runs.** From that state the holder is
put back, releases the lock, and its wake finds thread 1 BLOCKED and
makes it WAKING, un-enrolled, the lock free; thread 1 then publishes
RUNNING and is on its way back to the lock's compare-and-swap. -/
theorem sleeper_woken :
    Reach prog (init 2) sAwake ∧
    ((sWoken.cpu 1).pc = 75 ∧ sWoken.g "state" 1 = WAKING ∧ sWoken.g "onts" 1 = 0 ∧
      sWoken.g "owner" 1 = 0 ∧ sWoken.g "state" 2 = RUNNING) ∧
    ((sAwake.cpu 0).pc = 42 ∧ sAwake.g "state" 1 = RUNNING ∧ (sAwake.cpu 0).l "l" = 1) :=
  ⟨((block_reached.1.runTrace wakes).runTrace resumes),
   ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- In a state like that no pick is in flight. -/
theorem Asleep.good {s : Sys 2} (h : Asleep s) : GoodPick s := by
  intro c
  have hc : c = 0 ∨ c = 1 := by omega
  have := h.pc0; have := h.pc1
  rcases hc with rfl | rfl <;> constructor <;> intro hp <;> omega

/-- **A wake is pending in a state the test reaches**: the bound on
the wake (adaptive_bound.lean, `wake_bounded`) counts something. -/
theorem asleep_pend : Reach prog (init 2) sAsleep ∧ Pend sAsleep 1 := by
  have h := block_reached.2
  refine ⟨block_reached.1, Nat.le_refl 1, h.good, Or.inl (Or.inl ⟨1, h.on1⟩), ?_⟩
  rintro ⟨c, hp, -⟩
  have hc : c = 0 ∨ c = 1 := by omega
  have := h.pc0; have := h.pc1
  rcases hc with rfl | rfl <;> omega

/-- **And the lock is wanted there**, by a thread that is asleep: the
bound on the next taking (`acquire_bounded_from`) counts the holder's
return to its CPU, its release, the wake and the sleeper's way back. -/
theorem asleep_want : Want sAsleep 1 := by
  have h := block_reached.2
  refine ⟨Nat.le_refl 1, h.good, ⟨0, h.l0, ?_, ?_, ?_⟩, ?_⟩
  · have := h.pc0; omega
  · have := h.pc0; omega
  · have := h.pc0; unfold holds; omega
  · rintro ⟨c, -, hp, -⟩
    have hc : c = 0 ∨ c = 1 := by omega
    have := h.pc0; have := h.pc1
    rcases hc with rfl | rfl <;> omega

/-- The holder off its CPU is who that sleeper waits for: thread 2
holds lock 1 and is not RUNNING. Nothing in this program makes its
return sooner; that is lending's (PLAN.md, "Lending"). -/
theorem asleep_holder_away : holds (sAsleep.cpu 1) ∧ away (sAsleep.cpu 1) ∧
    sAsleep.g "state" (sAsleep.g "owner" 1) ≠ RUNNING := by
  have h := block_reached.2
  refine ⟨?_, h.pc1, ?_⟩
  · have := h.pc1; unfold holds; omega
  · rw [h.own, h.st2]; decide

/-! ## Barging starves -/

/-- The state a round begins and ends in: thread 2 holds lock 1 in its
section, thread 1 is at the fast path's compare-and-swap for it. -/
structure Cyc (s : Sys 2) : Prop where
  id0 : (s.cpu 0).id = 0
  id1 : (s.cpu 1).id = 1
  pc0 : (s.cpu 0).pc = 8
  l0 : (s.cpu 0).l "l" = 1
  self0 : (s.cpu 0).l "self" = 1
  pc1 : (s.cpu 1).pc = 43
  l1 : (s.cpu 1).l "l" = 1
  cur1 : s.g "current" 1 = 2
  owner : s.g "owner" 1 = 2
  run2 : s.g "state" 2 = 1
  flag : s.g "waiters" 1 = 0

/-- Thread 1's attempt: the compare-and-swap, which fails, the read of
the holder's state, the pause, and back. -/
def attempt : Trace 2 := List.replicate 8 (0, 0)
/-- Thread 2's release and its next acquire. -/
def again : Trace 2 := List.replicate 17 (1, 0)

set_option hygiene false in
/-- Run a fixed schedule from a state given by its facts. -/
macro "run_round " tr:ident : tactic => `(tactic| (
  constructor <;>
    simp [$tr:ident, List.replicate, runTrace, step, prog_eq, execInstr, Expr.eval, Cond.eval,
      Ref.eval, Ref.at, upd_apply, Store.set_def, *]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem attempt_keeps {s : Sys 2} (h : Cyc s) : Cyc (runTrace prog s attempt) := by
  obtain ⟨id0, id1, pc0, l0, self0, pc1, l1, cur1, owner, run2, flag⟩ := h
  have ne10 : (1 : Fin 2) ≠ 0 := by decide
  run_round attempt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem again_keeps {s : Sys 2} (h : Cyc s) : Cyc (runTrace prog s again) := by
  obtain ⟨id0, id1, pc0, l0, self0, pc1, l1, cur1, owner, run2, flag⟩ := h
  have ne10 : (1 : Fin 2) ≠ 0 := by decide
  have ne01 : (0 : Fin 2) ≠ 1 := by decide
  run_round again

/-- The attempt's compare-and-swap finds the lock held by thread 2. -/
theorem attempt_fails {s : Sys 2} (h : Cyc s) :
    ((step prog s 0 0).cpu 0).pc = 9 ∧ ((step prog s 0 0).cpu 0).l "old" = 2 := by
  obtain ⟨id0, id1, pc0, l0, self0, pc1, l1, cur1, owner, run2, flag⟩ := h
  constructor <;>
    simp [step, prog_eq, execInstr, Expr.eval, Ref.eval, Ref.at, upd_apply, Store.set_def, *]

/-- Four steps into `again` the lock is free, and thread 1 is at its
compare-and-swap for it. -/
theorem again_frees {s : Sys 2} (h : Cyc s) :
    (runTrace prog s (again.take 4)).g "owner" 1 = 0 ∧
    ((runTrace prog s (again.take 4)).cpu 0).pc = 8 := by
  obtain ⟨id0, id1, pc0, l0, self0, pc1, l1, cur1, owner, run2, flag⟩ := h
  have ne01 : (0 : Fin 2) ≠ 1 := by decide
  constructor <;>
    simp [again, List.replicate, List.take, runTrace, step, prog_eq, execInstr, Expr.eval,
      Cond.eval, Ref.eval, Ref.at, upd_apply, Store.set_def, *]

/-- From the initial state: thread 2 takes lock 1, thread 1 comes to
its compare-and-swap. -/
def setup : Trace 2 := List.replicate 11 (1, 0) ++ List.replicate 8 (0, 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem setup_cyc : Cyc (runTrace prog (init 2) setup) := by
  have ne10 : (1 : Fin 2) ≠ 0 := by decide
  have ne01 : (0 : Fin 2) ≠ 1 := by decide
  constructor <;>
    simp [setup, List.replicate, runTrace, step, prog_eq, execInstr, Expr.eval, Cond.eval,
      Ref.eval, Ref.at, upd_apply, Store.set_def, init, *]

/-- `N` rounds: an attempt by thread 1, then a release and an acquire
by thread 2. Every CPU steps in every round. -/
def rounds : Nat → Trace 2
  | 0 => []
  | N + 1 => attempt ++ again ++ rounds N

theorem rounds_keep {s : Sys 2} (h : Cyc s) : ∀ N, Cyc (runTrace prog s (rounds N))
  | 0 => h
  | N + 1 => by
    simp only [rounds, runTrace_append]
    exact rounds_keep (again_keeps (attempt_keeps h)) N

/-- **Barging starves.** On two CPUs there is a schedule, from the
initial state, in which both CPUs step in every round of twenty-five
steps for ever, thread 1 makes an attempt at lock 1 in every round
and never holds it, and thread 2 releases the lock and takes it again
in every round with thread 1 standing at its compare-and-swap
(`again_frees`). After any number of rounds thread 1 is where it was.
A scheduler that is fair to CPUs does not make the adaptive lock fair
to threads. -/
theorem barging_starves (N : Nat) :
    Reach prog (init 2) (runTrace prog (runTrace prog (init 2) setup) (rounds N)) ∧
    Cyc (runTrace prog (runTrace prog (init 2) setup) (rounds N)) :=
  ⟨((Reach.refl : Reach prog (init 2) (init 2)).runTrace setup).runTrace (rounds N),
    rounds_keep setup_cyc N⟩

/-- In a round's states thread 1 does not hold the lock. -/
theorem Cyc.waits {s : Sys 2} (h : Cyc s) : ¬ holds (s.cpu 0) := by
  have := h.pc0; unfold holds; omega

/-- info: 'Concurrency.Adaptive.chain_tenure_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_tenure_bounded
/-- info: 'Concurrency.Adaptive.acquire_bounded_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acquire_bounded_from
/-- info: 'Concurrency.Adaptive.want_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms want_exit
/-- info: 'Concurrency.Adaptive.barging_starves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms barging_starves
/-- info: 'Concurrency.Adaptive.block_reached' depends on axioms: [propext] -/
#guard_msgs in #print axioms block_reached
/-- info: 'Concurrency.Adaptive.sleeper_woken' depends on axioms: [propext] -/
#guard_msgs in #print axioms sleeper_woken
/-- info: 'Concurrency.Adaptive.asleep_pend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asleep_pend
/-- info: 'Concurrency.Adaptive.asleep_want' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asleep_want

end Concurrency.Adaptive
