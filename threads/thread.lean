-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem

/-!
# threads/thread.lean

The thread state machine and its conservation proof (root
INVARIANTS.md, "Threads are conserved"; PLAN.md, proof 2).

A thread's `state` is one of RUNNABLE, RUNNING, BLOCKED, WAKING. The
transitions are:

    RUNNABLE --claim (CAS by a CPU)-->        RUNNING
    RUNNING  --switched_out (by that CPU)-->  RUNNABLE or BLOCKED
    BLOCKED  --wake (CAS, from a stub)-->     WAKING
    WAKING   --drained (by the owning CPU)--> RUNNABLE

What is proved, for any number of CPUs under every interleaving of a
test in which each CPU forever picks an arbitrary thread and either
tries to run it or tries to wake it:

* `running_unique`: no two CPUs run the same thread.
* `current_running`: a CPU whose `current` names a thread is running
  that thread, and that thread's state is RUNNING.
* `waking_unique`: a WAKING thread has exactly one waker.

Being on a run queue or a wake list is proof 3's business; this file
is about the state word and the per-CPU `current`, and about the CAS
that makes claiming a thread exclusive.

Assumptions beyond the model: as for the core lock (SC model versus
acquire/release C; one thread per CPU). The SC-to-acq/rel step is unformalised and rests, as for the
core lock, on every transition being a read-modify-write or a store
of a single location whose invariant needs only per-location
coherence and RMW atomicity; nothing here needs store-then-load order
across locations. See model/Sem.lean, "Memory model". The C functions here are the
primitive transitions the scheduler composes; the test program is
their inlined composition.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads
open Model

/-! ## States and the program -/

/-- BLOCKED is 0 so that a zero-initialised thread table holds threads
that have not been created yet, and RUNNABLE means exactly "on a run
queue" (scheduler/runqueue.lean). -/
def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def RUNNABLE : Nat := 2
def WAKING   : Nat := 3

/-- Threads are 1..NTHREADS; 0 means "no thread" in `current`. -/
def NTHREADS : Nat := 64

def stateOf (t : Expr) : Ref := Ref.at "state" t
def currentOf (c : Expr) : Ref := Ref.at "current" c

/-- `thread_claim(t)`: RUNNABLE -> RUNNING by CAS. Returns whether it won. -/
def claim : Stmt := .cas "old" (stateOf (.var "t")) (.lit RUNNABLE) (.lit RUNNING)
/-- `thread_set_current(t)`: this CPU now runs `t`. -/
def enter : Stmt := .store (currentOf .cpu) (.var "t")
/-- `thread_switched_out(t, st)`: this CPU stops running `t`, which
becomes `st` (RUNNABLE or BLOCKED). -/
def leave : Stmt := .seq (.store (currentOf .cpu) (.lit 0)) (.store (stateOf (.var "t")) (.var "st"))
/-- `thread_wake(t)`: BLOCKED -> WAKING by CAS. Returns whether it won.
Callable from a stub. -/
def wake : Stmt := .cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING)
/-- `thread_drained(t)`: WAKING -> RUNNABLE, by the CPU that drained
its wake list. -/
def drained : Stmt := .store (stateOf (.var "t")) (.lit RUNNABLE)

/-- What every CPU in the proof runs, forever: pick a thread and an
operation, run the protocol. -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "t" (.lit NTHREADS))
    (.seq (.assign "t" (.add (.var "t") (.lit 1)))
    (.seq (.choose "op" (.lit 2))
      (.ite (.eq (.var "op") (.lit 0))
        (.seq claim
          (.ite (.eq (.var "old") (.lit RUNNABLE))
            (.seq enter
            (.seq (.label "running")
            (.seq (.choose "b" (.lit 2))
            (.seq (.ite (.eq (.var "b") (.lit 0)) (.assign "st" (.lit RUNNABLE)) (.assign "st" (.lit BLOCKED)))
                  leave))))
            .skip))
        (.seq wake
          (.ite (.eq (.var "old") (.lit BLOCKED)) drained .skip))))))

def prog : List Instr := compile test 0

theorem prog_eq : prog =
    [ .br .tt 23,                                                      -- 0
      .choose "t" (.lit NTHREADS),                                     -- 1
      .assign "t" (.add (.var "t") (.lit 1)),                          -- 2
      .choose "op" (.lit 2),                                           -- 3
      .br (.eq (.var "op") (.lit 0)) 18,                               -- 4
      .cas "old" (stateOf (.var "t")) (.lit RUNNABLE) (.lit RUNNING),  -- 5
      .br (.eq (.var "old") (.lit RUNNABLE)) 17,                       -- 6
      .store (currentOf .cpu) (.var "t"),                              -- 7
      .label "running",                                                -- 8
      .choose "b" (.lit 2),                                            -- 9
      .br (.eq (.var "b") (.lit 0)) 13,                                -- 10
      .assign "st" (.lit RUNNABLE),                                    -- 11
      .jmp 14,                                                         -- 12
      .assign "st" (.lit BLOCKED),                                     -- 13
      .store (currentOf .cpu) (.lit 0),                                -- 14
      .store (stateOf (.var "t")) (.var "st"),                         -- 15
      .jmp 17,                                                         -- 16
      .jmp 22,                                                         -- 17
      .cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING),    -- 18
      .br (.eq (.var "old") (.lit BLOCKED)) 22,                        -- 19
      .store (stateOf (.var "t")) (.lit RUNNABLE),                     -- 20
      .jmp 22,                                                         -- 21
      .jmp 0 ] := by                                                   -- 22
  decide

/-! ## The invariant -/

/-- CPU `c` runs thread `τ`: from winning the claim to the store that
ends the run. -/
def owns (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 6 ∧ c.l "old" = RUNNABLE) ∨ (7 ≤ c.pc ∧ c.pc ≤ 15))

/-- CPU `c` is waking thread `τ`: from winning the wake CAS to the drain. -/
def wakes (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 19 ∧ c.l "old" = BLOCKED) ∨ c.pc = 20)

/-- `current` for this CPU names its thread exactly between the two
`current` stores, and 0 otherwise. -/
def curOK (g : Store) (c : Cpu) : Prop :=
  ((8 ≤ c.pc ∧ c.pc ≤ 14) → g "current" c.id = c.l "t") ∧
  (¬ (8 ≤ c.pc ∧ c.pc ≤ 14) → g "current" c.id = 0)

/-- The state a run ends in is RUNNABLE or BLOCKED, never RUNNING or
WAKING. -/
def stOK (c : Cpu) : Prop :=
  (c.pc = 12 ∨ c.pc = 14 ∨ c.pc = 15) → (c.l "st" = RUNNABLE ∨ c.l "st" = BLOCKED)

structure J (s : Sys n) : Prop where
  ids  : ∀ c, (s.cpu c).id = c.val
  ownS : ∀ c τ, owns (s.cpu c) τ → s.g "state" τ = RUNNING
  runO : ∀ τ, s.g "state" τ = RUNNING → ∃ c, owns (s.cpu c) τ
  ownU : ∀ c c' τ, owns (s.cpu c) τ → owns (s.cpu c') τ → c = c'
  wakS : ∀ c τ, wakes (s.cpu c) τ → s.g "state" τ = WAKING
  wakO : ∀ τ, s.g "state" τ = WAKING → ∃ c, wakes (s.cpu c) τ
  wakU : ∀ c c' τ, wakes (s.cpu c) τ → wakes (s.cpu c') τ → c = c'
  cur  : ∀ c, curOK s.g (s.cpu c)
  st   : ∀ c, stOK (s.cpu c)

/-! ## Facts simp needs -/

@[simp] theorem t_op : ("t" = "op") = False := by decide
@[simp] theorem t_old : ("t" = "old") = False := by decide
@[simp] theorem t_b : ("t" = "b") = False := by decide
@[simp] theorem t_st : ("t" = "st") = False := by decide
@[simp] theorem old_t : ("old" = "t") = False := by decide
@[simp] theorem old_op : ("old" = "op") = False := by decide
@[simp] theorem old_b : ("old" = "b") = False := by decide
@[simp] theorem old_st : ("old" = "st") = False := by decide
@[simp] theorem st_t : ("st" = "t") = False := by decide
@[simp] theorem st_op : ("st" = "op") = False := by decide
@[simp] theorem st_old : ("st" = "old") = False := by decide
@[simp] theorem st_b : ("st" = "b") = False := by decide
@[simp] theorem state_current : ("state" = "current") = False := by decide
@[simp] theorem current_state : ("current" = "state") = False := by decide

theorem owns_pc {c : Cpu} (h : owns c τ) : c.pc = 6 ∨ (7 ≤ c.pc ∧ c.pc ≤ 15) := by
  unfold owns at h; omega
theorem wakes_pc {c : Cpu} (h : wakes c τ) : c.pc = 19 ∨ c.pc = 20 := by
  unfold wakes at h; omega

theorem j_init (n : Nat) : J (init n) where
  ids  := fun _ => rfl
  ownS := fun c τ h => by simp [init, owns] at h
  runO := fun τ h => by simp [init, RUNNING] at h
  ownU := fun c c' τ h _ => by simp [init, owns] at h
  wakS := fun c τ h => by simp [init, wakes] at h
  wakO := fun τ h => by simp [init, WAKING] at h
  wakU := fun c c' τ h _ => by simp [init, wakes] at h
  cur  := fun c => by simp [init, curOK]
  st   := fun c => by simp [init, stOK, RUNNABLE]

/-! ## Preservation lemmas -/

/-- A step that changes only CPU `k`, keeps `state` as it was, and
touches `current` at most in `k`'s own slot, preserves `J` provided
`k`'s role (owner, waker, neither) is unchanged and its own clauses
hold afterwards. -/
theorem J.local {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (h : J s)
    (hid : c'.id = (s.cpu k).id)
    (hstate : ∀ τ, g' "state" τ = s.g "state" τ)
    (hcur : ∀ i, i ≠ (s.cpu k).id → g' "current" i = s.g "current" i)
    (hown : ∀ τ, owns c' τ ↔ owns (s.cpu k) τ)
    (hwak : ∀ τ, wakes c' τ ↔ wakes (s.cpu k) τ)
    (hc : curOK g' c') (hs : stOK c') :
    J { g := g', cpu := upd s.cpu k c' } := by
  have hid' : ∀ c, c ≠ k → (s.cpu c).id ≠ (s.cpu k).id := by
    intro c hck heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, hid, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c τ ho; simp only [hstate]; by_cases hck : c = k
    · subst hck; simp [upd_apply] at ho; exact h.ownS _ _ ((hown τ).1 ho)
    · simp [upd_apply, hck] at ho; exact h.ownS _ _ ho
  · intro τ hτ; simp only [hstate] at hτ
    obtain ⟨c, hc⟩ := h.runO τ hτ
    refine ⟨c, ?_⟩; by_cases hck : c = k
    · subst hck; simp [upd_apply]; exact (hown τ).2 hc
    · simp [upd_apply, hck]; exact hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, hck'] at h1 h2; exact h.ownU _ _ τ ((hown τ).1 h1) h2
    · subst hck'; simp [upd_apply, hck] at h1 h2; exact h.ownU _ _ τ h1 ((hown τ).1 h2)
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · intro c τ hw; simp only [hstate]; by_cases hck : c = k
    · subst hck; simp [upd_apply] at hw; exact h.wakS _ _ ((hwak τ).1 hw)
    · simp [upd_apply, hck] at hw; exact h.wakS _ _ hw
  · intro τ hτ; simp only [hstate] at hτ
    obtain ⟨c, hc⟩ := h.wakO τ hτ
    refine ⟨c, ?_⟩; by_cases hck : c = k
    · subst hck; simp [upd_apply]; exact (hwak τ).2 hc
    · simp [upd_apply, hck]; exact hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, hck'] at h1 h2; exact h.wakU _ _ τ ((hwak τ).1 h1) h2
    · subst hck'; simp [upd_apply, hck] at h1 h2; exact h.wakU _ _ τ h1 ((hwak τ).1 h2)
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.wakU _ _ τ h1 h2
  · intro c; by_cases hck : c = k
    · subst hck; simpa [upd_apply] using hc
    · simp [upd_apply, hck]
      have := h.cur c
      unfold curOK at this ⊢
      simp only [hcur _ (hid' c hck)]; exact this
  · intro c; by_cases hck : c = k
    · subst hck; simpa [upd_apply] using hs
    · simpa [upd_apply, hck] using h.st c

/-- Winning the claim (pc 5, state was RUNNABLE): `k` becomes the
unique owner. -/
theorem J.claim {s : Sys n} (k : Fin n) (h : J s) (hp : (s.cpu k).pc = 5)
    (h0 : s.g "state" ((s.cpu k).l "t") = RUNNABLE) :
    J { s with g := s.g.set "state" ((s.cpu k).l "t") RUNNING,
               cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "old" RUNNABLE } } := by
  have hnk : ∀ τ, ¬ owns (s.cpu k) τ := fun τ ho => by have := owns_pc ho; omega
  have hnw : ∀ τ, ¬ wakes (s.cpu k) τ := fun τ hw => by have := wakes_pc hw; omega
  have hnoOwner : ∀ c, ¬ owns (s.cpu c) ((s.cpu k).l "t") := fun c ho => by
    have := h.ownS c _ ho; simp [RUNNING, RUNNABLE] at this h0; omega
  have hnoWaker : ∀ c, ¬ wakes (s.cpu c) ((s.cpu k).l "t") := fun c hw => by
    have := h.wakS c _ hw; simp [WAKING, RUNNABLE] at this h0; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c τ ho; by_cases hck : c = k
    · subst hck; simp [upd_apply, owns] at ho; subst ho; simp [Store.set_def]
    · simp [upd_apply, hck] at ho
      have := h.ownS c τ ho
      by_cases hτ : τ = (s.cpu k).l "t" <;> simp [Store.set_def, hτ, this]
  · intro τ hτ
    by_cases hτk : τ = (s.cpu k).l "t"
    · subst hτk; exact ⟨k, by simp [upd_apply, owns]⟩
    · simp [Store.set_def, hτk] at hτ
      obtain ⟨c, hc⟩ := h.runO τ hτ
      have hck : c ≠ k := fun e => by subst e; exact hnk τ hc
      exact ⟨c, by simp [upd_apply, hck]; exact hc⟩
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, hck'] at h1 h2; simp [owns] at h1; subst h1
      exact absurd h2 (hnoOwner c')
    · subst hck'; simp [upd_apply, hck] at h1 h2; simp [owns] at h2; subst h2
      exact absurd h1 (hnoOwner c)
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · intro c τ hw; by_cases hck : c = k
    · subst hck; simp [upd_apply, wakes] at hw
    · simp [upd_apply, hck] at hw
      have hs := h.wakS c τ hw
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnoWaker c (e ▸ hw)
      simp [Store.set_def, hne]; exact hs
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by
      subst e; simp [Store.set_def, RUNNING, WAKING] at hτ
    simp [Store.set_def, hne] at hτ
    obtain ⟨c, hc⟩ := h.wakO τ hτ
    have hck : c ≠ k := fun e => by subst e; exact hnw τ hc
    exact ⟨c, by simp [upd_apply, hck]; exact hc⟩
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, wakes] at h1
    · subst hck'; simp [upd_apply, wakes] at h2
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.wakU _ _ τ h1 h2
  · intro c; by_cases hck : c = k
    · subst hck; have := h.cur c; unfold curOK at this ⊢
      simp [upd_apply, Store.set_def]; have := this.2 (by omega); simpa using this
    · have := h.cur c; unfold curOK at this ⊢; simpa [upd_apply, hck, Store.set_def] using this
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, stOK]
    · simpa [upd_apply, hck] using h.st c

/-- Ending a run (pc 15): `k` was the unique owner; the thread becomes
RUNNABLE or BLOCKED and nobody owns it. -/
theorem J.release {s : Sys n} (k : Fin n) (h : J s) (hp : (s.cpu k).pc = 15) :
    J { s with g := s.g.set "state" ((s.cpu k).l "t") ((s.cpu k).l "st"),
               cpu := upd s.cpu k { s.cpu k with pc := 16 } } := by
  have hko : owns (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hst : (s.cpu k).l "st" = RUNNABLE ∨ (s.cpu k).l "st" = BLOCKED := h.st k (by omega)
  have hnw : ∀ τ, ¬ wakes (s.cpu k) τ := fun τ hw => by have := wakes_pc hw; omega
  have honly : ∀ c, owns (s.cpu c) ((s.cpu k).l "t") → c = k := fun c hc => h.ownU c k _ hc hko
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c τ ho; by_cases hck : c = k
    · subst hck; simp [upd_apply, owns] at ho
    · simp [upd_apply, hck] at ho
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hck (honly c (e ▸ ho))
      simp [Store.set_def, hne]; exact h.ownS c τ ho
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by
      subst e; simp [Store.set_def, RUNNING] at hτ
      simp [RUNNABLE, BLOCKED] at hst; omega
    simp [Store.set_def, hne] at hτ
    obtain ⟨c, hc⟩ := h.runO τ hτ
    have hck : c ≠ k := fun e => by subst e; exact hne hc.1.symm
    exact ⟨c, by simp [upd_apply, hck]; exact hc⟩
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, owns] at h1
    · subst hck'; simp [upd_apply, owns] at h2
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · intro c τ hw; by_cases hck : c = k
    · subst hck; simp [upd_apply, wakes] at hw
    · simp [upd_apply, hck] at hw
      have hs := h.wakS c τ hw
      have hne : τ ≠ (s.cpu k).l "t" := fun e => by
        subst e; have := h.ownS k _ hko; simp [RUNNING, WAKING] at this hs; omega
      simp [Store.set_def, hne]; exact hs
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by
      subst e; simp [Store.set_def, WAKING] at hτ
      simp [RUNNABLE, BLOCKED] at hst; omega
    simp [Store.set_def, hne] at hτ
    obtain ⟨c, hc⟩ := h.wakO τ hτ
    have hck : c ≠ k := fun e => by subst e; exact hnw τ hc
    exact ⟨c, by simp [upd_apply, hck]; exact hc⟩
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, wakes] at h1
    · subst hck'; simp [upd_apply, wakes] at h2
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.wakU _ _ τ h1 h2
  · intro c; by_cases hck : c = k
    · subst hck; have := h.cur c; unfold curOK at this ⊢
      simp [upd_apply, Store.set_def]; have := this.2 (by omega); simpa using this
    · have := h.cur c; unfold curOK at this ⊢; simpa [upd_apply, hck, Store.set_def] using this
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, stOK]
    · simpa [upd_apply, hck] using h.st c

/-- Winning the wake (pc 18, state was BLOCKED): `k` becomes the unique
waker. -/
theorem J.wake {s : Sys n} (k : Fin n) (h : J s) (hp : (s.cpu k).pc = 18)
    (h2 : s.g "state" ((s.cpu k).l "t") = BLOCKED) :
    J { s with g := s.g.set "state" ((s.cpu k).l "t") WAKING,
               cpu := upd s.cpu k { s.cpu k with pc := 19, l := upd (s.cpu k).l "old" BLOCKED } } := by
  have hnk : ∀ τ, ¬ owns (s.cpu k) τ := fun τ ho => by have := owns_pc ho; omega
  have hnw : ∀ τ, ¬ wakes (s.cpu k) τ := fun τ hw => by have := wakes_pc hw; omega
  have hnoOwner : ∀ c, ¬ owns (s.cpu c) ((s.cpu k).l "t") := fun c ho => by
    have := h.ownS c _ ho; simp [RUNNING, BLOCKED] at this h2; omega
  have hnoWaker : ∀ c, ¬ wakes (s.cpu c) ((s.cpu k).l "t") := fun c hw => by
    have := h.wakS c _ hw; simp [WAKING, BLOCKED] at this h2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c τ ho; by_cases hck : c = k
    · subst hck; simp [upd_apply, owns] at ho
    · simp [upd_apply, hck] at ho
      have hs := h.ownS c τ ho
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnoOwner c (e ▸ ho)
      simp [Store.set_def, hne]; exact hs
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by
      subst e; simp [Store.set_def, RUNNING, WAKING] at hτ
    simp [Store.set_def, hne] at hτ
    obtain ⟨c, hc⟩ := h.runO τ hτ
    have hck : c ≠ k := fun e => by subst e; exact hnk τ hc
    exact ⟨c, by simp [upd_apply, hck]; exact hc⟩
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, owns] at h1
    · subst hck'; simp [upd_apply, owns] at h2
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · intro c τ hw; by_cases hck : c = k
    · subst hck; simp [upd_apply, wakes] at hw; subst hw; simp [Store.set_def]
    · simp [upd_apply, hck] at hw
      have := h.wakS c τ hw
      by_cases hτ : τ = (s.cpu k).l "t" <;> simp [Store.set_def, hτ, this]
  · intro τ hτ
    by_cases hτk : τ = (s.cpu k).l "t"
    · subst hτk; exact ⟨k, by simp [upd_apply, wakes]⟩
    · simp [Store.set_def, hτk] at hτ
      obtain ⟨c, hc⟩ := h.wakO τ hτ
      have hck : c ≠ k := fun e => by subst e; exact hnw τ hc
      exact ⟨c, by simp [upd_apply, hck]; exact hc⟩
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, hck'] at h1 h2; simp [wakes] at h1; subst h1
      exact absurd h2 (hnoWaker c')
    · subst hck'; simp [upd_apply, hck] at h1 h2; simp [wakes] at h2; subst h2
      exact absurd h1 (hnoWaker c)
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.wakU _ _ τ h1 h2
  · intro c; by_cases hck : c = k
    · subst hck; have := h.cur c; unfold curOK at this ⊢
      simp [upd_apply, Store.set_def]; have := this.2 (by omega); simpa using this
    · have := h.cur c; unfold curOK at this ⊢; simpa [upd_apply, hck, Store.set_def] using this
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, stOK]
    · simpa [upd_apply, hck] using h.st c

/-- Draining (pc 20): `k` was the unique waker; the thread becomes
RUNNABLE and nobody is waking it. -/
theorem J.drain {s : Sys n} (k : Fin n) (h : J s) (hp : (s.cpu k).pc = 20) :
    J { s with g := s.g.set "state" ((s.cpu k).l "t") RUNNABLE,
               cpu := upd s.cpu k { s.cpu k with pc := 21 } } := by
  have hkw : wakes (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr hp⟩
  have hnk : ∀ τ, ¬ owns (s.cpu k) τ := fun τ ho => by have := owns_pc ho; omega
  have honly : ∀ c, wakes (s.cpu c) ((s.cpu k).l "t") → c = k := fun c hc => h.wakU c k _ hc hkw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c τ ho; by_cases hck : c = k
    · subst hck; simp [upd_apply, owns] at ho
    · simp [upd_apply, hck] at ho
      have hs := h.ownS c τ ho
      have hne : τ ≠ (s.cpu k).l "t" := fun e => by
        subst e; have := h.wakS k _ hkw; simp [RUNNING, WAKING] at this hs; omega
      simp [Store.set_def, hne]; exact hs
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by
      subst e; simp [Store.set_def, RUNNING, RUNNABLE] at hτ
    simp [Store.set_def, hne] at hτ
    obtain ⟨c, hc⟩ := h.runO τ hτ
    have hck : c ≠ k := fun e => by subst e; exact hnk τ hc
    exact ⟨c, by simp [upd_apply, hck]; exact hc⟩
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, owns] at h1
    · subst hck'; simp [upd_apply, owns] at h2
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.ownU _ _ τ h1 h2
  · intro c τ hw; by_cases hck : c = k
    · subst hck; simp [upd_apply, wakes] at hw
    · simp [upd_apply, hck] at hw
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hck (honly c (e ▸ hw))
      simp [Store.set_def, hne]; exact h.wakS c τ hw
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by
      subst e; simp [Store.set_def, WAKING, RUNNABLE] at hτ
    simp [Store.set_def, hne] at hτ
    obtain ⟨c, hc⟩ := h.wakO τ hτ
    have hck : c ≠ k := fun e => by subst e; exact hne hc.1.symm
    exact ⟨c, by simp [upd_apply, hck]; exact hc⟩
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, wakes] at h1
    · subst hck'; simp [upd_apply, wakes] at h2
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.wakU _ _ τ h1 h2
  · intro c; by_cases hck : c = k
    · subst hck; have := h.cur c; unfold curOK at this ⊢
      simp [upd_apply, Store.set_def]; have := this.2 (by omega); simpa using this
    · have := h.cur c; unfold curOK at this ⊢; simpa [upd_apply, hck, Store.set_def] using this
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, stOK]
    · simpa [upd_apply, hck] using h.st c

/-! ## Every step preserves J -/

/-- The simp set that evaluates one step of `prog` at a known pc. -/
macro "step_simp" hp:ident : tactic =>
  `(tactic| simp [step, prog_eq, $hp:ident, execInstr, Expr.eval, Ref.eval, Cond.eval,
                  stateOf, currentOf, Ref.at, Ref.scalar])

theorem j_step (s : Sys n) (k : Fin n) (v : Nat) (h : J s) : J (step prog s k v) := by
  have hcu := h.cur k
  have hsk := h.st k
  rcases (by omega : (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨ (s.cpu k).pc = 3 ∨
      (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨ (s.cpu k).pc = 7 ∨ (s.cpu k).pc = 8 ∨
      (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 10 ∨ (s.cpu k).pc = 11 ∨ (s.cpu k).pc = 12 ∨
      (s.cpu k).pc = 13 ∨ (s.cpu k).pc = 14 ∨ (s.cpu k).pc = 15 ∨ (s.cpu k).pc = 16 ∨
      (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨ (s.cpu k).pc = 20 ∨
      (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨ 23 ≤ (s.cpu k).pc) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · -- 0: br tt
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 1 } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 1: choose t
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 2, l := upd (s.cpu k).l "t" (if v < NTHREADS then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 2: t = t + 1
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 3, l := upd (s.cpu k).l "t" ((s.cpu k).l "t" + 1) } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 3: choose op
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 4, l := upd (s.cpu k).l "op" (if v < 2 then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 4: branch on op
    by_cases hop : (s.cpu k).l "op" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 5 } } := by step_simp hp; simp [hop]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp]
      · intro τ; simp [wakes, hp]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 18 } } := by step_simp hp; simp [hop]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp]
      · intro τ; simp [wakes, hp]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
  · -- 5: claim
    by_cases h0 : s.g "state" ((s.cpu k).l "t") = RUNNABLE
    · have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") RUNNING, cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "old" RUNNABLE } } := by step_simp hp; simp [h0]
      rw [e]; exact J.claim k h hp h0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "old" (s.g "state" ((s.cpu k).l "t")) } } := by step_simp hp; simp [h0]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp, upd_apply, h0]
      · intro τ; simp [wakes, hp]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
  · -- 6: branch on the claim's result
    by_cases hold : (s.cpu k).l "old" = RUNNABLE
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 7 } } := by step_simp hp; simp [hold]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp, hold]
      · intro τ; simp [wakes, hp]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 17 } } := by step_simp hp; simp [hold]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp, hold]
      · intro τ; simp [wakes, hp]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
  · -- 7: current = t
    have e : step prog s k v = { s with g := s.g.set "current" (s.cpu k).id ((s.cpu k).l "t"), cpu := upd s.cpu k { s.cpu k with pc := 8 } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun τ => by simp [Store.set_def]) (fun i hi => by simp [Store.set_def, hi]) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK; simp [Store.set_def]
    · simp [stOK]
  · -- 8: running
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 9 } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 9: choose b
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 10, l := upd (s.cpu k).l "b" (if v < 2 then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 10: branch on b
    by_cases hb : (s.cpu k).l "b" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 11 } } := by step_simp hp; simp [hb]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp]
      · intro τ; simp [wakes, hp]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 13 } } := by step_simp hp; simp [hb]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp]
      · intro τ; simp [wakes, hp]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
  · -- 11: st = RUNNABLE
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 12, l := upd (s.cpu k).l "st" RUNNABLE } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 12: jmp 14
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 14 } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · unfold stOK at hsk ⊢; simp [hp] at hsk ⊢; exact hsk
  · -- 13: st = BLOCKED
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 14, l := upd (s.cpu k).l "st" BLOCKED } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 14: current = 0
    have e : step prog s k v = { s with g := s.g.set "current" (s.cpu k).id 0, cpu := upd s.cpu k { s.cpu k with pc := 15 } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun τ => by simp [Store.set_def]) (fun i hi => by simp [Store.set_def, hi]) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK; simp [Store.set_def]
    · unfold stOK at hsk ⊢; simp [hp] at hsk ⊢; exact hsk
  · -- 15: state[t] = st
    have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") ((s.cpu k).l "st"), cpu := upd s.cpu k { s.cpu k with pc := 16 } } := by step_simp hp
    rw [e]; exact J.release k h hp
  · -- 16: jmp 17
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 17 } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 17: jmp 22
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 22 } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 18: wake
    by_cases h2 : s.g "state" ((s.cpu k).l "t") = BLOCKED
    · have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") WAKING, cpu := upd s.cpu k { s.cpu k with pc := 19, l := upd (s.cpu k).l "old" BLOCKED } } := by step_simp hp; simp [h2]
      rw [e]; exact J.wake k h hp h2
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 19, l := upd (s.cpu k).l "old" (s.g "state" ((s.cpu k).l "t")) } } := by step_simp hp; simp [h2]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp]
      · intro τ; simp [wakes, hp, upd_apply, h2]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
  · -- 19: branch on the wake's result
    by_cases hold : (s.cpu k).l "old" = BLOCKED
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 20 } } := by step_simp hp; simp [hold]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp]
      · intro τ; simp [wakes, hp, hold]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 22 } } := by step_simp hp; simp [hold]
      rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
      · intro τ; simp [owns, hp]
      · intro τ; simp [wakes, hp, hold]
      · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
      · simp [stOK]
  · -- 20: drained
    have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") RUNNABLE, cpu := upd s.cpu k { s.cpu k with pc := 21 } } := by step_simp hp
    rw [e]; exact J.drain k h hp
  · -- 21: jmp 22
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 22 } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- 22: loop
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 0 } } := by step_simp hp
    rw [e]; refine J.local k _ _ h rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_ ?_
    · intro τ; simp [owns, hp]
    · intro τ; simp [wakes, hp]
    · unfold curOK at hcu ⊢; simp [hp] at hcu ⊢; exact hcu
    · simp [stOK]
  · -- off the end
    have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact h

/-! ## The theorems -/

theorem j_reach {s : Sys n} (h : Reach prog (init n) s) : J s :=
  Reach.inv (j_init n) (fun s k v hs => j_step s k v hs) h

/-- No two CPUs run the same thread. -/
theorem running_unique {s : Sys n} (h : Reach prog (init n) s) (c c' : Fin n) (τ : Nat)
    (hc : owns (s.cpu c) τ) (hc' : owns (s.cpu c') τ) : c = c' :=
  (j_reach h).ownU c c' τ hc hc'

/-- A CPU whose `current` names a thread is running it, and its state
says so. -/
theorem current_running {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hne : s.g "current" c.val ≠ 0) :
    s.g "state" (s.g "current" c.val) = RUNNING ∧ owns (s.cpu c) (s.g "current" c.val) := by
  have j := j_reach h
  have hcur := j.cur c
  unfold curOK at hcur
  rw [j.ids c] at hcur
  by_cases hin : 8 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 14
  · have heq := hcur.1 hin
    have ho : owns (s.cpu c) (s.g "current" c.val) := ⟨heq.symm, Or.inr ⟨by omega, by omega⟩⟩
    exact ⟨j.ownS c _ ho, ho⟩
  · exact absurd (hcur.2 hin) hne

/-- A WAKING thread has exactly one waker. -/
theorem waking_unique {s : Sys n} (h : Reach prog (init n) s) (c c' : Fin n) (τ : Nat)
    (hc : wakes (s.cpu c) τ) (hc' : wakes (s.cpu c') τ) : c = c' :=
  (j_reach h).wakU c c' τ hc hc'

/-- info: 'Threads.running_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms running_unique

/-- info: 'Threads.current_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms current_running

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "state" then s!"threads[{i}].state"
    else if g = "current" then s!"ccb[{i}].current" else s!"{g}[{i}]"
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"

def claimFn : Fn :=
  { name := "thread_claim", params := "uint64_t t", paramNames := ["t"], body := claim,
    retType := "bool", returns := some (.eq (.var "old") (.lit RUNNABLE)) }
def enterFn : Fn :=
  { name := "thread_set_current", params := "uint64_t t", paramNames := ["t"], body := enter }
def leaveFn : Fn :=
  { name := "thread_switched_out", params := "uint64_t t, uint64_t st",
    paramNames := ["t", "st"], body := leave }
def wakeFn : Fn :=
  { name := "thread_wake", params := "uint64_t t", paramNames := ["t"], body := wake,
    retType := "bool", returns := some (.eq (.var "old") (.lit BLOCKED)) }
def drainedFn : Fn :=
  { name := "thread_drained", params := "uint64_t t", paramNames := ["t"], body := drained }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from threads/thread.lean by `lake build thread_gen`.
 * Do not edit. The Lean file holds the state machine, the conservation
 * proofs, and the printer that produced this text.
 */
#include <stdbool.h>
#include <stdint.h>
#include \"threads/thread.h\"
#include \"threads/thread_prims.h\"
"

end Threads

def main : IO Unit :=
  IO.print (Model.emit Threads.ctx Threads.header
    [Threads.claimFn, Threads.enterFn, Threads.leaveFn, Threads.wakeFn, Threads.drainedFn])
