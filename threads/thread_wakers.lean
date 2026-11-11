-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.thread_life_thm

/-!
# threads/thread_wakers.lean

The wakers' discipline: threads/thread_life.lean's `Allowed`, which
the lifetime theorems assume, from what a waker's own module says of
it. This file is the wake token, its invariant and the lemmas that
carry it across a step; threads/thread_wakers_step.lean is the step
theorem and threads/thread_wakers_thm.lean the theorems.

The token. Beside a run of thread_life.lean's program a ghost word
per thread is kept (`gtok`; the program is not changed and does not
read it):

* 0, enrolled: the thread is on a queue (a sleep queue's list, a
  turnstile's FIFO, a callout armed for it), or it is a record in the
  thread cache;
* 1, its own: the thread is awake, or it has exited and not been
  recycled;
* 2 + c, in CPU c's hand: c took it off its queue and has not yet
  made the wake's compare-and-swap.

It moves at four instructions. The switch that takes a thread off
its CPU with SCHED_BLOCK recorded enrols it (pc 242, the switch of
the `schedule` a wait calls; thread_exit's own copy, pc 132, enrols
nothing: it is not a wait). An arrival's choice of a thread
(loop.lean's pc 23) takes the token into the CPU's hand. Its
compare-and-swap (pc 25 there) gives the token to the thread, woken,
or puts it back, the thread not yet published. thread_free (pc 25
here) returns the record to the cache.

The discipline, `WAllowed`: an arrival names an enrolled thread, or
one of a fixed set `M` of threads that never call thread_exit. The
first speaks of no exit: the token is in one place, so it is "a
waker's reference is a thread that enrolled, and it comes off the
queue as the waker takes it", which each waker's module proves of
itself (threads/INVARIANTS.md, "The wakers", has the list and the
theorem each rests on). The second is the stub's wake
(time/handoff.lean): a stub posts to its pinned interrupt thread
whatever that thread is doing, and holds its reference for good; the
threads it names are the kernel's `handoff_loop` threads, which do
not return. No token is kept for a thread of `M`. Enrolment at the switch is the rule
"Blocking across CPUs" (PLAN.md): the queue's lock is held across
the switch and served after the publication, or the waker is pinned
behind one mask, so no waker finds the thread sooner.

The invariant, `W`: a token is in CPU c's hand exactly while c's
arrival is aimed at the thread (`hand`), and a worker whose token is
not its own has not exited and is BLOCKED, or switched from with
SCHED_BLOCK recorded and not yet published (`park`). So a running
thread holds its own token: the thread that begins thread_exit is in
no hand, which is the second half of `Allowed`; and an enrolled
thread has not exited, which is the first.

What is not here: the token is this model's, and what joins it to a
sleep queue's lists or a turnstile's FIFO is that each module's wake
has the shape the discipline states, not a program with both in it.
Assumptions otherwise as for threads/thread_life.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)

variable {n : Nat} (M : Nat → Prop)

/-! ## The token -/

def setT (tok : Nat → Nat) (x b : Nat) : Nat → Nat := fun τ => if τ = x then b else tok τ

/-- The thread an arrival's choice names. -/
def tgt (v : Nat) : Nat := (if v < 8 then v else 0) + 5

open Classical in
/-- The token after the step CPU `k` takes from `s`. -/
noncomputable def gtok (s : Sys n) (k : Fin n) (v : Nat) (tok : Nat → Nat) : Nat → Nat :=
  if phi (s.cpu k).pc = 23 then
    if M (tgt v) then tok else setT tok (tgt v) (2 + k.val)
  else if phi (s.cpu k).pc = 25 then
    if M ((s.cpu k).l "t") then tok
    else setT tok ((s.cpu k).l "t") (if s.g "state" ((s.cpu k).l "t") = 0 then 1 else 0)
  else if (s.cpu k).pc = 25 then setT tok ((s.cpu k).l "rz") 0
  else if (s.cpu k).pc = 242 ∧ s.g "prevst" (s.cpu k).id = 2 ∧ NCPU < s.g "prev" (s.cpu k).id ∧
      ¬ M (s.g "prev" (s.cpu k).id) then
    setT tok (s.g "prev" (s.cpu k).id) 0
  else tok

/-- The wakers' discipline: an arrival names an enrolled thread or a
thread of `M`, and no thread of `M` calls thread_exit. -/
def WAllowed (s : Sys n) (tok : Nat → Nat) (k : Fin n) (v : Nat) : Prop :=
  (phi (s.cpu k).pc = 23 → tok (tgt v) = 0 ∨ M (tgt v)) ∧
  ((s.cpu k).pc = 46 → ¬ M ((s.cpu k).l "xt"))

/-- A CPU's arrival is aimed at `τ`: chosen, the compare-and-swap not
yet made. -/
def Hk (κ : Key) (τ : Nat) : Prop :=
  (κ.k.a24 = true ∧ κ.l "t" + 5 = τ) ∨ (κ.k.a25 = true ∧ κ.l "t" = τ)

structure WW (G : Store) (κ : Fin n → Key) (tok : Nat → Nat) : Prop where
  /-- The mark thread_exit sets is a flag. -/
  flag : ∀ τ, G "dead" τ ≤ 1
  /-- A thread of `M` has not exited. -/
  imm : ∀ τ, M τ → G "dead" τ = 0
  /-- A token is in a CPU's hand exactly while its arrival is aimed
  at the thread. -/
  hand : ∀ c τ, ¬ M τ → (tok τ = 2 + c.val ↔ Hk (κ c) τ)
  /-- A worker whose token is not its own has not exited, and is
  BLOCKED or switched from and being published BLOCKED. -/
  park : ∀ τ, isWorker τ → ¬ M τ → tok τ ≠ 1 → G "dead" τ = 0 ∧
    (G "state" τ = 0 ∨
     ∃ c, (κ c).k.pub = true ∧ G "prev" (κ c).id = τ ∧ G "prevst" (κ c).id = 2)

/-- The token's invariant. -/
def W (s : Sys n) (tok : Nat → Nat) : Prop := WW M (gR s.g) (fun c => key (s.cpu c)) tok

theorem W_congr {s s' : Sys n} {tok : Nat → Nat} (hg : gR s'.g = gR s.g)
    (hk : ∀ c, key (s'.cpu c) = key (s.cpu c)) (h : W M s tok) : W M s' tok := by
  unfold W at h ⊢
  rw [hg, funext hk]; exact h

/-- A neutral instruction changes nothing the invariants read. -/
theorem neutral_frame {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hn : neutral (s.cpu k).pc ins = true) :
    gR (step prog s k v).g = gR s.g ∧ ∀ c, key ((step prog s k v).cpu c) = key (s.cpu c) := by
  simp only [neutral, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨hpl, hw⟩, hl⟩, hs⟩ := hn
  rw [step_plain hins hpl]
  refine ⟨?_, ?_⟩
  · refine exec_gR ?_
    intro w e; rw [e] at hw; simpa using hw
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine exec_key hpl ?_ hs
      intro x e; rw [e] at hl; simpa using hl
    · simp only [upd_ne _ _ _ _ hck]

section frames
variable {M}
variable {G G' : Store} {κ : Fin n → Key} {tok : Nat → Nat} {k : Fin n} {κ' : Key}

/-- One thread's clause of `park` across a step of CPU `k`. -/
theorem park_step (h : WW M G κ tok) (k : Fin n) (κ' : Key) (G' : Store) (τ : Nat)
    (hw : isWorker τ) (hM : ¬ M τ) (ht : tok τ ≠ 1)
    (hd : G "dead" τ = 0 → G' "dead" τ = 0)
    (hst : G "state" τ = 0 → G' "state" τ = 0)
    (hpv : ∀ c, c ≠ k → G' "prev" (κ c).id = G "prev" (κ c).id ∧
      G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hpub : (κ k).k.pub = true → G "prev" (κ k).id = τ → G "prevst" (κ k).id = 2 →
      (κ'.k.pub = true ∧ G' "prev" κ'.id = τ ∧ G' "prevst" κ'.id = 2) ∨ G' "state" τ = 0) :
    G' "dead" τ = 0 ∧ (G' "state" τ = 0 ∨ ∃ c, (upd κ k κ' c).k.pub = true ∧
      G' "prev" (upd κ k κ' c).id = τ ∧ G' "prevst" (upd κ k κ' c).id = 2) := by
  obtain ⟨hd0, hc⟩ := h.park τ hw hM ht
  refine ⟨hd hd0, ?_⟩
  rcases hc with h0 | ⟨c, hc, hp, hps⟩
  · exact Or.inl (hst h0)
  · by_cases hck : c = k
    · rw [hck] at hc hp hps
      rcases hpub hc hp hps with ⟨a, b, d⟩ | a
      · exact Or.inr ⟨k, by rw [upd_same]; exact a, by rw [upd_same]; exact b,
          by rw [upd_same]; exact d⟩
      · exact Or.inl a
    · obtain ⟨e1, e2⟩ := hpv c hck
      exact Or.inr ⟨c, by rw [upd_ne _ _ _ _ hck]; exact hc,
        by rw [upd_ne _ _ _ _ hck, e1]; exact hp, by rw [upd_ne _ _ _ _ hck, e2]; exact hps⟩

/-- A step that moves no token. -/
theorem WW.keep (h : WW M G κ tok) (k : Fin n) (κ' : Key) (G' : Store)
    (hfl : ∀ τ, (G "dead" τ ≤ 1 → G' "dead" τ ≤ 1) ∧ (M τ → G "dead" τ = 0 → G' "dead" τ = 0))
    (hH : ∀ τ, Hk κ' τ ↔ Hk (κ k) τ)
    (hd : ∀ τ, isWorker τ → tok τ ≠ 1 → G "dead" τ = 0 → G' "dead" τ = 0)
    (hst : ∀ τ, isWorker τ → tok τ ≠ 1 → G "state" τ = 0 → G' "state" τ = 0)
    (hpv : ∀ c, c ≠ k → G' "prev" (κ c).id = G "prev" (κ c).id ∧
      G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hpub : (κ k).k.pub = true → isWorker (G "prev" (κ k).id) → tok (G "prev" (κ k).id) ≠ 1 →
      G "prevst" (κ k).id = 2 →
      (κ'.k.pub = true ∧ G' "prev" κ'.id = G "prev" (κ k).id ∧ G' "prevst" κ'.id = 2) ∨
      G' "state" (G "prev" (κ k).id) = 0) :
    WW M G' (upd κ k κ') tok where
  flag := fun τ => (hfl τ).1 (h.flag τ)
  imm := fun τ hM => (hfl τ).2 hM (h.imm τ hM)
  hand := fun c τ hM => by
    rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e]
    · rw [hH τ, e1]; exact h.hand k τ hM
    · exact h.hand c τ hM
  park := fun τ hw hM ht =>
    park_step h k κ' G' τ hw hM ht (hd τ hw ht) (hst τ hw ht) hpv
      (fun hc hp hps => by
        have := hpub hc (hp ▸ hw) (hp ▸ ht) hps
        rw [hp] at this; exact this)

/-- An arrival's choice takes an enrolled thread into the CPU's hand. -/
theorem WW.take (h : WW M G κ tok) (k : Fin n) (κ' : Key) (x : Nat)
    (hno : ∀ τ, ¬ Hk (κ k) τ) (hH' : ∀ τ, Hk κ' τ ↔ τ = x) (hx : tok x = 0)
    (hpk : (κ k).k.pub = false) :
    WW M G (upd κ k κ') (setT tok x (2 + k.val)) where
  flag := h.flag
  imm := h.imm
  hand := fun c τ hM => by
    rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨hck, e⟩ <;> rw [e]
    · rw [hH' τ, e1]
      by_cases hτ : τ = x
      · simp [setT, hτ]
      · simp only [setT, hτ, ↓reduceIte, iff_false]
        exact fun e => hno τ ((h.hand k τ hM).1 e)
    · by_cases hτ : τ = x
      · have hne : k.val ≠ c.val := fun e => hck (Fin.ext e.symm)
        have hnh : ¬ Hk (κ c) τ := fun hh => by
          have := (h.hand c τ hM).2 hh; rw [hτ, hx] at this; omega
        simp only [setT, hτ, ↓reduceIte]
        rw [hτ] at hnh
        constructor
        · intro e; omega
        · intro hh; exact absurd hh hnh
      · simp only [setT, hτ, ↓reduceIte]; exact h.hand c τ hM
  park := fun τ hw hM ht => by
    have ht0 : tok τ ≠ 1 := by
      by_cases hτ : τ = x
      · rw [hτ, hx]; omega
      · simpa [setT, hτ] using ht
    exact park_step h k κ' G τ hw hM ht0 id id (fun _ _ => ⟨rfl, rfl⟩)
      (fun hc => by rw [hpk] at hc; cases hc)

/-- An arrival that names a thread of `M`: no token moves, whatever
the compare-and-swap does to that thread's state. -/
theorem WW.imm_step (h : WW M G κ tok) (k : Fin n) (κ' : Key) (G' : Store)
    (hH : ∀ τ, ¬ M τ → (Hk κ' τ ↔ Hk (κ k) τ))
    (hd : ∀ τ, G' "dead" τ = G "dead" τ)
    (hst : ∀ τ, ¬ M τ → G "state" τ = 0 → G' "state" τ = 0)
    (hpv : ∀ c, c ≠ k → G' "prev" (κ c).id = G "prev" (κ c).id ∧
      G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hpk : (κ k).k.pub = false) :
    WW M G' (upd κ k κ') tok where
  flag := fun τ => by rw [hd τ]; exact h.flag τ
  imm := fun τ hM => by rw [hd τ]; exact h.imm τ hM
  hand := fun c τ hM => by
    rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e]
    · rw [hH τ hM, e1]; exact h.hand k τ hM
    · exact h.hand c τ hM
  park := fun τ hw hM ht =>
    park_step h k κ' G' τ hw hM ht (fun h0 => by rw [hd τ]; exact h0) (hst τ hM) hpv
      (fun hc => by rw [hpk] at hc; cases hc)

/-- A token set down: given to its thread (1) or put back (0), the
thread in no other CPU's hand. -/
theorem WW.settle (h : WW M G κ tok) (k : Fin n) (κ' : Key) (G' : Store) (x b : Nat)
    (hb : b = 0 ∨ b = 1)
    (hfl : ∀ τ, (G "dead" τ ≤ 1 → G' "dead" τ ≤ 1) ∧ (M τ → G "dead" τ = 0 → G' "dead" τ = 0))
    (hH' : ∀ τ, Hk κ' τ ↔ (Hk (κ k) τ ∧ τ ≠ x))
    (hx : ∀ c, c ≠ k → ¬ Hk (κ c) x)
    (hd : ∀ τ, isWorker τ → τ ≠ x → tok τ ≠ 1 → G "dead" τ = 0 → G' "dead" τ = 0)
    (hst : ∀ τ, isWorker τ → τ ≠ x → tok τ ≠ 1 → G "state" τ = 0 → G' "state" τ = 0)
    (hpv : ∀ c, c ≠ k → G' "prev" (κ c).id = G "prev" (κ c).id ∧
      G' "prevst" (κ c).id = G "prevst" (κ c).id)
    (hpub : (κ k).k.pub = true → G "prev" (κ k).id ≠ x → isWorker (G "prev" (κ k).id) →
      tok (G "prev" (κ k).id) ≠ 1 → G "prevst" (κ k).id = 2 →
      (κ'.k.pub = true ∧ G' "prev" κ'.id = G "prev" (κ k).id ∧ G' "prevst" κ'.id = 2) ∨
      G' "state" (G "prev" (κ k).id) = 0)
    (hpx : b = 0 → isWorker x → G' "dead" x = 0 ∧
      (G' "state" x = 0 ∨ ∃ c, (upd κ k κ' c).k.pub = true ∧
        G' "prev" (upd κ k κ' c).id = x ∧ G' "prevst" (upd κ k κ' c).id = 2)) :
    WW M G' (upd κ k κ') (setT tok x b) where
  flag := fun τ => (hfl τ).1 (h.flag τ)
  imm := fun τ hM => (hfl τ).2 hM (h.imm τ hM)
  hand := fun c τ hM => by
    by_cases hτ : τ = x
    · simp only [setT, hτ, ↓reduceIte]
      constructor
      · intro e; omega
      · intro hh
        rcases upd_cases κ k κ' c with ⟨-, e⟩ | ⟨hck, e⟩ <;> rw [e] at hh
        · exact absurd rfl ((hH' x).1 hh).2
        · exact absurd hh (hx c hck)
    · simp only [setT, hτ, ↓reduceIte]
      rcases upd_cases κ k κ' c with ⟨e1, e⟩ | ⟨-, e⟩ <;> rw [e]
      · rw [hH' τ, e1]
        constructor
        · intro e'; exact ⟨(h.hand k τ hM).1 e', hτ⟩
        · intro hh; exact (h.hand k τ hM).2 hh.1
      · exact h.hand c τ hM
  park := fun τ hw hM ht => by
    by_cases hτ : τ = x
    · rw [hτ] at hw ht ⊢
      have hb0 : b = 0 := by
        rcases hb with e | e
        · exact e
        · simp [setT, e] at ht
      exact hpx hb0 hw
    · have ht0 : tok τ ≠ 1 := by simpa [setT, hτ] using ht
      exact park_step h k κ' G' τ hw hM ht0 (hd τ hw hτ ht0) (hst τ hw hτ ht0) hpv
        (fun hc hp hps => by
          have := hpub hc (hp ▸ hτ) (hp ▸ hw) (hp ▸ ht0) hps
          rw [hp] at this; exact this)

end frames

/-! ## What a running thread's token is -/

variable {M} {s : Sys n} {tok : Nat → Nat}

/-- A worker running on a CPU that is not publishing holds its own
token. -/
theorem tok_running (hF : Sched s) (h : W M s tok) (k : Fin n) (hp : 4 ≤ phi (s.cpu k).pc)
    (hw : isWorker (ar (s.cpu k))) (hM : ¬ M (ar (s.cpu k))) (hnp : pubB (s.cpu k).pc = false) :
    tok (ar (s.cpu k)) = 1 := by
  unfold W at h
  apply Classical.byContradiction
  intro ht
  have hrun := hF.runState k hp
  obtain ⟨-, hc⟩ := h.park _ hw hM ht
  rcases hc with h0 | ⟨c, hc, hpv, -⟩
  · simp [gR, readW, hrun, RUNNING] at h0
  · have hck : c = k := hF.ownU c k _ hw
      (Or.inr (Or.inr (pub_sw (by simpa [key, kpc] using hc) (by simpa [key, gR, readW] using hpv))))
      (Or.inl rfl)
    rw [hck] at hc
    simp [key, kpc, hnp] at hc

/-- A worker running on a CPU that is neither exiting nor publishing
has not exited. -/
theorem alive_running (hF : Sched s) (hL : L s) (k : Fin n) (hp : 4 ≤ phi (s.cpu k).pc)
    (hw : isWorker (ar (s.cpu k))) (hne : exB (s.cpu k).pc = false)
    (hnp : pubB (s.cpu k).pc = false) : s.g "dead" (ar (s.cpu k)) ≠ 1 := by
  intro hd
  have hrun := hF.runState k hp
  unfold L at hL
  obtain ⟨-, hcase⟩ := hL.dead _ (by simpa [gR, readW] using hd)
  rcases hcase with ⟨c, hc, hs⟩ | ⟨c, hc, hp', -⟩ | hst
  · have hck : c = k := hF.ownU c k _ hw (Or.inl (by
      rw [ar_ex (by simpa [key, kpc] using hc)]; simpa [key, readL] using hs)) (Or.inl rfl)
    rw [hck] at hc
    simp [key, kpc, hne] at hc
  · have hck : c = k := hF.ownU c k _ hw
      (Or.inr (Or.inr (pub_sw (by simpa [key, kpc] using hc) (by simpa [key, gR, readW] using hp'))))
      (Or.inl rfl)
    rw [hck] at hc
    simp [key, kpc, hnp] at hc
  · simp [gR, readW, hrun, RUNNING] at hst

/-- The thread at thread_exit's mark holds its own token. -/
theorem tok_exit {k : Fin n} (hF : Sched s) (hL : L s) (h : W M s tok)
    (hM : ¬ M ((s.cpu k).l "xt")) (hp : (s.cpu k).pc = 46) : tok ((s.cpu k).l "xt") = 1 := by
  have har : ar (s.cpu k) = (s.cpu k).l "self" := ar_push (by rw [hp]; omega)
  unfold L at hL
  have hk := hL.priv k
  have hni := hk.xNotIdle
  have hxs := hk.xtSelf
  simp [key, kpc, rpOf, readL, hp] at hni hxs
  have hw : isWorker (ar (s.cpu k)) := by
    rcases hF.runKind k (by rw [hp]; decide) with e | e
    · rw [har] at e; exact absurd e hni
    · exact e
  have ht1 := tok_running hF h k (by rw [hp]; decide) hw (by rw [har, ← hxs]; exact hM)
    (by rw [hp]; decide)
  rw [har, ← hxs] at ht1
  exact ht1

theorem W_init : W M (init n) (fun _ => 0) := by
  unfold W
  have hg : gR (init n).g = fun _ _ => 0 := by funext w i; simp [gR, init]
  rw [hg]
  refine ⟨fun _ => Nat.zero_le _, fun _ _ => rfl, fun c τ _ => ?_, fun τ _ _ _ => ⟨rfl, Or.inl rfl⟩⟩
  simp [Hk, key, kpc, a24B, a25B, phi, init]
  omega

end Threads.Life
