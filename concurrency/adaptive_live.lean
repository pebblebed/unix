-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_step

/-!
# concurrency/adaptive_live.lean

The adaptive lock's progress, as an invariant: a thread asleep on a
lock always has a wake on its way (concurrency/INVARIANTS.md, "No
lost wakeups"; PLAN.md, proof backlog, "every blocked thread is
woken"). Proof-only, over concurrency/adaptive.lean's program and
invariant; nothing here is printed.

adaptive.lean proves that a wake finds its thread BLOCKED and that an
enrolled thread's lock has its flag set. Neither says a wake happens:
the lock barges, so a release clears the owner and only then looks
for sleepers, and a thread that goes to sleep after that look must be
somebody else's to wake. The argument that somebody always is was
prose in adaptive.lean's docstring. Here it is `Live`, an invariant
of the program, with the barging chain as its three links.

Lock `l` owes a wake (`owes`) while a thread is enrolled on its
turnstile or is about to be (its second compare-and-swap has found
the lock held, pcs 26 and 31, the chain lock still its own). Then
(`pipe`) one of:

* the lock is held: its holder will release it;
* a releaser of `l` is between its clear of the owner and its wake
  (`rel`: at the flag's read, past it with the flag read as set, in
  the chain lock's queue, or in the pop);
* a thread is on its way to `l`'s fast-path compare-and-swap (`com`:
  woken and not yet running, or at the loop's top), where it takes
  the lock or finds it held.

Each link hands to the next, and the two places a releaser can leave
without waking are closed by adaptive.lean's invariant: at the flag's
read a lock that owes a wake has the flag set (`release_sees_flag`,
from `flagCovers` and the flag pinned under the chain lock), and a
count read as zero in the chain lock's section means nobody is
enrolled and, the section being exclusive, nobody is about to be
(`empty_owes_none`). The one fact this module adds to carry the chain
across the wake itself is that a waker's target took the lock the
waker is releasing (`wakeL`).

What is proved, for any number of CPUs up to the model's eight
threads (NTHREADS, the kernel's MAX_CPUS), under every interleaving of adaptive.lean's test:

* `wake_coming`: for every enrolled thread, `pipe` holds of its lock.
  No reachable state has a sleeper and nothing coming for it.
* `wake_coming_tso`: the same of every state x86-TSO reaches, the
  program being free of plain stores.

What this is not. It is not a bound: the pop of adaptive.lean's
abstract turnstile retries a `choose` until it names an enrolled
thread, which no step count bounds, and a holder's section is the
client's. It does not say which sleeper is woken (the turnstile's
FIFO, concurrency/turnstile_step.lean) and it does not say that a
woken thread takes the lock: the lock barges, and a thread that loses
again enrols again, at the tail. Both are the next entries in PLAN's
backlog.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Adaptive
open Model

variable {n : Nat}

/-! ## The wake's pipeline -/

/-- About to enrol on `l`: the second CAS found the lock held, and the
chain lock is still this CPU's. -/
def ent (c : Cpu) : Prop := (c.pc = 26 ∧ c.l "old" ≠ 0) ∨ c.pc = 31
/-- Releasing `l`, between the owner's clear and the wake: about to
read the flag, having read it set, taking the chain lock, or popping. -/
def rel (c : Cpu) : Prop :=
  c.pc = 50 ∨ (c.pc = 51 ∧ c.l "w" ≠ 0) ∨ (54 ≤ c.pc ∧ c.pc ≤ 64) ∨ (66 ≤ c.pc ∧ c.pc ≤ 74)
/-- On its way to the fast path's CAS of `l`: woken and not yet
running, or at the loop's top. -/
def com (g : Store) (c : Cpu) : Prop :=
  c.pc = 7 ∨ c.pc = 8 ∨ c.pc = 41 ∨ c.pc = 42 ∨ (36 ≤ c.pc ∧ c.pc ≤ 40 ∧ g "state" (c.id + 1) = WAKING)

/-- Lock `l` owes a wake: a thread is enrolled on it, or about to be. -/
def owes (s : Sys n) (l : Nat) : Prop :=
  (∃ τ, s.g "onts" τ = l) ∨ ∃ c, ent (s.cpu c) ∧ (s.cpu c).l "l" = l
/-- A wake of `l` is on its way: the lock is held, so its holder will
release it; or a releaser is between its clear and its wake; or a
thread is on its way to take it. -/
def pipe (s : Sys n) (l : Nat) : Prop :=
  s.g "owner" l ≠ 0 ∨ (∃ c, rel (s.cpu c) ∧ (s.cpu c).l "l" = l) ∨
  (∃ c, com s.g (s.cpu c) ∧ (s.cpu c).l "l" = l)

structure Live (s : Sys n) : Prop where
  cov   : ∀ l, 1 ≤ l → owes s l → pipe s l
  /-- A waker's target took the lock the waker releases. -/
  wakeL : ∀ c c', (s.cpu c).pc = 74 → c'.val + 1 = (s.cpu c).l "t" → (s.cpu c').l "l" = (s.cpu c).l "l"

/-! ## Frames -/

theorem owes_back {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store}
    (honts : ∀ τ, g' "onts" τ = s.g "onts" τ)
    (hent : ent c' → ent (s.cpu k) ∧ c'.l "l" = (s.cpu k).l "l") {l : Nat}
    (h : owes { s with g := g', cpu := upd s.cpu k c' } l) : owes s l := by
  rcases h with ⟨τ, hτ⟩ | ⟨c, hc, hl⟩
  · exact Or.inl ⟨τ, by rw [← honts]; exact hτ⟩
  · by_cases hck : c = k
    · subst hck
      have hc' : ent c' := by simpa [upd_apply] using hc
      have hl' : c'.l "l" = l := by simpa [upd_apply] using hl
      exact Or.inr ⟨c, (hent hc').1, by rw [← (hent hc').2]; exact hl'⟩
    · exact Or.inr ⟨c, by simpa [upd_apply, hck] using hc, by simpa [upd_apply, hck] using hl⟩

theorem pipe_self {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store} {l : Nat}
    (h : rel c' ∨ com g' c') (hl : c'.l "l" = l) :
    pipe { s with g := g', cpu := upd s.cpu k c' } l := by
  rcases h with h | h
  · exact Or.inr (Or.inl ⟨k, by simpa [upd_apply] using h, by simpa [upd_apply] using hl⟩)
  · exact Or.inr (Or.inr ⟨k, by simpa [upd_apply] using h, by simpa [upd_apply] using hl⟩)

theorem pipe_keep {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store} (l : Nat)
    (hown : s.g "owner" l ≠ 0 → pipe { s with g := g', cpu := upd s.cpu k c' } l)
    (hst : ∀ c, c ≠ k → s.g "state" ((s.cpu c).id + 1) = WAKING → g' "state" ((s.cpu c).id + 1) = WAKING)
    (hk : (rel (s.cpu k) ∨ com s.g (s.cpu k)) → (s.cpu k).l "l" = l →
      pipe { s with g := g', cpu := upd s.cpu k c' } l)
    (h : pipe s l) : pipe { s with g := g', cpu := upd s.cpu k c' } l := by
  rcases h with h | ⟨c, hc, hl⟩ | ⟨c, hc, hl⟩
  · exact hown h
  · by_cases hck : c = k
    · subst hck; exact hk (Or.inl hc) hl
    · exact Or.inr (Or.inl ⟨c, by simpa [upd_apply, hck] using hc, by simpa [upd_apply, hck] using hl⟩)
  · by_cases hck : c = k
    · subst hck; exact hk (Or.inr hc) hl
    · refine Or.inr (Or.inr ⟨c, ?_, by simpa [upd_apply, hck] using hl⟩)
      show com g' (upd s.cpu k c' c)
      rw [upd_ne _ _ _ _ hck]
      rcases hc with h1 | h1 | h1 | h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, hst c hck h3⟩)))

/-- The waker's clause survives a step that brings no CPU to the wake
and changes the lock of no sleeping CPU. -/
theorem wakeL_keep {s : Sys n} (hI : Inv s) (hL : Live s) (k : Fin n) (c' : Cpu)
    (hwk : c'.pc = 74 → (s.cpu k).pc = 74 ∧ c'.l "t" = (s.cpu k).l "t" ∧ c'.l "l" = (s.cpu k).l "l")
    (hl : c'.l "l" = (s.cpu k).l "l" ∨ ¬ spinning (s.cpu k)) :
    ∀ c c2, (upd s.cpu k c' c).pc = 74 → c2.val + 1 = (upd s.cpu k c' c).l "t" →
      (upd s.cpu k c' c2).l "l" = (upd s.cpu k c' c).l "l" := by
  intro c c2 hp ht
  have htarget : ∀ c0, (s.cpu c0).pc = 74 → k.val + 1 = (s.cpu c0).l "t" → spinning (s.cpu k) := by
    intro c0 h0 e
    obtain ⟨c3, e3, hs3⟩ := hI.wakerSpin c0 h0
    have : c3 = k := Fin.ext (by omega)
    subst this; exact hs3
  by_cases hck : c = k
  · subst hck
    simp only [upd_same] at hp ht ⊢
    obtain ⟨hp0, ht0, hl0⟩ := hwk hp
    by_cases hc2 : c2 = c
    · subst hc2
      have := htarget c2 hp0 (by rw [← ht0]; exact ht)
      unfold spinning at this; omega
    · rw [upd_ne _ _ _ _ hc2, hl0]; exact hL.wakeL c c2 hp0 (by rw [← ht0]; exact ht)
  · rw [upd_ne _ _ _ _ hck] at hp ht ⊢
    by_cases hc2 : c2 = k
    · subst hc2
      simp only [upd_same]
      have hsp := htarget c hp ht
      rcases hl with e | e
      · rw [e]; exact hL.wakeL c c2 hp ht
      · exact absurd hsp e
    · rw [upd_ne _ _ _ _ hc2]; exact hL.wakeL c c2 hp ht

theorem live_frame {s : Sys n} (hL : Live s) (k : Fin n) (c' : Cpu) (g' : Store)
    (howes : ∀ l, 1 ≤ l → owes { s with g := g', cpu := upd s.cpu k c' } l →
      owes s l ∨ pipe { s with g := g', cpu := upd s.cpu k c' } l)
    (hpipe : ∀ l, 1 ≤ l → owes { s with g := g', cpu := upd s.cpu k c' } l → pipe s l →
      pipe { s with g := g', cpu := upd s.cpu k c' } l)
    (hwake : ∀ c c2, (upd s.cpu k c' c).pc = 74 → c2.val + 1 = (upd s.cpu k c' c).l "t" →
      (upd s.cpu k c' c2).l "l" = (upd s.cpu k c' c).l "l") :
    Live { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨fun l hl ho => ?_, hwake⟩
  rcases howes l hl ho with h | h
  · exact hpipe l hl ho (hL.cov l hl h)
  · exact h

/-! ## The step theorem -/

set_option hygiene false in
/-- The rest of a step that moves no thread into or out of the
pipeline, after `step_simp`. -/
macro "lvfin " hp:ident : tactic => `(tactic| (
  refine live_frame hL k _ _
    (fun l hl ho => Or.inl (owes_back (by intro τ; first | rfl | (simp [Store.set_def]; done))
      (by first | (simp [ent, $hp:ident, upd_apply]; done)
                | (intro he; simp [ent, $hp:ident, upd_apply] at he ⊢; simp_all)) ho))
    (fun l hl ho hp' => pipe_keep l (fun h => Or.inl (by first | exact h | simpa [Store.set_def] using h))
      (by intro c hck hw; first | exact hw | (simp [Store.set_def]; exact hw)
                                | (have hne : (s.cpu c).id ≠ (s.cpu k).id := by
                                     rw [hI.ids c, hI.ids k]; exact fun e => hck (Fin.ext e)
                                   simp [Store.set_def, hself, hne]; exact hw))
      (fun hr e => by
        first
        | (exfalso; simp [rel, com, $hp:ident] at hr; done)
        | (exfalso; simp [rel, com, $hp:ident] at hr; simp_all; done)
        | exact pipe_self (by
            simp [rel, com, $hp:ident, upd_apply] at hr ⊢
            first | done | exact hr | (simp_all; done) | omega)
            (by first | exact e | (simp [upd_apply]; exact e))) hp')
    (wakeL_keep hI hL k _ (by first | (simp; done) | (intro hwk; simp at hwk))
      (by first | (left; rfl) | (left; simp [upd_apply]; done) | (right; simp [spinning, $hp:ident])))))

set_option hygiene false in
macro "lv " hp:ident : tactic => `(tactic| (step_simp $hp prog_eq; lvfin $hp))

set_option hygiene false in
/-- A branch: both ways. -/
macro "lvb " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  split <;> rename_i hc <;> (try simp at hc) <;> lvfin $hp))

set_option maxHeartbeats 4000000 in
theorem live_step {s : Sys n} (hI : Inv s) (hL : Live s) (k : Fin n) (v : Nat) :
    Live (Model.step prog s k v) := by
  pc_cases (s.cpu k).pc : 82 with hp
  · lv hp   -- 0
  · have hself : (s.cpu k).id = (s.cpu k).id := rfl
    lv hp   -- 1
  · lv hp   -- 2
  · lv hp   -- 3
  · lv hp   -- 4
  · lv hp   -- 5
  · lv hp   -- 6
  · lv hp   -- 7
  · have hself := (hI.cpu k).self (by omega)   -- 8
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine live_frame hL k _ _
        (fun l hl ho => Or.inl (owes_back (by intro τ; simp [Store.set_def]) (by simp [ent, upd_apply]) ho))
        (fun l hl ho hp' => pipe_keep l
          (fun h => Or.inl (by
            show (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) "owner" l ≠ 0
            rw [Store.set_def]; split
            · rw [hself]; omega
            · exact h))
          (by intro c hck hw; simp [Store.set_def]; exact hw)
          (fun hr e => Or.inl (by subst e; simp [Store.set_def, hself])) hp')
        (wakeL_keep hI hL k _ (by simp) (Or.inl (by simp [upd_apply])))
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine live_frame hL k _ _
        (fun l hl ho => Or.inl (owes_back (fun τ => rfl) (by simp [ent, upd_apply]) ho))
        (fun l hl ho hp' => pipe_keep l (fun h => Or.inl h) (fun c hck hw => hw)
          (fun hr e => Or.inl (e ▸ h0)) hp')
        (wakeL_keep hI hL k _ (by simp) (Or.inl (by simp [upd_apply])))
  · lvb hp   -- 9
  · lv hp   -- 10
  · lv hp   -- 11
  · lv hp   -- 12
  · lvb hp   -- 13
  · lv hp   -- 14
  · lv hp   -- 15
  · lv hp   -- 16
  · lv hp   -- 17
  · lv hp   -- 18
  · lv hp   -- 19
  · lvb hp   -- 20
  · lv hp   -- 21
  · lv hp   -- 22
  · lv hp   -- 23
  · lv hp   -- 24
  · have hself := (hI.cpu k).self (by omega)   -- 25
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine live_frame hL k _ _
        (fun l hl ho => Or.inl (owes_back (by intro τ; simp [Store.set_def]) (by simp [ent, upd_apply]) ho))
        (fun l hl ho hp' => pipe_keep l
          (fun h => Or.inl (by
            show (s.g.set "owner" ((s.cpu k).l "l") ((s.cpu k).l "self")) "owner" l ≠ 0
            rw [Store.set_def]; split
            · rw [hself]; omega
            · exact h))
          (by intro c hck hw; simp [Store.set_def]; exact hw)
          (fun hr e => by exfalso; simp [rel, com, hp] at hr) hp')
        (wakeL_keep hI hL k _ (by simp) (Or.inl (by simp [upd_apply])))
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine live_frame hL k _ _ (fun l hl ho => ?_)
        (fun l hl ho hp' => pipe_keep l (fun h => Or.inl h) (fun c hck hw => hw)
          (fun hr e => by exfalso; simp [rel, com, hp] at hr) hp')
        (wakeL_keep hI hL k _ (by simp) (Or.inl (by simp [upd_apply])))
      -- the CAS found the lock held: that holder is the wake's pipeline
      by_cases e : l = (s.cpu k).l "l"
      · exact Or.inr (Or.inl (e ▸ h0))
      · refine Or.inl ?_
        rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
        · exact Or.inl ⟨τ, hτ⟩
        · by_cases hck : c = k
          · subst hck; exact absurd (by simpa [upd_apply] using hlc.symm) e
          · exact Or.inr ⟨c, by simpa [upd_apply, hck] using hc, by simpa [upd_apply, hck] using hlc⟩
  · lvb hp   -- 26
  · lv hp   -- 27
  · lv hp   -- 28
  · lv hp   -- 29
  · lv hp   -- 30
  · have hself := (hI.cpu k).self (by omega)   -- 31
    step_simp hp prog_eq
    refine live_frame hL k _ _ (fun l hl ho => Or.inl ?_)
      (fun l hl ho hp' => pipe_keep l (fun h => Or.inl (by simpa [Store.set_def] using h))
        (by intro c hck hw; simp [Store.set_def]; exact hw)
        (fun hr e => by exfalso; simp [rel, com, hp] at hr) hp')
      (wakeL_keep hI hL k _ (by simp) (Or.inl (by simp [upd_apply])))
    -- the enrolment is the one that was owed
    rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
    · by_cases e : τ = (s.cpu k).l "self"
      · subst e; simp [Store.set_def] at hτ
        exact Or.inr ⟨k, Or.inr hp, hτ⟩
      · exact Or.inl ⟨τ, by simpa [Store.set_def, e] using hτ⟩
    · by_cases hck : c = k
      · subst hck; simp [ent, upd_apply] at hc
      · exact Or.inr ⟨c, by simpa [upd_apply, hck] using hc, by simpa [upd_apply, hck] using hlc⟩
  · lv hp   -- 32
  · lv hp   -- 33
  · have hself := (hI.cpu k).self (by omega)
    lv hp   -- 34
  · lv hp   -- 35
  · lv hp   -- 36
  · lvb hp   -- 37
  · lv hp   -- 38
  · lv hp   -- 39
  · lv hp   -- 40
  · have hself := (hI.cpu k).self (by omega)
    lv hp   -- 41
  · lv hp   -- 42
  · lv hp   -- 43
  · lv hp   -- 44
  · lvb hp   -- 45
  · have hself := (hI.cpu k).self (by omega)
    lv hp   -- 46
  · have hself := (hI.cpu k).self (by omega)
    lv hp   -- 47
  · lv hp   -- 48
  · step_simp hp prog_eq   -- 49
    refine live_frame hL k _ _
      (fun l hl ho => Or.inl (owes_back (by intro τ; simp [Store.set_def]) (by simp [ent, upd_apply]) ho))
      (fun l hl ho hp' => pipe_keep l (fun h => ?_) (by intro c hck hw; simp [Store.set_def]; exact hw)
        (fun hr e => by exfalso; simp [rel, com, hp] at hr) hp')
      (wakeL_keep hI hL k _ (by simp) (Or.inl (by simp [upd_apply])))
    by_cases e : l = (s.cpu k).l "l"
    · exact pipe_self (Or.inl (by simp [rel])) (by simp [upd_apply, e])
    · exact Or.inl (by simp [Store.set_def, e]; exact h)
  · step_simp hp prog_eq   -- 50
    refine live_frame hL k _ _
      (fun l hl ho => Or.inl (owes_back (fun τ => rfl) (by simp [ent, upd_apply]) ho))
      (fun l hl ho hp' => pipe_keep l (fun h => Or.inl h) (fun c hck hw => hw) (fun hr e => ?_) hp')
      (wakeL_keep hI hL k _ (by simp) (Or.inl (by simp [upd_apply])))
    -- a lock that owes a wake has its flag set: the releaser reads it
    have ho' : owes s l := owes_back (fun τ => rfl) (by simp [ent, upd_apply]) ho
    have hfl : s.g "waiters" l = 1 := by
      rcases ho' with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
      · have := hI.flagCovers τ (by omega); rw [hτ] at this; exact this
      · have := (hI.cpu c).flagSet (by unfold ent at hc; unfold flagPinned; omega)
        rw [hlc] at this; exact this
    exact pipe_self (Or.inl (by simp [rel, upd_apply, e, hfl])) (by simp [upd_apply, e])
  · lvb hp   -- 51
  · lv hp   -- 52
  · lv hp   -- 53
  · lv hp   -- 54
  · lv hp   -- 55
  · lv hp   -- 56
  · lv hp   -- 57
  · lvb hp   -- 58
  · lv hp   -- 59
  · lv hp   -- 60
  · lv hp   -- 61
  · lv hp   -- 62
  · lv hp   -- 63
  · step_simp hp prog_eq   -- 64
    split <;> rename_i hc <;> (try simp at hc)
    · -- the count is zero: nobody is enrolled and nobody can be about to
      refine live_frame hL k _ _
        (fun l hl ho => Or.inl (owes_back (fun τ => rfl) (by simp [ent, upd_apply]) ho))
        (fun l hl ho hp' => pipe_keep l (fun h => Or.inl h) (fun c hck hw => hw) (fun hr e => ?_) hp')
        (wakeL_keep hI hL k _ (by simp) (Or.inl rfl))
      exfalso
      have ho' : owes s l := owes_back (fun τ => rfl) (by simp [ent, upd_apply]) ho
      have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
      rcases ho' with ⟨τ, hτ⟩ | ⟨c, hc', hlc⟩
      · have hτn : 1 ≤ τ ∧ τ ≤ n := by
          refine Classical.byContradiction fun hx => ?_
          have := hI.ontsDead τ (by omega); omega
        have hpos := countEnr_pos hτ NTHREADS hτn.1 (by have := hI.small; omega)
        have hidle := hI.cntIdle l hl (fun c ⟨hw, hlc⟩ => by
          have : c = k := hI.sameLock c k (by unfold window at hw; unfold inCrit; omega) hkc (hlc.trans e.symm)
          subst this; unfold window at hw; omega)
        have := (hI.cpu k).cntOK (by omega)
        rw [e] at this; omega
      · have : c = k := hI.sameLock c k (by unfold ent at hc'; unfold inCrit; omega) hkc (hlc.trans e.symm)
        subst this; unfold ent at hc'; omega
    · lvfin hp
  · lv hp   -- 65
  · lv hp   -- 66
  · lv hp   -- 67
  · lvb hp   -- 68
  · lv hp   -- 69
  · lv hp   -- 70
  · lv hp   -- 71
  · lv hp   -- 72
  · have hfound := (hI.cpu k).found (by omega)   -- 73
    have hlr := (hI.cpu k).lRange (by omega)
    step_simp hp prog_eq
    refine live_frame hL k _ _ (fun l hl ho => Or.inl ?_)
      (fun l hl ho hp' => pipe_keep l (fun h => Or.inl (by simpa [Store.set_def] using h))
        (by intro c hck hw; simp [Store.set_def]; exact hw)
        (fun hr e => pipe_self (Or.inl (by simp [rel])) (by simp [upd_apply, e])) hp') ?_
    · rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, hlc⟩
      · by_cases e : τ = (s.cpu k).l "t"
        · subst e; simp [Store.set_def] at hτ; omega
        · exact Or.inl ⟨τ, by simpa [Store.set_def, e] using hτ⟩
      · by_cases hck : c = k
        · subst hck; simp [ent, upd_apply] at hc
        · exact Or.inr ⟨c, by simpa [upd_apply, hck] using hc, by simpa [upd_apply, hck] using hlc⟩
    · -- the thread popped was enrolled on this lock, so it took this lock
      intro c c2 hpw ht
      by_cases hck : c = k
      · have ht' : c2.val + 1 = (s.cpu k).l "t" := by rw [hck] at ht; simpa [upd_apply] using ht
        have hc2 : c2 ≠ k := by
          intro e2
          have := (hI.cpu k).ontsClean (by omega)
          rw [hI.ids k, ← e2, ht'] at this; omega
        have hon : s.g "onts" ((s.cpu c2).id + 1) = (s.cpu k).l "l" := by rw [hI.ids c2, ht']; exact hfound
        have h2 := hI.cpu c2
        have key : (s.cpu c2).l "l" = (s.cpu k).l "l" := by
          by_cases hen : enrolled (s.cpu c2)
          · rw [h2.ontsEnr hen] at hon; exact hon
          · by_cases hsp : spinning (s.cpu c2)
            · rcases h2.spin hsp with ⟨e1, _⟩ | ⟨e1, _⟩
              · rw [e1] at hon; exact hon
              · omega
            · have := h2.ontsClean (by unfold enrolled at hen; unfold spinning at hsp; omega)
              omega
        simpa [upd_apply, hck, hc2] using key
      · have hp' : (s.cpu c).pc = 74 := by simpa [upd_apply, hck] using hpw
        have ht' : c2.val + 1 = (s.cpu c).l "t" := by simpa [upd_apply, hck] using ht
        have key := hL.wakeL c c2 hp' ht'
        by_cases hc2 : c2 = k
        · rw [hc2] at key; simpa [upd_apply, hck, hc2] using key
        · simpa [upd_apply, hck, hc2] using key
  · have hb := (hI.cpu k).wakeBlocked hp   -- 74
    obtain ⟨c2, e2, hs2⟩ := hI.wakerSpin k hp
    have hl2 := hL.wakeL k c2 hp e2
    have hc2 : c2 ≠ k := by intro e; subst e; unfold spinning at hs2; omega
    simp only [BLOCKED] at hb
    step_simp hp prog_eq
    simp only [hb, ↓reduceIte]
    refine live_frame hL k _ _
      (fun l hl ho => Or.inl (owes_back (by intro τ; simp [Store.set_def]) (by simp [ent, upd_apply]) ho))
      (fun l hl ho hp' => pipe_keep l (fun h => Or.inl (by simpa [Store.set_def] using h))
        (by intro c hck hw; rw [Store.set_def]; split
            · rfl
            · exact hw)
        (fun hr e => ?_) hp')
      (wakeL_keep hI hL k _ (by simp) (Or.inl (by simp [upd_apply])))
    -- the woken thread is now on its way to the lock
    refine Or.inr (Or.inr ⟨c2, ?_, by rw [show ({ s with g := _, cpu := upd s.cpu k _ } : Sys n).cpu c2 = s.cpu c2 from upd_ne _ _ _ _ hc2]; exact hl2.trans e⟩)
    show com _ (upd s.cpu k _ c2)
    rw [upd_ne _ _ _ _ hc2]
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hs2.1, hs2.2, ?_⟩)))
    rw [hI.ids c2, e2]; simp [Store.set_def, WAKING]
  · lv hp   -- 75
  · lvb hp   -- 76
  · lv hp   -- 77
  · lv hp   -- 78
  · lv hp   -- 79
  · lv hp   -- 80
  · lv hp   -- 81
  · step_halted prog prog_eq hL (s.cpu k).pc

theorem live_init (n : Nat) : Live (init n) := by
  refine ⟨fun l hl ho => ?_, fun c c' hp => by simp [Model.init] at hp⟩
  rcases ho with ⟨τ, hτ⟩ | ⟨c, hc, _⟩
  · simp [Model.init] at hτ; omega
  · simp [ent, Model.init] at hc

theorem live_reach {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Live s := by
  induction h with
  | refl => exact live_init n
  | next i v hr ih => exact live_step (inv_reach hn hr) ih i v

/-! ## The theorems -/

/-- **A wake is always on its way.** While a thread is enrolled on a
lock's turnstile, the lock is held, or a releaser is between clearing
the owner and waking a thread of that turnstile, or a thread is on
its way to the lock's compare-and-swap (woken and not yet running, or
at the loop's top). Each of the three leads to the next by the steps
of the CPU named: a holder releases, a releaser that owes a wake reads
the flag set and wakes, and a thread at the compare-and-swap takes
the lock or finds it held. This is the barging chain as an invariant:
no state has a sleeper and nothing coming for it. -/
theorem wake_coming {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (τ : Nat)
    (hτ : s.g "onts" τ ≠ 0) : pipe s (s.g "onts" τ) :=
  (live_reach hn h).cov _ (by omega) (Or.inl ⟨τ, rfl⟩)

/-- **A releaser that owes a wake does not take the fast path.** At
the flag's read (pc 50), if a thread is enrolled on the lock or about
to be, the flag is set. -/
theorem release_sees_flag {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (ho : owes s ((s.cpu c).l "l")) (hl : 1 ≤ (s.cpu c).l "l") : s.g "waiters" ((s.cpu c).l "l") = 1 := by
  have hI := inv_reach hn h
  rcases ho with ⟨τ, hτ⟩ | ⟨c', hc, hlc⟩
  · have := hI.flagCovers τ (by omega); rw [hτ] at this; exact this
  · have := (hI.cpu c').flagSet (by unfold ent at hc; unfold flagPinned; omega)
    rw [hlc] at this; exact this

/-- **A releaser that finds the count zero owes no wake.** In the
chain lock's section with the count read as zero (pc 65), no thread is
enrolled on the lock and none is about to be. -/
theorem empty_owes_none {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 65) : ¬ owes s ((s.cpu c).l "l") := by
  have hI := inv_reach hn h
  have hkc : inCrit (s.cpu c) := by unfold inCrit; omega
  have hl := (hI.cpu c).lRange (by omega)
  have hcnt := (hI.cpu c).cntNone hp
  have hm := (hI.cpu c).cntOK
  rintro (⟨τ, hτ⟩ | ⟨c', hc', hlc⟩)
  · have hτn : 1 ≤ τ ∧ τ ≤ n := by
      refine Classical.byContradiction fun hx => ?_
      have := hI.ontsDead τ (by omega); omega
    have hpos := countEnr_pos hτ NTHREADS hτn.1 (by have := hI.small; omega)
    have hidle := hI.cntIdle _ hl (fun c2 ⟨hw, hlc⟩ => by
      have : c2 = c := hI.sameLock c2 c (by unfold window at hw; unfold inCrit; omega) hkc hlc
      subst this; unfold window at hw; omega)
    have := hm (by omega); omega
  · have : c' = c := hI.sameLock c' c (by unfold ent at hc'; unfold inCrit; omega) hkc hlc
    subst this; unfold ent at hc'; omega

/-- The same of every state x86-TSO reaches: every write is a
read-modify-write (`prog_storeFree`), so the buffers are empty. -/
theorem wake_coming_tso (hn : n ≤ NTHREADS) {s : SysT n} (h : ReachT prog (initT n) s) (τ : Nat)
    (hτ : s.g "onts" τ ≠ 0) : pipe s.toSC (s.g "onts" τ) :=
  wake_coming hn (ReachT_storeFree prog_storeFree h).1 τ hτ

/-- info: 'Concurrency.Adaptive.wake_coming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_coming
/-- info: 'Concurrency.Adaptive.wake_coming_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_coming_tso

end Concurrency.Adaptive
