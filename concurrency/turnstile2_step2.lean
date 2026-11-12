-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_step

/-!
# concurrency/turnstile2_step2.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant,
continued (PLAN.md, "In flight"): the steps that write none of the
structure's words but cross a window's edge or need a fact of the
whole structure. Each is still `Inv.local`; what differs from
concurrency/turnstile2_step.lean's is that the side conditions are
given facts read off the invariant before the step.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

set_option hygiene false in
/-- `t_local` with facts: `fs` are hypotheses the roles' and the
clauses' simplification may use. -/
macro "t_localw " hp:ident " [" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine Inv.local h hL hC k _ _ _ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_
             · first
               | exact GSame.rfl
               | (constructor <;> intro _ <;> simp [Store.set_def])
             · intro _; simp [Store.set_def]
             · intro _; simp [Store.set_def]
             · intro _; simp [Store.set_def]
             · (constructor <;>
                 simp [tailStale, prevStale, priStale, enrolling, unlinked, cntLow, cntHigh, emptyWin,
                   transit, swapWin, sobjWin, appended, sleeping, popping, moving, poppedT, iP, iQ,
                   $hp:ident, upd_apply, $fs,*]) <;> (try omega) <;>
                 (try (intro l τ h1 h2 h3 h4; subst h3; subst h4;
                       first | contradiction | (simp_all; done) | omega))
             · (have hl0 := h.lkCpu k
                simp only [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl0 ⊢
                simp_all <;> omega)
             · simp [holding, $hp:ident, upd_apply]
             · (have hq := hC k
                cases hq
                constructor <;> (try intro hh) <;>
                  simp only [$hp:ident, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
                    chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow] at * <;>
                  simp_all <;> omega)))

set_option hygiene false in
macro "t_branchw " hp:ident hc:ident " [" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (step_simp $hp prog_eq
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true]
             t_localw $hp [$fs,*]))

/-! ## A thread that names a lock, seen from inside the lock's chain section -/

theorem unlinked_on {g : Store} {W : Nat → List Nat} {c : Cpu} {τ : Nat} (hc : CpuOK g W c)
    (h : unlinked c τ) : g "on" τ = c.l "l" := by
  obtain ⟨rfl, hp⟩ := h
  rcases hp with hp | hp | hp
  · exact hc.onPop (Or.inl hp)
  · exact hc.onPop (Or.inr hp)
  · exact (hc.onT (by unfold moving at hp; omega)).1

theorem enrolling_on {g : Store} {W : Nat → List Nat} {c : Cpu} {τ : Nat} (hc : CpuOK g W c)
    (hid : c.l "self" = c.id + 1 → True) (h : enrolling c τ) : g "on" τ = c.l "l" := by
  obtain ⟨rfl, hp⟩ := h
  rw [hc.self (by omega)]; exact hc.onSelf (by omega)

theorem priStale_on {g : Store} {W : Nat → List Nat} {c : Cpu} {τ : Nat} (hc : CpuOK g W c)
    (h : priStale c τ) : g "on" τ = c.l "l" := by
  rcases h with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · rw [hc.self (by omega)]; exact hc.onSelf (by omega)
  · exact (hc.onT (by omega)).1

/-- `on_under_chain`, of a state that satisfies the invariant: a CPU
inside the chain section of its lock, outside its own windows, that
finds `on[τ]` naming the lock finds `τ` asleep on it, at the level
`tpri[τ]` says. -/
theorem Inv.enrolled (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hk : inCrit (s.cpu k)) (τ : Nat)
    (hon : s.g "on" τ = (s.cpu k).l "l") (hu : ¬ unlinked (s.cpu k) τ)
    (he : ¬ enrolling (s.cpu k) τ) (hp : ¬ priStale (s.cpu k) τ) :
    s.g "lts" ((s.cpu k).l "l") ≠ 0 ∧ s.g "tpri" τ < NPRIO ∧
      τ ∈ W (s.g "lts" ((s.cpu k).l "l") * NPRIO + s.g "tpri" τ) := by
  have hl := (hC k).lRange (by unfold inCrit at hk; omega)
  have other : ∀ c, s.g "on" τ = (s.cpu c).l "l" → inCrit (s.cpu c) → c = k := fun c e hc =>
    h.sameLock hC c k hc hk (e.symm.trans hon)
  have h1 := hL.onMem τ (by rw [hon]; omega)
    (fun c hc => hu (other c (unlinked_on (hC c) hc) (inCrit_of_unlinked hc) ▸ hc))
    (fun c hc => he (other c (enrolling_on (hC c) (fun _ => trivial) hc)
      (inCrit_of_enrolling hc) ▸ hc))
  rw [hon] at h1
  have h2 := h1.2.2 (fun c hc => hp (other c (priStale_on (hC c) hc) (inCrit_of_priStale hc) ▸ hc))
  exact ⟨h1.1, h2.1, h2.2⟩

/-! ## The unlink's second branch: the tail's store or the back link's -/

set_option maxHeartbeats 1000000 in
theorem step_65_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 65)
    (hc : (s.cpu k).l "n" = 0) : Inv (step prog s k v) := by
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
theorem step_65_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 65)
    (hc : ¬ (s.cpu k).l "n" = 0) : Inv (step prog s k v) := by
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
theorem step_108_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 108)
    (hc : (s.cpu k).l "n" = 0) : Inv (step prog s k v) := by
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
theorem step_108_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 108)
    (hc : ¬ (s.cpu k).l "n" = 0) : Inv (step prog s k v) := by
  t_branchw hp hc [hc]

/-! ## The wake: a thread that leaves with its own turnstile, and the last sleeper's way out -/

set_option maxHeartbeats 1000000 in
/-- The woken thread's word does not name the lock's turnstile: it
is in transit no longer, and nothing is swapped. -/
theorem step_78_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 78)
    (hc : ¬ (s.cpu k).l "m" = (s.cpu k).l "ts") : Inv (step prog s k v) := by
  have hm := (hC k).mLoaded hp
  have hts := ((hC k).tsActive (by omega)).1
  have hne : ¬ s.g "ts" ((s.cpu k).l "t") = s.g "lts" ((s.cpu k).l "l") := by
    rw [hm, hts]; exact hc
  t_branchw hp hc [hc, hne]

set_option maxHeartbeats 1000000 in
theorem step_76 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 76) :
    Inv (step prog s k v) := by
  have h0 := (hC k).ltsGone (by omega)
  step_simp hp prog_eq
  t_localw hp [h0]

/-! ## The move's caller -/

set_option maxHeartbeats 1000000 in
/-- The caller read its own lock in `on[t]`: the move is entered with
the thread enrolled. -/
theorem step_96_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 96)
    (hc : (s.cpu k).l "m" = (s.cpu k).l "l") : Inv (step prog s k v) := by
  have hon := (hC k).mOn hp hc
  have hl := (hC k).lRange (by omega)
  have ht0 : (s.cpu k).l "t" ≠ 0 := by
    intro e; rw [e, hL.dead.2.2] at hon; omega
  t_branchw hp hc [hc, hon, ht0]

set_option maxHeartbeats 1000000 in
/-- The move loads the lock's turnstile: the lock has one, its thread
being asleep on it. -/
theorem step_97 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 97) :
    Inv (step prog s k v) := by
  have hon := ((hC k).onT (by omega)).1
  have hen := h.enrolled hL hC k (by unfold inCrit; omega) _ hon
    (by simp [unlinked, moving, hp]) (by simp [enrolling, hp]) (by simp [priStale, hp])
  have h0 := hen.1
  step_simp hp prog_eq
  t_localw hp [h0]

set_option maxHeartbeats 1000000 in
/-- The move goes on: its thread is on the level it read. -/
theorem step_99_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 99)
    (hc : ¬ (s.cpu k).l "q" = (s.cpu k).l "p") : Inv (step prog s k v) := by
  have hon := ((hC k).onT (by omega)).1
  have hen := h.enrolled hL hC k (by unfold inCrit; omega) _ hon
    (by simp [unlinked, moving, hp]) (by simp [enrolling, hp]) (by simp [priStale, hp])
  have hts := ((hC k).tsActive (by omega)).1
  have hq := (hC k).qPri hp
  have hlt : (s.cpu k).l "q" < 4 := by have := hen.2.1; rw [hq] at this; exact this
  have hin : (s.cpu k).l "t" ∈ W ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") := by
    have := hen.2.2; rw [hts, hq] at this; exact this
  t_branchw hp hc [hc, hlt, hin]

end Concurrency.Turnstile2
