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
theorem step_66_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 66)
    (hc : (s.cpu k).l "n" = 0) : Inv (step prog s k v) := by
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
theorem step_66_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 66)
    (hc : ¬ (s.cpu k).l "n" = 0) : Inv (step prog s k v) := by
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
theorem step_109_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 109)
    (hc : (s.cpu k).l "n" = 0) : Inv (step prog s k v) := by
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
theorem step_109_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 109)
    (hc : ¬ (s.cpu k).l "n" = 0) : Inv (step prog s k v) := by
  t_branchw hp hc [hc]

/-! ## The wake: a thread that leaves with its own turnstile, and the last sleeper's way out -/

set_option maxHeartbeats 1000000 in
/-- The woken thread's word does not name the lock's turnstile: it
is in transit no longer, and nothing is swapped. -/
theorem step_79_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 79)
    (hc : ¬ (s.cpu k).l "m" = (s.cpu k).l "ts") : Inv (step prog s k v) := by
  have hm := (hC k).mLoaded hp
  have hts := ((hC k).tsActive (by omega)).1
  have hne : ¬ s.g "ts" ((s.cpu k).l "t") = s.g "lts" ((s.cpu k).l "l") := by
    rw [hm, hts]; exact hc
  t_branchw hp hc [hc, hne]

set_option maxHeartbeats 1000000 in
theorem step_77 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 77) :
    Inv (step prog s k v) := by
  have h0 := (hC k).ltsGone (by omega)
  step_simp hp prog_eq
  t_localw hp [h0]

/-! ## The move's caller -/

set_option maxHeartbeats 1000000 in
/-- The caller read its own lock in `on[t]`: the move is entered with
the thread enrolled. -/
theorem step_97_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 97)
    (hc : (s.cpu k).l "m" = (s.cpu k).l "l") : Inv (step prog s k v) := by
  have hon := (hC k).mOn hp hc
  have hl := (hC k).lRange (by omega)
  have ht0 : (s.cpu k).l "t" ≠ 0 := by
    intro e; rw [e, hL.dead.2.2] at hon; omega
  t_branchw hp hc [hc, hon, ht0]

set_option maxHeartbeats 1000000 in
/-- The move loads the lock's turnstile: the lock has one, its thread
being asleep on it. -/
theorem step_98 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 98) :
    Inv (step prog s k v) := by
  have hon := ((hC k).onT (by omega)).1
  have hen := h.enrolled hL hC k (by unfold inCrit; omega) _ hon
    (by simp [unlinked, moving, hp]) (by simp [enrolling, hp]) (by simp [priStale, hp])
  have h0 := hen.1
  step_simp hp prog_eq
  t_localw hp [h0]

set_option maxHeartbeats 1000000 in
/-- The move goes on: its thread is on the level it read. -/
theorem step_100_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 100)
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

/-! ## One lock's turnstile, one CPU

Indices of a turnstile's levels belong to the lock that names it, and
the lock's chain section to one CPU: a window another CPU has open
is on other lists. -/

/-- Two CPUs in chain sections, each with its lock's turnstile in
hand, that meet on an index are one CPU. -/
theorem Inv.idx_own (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (c k : Fin n) (hc : inCrit (s.cpu c))
    (hk : inCrit (s.cpu k))
    (tc : s.g "lts" ((s.cpu c).l "l") = (s.cpu c).l "ts" ∧ (s.cpu c).l "ts" ≠ 0)
    (tk : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts")
    {a b : Nat} (ha : a < NPRIO) (hb : b < NPRIO)
    (e : (s.cpu c).l "ts" * NPRIO + a = (s.cpu k).l "ts" * NPRIO + b) : c = k := by
  have e' : (s.cpu c).l "ts" = (s.cpu k).l "ts" := by simp only [NPRIO] at *; omega
  apply h.sameLock hC c k hc hk
  exact hL.ltsInj _ _ (by rw [tc.1]; exact tc.2) (by rw [tc.1, tk, e'])

theorem tailStale_idx {g : Store} {W : Nat → List Nat} {c : Cpu} {i : Nat} (hc : CpuOK g W c)
    (h : tailStale c i) : (g "lts" (c.l "l") = c.l "ts" ∧ c.l "ts" ≠ 0) ∧
      ∃ a, a < NPRIO ∧ c.l "ts" * NPRIO + a = i := by
  rcases h with ⟨rfl, hp⟩ | ⟨rfl, _, hp⟩
  · exact ⟨hc.tsActive (by omega), _, hc.pRange (by omega), rfl⟩
  · refine ⟨hc.tsActive (by omega), _, ?_, rfl⟩
    by_cases h6 : c.pc ≤ 69
    · exact (hc.gapW (by omega)).2.2
    · exact hc.qLt (by omega)

/-- No other CPU has the tail of this CPU's lists stale. -/
theorem Inv.no_tailStale (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hk : inCrit (s.cpu k))
    (tk : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts") {a : Nat} (ha : a < NPRIO)
    (hn : ¬ tailStale (s.cpu k) ((s.cpu k).l "ts" * NPRIO + a)) :
    ∀ c, ¬ tailStale (s.cpu c) ((s.cpu k).l "ts" * NPRIO + a) := by
  intro c hc
  obtain ⟨tc, b, hb, e⟩ := tailStale_idx (hC c) hc
  have := h.idx_own hL hC c k (inCrit_of_tailStale hc) hk tc tk hb ha e
  subst this; exact hn hc

theorem prevStale_mem {g : Store} {W : Nat → List Nat} {c : Cpu} {b : Nat} (hc : CpuOK g W c)
    (hch : Chain (Nxt g) (g "head" (iQ c)) (W (iQ c))) (h : prevStale c b) :
    (g "lts" (c.l "l") = c.l "ts" ∧ c.l "ts" ≠ 0) ∧ c.l "q" < NPRIO ∧ b ∈ W (iQ c) := by
  obtain ⟨hb0, rfl, hp⟩ := h
  refine ⟨hc.tsActive (by omega), ?_, ?_⟩
  · by_cases h6 : c.pc ≤ 69
    · exact (hc.gapW (by omega)).2.2
    · exact hc.qLt (by omega)
  · by_cases h6 : c.pc ≤ 69
    · have hg := (hc.gapW (by omega)).1
      rw [hg] at hch; exact hch.head_mem hb0
    · obtain ⟨l1, l2, e, _, hn⟩ := hc.gap (by omega)
      rw [e]
      cases l2 with
      | nil => simp at hn; exact absurd hn hb0
      | cons x l2 => simp at hn; subst hn; simp

/-- No other CPU has the back link of a thread on this CPU's lists
stale. -/
theorem Inv.no_prevStale (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hk : inCrit (s.cpu k))
    (tk : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts") {a b : Nat} (ha : a < NPRIO)
    (hb : b ∈ W ((s.cpu k).l "ts" * NPRIO + a)) (hn : ¬ prevStale (s.cpu k) b) :
    ∀ c, ¬ prevStale (s.cpu c) b := by
  intro c hc
  obtain ⟨tc, hq, hm⟩ := prevStale_mem (hC c) (hL.chain _) hc
  have e := hL.disj _ _ _ hm hb
  have := h.idx_own hL hC c k (inCrit_of_prevStale hc) hk tc tk hq ha e
  subst this; exact hn hc

/-! ## The total of a turnstile -/

theorem total_eq (W : Nat → List Nat) (ts : Nat) :
    total W ts = (W (ts * NPRIO + 0)).length + (W (ts * NPRIO + 1)).length +
      (W (ts * NPRIO + 2)).length + (W (ts * NPRIO + 3)).length := by
  simp [total, NPRIO, List.range_succ, Nat.add_assoc]

theorem total_zero {W : Nat → List Nat} {ts : Nat} (h : total W ts = 0) :
    ∀ j, j < NPRIO → W (ts * NPRIO + j) = [] := by
  intro j hj
  rw [total_eq] at h
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simp only [NPRIO] at hj; omega
  rcases this with rfl | rfl | rfl | rfl <;> exact List.length_eq_zero_iff.1 (by omega)

theorem total_pos {W : Nat → List Nat} {ts : Nat} (h : 0 < total W ts) :
    ∃ j, j < NPRIO ∧ W (ts * NPRIO + j) ≠ [] := by
  refine Classical.byContradiction fun hn => ?_
  have e : ∀ j, j < NPRIO → W (ts * NPRIO + j) = [] := fun j hj =>
    Classical.byContradiction fun hne => hn ⟨j, hj, hne⟩
  rw [total_eq, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)] at h
  simp at h

/-- The tail word of a list no CPU is appending to or unlinking the
last of: 0 and the list empty, or its last thread. -/
theorem ListsOK.tail_cases {W : Nat → List Nat} (hL : ListsOK s W) (i : Nat)
    (hn : ∀ c, ¬ tailStale (s.cpu c) i) :
    (s.g "tail" i = 0 ∧ W i = []) ∨
      (s.g "tail" i ≠ 0 ∧ (W i).getLast? = some (s.g "tail" i)) := by
  have ht := hL.tail i hn
  cases hW : (W i).getLast? with
  | none =>
    left; rw [hW] at ht
    exact ⟨ht, List.getLast?_eq_none_iff.1 hW⟩
  | some a =>
    right; rw [hW] at ht
    have ha : s.g "tail" i = a := ht
    rw [ha]; exact ⟨(hL.chain i).mem_ne_zero (mem_of_getLast? hW), rfl⟩

/-! ## The scans go on: a level above holds a sleeper -/

/-- A scan that found level `q` empty with the levels below is not at
the last level: the turnstile holds a sleeper. -/
theorem Inv.scan_on (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hk : inCrit (s.cpu k))
    (hw : ¬ emptyWin (s.cpu k) ((s.cpu k).l "l"))
    (tk : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts" ∧ (s.cpu k).l "ts" ≠ 0)
    (hb : emptyBelow s.g ((s.cpu k).l "ts") ((s.cpu k).l "q"))
    (hh : s.g "head" ((s.cpu k).l "ts" * NPRIO + (s.cpu k).l "q") = 0) :
    (s.cpu k).l "q" + 1 < NPRIO ∧ emptyBelow s.g ((s.cpu k).l "ts") ((s.cpu k).l "q" + 1) := by
  have hpos := hL.actNE _ (by rw [tk.1]; exact tk.2) (fun c hc => by
    have := h.win_unique hC (inCrit_of_emptyWin hc) hk hc.1 rfl
    subst this; exact hw hc)
  rw [tk.1] at hpos
  obtain ⟨j, hj, hne⟩ := total_pos hpos
  have hjh : s.g "head" ((s.cpu k).l "ts" * NPRIO + j) ≠ 0 := fun e => hne (by
    have := hL.chain ((s.cpu k).l "ts" * NPRIO + j); rw [e] at this; exact this.zero)
  have hb' : emptyBelow s.g ((s.cpu k).l "ts") ((s.cpu k).l "q" + 1) := by
    intro j' hj'
    rcases Nat.lt_or_ge j' ((s.cpu k).l "q") with a | a
    · exact hb j' a
    · have : j' = (s.cpu k).l "q" := by omega
      rw [this]; exact hh
  refine ⟨?_, hb'⟩
  rcases Nat.lt_or_ge j ((s.cpu k).l "q" + 1) with a | a
  · exact absurd (hb' j a) hjh
  · omega

set_option maxHeartbeats 1000000 in
theorem step_57 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 57) :
    Inv (step prog s k v) := by
  obtain ⟨ht, hh, hq⟩ := (hC k).tNone (Or.inl hp)
  obtain ⟨hlt, hb'⟩ := h.scan_on hL hC k (by unfold inCrit; omega)
    (by simp [emptyWin, moving, hp]) ((hC k).tsActive (by omega)) ((hC k).below (by omega)) hh
  simp only [emptyBelow, NPRIO] at hlt hb'
  step_simp hp prog_eq
  t_localw hp []

set_option maxHeartbeats 1000000 in
theorem step_83 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 83) :
    Inv (step prog s k v) := by
  obtain ⟨ht, hh, hq⟩ := (hC k).tNone (Or.inr hp)
  obtain ⟨hlt, hb'⟩ := h.scan_on hL hC k (by unfold inCrit; omega)
    (by simp [emptyWin, moving, hp]) ((hC k).tsActive (by omega)) ((hC k).below (by omega)) hh
  simp only [emptyBelow, NPRIO] at hlt hb'
  step_simp hp prog_eq
  t_localw hp []

set_option maxHeartbeats 1000000 in
/-- The second scan found the swap's partner: a sleeper of the lock. -/
theorem step_82_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 82)
    (hc : ¬ (s.cpu k).l "t" = 0) : Inv (step prog s k v) := by
  obtain ⟨hh, hq⟩ := (hC k).tHead (by omega)
  have hex : ∃ j, j < 4 ∧ (s.cpu k).l "t" ∈ W ((s.cpu k).l "ts" * 4 + j) := by
    have hch := hL.chain (iQ (s.cpu k)); rw [hh] at hch
    exact ⟨_, hq, hch.head_mem hc⟩
  t_branchw hp hc [hc]

/-! ## The wake's head has no thread before it -/

set_option maxHeartbeats 1000000 in
theorem step_61 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 61) :
    Inv (step prog s k v) := by
  obtain ⟨ht0, hq, hh⟩ := (hC k).found (by omega)
  have hch := hL.chain (iQ (s.cpu k)); rw [hh] at hch
  obtain ⟨h', L', eW, _, _⟩ := hch.uncons ht0
  have hpv : s.g "tprev" ((s.cpu k).l "t") = 0 :=
    hL.mirror (iQ (s.cpu k)) [] _ L' eW
      (h.no_prevStale hL hC k (by unfold inCrit; omega) ((hC k).tsActive (by omega)).1 hq
        (by have := hch.head_mem ht0; exact this) (by simp [prevStale, hp]))
  step_simp hp prog_eq
  t_localw hp []

/-! ## The swap's partner names another turnstile -/

set_option maxHeartbeats 1000000 in
theorem step_86 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 86) :
    Inv (step prog s k v) := by
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨ht0, j, hj, hmem⟩ := (hC k).partner (by omega)
  obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
  have hcar := (hC k).carries (by omega)
  have hne : ¬ s.g "ts" ((s.cpu k).l "t") = (s.cpu k).l "ts" := by
    intro e
    obtain ⟨τ, _, hu⟩ := hL.carry ((s.cpu k).l "l") (by rw [hts]; exact hts0) (fun c hc => by
      have := h.win_unique hC (inCrit_of_swapWin hc) hk hc.1 rfl
      subst this; simp [swapWin, hp] at hc)
    have e1 := hu ((s.cpu k).l "t") ⟨Or.inl ⟨j, hj, by rw [hts]; exact hmem⟩, by rw [hts]; exact e⟩
    have e2 := hu (poppedT (s.cpu k))
      ⟨Or.inr ⟨k, rfl, Or.inr (Or.inl ⟨Or.inr ⟨by omega, by omega⟩, rfl⟩)⟩, by rw [hts]; exact hcar⟩
    exact hL.popNot k (by unfold popping; omega) _ (by rw [e2, ← e1]; exact hmem)
  step_simp hp prog_eq
  t_localw hp []

/-! ## The block and the move test the tail -/

set_option maxHeartbeats 1000000 in
theorem step_29_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 29)
    (hc : (s.cpu k).l "tl" = 0) : Inv (step prog s k v) := by
  have htl : s.g "tail" ((s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p") = (s.cpu k).l "tl" :=
    (hC k).tlLoaded (by omega)
  have hW : W ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") = [] := by
    rcases hL.tail_cases _ (h.no_tailStale hL hC k (by unfold inCrit; omega)
      ((hC k).tsActive (by omega)).1 ((hC k).pRange (by omega))
      (by simp [tailStale, iP, iQ, hp])) with a | a
    · exact a.2
    · exact absurd (htl.trans hc) a.1
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
theorem step_29_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 29)
    (hc : ¬ (s.cpu k).l "tl" = 0) : Inv (step prog s k v) := by
  have htl : s.g "tail" ((s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p") = (s.cpu k).l "tl" :=
    (hC k).tlLoaded (by omega)
  have hW : (W ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p")).getLast? = some ((s.cpu k).l "tl") := by
    rcases hL.tail_cases _ (h.no_tailStale hL hC k (by unfold inCrit; omega)
      ((hC k).tsActive (by omega)).1 ((hC k).pRange (by omega))
      (by simp [tailStale, iP, iQ, hp])) with a | a
    · exact absurd (htl.symm.trans a.1) hc
    · have := a.2; rw [htl] at this; exact this
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
theorem step_116_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 116)
    (hc : (s.cpu k).l "tl" = 0) : Inv (step prog s k v) := by
  have htl : s.g "tail" ((s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p") = (s.cpu k).l "tl" :=
    (hC k).tlLoaded2 (by omega)
  have hW : W ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") = [] := by
    rcases hL.tail_cases _ (h.no_tailStale hL hC k (by unfold inCrit; omega)
      ((hC k).tsActive (by omega)).1 ((hC k).pRange (by omega))
      (by simp [tailStale, iP, iQ, hp])) with a | a
    · exact a.2
    · exact absurd (htl.trans hc) a.1
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
theorem step_116_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 116)
    (hc : ¬ (s.cpu k).l "tl" = 0) : Inv (step prog s k v) := by
  have htl : s.g "tail" ((s.cpu k).l "ts" * NPRIO + (s.cpu k).l "p") = (s.cpu k).l "tl" :=
    (hC k).tlLoaded2 (by omega)
  have hW : (W ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p")).getLast? = some ((s.cpu k).l "tl") := by
    rcases hL.tail_cases _ (h.no_tailStale hL hC k (by unfold inCrit; omega)
      ((hC k).tsActive (by omega)).1 ((hC k).pRange (by omega))
      (by simp [tailStale, iP, iQ, hp])) with a | a
    · exact absurd (htl.symm.trans a.1) hc
    · have := a.2; rw [htl] at this; exact this
  t_branchw hp hc [hc]

/-! ## The wake counts the sleepers left -/

/-- After the wake's decrement the count is the lists' total. -/
theorem Inv.cnt_total (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hk : inCrit (s.cpu k))
    (tk : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts" ∧ (s.cpu k).l "ts" ≠ 0)
    (h1 : ¬ cntLow (s.cpu k) ((s.cpu k).l "l")) (h2 : ¬ cntHigh (s.cpu k) ((s.cpu k).l "l")) :
    s.g "cnt" ((s.cpu k).l "ts") = total W ((s.cpu k).l "ts") := by
  have := hL.cntOK ((s.cpu k).l "l") (by rw [tk.1]; exact tk.2)
    (fun c hc => by
      have := h.win_unique hC (inCrit_of_cntLow hc) hk hc.1 rfl
      subst this; exact h1 hc)
    (fun c hc => by
      have := h.win_unique hC (inCrit_of_cntHigh hc) hk hc.1 rfl
      subst this; exact h2 hc)
  rw [tk.1] at this; exact this

/-- The woken thread was the last: it is the lock's one carrier, so it
still names the lock's turnstile (`lastKeeps` at 74). No other CPU is
in the lock's section, and the levels are empty, so the carrier `carry`
gives is in this CPU's hand: the thread it unlinked. -/
theorem Inv.lastCarrier (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (hp : (s.cpu k).pc = 73)
    (hnil : ∀ j, j < NPRIO → W ((s.cpu k).l "ts" * NPRIO + j) = []) :
    s.g "ts" ((s.cpu k).l "t") = (s.cpu k).l "ts" := by
  have hkin : inCrit (s.cpu k) := by unfold inCrit; omega
  obtain ⟨hts, hT0⟩ := (hC k).tsActive (by omega)
  have hsw : ∀ c, ¬ swapWin (s.cpu c) ((s.cpu k).l "l") := fun c ⟨hl, h87⟩ => by
    have := h.sameLock hC c k (by unfold inCrit; omega) hkin hl
    subst this; omega
  obtain ⟨τ, ⟨hτm, hτts⟩, -⟩ := hL.carry _ (by rw [hts]; exact hT0) hsw
  rcases hτm with ⟨p, hp', hm⟩ | ⟨c, hl, hwin⟩
  · rw [hts, hnil p hp'] at hm; simp at hm
  · have hin : inCrit (s.cpu c) := by unfold inCrit; unfold moving at hwin; omega
    have := h.sameLock hC c k hin hkin hl
    subst this
    have hpt : poppedT (s.cpu c) = (s.cpu c).l "t" := by simp [poppedT, hp]
    have hτ : τ = (s.cpu c).l "t" := by
      rcases hwin with ⟨hw, _⟩ | ⟨_, hw⟩ | ⟨hw, _⟩
      · omega
      · rw [← hw, hpt]
      · unfold moving at hw; omega
    rw [← hτ, hτts, hts]

set_option maxHeartbeats 1000000 in
/-- The woken thread was the last: every level is empty. -/
theorem step_73_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 73)
    (hc : (s.cpu k).l "c" = 1) : Inv (step prog s k v) := by
  have h72 := (hC k).c72 hp
  have hct := h.cnt_total hL hC k (by unfold inCrit; omega) ((hC k).tsActive (by omega))
    (by simp [cntLow, hp]) (by simp [cntHigh, moving, hp])
  have hcnt : s.g "cnt" ((s.cpu k).l "ts") = 0 := by omega
  have hnil := total_zero (hct.symm.trans hcnt)
  have hkeep := h.lastCarrier hL hC k hp hnil
  simp only [NPRIO] at hnil
  t_branchw hp hc [hc]

set_option maxHeartbeats 1000000 in
/-- Sleepers are left: the turnstile stays the lock's. -/
theorem step_73_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 73)
    (hc : ¬ (s.cpu k).l "c" = 1) : Inv (step prog s k v) := by
  have h72 := (hC k).c72 hp
  have hts := ((hC k).tsActive (by omega)).1
  have hct := h.cnt_total hL hC k (by unfold inCrit; omega) ((hC k).tsActive (by omega))
    (by simp [cntLow, hp]) (by simp [cntHigh, moving, hp])
  have hcnt : 1 ≤ s.g "cnt" ((s.cpu k).l "ts") := by omega
  have hpos : 0 < total W (s.g "lts" ((s.cpu k).l "l")) := by rw [hts]; omega
  t_branchw hp hc [hc, hpos]

/-! ## A blocker that finds a turnstile keeps its own -/

/-- A thread that is awake, in no CPU's hand for `l`, does not name
`l`'s turnstile: the one that does is a sleeper or in transit. -/
theorem Inv.awake_not_carrier (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (l : Nat) (h3 : 3 ≤ (s.cpu k).pc)
    (hl0 : s.g "lts" l ≠ 0) (hsw : ∀ c, ¬ swapWin (s.cpu c) l)
    (hns : ¬ sleeping (s.cpu k)) (hna : ¬ appended (s.cpu k))
    (hnt : ∀ c, ¬ transit (s.cpu c) l (k.val + 1)) :
    s.g "ts" (k.val + 1) ≠ s.g "lts" l := by
  intro e
  obtain ⟨τ, hτ, _⟩ := hL.carry l hl0 hsw
  have hne : k.val + 1 ≠ τ := by
    intro e'; subst e'
    rcases hτ.1 with hm | ⟨c, hc⟩
    · obtain ⟨c, hc1, _, hc3, _⟩ := hL.mem l _ hl0 hm
      have : c = k := Fin.ext (by omega)
      subst this; exact hc3.elim hna hns
    · exact hnt c hc
  have hlive : live s τ := Classical.byContradiction fun hn =>
    hl0 (by rw [← hτ.2, (hL.ownDead τ hn).1])
  refine hL.ownInj (k.val + 1) τ ⟨k, rfl, h3⟩ hlive hne ?_ (e.trans hτ.2.symm)
  rintro c ⟨hc87, hwt⟩
  have hpop : popping (s.cpu c) := by unfold popping; omega
  have hpT : poppedT (s.cpu c) = (s.cpu c).l "w" := by simp [poppedT, hc87]
  obtain ⟨_, j, hj, hmem⟩ := (hC c).partner (by omega)
  obtain ⟨hts, hts0⟩ := (hC c).tsActive (by omega)
  rcases hwt with ⟨hw, _⟩ | ⟨_, ht⟩
  · obtain ⟨c', e1, hs⟩ := hL.popSpin c hpop
    rw [hpT, hw] at e1
    have : c' = k := Fin.ext (by omega)
    subst this; exact hns hs
  · obtain ⟨c', hc1, _, hc3, _⟩ := hL.mem ((s.cpu c).l "l") ((s.cpu c).l "t")
      (by rw [hts]; exact hts0) ⟨j, hj, by rw [hts]; exact hmem⟩
    rw [ht] at hc1
    have : c' = k := Fin.ext (by omega)
    subst this; exact hc3.elim hna hns

set_option maxHeartbeats 1000000 in
theorem step_21_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 21)
    (hc : ¬ (s.cpu k).l "ts" = 0) : Inv (step prog s k v) := by
  have hk : inCrit (s.cpu k) := by unfold inCrit; omega
  have hts := (hC k).tsLoaded (Or.inl hp)
  have hself : (s.cpu k).l "self" = k.val + 1 := by
    rw [(hC k).self (by omega), h.ids k]
  have hne : ¬ s.g "ts" ((s.cpu k).l "self") = s.g "lts" ((s.cpu k).l "l") := by
    rw [hself]
    exact h.awake_not_carrier hL hC k _ (by omega) (by rw [hts]; exact hc)
      (fun c hc' => by
        have := h.win_unique hC (inCrit_of_swapWin hc') hk hc'.1 rfl
        subst this; simp [swapWin, hp] at hc')
      (by simp [sleeping, hp]) (by simp [appended, hp])
      (fun c hc' => by
        have := h.win_unique hC (inCrit_of_transit hc') hk hc'.1 rfl
        subst this; simp [transit, moving, hp] at hc')
  t_branchw hp hc [hc, hne]

end Concurrency.Turnstile2
