-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_cover
import model.Frame
import model.Cut

/-!
# concurrency/lend_walk2_count.lean

The lending is counted, in the walk's program under the release that
wakes one (CONFIRMED by the owner, 2026-11-12, PLAN.md):
lend_walk_count.lean carried to
lend_walk2.lean. lend.lean's equation over the locks' turnstiles,

  lent(t, p) = back(t, p) + the turnstiles that lend t level p
                          + the CPUs between a count and its words

(`Cnt.cnt`; `lockSum`, `J`), with the count sites this program adds:
lend_return in the block path and in the release, and the release's
lend_inherit for the popped thread. A third invariant beside `Inv`
and `Cov`, proved with them (`cnt_reach`).

  `walk_counts`    the equation, of every reachable state
  `lends_counted`  a turnstile that lends is counted, at every
                   instant
  `epri_covers`    so the effective priority computed from the
                   counts (lend.lean's `best`) is at least the
                   level of every turnstile that lends to the thread
  `hop_covers`     with lend_walk2_cover.lean's `hop_lends`: when a
                   hop is done with lend_inherit, the effective
                   priority of the thread it read (the owner, or
                   the inheritor of a free lock) is at least as
                   good as the level the walk carries
  `counted_attained`
                   nothing is counted that nobody lends

and `lends_counted`, `hop_covers` under x86-TSO.

Owed: that the scan inlined in the block path returns `best`
(lend_scan.lean's theorem, of this program), and the cover with no
chain lock held.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Base
open Model

variable {n : Nat} {s : Sys n}

/-- Turnstile `b` lends level `p` to thread `t`. -/
def lk (g : Store) (t p b : Nat) : Nat :=
  if t = g "inh" b ∧ p = g "tepri" b then 1 else 0

/-- How many of the turnstiles 1..N lend level `p` to thread `t`. -/
def lockSum (g : Store) (t p : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => lockSum g t p b + lk g t p (b + 1)

theorem lockSum_step (g g' : Store) (t p x : Nat)
    (hfr : ∀ b, b ≠ x → lk g' t p b = lk g t p b) :
    ∀ N, (1 ≤ x ∧ x ≤ N → lockSum g' t p N + lk g t p x = lockSum g t p N + lk g' t p x) ∧
         (¬(1 ≤ x ∧ x ≤ N) → lockSum g' t p N = lockSum g t p N)
  | 0 => ⟨fun h => by omega, fun _ => rfl⟩
  | N + 1 => by
    obtain ⟨ih1, ih2⟩ := lockSum_step g g' t p x hfr N
    simp only [lockSum]
    by_cases e : x = N + 1
    · subst e
      have := ih2 (by omega)
      exact ⟨fun _ => by omega, fun h => by omega⟩
    · have := hfr (N + 1) (fun e' => e e'.symm)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := ih1 (by omega); omega
      · have := ih2 (by omega); omega

theorem lk_le_lockSum (g : Store) (t p x : Nat) :
    ∀ N, 1 ≤ x → x ≤ N → lk g t p x ≤ lockSum g t p N
  | 0 => by omega
  | N + 1 => by
    intro h1 h2
    simp only [lockSum]
    by_cases e : x = N + 1
    · subst e; omega
    · have := lk_le_lockSum g t p x N h1 (by omega); omega

/-- What a CPU holds of a count that its turnstile's words do not
show: a `lent` added before the words are set, a `back` not yet
added after they are changed. -/
def J (t p : Nat) (c : Cpu) : Nat :=
  if ((c.pc = 92 ∨ c.pc = 93 ∨ c.pc = 98 ∨ c.pc = 121 ∨ c.pc = 122 ∨ c.pc = 241 ∨ c.pc = 242 ∨
        c.pc = 247) ∧ t = c.l "t" ∧ p = c.l "p") ∨
      ((c.pc = 42 ∨ c.pc = 99 ∨ c.pc = 200 ∨ c.pc = 248) ∧ t = c.l "t" ∧ p = c.l "e") ∨
      (c.pc = 110 ∧ t = c.l "i" ∧ p = c.l "e") then 1 else 0

/-- The levels a CPU has in hand are levels. -/
structure CntOK (c : Cpu) : Prop where
  pB : (c.pc ≤ 2 ∨ (233 ≤ c.pc ∧ c.pc ≤ 252)) → c.l "p" < 4
  bB : (45 ≤ c.pc ∧ c.pc ≤ 55) → c.l "b" < 4
  qB : (47 ≤ c.pc ∧ c.pc ≤ 50) → c.l "q" < c.l "b"
  rB : (c.pc = 51 ∨ (56 ≤ c.pc ∧ c.pc ≤ 167)) → c.l "r" < 4
  eB : (c.pc = 42 ∨ c.pc = 99 ∨ c.pc = 110 ∨ c.pc = 200 ∨ c.pc = 248) → c.l "e" < 4

structure Cnt {n : Nat} (s : Sys n) : Prop where
  cpu : ∀ c, CntOK (s.cpu c)
  tepB : ∀ u, s.g "tepri" u < 4
  baseB : ∀ t, s.g "base" t < 4
  inhR : ∀ b, s.g "inh" b ≠ 0 → 1 ≤ b ∧ b ≤ NLOCKS
  /-- A thread's count at a level is the turnstiles that lend it that
  level, and the CPUs between a count and its words. -/
  cnt : ∀ t p, t ≠ 0 → p < 4 →
    s.g "lent" (t * 4 + p) =
      s.g "back" (t * 4 + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p)

theorem cpu_upd {P : Cpu → Prop} (h : ∀ c : Fin n, P (s.cpu c)) (k : Fin n) (c' : Cpu)
    (hc : P c') : ∀ c, P (upd s.cpu k c' c) := by
  intro c
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hc
  · rw [upd_ne _ _ _ _ e]; exact h c

/-- A step that writes no count and no lending word. -/
theorem Cnt.keep (h : Cnt s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hl : g' "lent" = s.g "lent") (hb : g' "back" = s.g "back")
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hbs : ∀ t, g' "base" t < 4)
    (hc : CntOK c') (hJ : ∀ t p, J t p c' = J t p (s.cpu k)) :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨cpu_upd h.cpu k c' hc, fun u => ?_, hbs, fun b hb' => ?_, fun t p ht' hp' => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have h1 := h.cnt t p ht' hp'
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p 0 (fun b _ => by unfold lk; rw [hi, ht]) NLOCKS).2
      (by omega)
    rw [hl, hb, h3, hJ] at *
    omega

/-- A step that adds to a count: `lent` or `back`. -/
theorem Cnt.count (h : Cnt s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hbs : g' "base" = s.g "base")
    (hc : CntOK c')
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      g' "lent" (t * 4 + p) + s.g "back" (t * 4 + p) + J t p (s.cpu k) =
      s.g "lent" (t * 4 + p) + g' "back" (t * 4 + p) + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨cpu_upd h.cpu k c' hc, fun u => ?_, fun t => ?_, fun b hb' => ?_, fun t p ht' hp' => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · show g' "base" t < 4
    rw [hbs]; exact h.baseB t
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have h1 := h.cnt t p ht' hp'
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p 0 (fun b _ => by unfold lk; rw [hi, ht]) NLOCKS).2
      (by omega)
    have h4 := hcnt t p ht' hp'
    rw [h3]
    omega

/-- A step that writes a lending word of turnstile `x`. -/
theorem Cnt.words (h : Cnt s) (k : Fin n) (c' : Cpu) (g' : Store) (x : Nat)
    (hl : g' "lent" = s.g "lent") (hb : g' "back" = s.g "back")
    (hbs : g' "base" = s.g "base")
    (hfr : ∀ b, b ≠ x → g' "inh" b = s.g "inh" b ∧ g' "tepri" b = s.g "tepri" b)
    (hx : 1 ≤ x ∧ x ≤ NLOCKS)
    (hc : CntOK c')
    (htep : g' "tepri" x < 4)
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      lk s.g t p x + J t p (s.cpu k) = lk g' t p x + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨cpu_upd h.cpu k c' hc, fun u => ?_, fun t => ?_, fun b hb' => ?_, fun t p ht' hp' => ?_⟩
  · show g' "tepri" u < 4
    by_cases e : u = x
    · rw [e]; exact htep
    · rw [(hfr u e).2]; exact h.tepB u
  · show g' "base" t < 4
    rw [hbs]; exact h.baseB t
  · replace hb' : g' "inh" b ≠ 0 := hb'
    by_cases e : b = x
    · rw [e]; exact hx
    · rw [(hfr b e).1] at hb'; exact h.inhR b hb'
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have h1 := h.cnt t p ht' hp'
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p x (fun b e => by
      unfold lk; rw [(hfr b e).1, (hfr b e).2]) NLOCKS).1 hx
    have h4 := hcnt t p ht' hp'
    rw [hl, hb]
    omega

set_option hygiene false in
macro "ct_close " hp:ident : tactic => `(tactic| (
  constructor
  all_goals (first
      | (simp [upd_apply, $hp:ident]; done)
      | (simp [upd_apply, $hp:ident] <;> omega)
      | (have hf := hk.pB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.bB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.qB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.rB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.eB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | skip)))

set_option hygiene false in
macro "ct_fin " hp:ident : tactic => `(tactic| (
  refine h.keep k _ _ (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | exact h.baseB | (intro y; simpa [Store.set_def] using h.baseB y)) ?_
    (fun t p => by simp [J, $hp:ident, upd_apply])
  ct_close $hp))

set_option hygiene false in
macro "ct_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog0_eq
  ct_fin $hp))

set_option hygiene false in
macro "cn_b " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog0_eq
  split <;> rename_i hc))


/-! ## The instructions that keep the count for a reason in the text

`Cnt.keep` asks of a step that it write none of five arrays, that
its CPU's clauses hold after it and that what the CPU holds of each
count (`J`) is what it held. For most instructions all three follow
from the text: the instruction stores to none of the arrays; each
pc it can go to is in the classes of `J` its own pc is in, and in
no range of `CntOK` its own is outside; and it assigns no local a
class or range it stays in reads. `cnOK` is that, a Bool of the
instruction and its pc, `cn_of_ok` the one argument, and `cnt_tbl`
the check run over the listing by the kernel (model/Frame.lean;
HACKING.md, "A step theorem by table"). The pcs that fail it
(`cnX`) are the cases the windows below still argue. -/

/-- The classes of the pc that `J` reads. -/
abbrev jA (p : Nat) : Prop :=
  p = 92 ∨ p = 93 ∨ p = 98 ∨ p = 121 ∨ p = 122 ∨ p = 241 ∨ p = 242 ∨ p = 247
abbrev jB (p : Nat) : Prop := p = 42 ∨ p = 99 ∨ p = 200 ∨ p = 248
abbrev jC (p : Nat) : Prop := p = 110

/-- The ranges of `CntOK`'s clauses. -/
abbrev rP (p : Nat) : Prop := p ≤ 2 ∨ (233 ≤ p ∧ p ≤ 252)
abbrev rB (p : Nat) : Prop := 45 ≤ p ∧ p ≤ 55
abbrev rQ (p : Nat) : Prop := 47 ≤ p ∧ p ≤ 50
abbrev rR (p : Nat) : Prop := p = 51 ∨ (56 ≤ p ∧ p ≤ 167)
abbrev rE (p : Nat) : Prop := p = 42 ∨ p = 99 ∨ p = 110 ∨ p = 200 ∨ p = 248

/-- The instruction at `p` keeps the count, by its text. -/
def cnOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "lent" && ins.keepsW "back" && ins.keepsW "inh" &&
  ins.keepsW "tepri" && ins.keepsW "base" &&
  (ins.nextPcs p).all fun q =>
    decide ((jA q ↔ jA p) ∧ (jA p → ins.def? ≠ some "t" ∧ ins.def? ≠ some "p")) &&
    decide ((jB q ↔ jB p) ∧ (jB p → ins.def? ≠ some "t" ∧ ins.def? ≠ some "e")) &&
    decide ((jC q ↔ jC p) ∧ (jC p → ins.def? ≠ some "i" ∧ ins.def? ≠ some "e")) &&
    decide (rP q → rP p ∧ ins.def? ≠ some "p") &&
    decide (rB q → rB p ∧ ins.def? ≠ some "b") &&
    decide (rQ q → rQ p ∧ ins.def? ≠ some "q" ∧ ins.def? ≠ some "b") &&
    decide (rR q → rR p ∧ ins.def? ≠ some "r") &&
    decide (rE q → rE p ∧ ins.def? ≠ some "e")

/-- An instruction that passes keeps its CPU's clauses and what it
holds of every count. -/
theorem cn_of_ok {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (hc : CntOK c)
    (h : cnOK c.pc ins = true) :
    CntOK (execInstr g c v ins).2 ∧ ∀ t p, J t p (execInstr g c v ins).2 = J t p c := by
  simp only [cnOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h.2 _ (Wait.exec_pc_mem g c v ins)
  have hl : ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
    fun y hy => Wait.exec_keeps g c v hy
  refine ⟨⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩, fun t p => ?_⟩
  · obtain ⟨hp, n⟩ := h1 hq
    rw [hl _ n]; exact hc.pB hp
  · obtain ⟨hp, n⟩ := h2 hq
    rw [hl _ n]; exact hc.bB hp
  · obtain ⟨hp, n1, n2⟩ := h3 hq
    rw [hl _ n1, hl _ n2]; exact hc.qB hp
  · obtain ⟨hp, n⟩ := h4 hq
    rw [hl _ n]; exact hc.rB hp
  · obtain ⟨hp, n⟩ := h5 hq
    rw [hl _ n]; exact hc.eB hp
  · have eA : (jA (execInstr g c v ins).2.pc ∧ t = (execInstr g c v ins).2.l "t" ∧
        p = (execInstr g c v ins).2.l "p") ↔ (jA c.pc ∧ t = c.l "t" ∧ p = c.l "p") := by
      constructor
      · rintro ⟨a, b, d⟩
        obtain ⟨n1, n2⟩ := hA.2 (hA.1.1 a)
        exact ⟨hA.1.1 a, (hl _ n1) ▸ b, (hl _ n2) ▸ d⟩
      · rintro ⟨a, b, d⟩
        obtain ⟨n1, n2⟩ := hA.2 a
        exact ⟨hA.1.2 a, (hl _ n1).symm ▸ b, (hl _ n2).symm ▸ d⟩
    have eB : (jB (execInstr g c v ins).2.pc ∧ t = (execInstr g c v ins).2.l "t" ∧
        p = (execInstr g c v ins).2.l "e") ↔ (jB c.pc ∧ t = c.l "t" ∧ p = c.l "e") := by
      constructor
      · rintro ⟨a, b, d⟩
        obtain ⟨n1, n2⟩ := hB.2 (hB.1.1 a)
        exact ⟨hB.1.1 a, (hl _ n1) ▸ b, (hl _ n2) ▸ d⟩
      · rintro ⟨a, b, d⟩
        obtain ⟨n1, n2⟩ := hB.2 a
        exact ⟨hB.1.2 a, (hl _ n1).symm ▸ b, (hl _ n2).symm ▸ d⟩
    have eC : (jC (execInstr g c v ins).2.pc ∧ t = (execInstr g c v ins).2.l "i" ∧
        p = (execInstr g c v ins).2.l "e") ↔ (jC c.pc ∧ t = c.l "i" ∧ p = c.l "e") := by
      constructor
      · rintro ⟨a, b, d⟩
        obtain ⟨n1, n2⟩ := hC.2 (hC.1.1 a)
        exact ⟨hC.1.1 a, (hl _ n1) ▸ b, (hl _ n2) ▸ d⟩
      · rintro ⟨a, b, d⟩
        obtain ⟨n1, n2⟩ := hC.2 a
        exact ⟨hC.1.2 a, (hl _ n1).symm ▸ b, (hl _ n2).symm ▸ d⟩
    unfold J
    simp only [eA, eB, eC]

/-- The pcs that fail the check, by evaluation: the stores of the
counts and of the lending words, the assignments of a level a
clause then bounds, and the instructions that enter or leave a
class of `J`. Thirty-one of 259. -/
def cnX : List Nat :=
  [1, 2, 41, 42, 44, 46, 50, 55, 91, 92, 93, 97, 98, 99, 109, 110, 120, 121, 122, 126, 127,
   128, 199, 200, 232, 240, 241, 242, 246, 247, 248]

set_option maxRecDepth 100000 in
/-- Every other instruction passes: the program's text, read by the
kernel. -/
theorem cnt_tbl : allPcs prog0 259 (fun p => cnX.contains p) cnOK = true := by
  rw [prog0_eq]; decide +kernel

/-- **The count's frame.** A step at a pc outside `cnX` keeps the
invariant. -/
theorem Cnt.table (h : Cnt s) (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 259)
    (hx : cnX.contains (s.cpu k).pc = false) : Cnt (step prog0 s k v) := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get cnt_tbl hlt hx
  obtain ⟨hc, hJ⟩ := cn_of_ok (g := s.g) (v := v) (h.cpu k) hk
  simp only [cnOK, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨hpl, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, -⟩ := hk
  rw [step_plain hi hpl]
  exact h.keep k _ _ (exec_keepsW w1 _ _ _) (exec_keepsW w2 _ _ _) (exec_keepsW w3 _ _ _)
    (exec_keepsW w4 _ _ _) (fun y => by rw [exec_keepsW w5]; exact h.baseB y) hc hJ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_0_59 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 59) : Cnt (step prog0 s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 0 .. 59 with hp
  · omega
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 0
  · ct_k hp   -- 1
    · intro _; simp only [upd_same]; by_cases e : v < 4 <;> simp [e]
  · have hk := h.cpu k   -- 2
    step_simp hp prog0_eq
    refine h.keep k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y => ?_) ?_ (fun t p => by simp [J, hp, upd_apply])
    · have a := hk.pB (by omega)
      have b := h.baseB y
      simp only [Store.set_def]; split <;> omega
    · ct_close hp
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 3
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 4
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 5
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 6
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 7
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 8
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 9
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 10
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 11
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 12
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 13
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 14
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 15
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 16
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 17
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 18
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 19
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 20
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 21
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 22
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 23
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 24
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 25
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 26
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 27
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 28
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 29
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 30
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 31
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 32
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 33
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 34
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 35
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 36
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 37
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 38
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 39
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 40
  · have hk := h.cpu k   -- 41
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      exact hik.lRange (by omega) (by omega)
    have hi := hcv.iG (by omega)
    have hit := hcv.iMine (by omega)
    have he := hcv.eG (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "l")
        simp only [upd_apply]
        simp
        omega
    · have a := h.tepB ((s.cpu k).l "l"); simpa [Store.set_def, hts] using a
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 42
    have heB := hk.eB (by omega)
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 43
  · ct_k hp   -- 44
    · intro _; simpa [upd_apply] using h.baseB _
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 45
  · cn_b hp   -- 46
    · have hlt : (s.cpu k).l "q" < (s.cpu k).l "b" := of_decide_eq_true hc
      ct_fin hp
    · ct_fin hp
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 47
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 48
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 49
  · ct_k hp   -- 50
    · intro _
      have a := hk.qB (by omega)
      have b := hk.bB (by omega)
      simp only [upd_same]
      omega
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 51
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 52
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 53
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 54
  · ct_k hp   -- 55
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 56
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 57
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 58
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_59_99 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 59 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) : Cnt (step prog0 s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 59 .. 99 with hp
  · omega
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 59
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 60
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 61
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 62
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 63
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 64
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 65
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 66
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 67
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 68
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 69
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 70
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 71
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 72
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 73
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 74
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 75
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 76
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 77
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 78
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 79
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 80
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 81
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 82
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 83
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 84
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 85
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 86
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 87
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 88
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 89
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 90
  · have hk := h.cpu k   -- 91
    have hpB : (s.cpu k).l "p" < 4 := by have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 92
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have z := hcv.none (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a : (s.cpu k).l "p" < 4 := by
        have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
      simp [Store.set_def, hts]; omega
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 93
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have z := hcv.none (by omega)
    have tq := hcv.tepEq (by omega)
    have htO := hcv.tO (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a := h.tepB ((s.cpu k).l "x"); simpa [Store.set_def, hts] using a
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 94
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 95
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 96
  · have hk := h.cpu k   -- 97
    have hpB : (s.cpu k).l "p" < 4 := by have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 98
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have hm := hcv.mine (by omega)
    have he := hcv.eRd (by omega)
    have htO := hcv.tO (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "x")
        simp only [upd_apply]
        simp
        omega
    · have a : (s.cpu k).l "p" < 4 := by
        have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
      simp [Store.set_def, hts]; omega
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_99_140 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 99 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 140) : Cnt (step prog0 s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 99 .. 140 with hp
  · omega
  · have hk := h.cpu k   -- 99
    have heB := hk.eB (by omega)
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 100
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 101
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 102
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 103
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 104
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 105
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 106
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 107
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 108
  · have hk := h.cpu k   -- 109
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have hi := hcv.iRd (by omega)
    have he := hcv.eW hp
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "x")
        simp only [upd_apply]
        simp
        omega
    · have a := h.tepB ((s.cpu k).l "x"); simpa [Store.set_def, hts] using a
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 110
    have heB := hk.eB (by omega)
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "i" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "i" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 111
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 112
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 113
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 114
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 115
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 116
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 117
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 118
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 119
  · have hk := h.cpu k   -- 120
    have hpB : (s.cpu k).l "p" < 4 := by have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 121
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have z := hcv.none (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a : (s.cpu k).l "p" < 4 := by
        have a := hcv.pLe (by omega); have b := hk.rB (by omega); omega
      simp [Store.set_def, hts]; omega
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 122
    have hts := hcv.tsX (by omega)
    have hxr : 1 ≤ (s.cpu k).l "x" ∧ (s.cpu k).l "x" ≤ NLOCKS := by
      have a := hik.xAbove (by omega); have b := hik.lRange (by omega) (by omega); omega
    have z := hcv.none (by omega)
    have tq := hcv.tepEq (by omega)
    have htO := hcv.tO (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a := h.tepB ((s.cpu k).l "x"); simpa [Store.set_def, hts] using a
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 123
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 124
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 125
  · exact (hcv.never (by omega)).elim   -- 126
  · exact (hcv.never (by omega)).elim   -- 127
  · exact (hcv.never (by omega)).elim   -- 128
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 129
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 130
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 131
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 132
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 133
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 134
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 135
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 136
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 137
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 138
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_140_200 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 140 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 200) : Cnt (step prog0 s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 140 .. 200 with hp
  · omega
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 140
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 141
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 142
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 143
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 144
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 145
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 146
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 147
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 148
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 149
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 150
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 151
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 152
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 153
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 154
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 155
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 156
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 157
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 158
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 159
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 160
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 161
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 162
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 163
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 164
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 165
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 166
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 167
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 168
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 169
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 170
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 171
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 172
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 173
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 174
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 175
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 176
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 177
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 178
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 179
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 180
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 181
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 182
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 183
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 184
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 185
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 186
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 187
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 188
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 189
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 190
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 191
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 192
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 193
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 194
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 195
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 196
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 197
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 198
  · have hk := h.cpu k   -- 199
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      have a := hik.relL (by omega); have b := hik.topB; omega
    have hi := hcv.iG (by omega)
    have hit := hcv.iMine (by omega)
    have he := hcv.eG (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "l")
        simp only [upd_apply]
        simp
        omega
    · have a := h.tepB ((s.cpu k).l "l"); simpa [Store.set_def, hts] using a
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cnt_step_200_259 (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hlo : 200 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 259) : Cnt (step prog0 s k v) := by
  have hik := hI.cpu k
  have hcv := hC.cpu k
  pc_cases (s.cpu k).pc : 200 .. 259 with hp
  · omega
  · have hk := h.cpu k   -- 200
    have heB := hk.eB (by omega)
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 201
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 202
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 203
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 204
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 205
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 206
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 207
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 208
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 209
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 210
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 211
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 212
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 213
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 214
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 215
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 216
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 217
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 218
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 219
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 220
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 221
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 222
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 223
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 224
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 225
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 226
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 227
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 228
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 229
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 230
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 231
  · cn_b hp   -- 232
    · have hlt : (s.cpu k).l "p" < 4 := of_decide_eq_true hc
      ct_fin hp
    · ct_fin hp
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 233
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 234
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 235
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 236
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 237
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 238
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 239
  · have hk := h.cpu k   -- 240
    have hpB : (s.cpu k).l "p" < 4 := hk.pB (by omega)
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 241
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      have a := hik.relL (by omega); have b := hik.topB; omega
    have z := hcv.noneR (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a : (s.cpu k).l "p" < 4 := hk.pB (by omega); simp [Store.set_def, hts]; omega
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 242
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      have a := hik.relL (by omega); have b := hik.topB; omega
    have z := hcv.noneR (by omega)
    have tq := hcv.tepEqR (by omega)
    have htw := hcv.tWk (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
    · have a := h.tepB ((s.cpu k).l "l"); simpa [Store.set_def, hts] using a
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 243
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 244
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 245
  · have hk := h.cpu k   -- 246
    have hpB : (s.cpu k).l "p" < 4 := hk.pB (by omega)
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "p"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · have hk := h.cpu k   -- 247
    have hts := hcv.tsL (by omega)
    have hxr : 1 ≤ (s.cpu k).l "l" ∧ (s.cpu k).l "l" ≤ NLOCKS := by
      have a := hik.relL (by omega); have b := hik.topB; omega
    have hm := hcv.mineR (by omega)
    have he := hcv.eRdR (by omega)
    have htw := hcv.tWk (by omega)
    step_simp hp prog0_eq
    refine h.words k _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun b hb => by simp [Store.set_def, hts, hb]) hxr ?_ ?_ (fun t' p' ht' _ => ?_)
    · ct_close hp
      · intro _
        have a := h.tepB ((s.cpu k).l "l")
        simp only [upd_apply]
        simp
        omega
    · have a : (s.cpu k).l "p" < 4 := hk.pB (by omega); simp [Store.set_def, hts]; omega
    · cut_simp [lk, J, hp, upd_apply, Store.set_def, hts]
      repeat' split
      all_goals simp_all
      all_goals omega
  · have hk := h.cpu k   -- 248
    have heB := hk.eB (by omega)
    step_simp hp prog0_eq
    refine h.count k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (fun t' p' _ hp' => ?_)
    · ct_close hp
    · by_cases e : t' = (s.cpu k).l "t" ∧ p' = (s.cpu k).l "e"
      · obtain ⟨e1, e2⟩ := e
        subst e1 e2
        simp [J, hp, upd_apply, Store.set_def] <;> omega
      · have hidx : t' * 4 + p' ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [J, hp, upd_apply, Store.set_def, hidx, e]
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 249
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 250
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 251
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 252
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 253
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 254
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 255
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 256
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 257
  · exact h.table k v (by omega) (by rw [hp]; rfl)   -- 258
  · omega

/-! ## Every reachable state -/

theorem lockSum_zero (g : Store) (t p : Nat) (h : ∀ b, g "inh" b ≠ t) :
    ∀ N, lockSum g t p N = 0
  | 0 => rfl
  | N + 1 => by simp [lockSum, lk, lockSum_zero g t p h N, Ne.symm (h (N + 1))]

theorem cnt_init : Cnt (init n) where
  cpu := fun c => by constructor <;> simp [init]
  tepB := fun u => by simp [init]
  baseB := fun t => by simp [init]
  inhR := fun b hb => by simp [init] at hb
  cnt := fun t p ht _ => by
    have h1 : cpuSum (init n).cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by simp [J, init])
    have h2 := lockSum_zero (init n).g t p (fun b => by simpa [init] using Ne.symm ht) NLOCKS
    rw [h1, h2]; rfl

theorem cnt_step (hI : Inv s) (hC : Cov s) (h : Cnt s) (k : Fin n) (v : Nat) :
    Cnt (step prog0 s k v) := by
  have hmax := (hI.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 59
  · exact cnt_step_0_59 hI hC h k v (by omega) h1
  by_cases h2 : (s.cpu k).pc < 99
  · exact cnt_step_59_99 hI hC h k v (by omega) h2
  by_cases h3 : (s.cpu k).pc < 140
  · exact cnt_step_99_140 hI hC h k v (by omega) h3
  by_cases h4 : (s.cpu k).pc < 200
  · exact cnt_step_140_200 hI hC h k v (by omega) h4
  · exact cnt_step_200_259 hI hC h k v (by omega) (by omega)

theorem cnt_reach (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : Cnt s :=
  (Reach.inv (P := fun s => (Inv s ∧ Cov s) ∧ Cnt s) ⟨⟨inv_init hn, cov_init⟩, cnt_init⟩
    (fun _ i v hP => ⟨⟨inv_step hP.1.1 hP.1.2.lo i v, cov_step hP.1.1 hP.1.2 i v⟩,
      cnt_step hP.1.1 hP.1.2 hP.2 i v⟩) h).2

/-! ## The theorems -/

/-- **A count is its lenders.** What thread `t` has been lent at level
`p` and not given back is the turnstiles that lend it `p`, and the
CPUs between a count and the words (`J`). -/
theorem walk_counts (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (t p : Nat) (ht : t ≠ 0)
    (hp : p < NPRIO) :
    s.g "lent" (t * NPRIO + p) =
      s.g "back" (t * NPRIO + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p) :=
  (cnt_reach hn h).cnt t p ht hp

/-- **Never less than is lent.** At every instant a turnstile that
lends is counted: the count of its thread at its level stands above
what has been given back. -/
theorem lends_counted (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (b : Nat)
    (hb : s.g "inh" b ≠ 0) :
    s.g "back" (s.g "inh" b * NPRIO + s.g "tepri" b) <
      s.g "lent" (s.g "inh" b * NPRIO + s.g "tepri" b) := by
  have hI := cnt_reach hn h
  obtain ⟨h1, h2⟩ := hI.inhR b hb
  have hc := hI.cnt _ _ hb (hI.tepB b)
  have hle := lk_le_lockSum s.g (s.g "inh" b) (s.g "tepri" b) b NLOCKS h1 h2
  have : lk s.g (s.g "inh" b) (s.g "tepri" b) b = 1 := by simp [lk]
  show s.g "back" (s.g "inh" b * 4 + s.g "tepri" b) < s.g "lent" (s.g "inh" b * 4 + s.g "tepri" b)
  omega

/-- **Effective priority.** Computed from a base `b` and the counts
(lend.lean's `best`, what lend_epri returns of a quiet thread), it
is at least the level of every turnstile that lends to the thread. -/
theorem epri_covers (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (u : Nat)
    (hu : s.g "inh" u ≠ 0) (b : Nat) :
    Concurrency.Lend.best s.g (s.g "inh" u) b ≤ s.g "tepri" u := by
  by_cases e : s.g "tepri" u < b
  · exact Concurrency.Lend.best_min _ _ _ _ e (lends_counted hn h u hu)
  · have := Concurrency.Lend.best_le s.g (s.g "inh" u) b; omega

/-- **What a hop leaves, in the counts.** When the walk has done with
lend_inherit at a lock, and while it holds that lock's chain, the
effective priority of the owner it read, computed from the counts
and any base, is at least as good as the walker's level. -/
theorem hop_covers (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 133 ∨
      (134 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 136 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l"))
    (b : Nat) :
    Concurrency.Lend.best s.g ((s.cpu c).l "o") b ≤ (s.cpu c).l "p" := by
  obtain ⟨a1, a2, a3⟩ := hop_lends hn h c hp
  have := epri_covers hn h ((s.cpu c).l "x") (by rw [a1]; exact a2) b
  rw [a1] at this
  omega

/-- **Nothing is counted that nobody lends.** A count that stands
above what was given back has a turnstile behind it, or a CPU in the
few instructions between a count and its words. -/
theorem counted_attained (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (t p : Nat)
    (ht : t ≠ 0) (hp : p < NPRIO)
    (hlt : s.g "back" (t * NPRIO + p) < s.g "lent" (t * NPRIO + p)) :
    0 < lockSum s.g t p NLOCKS ∨ ∃ c, 0 < J t p (s.cpu c) := by
  refine Classical.byContradiction fun hno => ?_
  have hz : cpuSum s.cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by
    by_cases hz : J t p (s.cpu c) = 0
    · exact hz
    · exact absurd (Or.inr ⟨c, by omega⟩) hno)
  have h0 : lockSum s.g t p NLOCKS = 0 := by
    by_cases hz : lockSum s.g t p NLOCKS = 0
    · exact hz
    · exact absurd (Or.inl (by omega)) hno
  have := walk_counts hn h t p ht hp
  omega

/-! ## Under x86-TSO -/

theorem lends_counted_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T)
    (b : Nat) (hb : T.toSC.g "inh" b ≠ 0) :
    T.toSC.g "back" (T.toSC.g "inh" b * NPRIO + T.toSC.g "tepri" b) <
      T.toSC.g "lent" (T.toSC.g "inh" b * NPRIO + T.toSC.g "tepri" b) :=
  lends_counted hn (ReachT_storeFree prog0_storeFree h).1 b hb

theorem hop_covers_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T) (c : Fin n)
    (hp : (T.toSC.cpu c).pc = 133 ∨
      (134 ≤ (T.toSC.cpu c).pc ∧ (T.toSC.cpu c).pc ≤ 136 ∧
        (T.toSC.cpu c).l "x" ≠ (T.toSC.cpu c).l "l"))
    (b : Nat) :
    Concurrency.Lend.best T.toSC.g ((T.toSC.cpu c).l "o") b ≤ (T.toSC.cpu c).l "p" :=
  hop_covers hn (ReachT_storeFree prog0_storeFree h).1 c hp b

/-- info: 'Concurrency.LendWalk2.Base.walk_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk_counts
/-- info: 'Concurrency.LendWalk2.Base.lends_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_counted
/-- info: 'Concurrency.LendWalk2.Base.epri_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epri_covers
/-- info: 'Concurrency.LendWalk2.Base.hop_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_covers
/-- info: 'Concurrency.LendWalk2.Base.counted_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counted_attained
/-- info: 'Concurrency.LendWalk2.Base.lends_counted_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_counted_tso
/-- info: 'Concurrency.LendWalk2.Base.hop_covers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_covers_tso

/-- The counts across the walk's end at the count's comparison
(lend_walk2.lean's `leave`): a jump from 151 to 152 passes the
table's check. -/
theorem cnt_leave (h : Cnt s) (k : Fin n) (hp : (s.cpu k).pc = 151) : Cnt (leave s k) := by
  have hok : cnOK (s.cpu k).pc (.jmp 152) = true := by rw [hp]; decide
  obtain ⟨hc, hJ⟩ := cn_of_ok (g := s.g) (v := 0) (h.cpu k) hok
  exact h.keep k _ _ rfl rfl rfl rfl (fun y => h.baseB y) hc hJ

/-- info: 'Concurrency.LendWalk2.Base.cnt_leave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cnt_leave

end Concurrency.LendWalk2.Base
