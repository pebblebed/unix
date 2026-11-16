-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.virtio.virtq_step

/-!
# devices/virtio/virtq_thm.lean

The virtqueue's invariant against a device within its contract, its
step theorem, and the theorems (PLAN.md, n1i).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Virtq
open Model

/-- What the driver knows at each pc of the areas and the ghosts. -/
structure CL (N : Nat) (c : Cpu) (g gh : Store) (ta tl du : Nat) : Prop where
  x3 : g "a_sh" 0 = if c.pc = 30 then (ta + 1) % 65536 else ta % 65536
  l22 : 22 ≤ c.pc ∧ c.pc ≤ 30 → g "st" (c.l "d") = 2 ∧ gh "own" (c.l "d") = 0
  l23 : c.pc = 23 → c.l "ad" = g "baddr" (c.l "d")
  l24 : 24 ≤ c.pc ∧ c.pc ≤ 30 → g "d_addr" (c.l "d") = g "baddr" (c.l "d")
  l27 : 27 ≤ c.pc ∧ c.pc ≤ 28 → c.l "a" = ta % 65536
  l28 : 28 ≤ c.pc ∧ c.pc ≤ 30 → g "a_ring" (ta % N) = c.l "d"
  l29 : 29 ≤ c.pc ∧ c.pc ≤ 30 → c.l "a" = (ta + 1) % 65536
  r41 : 41 ≤ c.pc ∧ c.pc ≤ 42 → c.l "u" ≠ tl % 65536 → tl < du
  r42 : c.pc = 42 → c.l "l" = tl % 65536
  r45 : 45 ≤ c.pc ∧ c.pc ≤ 48 → tl < du
  r45l : 45 ≤ c.pc ∧ c.pc ≤ 47 → c.l "l" = tl % 65536
  r46 : 46 ≤ c.pc ∧ c.pc ≤ 48 → c.l "d" < N ∧ gh "own" (c.l "d") = 3 ∧ gh "at" (c.l "d") = tl
  r48 : c.pc = 48 → c.l "l" = (tl + 1) % 65536
  r49 : 49 ≤ c.pc ∧ c.pc ≤ 52 → c.l "d" < N ∧ g "st" (c.l "d") = 2 ∧ gh "own" (c.l "d") = 0
  r55 : c.pc = 55 ∨ c.pc = 57 → False

/-- The contract's part of the invariant. -/
def CI (N : Nat) (s : G) : Prop :=
  CG N s.m.g s.gh s.ta s.tl s.m.dl s.m.infl s.m.dw s.m.du ∧
    CL N s.m.c s.m.g s.gh s.ta s.tl s.m.du

/-- The invariant. -/
def Inv (N : Nat) (s : G) : Prop := PInv N s.m ∧ CI N s

set_option hygiene false in
macro "copen" : tactic => `(tactic|
  (simp only [CI, gdrv, hp, Nat.reduceEqDiff, ite_false, ite_true, drv, prog_eq,
     List.getElem?_cons_succ, List.getElem?_cons_zero,
     execInstr, Expr.eval, Cond.eval, Ref.eval_at, Ref.at_name, Ref.eval_scalar, Ref.scalar_name]
   obtain ⟨a4, a7, a8, a9, o19, o20, o21, r50, r51, r52, f62, f63, f64, f65, f66, t75, t76, t77, t78⟩ := hl
   obtain ⟨x3, l22, l23, l24, l27, l28, l29, r41, r42, r45, r45l, r46, r48, r49, r55⟩ := hcl
   have hcg' := hcg
   obtain ⟨k1, k2, k3, x1, x2, x4, av, inf, nd, us, ow, ba⟩ := hcg'
   simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
     true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true, true_or,
     Nat.le_refl, ite_false, ite_true] at a4 a7 a8 a9 o19 o20 o21 r50 r51 r52 f62 f63 f64 f65 f66 t75 t76 t77 t78 x3 l22 l23 l24 l27 l28 l29 r41 r42 r45 r45l r46 r48 r49 r55))

set_option hygiene false in
macro "ccl" : tactic => `(tactic|
  (constructor <;> simp [upd_apply, Store.set_def] <;>
     (first | omega | assumption | (simp_all; done) | (simp_all <;> omega))))

set_option hygiene false in
macro "cgen" : tactic => `(tactic| (copen; refine ⟨hcg, ?_⟩; ccl))

set_option hygiene false in
macro "cbr" e:term : tactic => `(tactic|
  (copen; by_cases hb : $e <;>
     simp only [hb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
       beq_self_eq_true, beq_iff_eq] <;>
     refine ⟨hcg, ?_⟩ <;> ccl))

set_option hygiene false in
macro "cother" : tactic => `(tactic|
  (copen; refine ⟨CG.other hcg _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide), ?_⟩; ccl))

/-! ## The driver's instructions, one a theorem -/

theorem pc0 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 0) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc1 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 1) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc2 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 2) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "op" = 0)

theorem pc3 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 3) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc4 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 4) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "nf" = 0)

theorem pc5 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 5) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc6 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 6) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc7 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 7) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc8 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 8) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc9 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 9) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  have h1 : PI N s.m.g (s.m.c.l "nf" + 1) := by simpa [szOf, hp, a8] using hpi
  have h2 := h1.mem (s.m.c.l "nf") (by omega)
  rw [← a9] at h2
  refine ⟨CG.st hcg _ (hcg.mine h2.1 (by omega)), ?_⟩
  ccl

theorem pc10 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 10) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cother

theorem pc11 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 11) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc12 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 12) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "op" = 1)

theorem pc13 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 13) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc14 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 14) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc15 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 15) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc16 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 16) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc17 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 17) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc18 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 18) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "d" < N)

theorem pc19 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 19) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc20 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 20) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "s" = 1)

theorem pc21 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 21) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  refine ⟨CG.st hcg _ (hcg.mine o19 (by omega)), ?_⟩
  have := hcg.mine o19 (by omega : s.m.g "st" (s.m.c.l "d") ≠ 2)
  ccl

theorem pc22 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 22) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc23 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 23) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  refine ⟨CG.daddr hcg _ (by omega), ?_⟩
  ccl

theorem pc24 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 24) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cother

theorem pc25 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 25) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cother

theorem pc26 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 26) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc27 {N : Nat} (hdv : N ∣ 65536) {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 27) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  refine ⟨?_, ?_⟩
  · have := hcg.out_lt o19 l22.2
    rw [l27, slot_wrap hdv]; exact CG.ring hcg _ this
  · have e := slot_wrap hdv s.ta
    ccl

theorem pc28 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 28) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc29 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 29) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cother

theorem pc30 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 30) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  refine ⟨?_, ?_⟩
  · rw [l29]; exact CG.publish hcg o19 l22.2 l22.1 l28 l24
  · ccl

theorem pc31 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 31) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc32 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 32) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc33 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 33) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc34 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 34) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc35 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 35) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc36 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 36) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc37 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 37) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc38 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 38) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc39 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 39) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "op" = 2)

theorem pc40 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 40) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc41 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 41) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc42 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 42) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "u" = s.m.c.l "l")

theorem pc43 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 43) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc44 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 44) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc45 {N : Nat} (hdv : N ∣ 65536) {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 45) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  refine ⟨hcg, ?_⟩
  have hu := us s.tl (Nat.le_refl _) (by omega)
  have e := slot_wrap hdv s.tl
  ccl

theorem pc46 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 46) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  refine ⟨hcg, ?_⟩
  ccl

theorem pc47 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 47) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc48 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 48) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  refine ⟨?_, ?_⟩
  · rw [r48]; exact CG.reap hcg r45 r46.1 r46.2.1 r46.2.2
  · have := ow _ r46.1 (by omega)
    ccl

theorem pc49 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 49) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "d" < N)

theorem pc50 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 50) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc51 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 51) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "s" = 2)

theorem pc52 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 52) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  refine ⟨CG.st hcg _ r49.2.2, ?_⟩
  ccl

theorem pc53 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 53) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cother

theorem pc54 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 54) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc55 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 55) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  exact (hcl.r55 (by omega)).elim

theorem pc56 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 56) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc57 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 57) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  exact (hcl.r55 (by omega)).elim

theorem pc58 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 58) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc59 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 59) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "op" = 3)

theorem pc60 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 60) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc61 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 61) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "d" < N)

theorem pc62 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 62) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc63 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 63) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "s" = 1)

theorem pc64 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 64) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc65 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 65) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cother

theorem pc66 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 66) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  copen
  refine ⟨CG.st hcg _ (hcg.mine f62 (by omega)), ?_⟩
  ccl

theorem pc67 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 67) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cother

theorem pc68 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 68) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc69 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 69) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc70 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 70) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc71 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 71) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc72 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 72) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc73 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 73) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc74 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 74) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "x" < N)

theorem pc75 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 75) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc76 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 76) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cbr (s.m.c.l "s" = 1)

theorem pc77 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 77) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc78 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 78) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc79 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 79) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cother

theorem pc80 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 80) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc81 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 81) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

theorem pc82 {N : Nat} {s : G} (h : Inv N s) (val : Nat) (hp : s.m.c.pc = 82) :
    CI N (gdrv N s val) := by
  obtain ⟨⟨hpi, hl⟩, hcg, hcl⟩ := h
  cgen

/-- The driver's instruction keeps the invariant. -/
theorem inv_gdrv {N : Nat} (hdv : N ∣ 65536) {s : G} (h : Inv N s) (val : Nat) :
    Inv N (gdrv N s val) := by
  refine ⟨by rw [gdrv_m]; exact pinv_drv h.1 val, ?_⟩
  by_cases hlt : s.m.c.pc < 83
  · have hc : s.m.c.pc = 0 ∨ s.m.c.pc = 1 ∨ s.m.c.pc = 2 ∨ s.m.c.pc = 3 ∨ s.m.c.pc = 4 ∨ s.m.c.pc = 5 ∨ s.m.c.pc = 6 ∨ s.m.c.pc = 7 ∨ s.m.c.pc = 8 ∨ s.m.c.pc = 9 ∨ s.m.c.pc = 10 ∨ s.m.c.pc = 11 ∨ s.m.c.pc = 12 ∨ s.m.c.pc = 13 ∨ s.m.c.pc = 14 ∨ s.m.c.pc = 15 ∨ s.m.c.pc = 16 ∨ s.m.c.pc = 17 ∨ s.m.c.pc = 18 ∨ s.m.c.pc = 19 ∨ s.m.c.pc = 20 ∨ s.m.c.pc = 21 ∨ s.m.c.pc = 22 ∨ s.m.c.pc = 23 ∨ s.m.c.pc = 24 ∨ s.m.c.pc = 25 ∨ s.m.c.pc = 26 ∨ s.m.c.pc = 27 ∨ s.m.c.pc = 28 ∨ s.m.c.pc = 29 ∨ s.m.c.pc = 30 ∨ s.m.c.pc = 31 ∨ s.m.c.pc = 32 ∨ s.m.c.pc = 33 ∨ s.m.c.pc = 34 ∨ s.m.c.pc = 35 ∨ s.m.c.pc = 36 ∨ s.m.c.pc = 37 ∨ s.m.c.pc = 38 ∨ s.m.c.pc = 39 ∨ s.m.c.pc = 40 ∨ s.m.c.pc = 41 ∨ s.m.c.pc = 42 ∨ s.m.c.pc = 43 ∨ s.m.c.pc = 44 ∨ s.m.c.pc = 45 ∨ s.m.c.pc = 46 ∨ s.m.c.pc = 47 ∨ s.m.c.pc = 48 ∨ s.m.c.pc = 49 ∨ s.m.c.pc = 50 ∨ s.m.c.pc = 51 ∨ s.m.c.pc = 52 ∨ s.m.c.pc = 53 ∨ s.m.c.pc = 54 ∨ s.m.c.pc = 55 ∨ s.m.c.pc = 56 ∨ s.m.c.pc = 57 ∨ s.m.c.pc = 58 ∨ s.m.c.pc = 59 ∨ s.m.c.pc = 60 ∨ s.m.c.pc = 61 ∨ s.m.c.pc = 62 ∨ s.m.c.pc = 63 ∨ s.m.c.pc = 64 ∨ s.m.c.pc = 65 ∨ s.m.c.pc = 66 ∨ s.m.c.pc = 67 ∨ s.m.c.pc = 68 ∨ s.m.c.pc = 69 ∨ s.m.c.pc = 70 ∨ s.m.c.pc = 71 ∨ s.m.c.pc = 72 ∨ s.m.c.pc = 73 ∨ s.m.c.pc = 74 ∨ s.m.c.pc = 75 ∨ s.m.c.pc = 76 ∨ s.m.c.pc = 77 ∨ s.m.c.pc = 78 ∨ s.m.c.pc = 79 ∨ s.m.c.pc = 80 ∨ s.m.c.pc = 81 ∨ s.m.c.pc = 82 := by omega
    rcases hc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact pc0 h val hp
    · exact pc1 h val hp
    · exact pc2 h val hp
    · exact pc3 h val hp
    · exact pc4 h val hp
    · exact pc5 h val hp
    · exact pc6 h val hp
    · exact pc7 h val hp
    · exact pc8 h val hp
    · exact pc9 h val hp
    · exact pc10 h val hp
    · exact pc11 h val hp
    · exact pc12 h val hp
    · exact pc13 h val hp
    · exact pc14 h val hp
    · exact pc15 h val hp
    · exact pc16 h val hp
    · exact pc17 h val hp
    · exact pc18 h val hp
    · exact pc19 h val hp
    · exact pc20 h val hp
    · exact pc21 h val hp
    · exact pc22 h val hp
    · exact pc23 h val hp
    · exact pc24 h val hp
    · exact pc25 h val hp
    · exact pc26 h val hp
    · exact pc27 hdv h val hp
    · exact pc28 h val hp
    · exact pc29 h val hp
    · exact pc30 h val hp
    · exact pc31 h val hp
    · exact pc32 h val hp
    · exact pc33 h val hp
    · exact pc34 h val hp
    · exact pc35 h val hp
    · exact pc36 h val hp
    · exact pc37 h val hp
    · exact pc38 h val hp
    · exact pc39 h val hp
    · exact pc40 h val hp
    · exact pc41 h val hp
    · exact pc42 h val hp
    · exact pc43 h val hp
    · exact pc44 h val hp
    · exact pc45 hdv h val hp
    · exact pc46 h val hp
    · exact pc47 h val hp
    · exact pc48 h val hp
    · exact pc49 h val hp
    · exact pc50 h val hp
    · exact pc51 h val hp
    · exact pc52 h val hp
    · exact pc53 h val hp
    · exact pc54 h val hp
    · exact pc55 h val hp
    · exact pc56 h val hp
    · exact pc57 h val hp
    · exact pc58 h val hp
    · exact pc59 h val hp
    · exact pc60 h val hp
    · exact pc61 h val hp
    · exact pc62 h val hp
    · exact pc63 h val hp
    · exact pc64 h val hp
    · exact pc65 h val hp
    · exact pc66 h val hp
    · exact pc67 h val hp
    · exact pc68 h val hp
    · exact pc69 h val hp
    · exact pc70 h val hp
    · exact pc71 h val hp
    · exact pc72 h val hp
    · exact pc73 h val hp
    · exact pc74 h val hp
    · exact pc75 h val hp
    · exact pc76 h val hp
    · exact pc77 h val hp
    · exact pc78 h val hp
    · exact pc79 h val hp
    · exact pc80 h val hp
    · exact pc81 h val hp
    · exact pc82 h val hp
  · have hn : (prog N)[s.m.c.pc]? = none := by
      rw [List.getElem?_eq_none_iff, prog_len]; omega
    have e : gdrv N s val = s := by
      have h30 : s.m.c.pc ≠ 30 := by omega
      have h48 : s.m.c.pc ≠ 48 := by omega
      simp [gdrv, h30, h48, drv, hn]
    rw [e]; exact h.2

/-! ## The device's moves -/

/-- What the driver knows survives a move that leaves its locals,
the words it reads and the ghosts of the descriptors that are its
own or in the used ring, and does not lower the used count. -/
theorem CL.frame {N : Nat} {c : Cpu} {g gh g' gh' : Store} {ta tl du du' : Nat}
    (h : CL N c g gh ta tl du)
    (e1 : ∀ i, g' "a_sh" i = g "a_sh" i) (e2 : ∀ i, g' "st" i = g "st" i)
    (e3 : ∀ i, g' "baddr" i = g "baddr" i) (e4 : ∀ i, g' "d_addr" i = g "d_addr" i)
    (e5 : ∀ i, g' "a_ring" i = g "a_ring" i)
    (ho : ∀ d, gh "own" d = 0 ∨ gh "own" d = 3 →
      gh' "own" d = gh "own" d ∧ gh' "at" d = gh "at" d)
    (hdu : du ≤ du') : CL N c g' gh' ta tl du' := by
  obtain ⟨x3, l22, l23, l24, l27, l28, l29, r41, r42, r45, r45l, r46, r48, r49, r55⟩ := h
  refine ⟨by rw [e1]; exact x3, ?_, by simpa only [e3] using l23, by simpa only [e3, e4] using l24,
    l27, by simpa only [e5] using l28, l29, ?_, r42, ?_, r45l, ?_, r48, ?_, r55⟩
  · intro hr; obtain ⟨a, b⟩ := l22 hr
    rw [e2, (ho _ (Or.inl b)).1]; exact ⟨a, b⟩
  · intro hr hu; have := r41 hr hu; omega
  · intro hr; have := r45 hr; omega
  · intro hr; obtain ⟨a, b, c⟩ := r46 hr
    rw [(ho _ (Or.inr b)).1, (ho _ (Or.inr b)).2]; exact ⟨a, b, c⟩
  · intro hr; obtain ⟨a, b, c⟩ := r49 hr
    rw [e2, (ho _ (Or.inl c)).1]; exact ⟨a, b, c⟩

/-- The device's move keeps the invariant. -/
theorem inv_gdev {N : Nat} {s s' : G} (h : Inv N s) (hd : GDev N s s') : Inv N s' := by
  refine ⟨pinv_hav h.1 hd.dev.hav, ?_⟩
  obtain ⟨-, hcg, hcl⟩ := h
  cases hd with
  | take hne =>
    have hlt : s.m.dl < s.ta := by
      have := hcg.k2; have := hcg.x2
      refine Nat.lt_of_le_of_ne (by omega) ?_
      intro e; rw [e] at hne; omega
    have hr := (hcg.av _ (Nat.le_refl _) hlt).2.1
    refine ⟨CG.take hcg hne, CL.frame hcl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) ?_ (Nat.le_refl _)⟩
    intro d hdo
    have hne' : d ≠ s.m.g "a_ring" (s.m.dl % N) := by rintro rfl; omega
    simp [Store.set_def, hne']
  | write pre post e x hi hw =>
    refine ⟨CG.other hcg _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), CL.frame hcl ?_ ?_ ?_ ?_ ?_ (fun _ _ => ⟨rfl, rfl⟩)
      (Nat.le_refl _)⟩ <;> intro i <;> simp [Store.set_def]
  | fill pre post e w hi hw =>
    have hcg' := hcg
    rw [hi] at hcg'
    have he := (hcg.inf e (by rw [hi]; exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))).2.1
    refine ⟨CG.fill hcg' w, CL.frame hcl ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _)⟩
    · intro i; simp [Store.set_def]
    · intro i; simp [Store.set_def]
    · intro i; simp [Store.set_def]
    · intro i; simp [Store.set_def]
    · intro i; simp [Store.set_def]
    · intro d hdo
      have hne' : d ≠ e.h := by rintro rfl; omega
      simp [Store.set_def, hne']
  | publish k hlo hhi =>
    refine ⟨CG.pub hcg hlo hhi, CL.frame hcl ?_ ?_ ?_ ?_ ?_ (fun _ _ => ⟨rfl, rfl⟩) (by
      show s.m.du ≤ k; omega)⟩ <;> intro i <;> simp [Store.set_def]
  | flags f =>
    refine ⟨CG.other hcg _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), CL.frame hcl ?_ ?_ ?_ ?_ ?_ (fun _ _ => ⟨rfl, rfl⟩)
      (Nat.le_refl _)⟩ <;> intro i <;> simp [Store.set_def]

theorem inv_gstep {N : Nat} (hdv : N ∣ 65536) {s s' : G} (h : Inv N s) (hs : GStep N s s') :
    Inv N s' := by
  cases hs with
  | drv val => exact inv_gdrv hdv h val
  | dev hd => exact inv_gdev h hd

/-- **The invariant holds in every state the machine reaches**: the
driver's instructions and the moves of a device within its contract,
in any order. -/
theorem inv_greach {N : Nat} (hdv : N ∣ 65536) {s0 s : G} (h0 : Inv N s0)
    (h : GReach N s0 s) : Inv N s := by
  induction h with
  | refl => exact h0
  | next _ hs ih => exact inv_gstep hdv ih hs

/-! ## The start -/

/-- A queue as `virtq_init` leaves it and as the transport hands it
to the device: every descriptor free, nothing offered, taken or
used, the four indexes at the same count `b` (0 in the kernel; the
simulator starts just below a wrap), and the buffers' addresses
distinct. -/
structure Start (N : Nat) (b : Nat) (m : M) : Prop where
  fresh : Fresh N m
  dl : m.dl = b
  dw : m.dw = b
  du : m.du = b
  infl : m.infl = []
  uidx : m.g "u_idx" 0 = b % 65536
  aidx : m.g "a_idx" 0 = b % 65536
  ash : m.g "a_sh" 0 = b % 65536
  lused : m.g "l_used" 0 = b % 65536
  ba : ∀ d d', d < N → d' < N → m.g "baddr" d = m.g "baddr" d' → d = d'

/-- The ghosts at the start. -/
def ghost0 (b : Nat) (m : M) : G := { m := m, ta := b, tl := b, gh := fun _ _ => 0 }

theorem Start.inv {N b : Nat} {m : M} (h : Start N b m) : Inv N (ghost0 b m) := by
  refine ⟨h.fresh.pinv, ?_, ?_⟩
  · refine ⟨by simp [ghost0, h.infl, h.dw, h.dl], by simp [ghost0, h.du, h.dw, h.dl], ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := countBelow_all (fun _ _ => 0) "own" 0 N (fun _ _ => rfl)
      simp only [ghost0]; omega
    · simp [ghost0, h.uidx, h.du]
    · simp [ghost0, h.aidx]
    · simp [ghost0, h.lused]
    · intro k a b'; simp only [ghost0, h.dl] at a b'; omega
    · intro e he; simp [ghost0, h.infl] at he
    · simp [ghost0, h.infl]
    · intro j a b'; simp only [ghost0, h.dw] at a b'; omega
    · intro d _ h0; simp [ghost0] at h0
    · exact h.ba
  · constructor <;> simp [ghost0, h.fresh.pc, h.ash]

/-- The invariant, of every state reached from the start, with the
ghosts that go with it. -/
theorem reach_inv {N b : Nat} (hdv : N ∣ 65536) {m0 m : M} (h0 : Start N b m0)
    (h : Reach N m0 m) : ∃ s : G, s.m = m ∧ Inv N s := by
  obtain ⟨s, hr, hm⟩ := erase h (ghost0 b m0) rfl
  exact ⟨s, hm, inv_greach hdv h0.inv hr⟩

/-! ## The theorems -/

section
variable {N b : Nat} {m0 m : M}

/-- **A used entry the driver reaps names a descriptor it offered**:
`virtq_reap` never answers `VIRTQ_BAD` to a device within its
contract. -/
theorem reap_never_bad (hdv : N ∣ 65536) (h0 : Start N b m0) (h : Reach N m0 m) :
    m.c.pc ≠ 55 ∧ m.c.pc ≠ 57 := by
  obtain ⟨s, rfl, hi⟩ := reach_inv hdv h0 h
  have := hi.2.2.r55
  exact ⟨fun e => this (Or.inl e), fun e => this (Or.inr e)⟩

/-- **What the device has in hand is offered, and is that
descriptor's buffer**: each entry it has taken and not returned
names a descriptor below `N` that is marked offered, at the address
of that descriptor's buffer, and no descriptor is in its hands
twice. -/
theorem in_hand_offered (hdv : N ∣ 65536) (h0 : Start N b m0) (h : Reach N m0 m) :
    (∀ e, e ∈ m.infl → e.h < N ∧ m.g "st" e.h = 2 ∧ e.a = m.g "baddr" e.h) ∧
      (m.infl.map Ent.h).Nodup := by
  obtain ⟨s, rfl, hi⟩ := reach_inv hdv h0 h
  refine ⟨fun e he => ?_, hi.2.1.nd⟩
  obtain ⟨a, b', c⟩ := hi.2.1.inf e he
  exact ⟨a, hi.2.1.ow _ a (by omega), c⟩

/-- **A buffer that is not offered is not written by the device**:
a move of the device leaves the buffer of every descriptor marked
free or held as it was. With `in_hand_offered`: the device writes
only into buffers offered. -/
theorem not_offered_stable (hdv : N ∣ 65536) (h0 : Start N b m0) (h : Reach N m0 m) {m' : M}
    (hd : Dev N m m') {x : Nat} (hx : x < N) (hs : m.g "st" x ≠ 2) :
    m'.g "mem" (m.g "baddr" x) = m.g "mem" (m.g "baddr" x) := by
  obtain ⟨hin, -⟩ := in_hand_offered hdv h0 h
  obtain ⟨s, rfl, hi⟩ := reach_inv hdv h0 h
  cases hd with
  | take hne => rfl
  | write pre post e y hi' hw =>
    obtain ⟨a, b', c⟩ := hin e (by rw [hi']; exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))
    have hne : s.m.g "baddr" x ≠ e.a := by
      intro e'; rw [c] at e'
      have := hi.2.1.ba x e.h hx a e'
      rw [this] at hs; exact hs b'
    simp [Store.set_def, hne]
  | fill pre post e w hi' hw => simp [Store.set_def]
  | publish k hlo hhi => simp [Store.set_def]
  | flags f => simp [Store.set_def]

/-- **The caller's write is to a buffer the device does not have**:
at the store of `touchS` (pc 79), whose descriptor is held, no entry
in the device's hands is at that address. -/
theorem touch_exclusive (hdv : N ∣ 65536) (h0 : Start N b m0) (h : Reach N m0 m)
    (hp : m.c.pc = 79) : ∀ e, e ∈ m.infl → e.a ≠ m.c.l "ad" := by
  obtain ⟨hin, -⟩ := in_hand_offered hdv h0 h
  obtain ⟨s, rfl, hi⟩ := reach_inv hdv h0 h
  intro e he heq
  obtain ⟨a, b', c⟩ := hin e he
  have hx := hi.1.2.t75 (by omega)
  have hst := hi.1.2.t77 (by omega)
  have had := hi.1.2.t78 (by omega)
  rw [had, c] at heq
  have := hi.2.1.ba _ _ a hx heq
  rw [this] at b'; omega

/-- **The driver writes a descriptor's fields only while the
descriptor is its own**: at the three stores of `virtq_offer` to the
descriptor table (pcs 23 to 25) the descriptor is in no entry the
device has in hand. -/
theorem desc_write_mine (hdv : N ∣ 65536) (h0 : Start N b m0) (h : Reach N m0 m)
    (hp : 23 ≤ m.c.pc ∧ m.c.pc ≤ 25) : ∀ e, e ∈ m.infl → e.h ≠ m.c.l "d" := by
  obtain ⟨s, rfl, hi⟩ := reach_inv hdv h0 h
  intro e he heq
  have := (hi.2.1.inf e he).2.1
  have := (hi.2.2.l22 (by omega)).2
  rw [heq] at *; omega

end

section
variable {N : Nat} {s : G}

/-- **A descriptor is in one place.** By its ghost: the driver's
(0), in the available ring (1), in the device's hands (2) or in the
used ring (3), which is a function; and each of the last three is
where the areas say: -/
theorem avail_distinct (h : Inv N s) {k k' : Nat} (hk : s.m.dl ≤ k ∧ k < s.ta)
    (hk' : s.m.dl ≤ k' ∧ k' < s.ta)
    (e : s.m.g "a_ring" (k % N) = s.m.g "a_ring" (k' % N)) : k = k' := by
  have a := (h.2.1.av k hk.1 hk.2).2.2.1
  have b := (h.2.1.av k' hk'.1 hk'.2).2.2.1
  rw [e] at a; omega

theorem used_distinct (h : Inv N s) {j j' : Nat} (hj : s.tl ≤ j ∧ j < s.m.dw)
    (hj' : s.tl ≤ j' ∧ j' < s.m.dw)
    (e : s.m.g "u_id" (j % N) = s.m.g "u_id" (j' % N)) : j = j' := by
  have a := (h.2.1.us j hj.1 hj.2).2.2
  have b := (h.2.1.us j' hj'.1 hj'.2).2.2
  rw [e] at a; omega

/-- The three parts are disjoint: an available entry is not in the
device's hands and not in the used ring, and an entry in hand is not
in the used ring. -/
theorem parts_disjoint (h : Inv N s) {k j : Nat} (hk : s.m.dl ≤ k ∧ k < s.ta)
    (hj : s.tl ≤ j ∧ j < s.m.dw) :
    s.m.g "a_ring" (k % N) ≠ s.m.g "u_id" (j % N) ∧
      (∀ e, e ∈ s.m.infl → e.h ≠ s.m.g "a_ring" (k % N) ∧ e.h ≠ s.m.g "u_id" (j % N)) := by
  have a := (h.2.1.av k hk.1 hk.2).2.1
  have c := (h.2.1.us j hj.1 hj.2).2.1
  refine ⟨fun e => by rw [e] at a; omega, fun e he => ?_⟩
  have i := (h.2.1.inf e he).2.1
  exact ⟨fun e' => by rw [e'] at i; omega, fun e' => by rw [e'] at i; omega⟩

/-- A descriptor marked free or held is in none of them. -/
theorem mine_nowhere (h : Inv N s) {d : Nat} (hd : d < N) (hs : s.m.g "st" d ≠ 2) :
    (∀ k, s.m.dl ≤ k → k < s.ta → s.m.g "a_ring" (k % N) ≠ d) ∧
      (∀ e, e ∈ s.m.infl → e.h ≠ d) ∧ (∀ j, s.tl ≤ j → j < s.m.dw → s.m.g "u_id" (j % N) ≠ d) := by
  have h0 := h.2.1.mine hd hs
  refine ⟨fun k a b' e => ?_, fun e he e' => ?_, fun j a b' e => ?_⟩
  · have := (h.2.1.av k a b').2.1; rw [e] at this; omega
  · have := (h.2.1.inf e he).2.1; rw [e'] at this; omega
  · have := (h.2.1.us j a b').2.1; rw [e] at this; omega

/-- **The indexes wrap correctly.** At most `N` descriptors are out
(offered and not reaped), the 16-bit indexes are the totals modulo
65536, and two live entries of a ring are in different slots: the
slot of a total index is its remainder by `N`, whatever multiple of
65536 the total has passed. -/
theorem wrap_ok (h : Inv N s) :
    s.ta ≤ N + s.tl ∧ s.tl ≤ s.m.dw ∧ s.m.dw ≤ s.m.dl ∧ s.m.dl ≤ s.ta ∧
    s.m.g "a_idx" 0 = s.ta % 65536 ∧ s.m.g "u_idx" 0 = s.m.du % 65536 ∧
    s.m.g "l_used" 0 = s.tl % 65536 ∧
    (∀ k k', s.tl ≤ k → k < k' → k' < s.ta → k % N ≠ k' % N) := by
  have hc := h.2.1
  have := hc.out_le; have := hc.k1; have := hc.k2
  exact ⟨by omega, by omega, by omega, by omega, hc.x2, hc.x1, hc.x4,
    fun k k' a b' c => slot_ne b' (by omega)⟩

end

/-- info: 'Devices.Virtq.inv_greach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_greach

/-- info: 'Devices.Virtq.reap_never_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reap_never_bad

/-- info: 'Devices.Virtq.not_offered_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_offered_stable

end Devices.Virtq
