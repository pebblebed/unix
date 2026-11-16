-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Count
import devices.virtio.virtq

/-!
# devices/virtio/virtq_inv.lean

The virtqueue driver's own accounting, against any device that
cannot write the driver's own words (`Hav`, virtq.lean): whatever
the used ring, its index and the buffers hold,

* the free stack is `sz` distinct descriptors below `N`, each marked
  free, and `sz` is the number of descriptors marked free (`PI`),
  where `sz` is `nfree` but for the one instruction of `virtq_alloc`
  and of `virtq_free` between the mark's store and the count's;
* every array the four functions index is indexed below `N`
  (`index_safe`): the free stack's top, a descriptor taken from it,
  a descriptor a used entry named (checked before it is used), a
  ring's slot;
* a descriptor the caller's write is aimed at is held (`PLoc.t77`),
  and `virtq_offer` and `virtq_free` change the mark only of a
  descriptor that was held, `virtq_reap` only of one that was
  offered (`PLoc.o21`, `f64`, `r52`).

`pinv_reachH` is the theorem: from a state with the queue well
formed, every state reached by the driver's instructions and such a
device's moves. The contract's invariant (virtq_step.lean) is built
on this one.

-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Virtq
open Model

/-! ## Counting -/

theorem countBelow_le (g : Store) (w : String) (x : Nat) : ∀ m, countBelow g w x m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    have := countBelow_le g w x m
    simp only [countBelow]; split <;> omega

/-- A word below the bound that does not hold the value: the count
is short of the bound. -/
theorem countBelow_lt (g : Store) (w : String) (x : Nat) :
    ∀ m j, j < m → g w j ≠ x → countBelow g w x m < m
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, j, h, e => by
    simp only [countBelow]
    by_cases hjm : j = m
    · subst hjm
      have := countBelow_le g w x j
      simp [e]; omega
    · have := countBelow_lt g w x m j (by omega) e
      split <;> omega

/-! ## The free stack -/

/-- The driver's accounting: the stack `free[0 .. sz)` holds `sz`
distinct descriptors, each below `N` and marked free, and `sz`
descriptors are marked free, so the stack is all of them. -/
structure PI (N : Nat) (g : Store) (sz : Nat) : Prop where
  cnt : sz = countBelow g "st" 0 N
  mem : ∀ i, i < sz → g "free" i < N ∧ g "st" (g "free" i) = 0
  inj : ∀ i j, i < sz → j < sz → g "free" i = g "free" j → i = j

theorem PI.le {N : Nat} {g : Store} {sz : Nat} (h : PI N g sz) : sz ≤ N := by
  rw [h.cnt]; exact countBelow_le _ _ _ _

/-- A descriptor not marked free: the stack is not full. -/
theorem PI.lt {N : Nat} {g : Store} {sz d : Nat} (h : PI N g sz) (hd : d < N)
    (hs : g "st" d ≠ 0) : sz < N := by
  rw [h.cnt]; exact countBelow_lt _ _ _ _ d hd hs

/-- The pop: the top's mark set to anything but free. -/
theorem PI.pop {N : Nat} {g : Store} {n d x : Nat} (h : PI N g (n + 1))
    (hd : d = g "free" n) (hx : x ≠ 0) : PI N (g.set "st" d x) n := by
  have hm := h.mem n (by omega)
  rw [← hd] at hm
  refine ⟨?_, ?_, ?_⟩
  · have := countBelow_set g "st" 0 d x N hm.1
    simp only [hm.2, ite_true, hx, ite_false] at this
    have := h.cnt; omega
  · intro i hi
    have hi' := h.mem i (by omega)
    have hne : g "free" i ≠ d := by
      intro e; rw [hd] at e; have := h.inj i n (by omega) (by omega) e; omega
    simp [Store.set_def, hne, hi'.1, hi'.2]
  · intro i j hi hj e
    simp only [Store.set_def] at e
    simp at e
    exact h.inj i j (by omega) (by omega) e

/-- The push: a descriptor not marked free, written at the top, its
mark set free. -/
theorem PI.push {N : Nat} {g : Store} {n d : Nat} (h : PI N g n) (hd : d < N)
    (hs : g "st" d ≠ 0) (ht : g "free" n = d) : PI N (g.set "st" d 0) (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have := countBelow_set g "st" 0 d 0 N hd
    simp only [hs, ite_false, ite_true] at this
    have := h.cnt; omega
  · intro i hi
    by_cases hin : i = n
    · subst hin; simp [Store.set_def, ht, hd]
    · have hi' := h.mem i (by omega)
      have hne : g "free" i ≠ d := by intro e; rw [e] at hi'; exact hs hi'.2
      simp [Store.set_def, hne, hi'.1, hi'.2]
  · intro i j hi hj e
    simp only [Store.set_def] at e
    simp at e
    by_cases hin : i = n
    · by_cases hjn : j = n
      · omega
      · have hj' := h.mem j (by omega)
        rw [hin, ht] at e; rw [← e] at hj'; exact absurd hj'.2 hs
    · by_cases hjn : j = n
      · have hi' := h.mem i (by omega)
        rw [hjn, ht] at e; rw [e] at hi'; exact absurd hi'.2 hs
      · exact h.inj i j (by omega) (by omega) e

/-- A descriptor not marked free given another mark that is not
free. -/
theorem PI.recolor {N : Nat} {g : Store} {n d x : Nat} (h : PI N g n) (hd : d < N)
    (hs : g "st" d ≠ 0) (hx : x ≠ 0) : PI N (g.set "st" d x) n := by
  refine ⟨?_, ?_, ?_⟩
  · have := countBelow_set g "st" 0 d x N hd
    simp only [hs, hx, ite_false] at this
    have := h.cnt; omega
  · intro i hi
    have hi' := h.mem i hi
    have hne : g "free" i ≠ d := by intro e; rw [e] at hi'; exact hs hi'.2
    simp [Store.set_def, hne, hi'.1, hi'.2]
  · intro i j hi hj e
    simp only [Store.set_def] at e
    simp at e
    exact h.inj i j hi hj e

/-- A store at or above the stack's top. -/
theorem PI.above {N : Nat} {g : Store} {n j d : Nat} (h : PI N g n) (hj : n ≤ j) :
    PI N (g.set "free" j d) n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [countBelow_set_other g "st" "free" (by decide)]; exact h.cnt
  · intro i hi
    have hi' := h.mem i hi
    have : i ≠ j := by omega
    simp [Store.set_def, this, hi'.1, hi'.2]
  · intro i j' hi hj' e
    have h1 : i ≠ j := by omega
    have h2 : j' ≠ j := by omega
    simp [Store.set_def, h1, h2] at e
    exact h.inj i j' hi hj' e

/-- A store to a word that is neither the marks nor the stack. -/
theorem PI.other {N : Nat} {g : Store} {n : Nat} (h : PI N g n) (w : String) (i x : Nat)
    (h1 : w ≠ "st") (h2 : w ≠ "free") : PI N (g.set w i x) n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [countBelow_set_other g "st" w h1]; exact h.cnt
  · intro k hk
    have hk' := h.mem k hk
    simp [Store.set_def, Ne.symm h1, Ne.symm h2, hk'.1, hk'.2]
  · intro a b ha hb e
    simp [Store.set_def, Ne.symm h2] at e
    exact h.inj a b ha hb e

/-- Two memories with the same marks and stack. -/
theorem PI.congr {N : Nat} {g g' : Store} {n : Nat} (h : PI N g n)
    (h1 : ∀ i, g' "st" i = g "st" i) (h2 : ∀ i, g' "free" i = g "free" i) : PI N g' n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [countBelow_congr N (fun j _ => h1 j)]; exact h.cnt
  · intro i hi; rw [h2, h1]; exact h.mem i hi
  · intro i j hi hj e; rw [h2, h2] at e; exact h.inj i j hi hj e

/-! ## The invariant -/

/-- The stack's true height: `nfree`, but for the instruction of
`virtq_alloc` (pc 10) and of `virtq_free` (pc 67) that follows the
mark's store and writes the count. -/
def szOf (c : Cpu) (g : Store) : Nat :=
  if c.pc = 10 then g "nfree" 0 - 1 else if c.pc = 67 then g "nfree" 0 + 1 else g "nfree" 0

/-- What the driver knows at each pc, of its locals and its own
words. -/
structure PLoc (N : Nat) (c : Cpu) (g : Store) : Prop where
  a4 : c.pc = 4 ∨ c.pc = 7 → c.l "nf" = g "nfree" 0
  a7 : c.pc = 7 → c.l "nf" ≠ 0
  a8 : 8 ≤ c.pc ∧ c.pc ≤ 10 → c.l "nf" + 1 = g "nfree" 0
  a9 : c.pc = 9 → c.l "d" = g "free" (c.l "nf")
  o19 : 19 ≤ c.pc ∧ c.pc ≤ 30 → c.l "d" < N
  o20 : c.pc = 20 → c.l "s" = g "st" (c.l "d")
  o21 : c.pc = 21 → g "st" (c.l "d") = 1
  r50 : 50 ≤ c.pc ∧ c.pc ≤ 52 → c.l "d" < N
  r51 : c.pc = 51 → c.l "s" = g "st" (c.l "d")
  r52 : c.pc = 52 → g "st" (c.l "d") = 2
  f62 : 62 ≤ c.pc ∧ c.pc ≤ 67 → c.l "d" < N
  f63 : c.pc = 63 → c.l "s" = g "st" (c.l "d")
  f64 : 64 ≤ c.pc ∧ c.pc ≤ 66 → g "st" (c.l "d") = 1
  f65 : 65 ≤ c.pc ∧ c.pc ≤ 67 → c.l "nf" = g "nfree" 0
  f66 : 66 ≤ c.pc ∧ c.pc ≤ 67 → g "free" (c.l "nf") = c.l "d"
  t75 : 75 ≤ c.pc ∧ c.pc ≤ 79 → c.l "x" < N
  t76 : c.pc = 76 → c.l "s" = g "st" (c.l "x")
  t77 : 77 ≤ c.pc ∧ c.pc ≤ 79 → g "st" (c.l "x") = 1
  t78 : 78 ≤ c.pc ∧ c.pc ≤ 79 → c.l "ad" = g "baddr" (c.l "x")

/-- The invariant of the driver's own words. -/
def PInv (N : Nat) (m : M) : Prop := PI N m.g (szOf m.c m.g) ∧ PLoc N m.c m.g

/-! ## The step -/

set_option hygiene false in
macro "dopen" : tactic => `(tactic|
  simp only [PInv, drv, prog_eq, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
    execInstr, Expr.eval, Cond.eval, Ref.eval_at, Ref.at_name, Ref.eval_scalar, Ref.scalar_name])

set_option hygiene false in
macro "pfacts" : tactic => `(tactic|
  (obtain ⟨a4, a7, a8, a9, o19, o20, o21, r50, r51, r52, f62, f63, f64, f65, f66, t75, t76, t77, t78⟩ := hl
   simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
     true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true, true_or,
     Nat.le_refl] at a4 a7 a8 a9 o19 o20 o21 r50 r51 r52 f62 f63 f64 f65 f66 t75 t76 t77 t78))

set_option hygiene false in
macro "pclose" : tactic => `(tactic|
  (refine ⟨?_, ?_⟩
   · simpa [szOf, hp] using hpi
   · constructor <;> simp [upd_apply] <;> (first | omega | assumption | simp_all)))

set_option hygiene false in
macro "pgen" : tactic => `(tactic|
  (dopen; pfacts; first | pclose | (split <;> pclose)))


set_option hygiene false in
macro "ploc" : tactic => `(tactic|
  (constructor <;> simp [upd_apply, Store.set_def] <;> (first | omega | assumption | simp_all)))

set_option hygiene false in
macro "pbr" e:term : tactic => `(tactic|
  (dopen; pfacts; by_cases hb : $e <;> simp only [hb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> pclose))

set_option hygiene false in
macro "pother" : tactic => `(tactic|
  (dopen; pfacts; refine ⟨?_, ?_⟩
   · have h1 := hpi
     simp only [szOf, hp, Nat.reduceEqDiff, ite_false, ite_true] at h1
     simp only [szOf, Nat.reduceEqDiff, ite_false, ite_true, Store.set_def, String.reduceEq, false_and, and_false]
     first | exact PI.other h1 _ _ _ (by decide) (by decide) | (simp at h1 ⊢; exact PI.other (by simpa using h1) _ _ _ (by decide) (by decide))
   · ploc))

/-- The driver's instruction keeps its own accounting. -/
theorem pinv_drv {N : Nat} {m : M} (h : PInv N m) (val : Nat) :
    PInv N (drv N m val) := by
  obtain ⟨hpi, hl⟩ := h
  by_cases hlt : m.c.pc < 83
  · have hc : m.c.pc = 0 ∨ m.c.pc = 1 ∨ m.c.pc = 2 ∨ m.c.pc = 3 ∨ m.c.pc = 4 ∨ m.c.pc = 5 ∨ m.c.pc = 6 ∨ m.c.pc = 7 ∨ m.c.pc = 8 ∨ m.c.pc = 9 ∨ m.c.pc = 10 ∨ m.c.pc = 11 ∨ m.c.pc = 12 ∨ m.c.pc = 13 ∨ m.c.pc = 14 ∨ m.c.pc = 15 ∨ m.c.pc = 16 ∨ m.c.pc = 17 ∨ m.c.pc = 18 ∨ m.c.pc = 19 ∨ m.c.pc = 20 ∨ m.c.pc = 21 ∨ m.c.pc = 22 ∨ m.c.pc = 23 ∨ m.c.pc = 24 ∨ m.c.pc = 25 ∨ m.c.pc = 26 ∨ m.c.pc = 27 ∨ m.c.pc = 28 ∨ m.c.pc = 29 ∨ m.c.pc = 30 ∨ m.c.pc = 31 ∨ m.c.pc = 32 ∨ m.c.pc = 33 ∨ m.c.pc = 34 ∨ m.c.pc = 35 ∨ m.c.pc = 36 ∨ m.c.pc = 37 ∨ m.c.pc = 38 ∨ m.c.pc = 39 ∨ m.c.pc = 40 ∨ m.c.pc = 41 ∨ m.c.pc = 42 ∨ m.c.pc = 43 ∨ m.c.pc = 44 ∨ m.c.pc = 45 ∨ m.c.pc = 46 ∨ m.c.pc = 47 ∨ m.c.pc = 48 ∨ m.c.pc = 49 ∨ m.c.pc = 50 ∨ m.c.pc = 51 ∨ m.c.pc = 52 ∨ m.c.pc = 53 ∨ m.c.pc = 54 ∨ m.c.pc = 55 ∨ m.c.pc = 56 ∨ m.c.pc = 57 ∨ m.c.pc = 58 ∨ m.c.pc = 59 ∨ m.c.pc = 60 ∨ m.c.pc = 61 ∨ m.c.pc = 62 ∨ m.c.pc = 63 ∨ m.c.pc = 64 ∨ m.c.pc = 65 ∨ m.c.pc = 66 ∨ m.c.pc = 67 ∨ m.c.pc = 68 ∨ m.c.pc = 69 ∨ m.c.pc = 70 ∨ m.c.pc = 71 ∨ m.c.pc = 72 ∨ m.c.pc = 73 ∨ m.c.pc = 74 ∨ m.c.pc = 75 ∨ m.c.pc = 76 ∨ m.c.pc = 77 ∨ m.c.pc = 78 ∨ m.c.pc = 79 ∨ m.c.pc = 80 ∨ m.c.pc = 81 ∨ m.c.pc = 82 := by omega
    rcases hc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · first | pgen | (trace "pc 0"; sorry)
    · first | pgen | (trace "pc 1"; sorry)
    · first | pgen | (trace "pc 2"; sorry)
    · first | pgen | (trace "pc 3"; sorry)
    · first | pgen | (trace "pc 4"; sorry)
    · first | pgen | (trace "pc 5"; sorry)
    · first | pgen | (trace "pc 6"; sorry)
    · first | pgen | (trace "pc 7"; sorry)
    · first | pgen | (trace "pc 8"; sorry)
    · dopen; pfacts; refine ⟨?_, ?_⟩
      · have h1 : PI N m.g (m.c.l "nf" + 1) := by simpa [szOf, hp, a8] using hpi
        have h2 := h1.pop a9 (x := 1) (by decide)
        simpa [szOf, Store.set_def, ← a8] using h2
      · ploc
    · dopen; pfacts; refine ⟨?_, ?_⟩
      · have h1 : PI N m.g (m.c.l "nf") := by simpa [szOf, hp, ← a8] using hpi
        simpa [szOf, Store.set_def] using h1.other "nfree" 0 (m.c.l "nf") (by decide) (by decide)
      · ploc
    · first | pgen | (trace "pc 11"; sorry)
    · first | pgen | (trace "pc 12"; sorry)
    · first | pgen | (trace "pc 13"; sorry)
    · first | pgen | (trace "pc 14"; sorry)
    · first | pgen | (trace "pc 15"; sorry)
    · first | pgen | (trace "pc 16"; sorry)
    · first | pgen | (trace "pc 17"; sorry)
    · pbr (m.c.l "d" < N)
    · first | pgen | (trace "pc 19"; sorry)
    · first | pgen | (trace "pc 20"; sorry)
    · dopen; pfacts; refine ⟨?_, ?_⟩
      · have h1 : PI N m.g (m.g "nfree" 0) := by simpa [szOf, hp] using hpi
        simpa [szOf, Store.set_def] using h1.recolor (x := 2) o19 (by omega) (by decide)
      · ploc
    · first | pgen | (trace "pc 22"; sorry)
    · pother
    · pother
    · pother
    · first | pgen | (trace "pc 26"; sorry)
    · pother
    · first | pgen | (trace "pc 28"; sorry)
    · pother
    · pother
    · first | pgen | (trace "pc 31"; sorry)
    · first | pgen | (trace "pc 32"; sorry)
    · first | pgen | (trace "pc 33"; sorry)
    · first | pgen | (trace "pc 34"; sorry)
    · first | pgen | (trace "pc 35"; sorry)
    · first | pgen | (trace "pc 36"; sorry)
    · first | pgen | (trace "pc 37"; sorry)
    · first | pgen | (trace "pc 38"; sorry)
    · first | pgen | (trace "pc 39"; sorry)
    · first | pgen | (trace "pc 40"; sorry)
    · first | pgen | (trace "pc 41"; sorry)
    · first | pgen | (trace "pc 42"; sorry)
    · first | pgen | (trace "pc 43"; sorry)
    · first | pgen | (trace "pc 44"; sorry)
    · first | pgen | (trace "pc 45"; sorry)
    · first | pgen | (trace "pc 46"; sorry)
    · first | pgen | (trace "pc 47"; sorry)
    · pother
    · pbr (m.c.l "d" < N)
    · first | pgen | (trace "pc 50"; sorry)
    · first | pgen | (trace "pc 51"; sorry)
    · dopen; pfacts; refine ⟨?_, ?_⟩
      · have h1 : PI N m.g (m.g "nfree" 0) := by simpa [szOf, hp] using hpi
        simpa [szOf, Store.set_def] using h1.recolor (x := 1) r50 (by omega) (by decide)
      · ploc
    · pother
    · first | pgen | (trace "pc 54"; sorry)
    · first | pgen | (trace "pc 55"; sorry)
    · first | pgen | (trace "pc 56"; sorry)
    · first | pgen | (trace "pc 57"; sorry)
    · first | pgen | (trace "pc 58"; sorry)
    · first | pgen | (trace "pc 59"; sorry)
    · first | pgen | (trace "pc 60"; sorry)
    · pbr (m.c.l "d" < N)
    · first | pgen | (trace "pc 62"; sorry)
    · first | pgen | (trace "pc 63"; sorry)
    · first | pgen | (trace "pc 64"; sorry)
    · dopen; pfacts; refine ⟨?_, ?_⟩
      · have h1 : PI N m.g (m.g "nfree" 0) := by simpa [szOf, hp] using hpi
        simpa [szOf, Store.set_def] using h1.above (j := m.c.l "nf") (d := m.c.l "d") (by omega)
      · ploc
    · dopen; pfacts; refine ⟨?_, ?_⟩
      · have h1 : PI N m.g (m.g "nfree" 0) := by simpa [szOf, hp] using hpi
        simpa [szOf, Store.set_def] using h1.push f62 (by omega) (by rw [← f65]; exact f66)
      · ploc
    · dopen; pfacts; refine ⟨?_, ?_⟩
      · have h1 : PI N m.g (m.c.l "nf" + 1) := by simpa [szOf, hp, f65] using hpi
        simpa [szOf, Store.set_def] using h1.other "nfree" 0 (m.c.l "nf" + 1) (by decide) (by decide)
      · ploc
    · first | pgen | (trace "pc 68"; sorry)
    · first | pgen | (trace "pc 69"; sorry)
    · first | pgen | (trace "pc 70"; sorry)
    · first | pgen | (trace "pc 71"; sorry)
    · first | pgen | (trace "pc 72"; sorry)
    · first | pgen | (trace "pc 73"; sorry)
    · pbr (m.c.l "x" < N)
    · first | pgen | (trace "pc 75"; sorry)
    · first | pgen | (trace "pc 76"; sorry)
    · first | pgen | (trace "pc 77"; sorry)
    · first | pgen | (trace "pc 78"; sorry)
    · pother
    · first | pgen | (trace "pc 80"; sorry)
    · first | pgen | (trace "pc 81"; sorry)
    · first | pgen | (trace "pc 82"; sorry)
  · have hn : (prog N)[m.c.pc]? = none := by
      rw [List.getElem?_eq_none_iff, prog_len]; omega
    simp only [drv, hn]; exact ⟨hpi, hl⟩

/-- So does any move of a device that cannot write the driver's own
words. -/
theorem pinv_hav {N : Nat} {m m' : M} (h : PInv N m) (hh : Hav m m') : PInv N m' := by
  obtain ⟨hc, hw⟩ := hh
  have e1 : ∀ i, m'.g "st" i = m.g "st" i := fun i => hw _ i (by simp [priv])
  have e2 : ∀ i, m'.g "free" i = m.g "free" i := fun i => hw _ i (by simp [priv])
  have e3 : ∀ i, m'.g "nfree" i = m.g "nfree" i := fun i => hw _ i (by simp [priv])
  have e4 : ∀ i, m'.g "baddr" i = m.g "baddr" i := fun i => hw _ i (by simp [priv])
  obtain ⟨hpi, hl⟩ := h
  refine ⟨?_, ?_⟩
  · have : szOf m'.c m'.g = szOf m.c m.g := by simp [szOf, hc, e3]
    rw [this]; exact hpi.congr e1 e2
  · obtain ⟨a4, a7, a8, a9, o19, o20, o21, r50, r51, r52, f62, f63, f64, f65, f66, t75, t76, t77, t78⟩ := hl
    constructor <;> simp only [hc, e1, e2, e3, e4] <;> assumption

theorem pinv_stepH {N : Nat} {m m' : M} (h : PInv N m) (hs : StepH N m m') : PInv N m' := by
  cases hs with
  | drv val => exact pinv_drv h val
  | dev hd => exact pinv_hav h hd

/-- **The driver's accounting holds against any device that cannot
write the driver's own words.** -/
theorem pinv_reachH {N : Nat} {m0 m : M} (h0 : PInv N m0) (h : ReachH N m0 m) : PInv N m := by
  induction h with
  | refl => exact h0
  | next _ hs ih => exact pinv_stepH ih hs

theorem pinv_reach {N : Nat} {m0 m : M} (h0 : PInv N m0) (h : Reach N m0 m) : PInv N m :=
  pinv_reachH h0 h.toH

/-- A queue as `virtq_init` leaves it (devices/virtio/virtq_glue.c):
every descriptor free and on the stack, the driver at its loop's
top. -/
structure Fresh (N : Nat) (m : M) : Prop where
  pc : m.c.pc = 0
  nfree : m.g "nfree" 0 = N
  free : ∀ i, i < N → m.g "free" i = i
  st : ∀ i, i < N → m.g "st" i = 0

theorem countBelow_all (g : Store) (w : String) (x : Nat) :
    ∀ m, (∀ i, i < m → g w i = x) → countBelow g w x m = m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [countBelow, h m (by omega), ite_true, countBelow_all g w x m (fun i hi => h i (by omega))]

theorem Fresh.pinv {N : Nat} {m : M} (h : Fresh N m) : PInv N m := by
  refine ⟨?_, ?_⟩
  · have hs : szOf m.c m.g = N := by simp [szOf, h.pc, h.nfree]
    rw [hs]
    refine ⟨(countBelow_all _ _ _ N h.st).symm, ?_, ?_⟩
    · intro i hi; rw [h.free i hi]; exact ⟨hi, h.st i hi⟩
    · intro i j hi hj e; rw [h.free i hi, h.free j hj] at e; exact e
  · constructor <;> simp [h.pc]

/-! ## Every index is inside its array -/

/-- The array an instruction indexes, and the index. -/
def idxOf : Instr → Option (String × Expr)
  | .load _ r | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ =>
      r.idx.map fun e => (r.name, e)
  | _ => none

set_option hygiene false in
macro "isafe" : tactic => `(tactic|
  (rw [prog_eq, hp] at hi
   simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
   subst hi
   simp only [idxOf, Ref.scalar, Ref.at, Option.map, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hx
   try (obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨a4, a7, a8, a9, o19, o20, o21, r50, r51, r52, f62, f63, f64, f65, f66, t75, t76, t77, t78⟩ := hl
        simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
          true_implies, false_implies, implies_true, and_self, or_false, false_or, or_true, true_or,
          Nat.le_refl] at a4 a7 a8 a9 o19 o20 o21 r50 r51 r52 f62 f63 f64 f65 f66 t75 t76 t77 t78
        simp only [Expr.eval, v, qn]
        first | assumption | exact Nat.mod_lt _ hN | exact absurd rfl hw | skip)))

/-- **Every array the driver indexes is indexed below `N`**, the
buffers' memory aside (`mem` is addressed, not indexed), against any
device that cannot write the driver's own words. -/
theorem index_safe {N : Nat} (hN : 0 < N) {m : M} (h : PInv N m) {ins : Instr} {w : String}
    {e : Expr} (hi : (prog N)[m.c.pc]? = some ins) (hx : idxOf ins = some (w, e))
    (hw : w ≠ "mem") : e.eval m.c < N := by
  obtain ⟨hpi, hl⟩ := h
  by_cases hlt : m.c.pc < 83
  · have hc : m.c.pc = 0 ∨ m.c.pc = 1 ∨ m.c.pc = 2 ∨ m.c.pc = 3 ∨ m.c.pc = 4 ∨ m.c.pc = 5 ∨ m.c.pc = 6 ∨ m.c.pc = 7 ∨ m.c.pc = 8 ∨ m.c.pc = 9 ∨ m.c.pc = 10 ∨ m.c.pc = 11 ∨ m.c.pc = 12 ∨ m.c.pc = 13 ∨ m.c.pc = 14 ∨ m.c.pc = 15 ∨ m.c.pc = 16 ∨ m.c.pc = 17 ∨ m.c.pc = 18 ∨ m.c.pc = 19 ∨ m.c.pc = 20 ∨ m.c.pc = 21 ∨ m.c.pc = 22 ∨ m.c.pc = 23 ∨ m.c.pc = 24 ∨ m.c.pc = 25 ∨ m.c.pc = 26 ∨ m.c.pc = 27 ∨ m.c.pc = 28 ∨ m.c.pc = 29 ∨ m.c.pc = 30 ∨ m.c.pc = 31 ∨ m.c.pc = 32 ∨ m.c.pc = 33 ∨ m.c.pc = 34 ∨ m.c.pc = 35 ∨ m.c.pc = 36 ∨ m.c.pc = 37 ∨ m.c.pc = 38 ∨ m.c.pc = 39 ∨ m.c.pc = 40 ∨ m.c.pc = 41 ∨ m.c.pc = 42 ∨ m.c.pc = 43 ∨ m.c.pc = 44 ∨ m.c.pc = 45 ∨ m.c.pc = 46 ∨ m.c.pc = 47 ∨ m.c.pc = 48 ∨ m.c.pc = 49 ∨ m.c.pc = 50 ∨ m.c.pc = 51 ∨ m.c.pc = 52 ∨ m.c.pc = 53 ∨ m.c.pc = 54 ∨ m.c.pc = 55 ∨ m.c.pc = 56 ∨ m.c.pc = 57 ∨ m.c.pc = 58 ∨ m.c.pc = 59 ∨ m.c.pc = 60 ∨ m.c.pc = 61 ∨ m.c.pc = 62 ∨ m.c.pc = 63 ∨ m.c.pc = 64 ∨ m.c.pc = 65 ∨ m.c.pc = 66 ∨ m.c.pc = 67 ∨ m.c.pc = 68 ∨ m.c.pc = 69 ∨ m.c.pc = 70 ∨ m.c.pc = 71 ∨ m.c.pc = 72 ∨ m.c.pc = 73 ∨ m.c.pc = 74 ∨ m.c.pc = 75 ∨ m.c.pc = 76 ∨ m.c.pc = 77 ∨ m.c.pc = 78 ∨ m.c.pc = 79 ∨ m.c.pc = 80 ∨ m.c.pc = 81 ∨ m.c.pc = 82 := by omega
    rcases hc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    all_goals first | isafe | skip
    · have := hpi.le; simp [szOf, hp] at this; omega
    · have h1 : PI N m.g (m.c.l "nf" + 1) := by simpa [szOf, hp, a8] using hpi
      rw [a9]; exact (h1.mem _ (by omega)).1
    · have h1 : PI N m.g (m.g "nfree" 0) := by simpa [szOf, hp] using hpi
      have := h1.lt f62 (by omega); omega
  · have hn : (prog N)[m.c.pc]? = none := by
      rw [List.getElem?_eq_none_iff, prog_len]; omega
    rw [hn] at hi; cases hi

/-- info: 'Devices.Virtq.pinv_reachH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinv_reachH

/-- info: 'Devices.Virtq.index_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index_safe

end Devices.Virtq
