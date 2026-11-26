-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_thm
import concurrency.adaptive_call

/-!
# vm/cow_ref.lean

vm/cow_thm.lean's theorems of the program with the adaptive lock's
real bodies in place of its specification. `progC` is vm/cow.lean's
test compiled with `acquire` and `release` (concurrency/adaptive.lean);
the refinement map sends each of its pcs to a pc of `progA`, the
bodies' pcs by concurrency/adaptive_spec.lean's two maps, and keeps
every word and local `progA` reads, dropping the lock's private ones.
The two checks (`respects_ok`, `sim_ok`) are by evaluation, and
`Reach_refines` (model/Refine.lean) gives every state `progC` reaches
an abstract state `progA` reaches with the same kept words, kept
locals and mapped pcs. So the count, a writable frame's single
mapping and a mapped frame's life are theorems of `progC`
(`count_mappings_c`, `writable_single_c`, `mapped_live_c`,
`ref_live_c`), and so is vm/cow_thm.lean's `writable_kept`, for a
step of `progC` (`writable_kept_c`: the concrete step is a stutter,
which keeps every kept word, or the abstract step at the mapped pc).

The link to the TLB machine is vm/cow_ref_tlb.lean's.

Under SC. The x86-TSO form of the concrete program (the lock's own
words are then in play) is owed, as it is for vm/space.lean's by the
same route (vm/space_tso.lean has that one).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- The test with the lock's real bodies. -/
def progC : List Instr := compile (test acquire release) 0

/-- The map: the pc map is constructed from the test's statement
(model/Call.lean, `Contract.phiT`). The five acquires are at abstract
18, 47, 88, 118 and 169, the releases at 33, 70, 103, 157 and 186. -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte" || w == "prm" || w == "live" ||
                      w == "shared" || w == "dropped" || w == "box"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "S" || x == "op" ||
                      x == "va" || x == "n" || x == "al" || x == "prot" || x == "e" || x == "x" ||
                      x == "f" || x == "d" || x == "s" || x == "word" || x == "k" || x == "g"
    φ := lockContract.phiT (test absAcquire absRelease) }

theorem respects_ok : respects rmap progA = true := by decide +kernel
set_option maxRecDepth 100000 in
/-- The test's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test absAcquire absRelease)) progA = true := by
  decide +kernel
set_option maxRecDepth 100000 in
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test absAcquire absRelease) = test acquire release := by
  decide +kernel
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 501 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h
theorem phi_zero : rmap.φ 0 = 0 := lockContract.phiT_zero lockContract_ok (test absAcquire absRelease) (by decide)

/-- Every state the concrete program reaches has an abstract state
the specification's program reaches, equal on what the map keeps. -/
theorem refines (h : Reach progC (init n) s) :
    ∃ s', Reach progA (init n) s' ∧ rmap.absS s = rmap.projS s' :=
  Reach_refines rmap respects_ok sim_ok phi_zero h

/-- What a concrete CPU holds in hand: `H` at its abstract pc. -/
def Hc (x : Nat) (c : Cpu) : Nat := H x (rmap.abs c)

theorem H_proj (x : Nat) (c : Cpu) : H x (rmap.proj c) = H x c := by
  simp [H, RMap.proj, RMap.locals, rmap]

theorem cpuSum_refines {s s' : Sys n} (he : rmap.absS s = rmap.projS s') (x : Nat) :
    cpuSum s.cpu (Hc x) = cpuSum s'.cpu (H x) := by
  have hc : ∀ c, Hc x (s.cpu c) = H x (s'.cpu c) := fun c => by
    have := congrArg (fun t => t.cpu c) he
    simp only [RMap.absS, RMap.projS] at this
    unfold Hc; rw [this, H_proj]
  unfold cpuSum
  exact congrArg List.sum (List.map_congr_left (fun c _ => hc c))

theorem countBelow_refines {s s' : Sys n} (he : rmap.absS s = rmap.projS s') (x m : Nat) :
    countBelow s.g "pte" x m = countBelow s'.g "pte" x m :=
  countBelow_congr m (fun j _ => refines_word rmap he (by decide) j)

theorem B_refines {s s' : Sys n} (he : rmap.absS s = rmap.projS s') (x : Nat) : B s.g x = B s'.g x := by
  simp only [B, refines_word rmap he (w := "box") (by decide)]

/-- A frame's count is its mappings and the references in boxes and
hands, of the program with the lock's real bodies. -/
theorem count_mappings_c (h : Reach progC (init n) s) (x : Nat) (hx : x ≠ 0) :
    s.g "shared" x + s.g "live" x =
      s.g "dropped" x + countBelow s.g "pte" x NE + cpuSum s.cpu (Hc x) + B s.g x := by
  obtain ⟨s', hr, he⟩ := refines h
  have := count_mappings hr x hx
  rw [refines_word rmap he (w := "shared") (by decide), refines_word rmap he (w := "live") (by decide),
    refines_word rmap he (w := "dropped") (by decide), countBelow_refines he, cpuSum_refines he, B_refines he]
  exact this

/-- A frame mapped writable has that one mapping and no other
reference. -/
theorem writable_single_c (h : Reach progC (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0) (hw : s.g "prm" e = 1) :
    countBelow s.g "pte" (s.g "pte" e) NE = 1 ∧ cpuSum s.cpu (Hc (s.g "pte" e)) = 0 ∧ B s.g (s.g "pte" e) = 0 := by
  obtain ⟨s', hr, hE⟩ := refines h
  have hp := refines_word rmap hE (w := "pte") (by decide) e
  have hm := refines_word rmap hE (w := "prm") (by decide) e
  have := writable_single hr e (by rw [← hp]; exact he) (by rw [← hm]; exact hw)
  rw [countBelow_refines hE, cpuSum_refines hE, B_refines hE, hp]
  exact this

/-- No frame is freed while mapped. -/
theorem mapped_live_c (h : Reach progC (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0) :
    s.g "live" (s.g "pte" e) = 1 := by
  obtain ⟨s', hr, hE⟩ := refines h
  have hp := refines_word rmap hE (w := "pte") (by decide) e
  have := mapped_live hr e (by rw [← hp]; exact he)
  rw [refines_word rmap hE (w := "live") (by decide), hp]
  exact this

/-- Nor while a box or a CPU holds a reference to it. -/
theorem ref_live_c (h : Reach progC (init n) s) (x : Nat) (hx : x ≠ 0)
    (hr : 1 ≤ countBelow s.g "pte" x NE + cpuSum s.cpu (Hc x) + B s.g x) : s.g "live" x = 1 := by
  obtain ⟨s', hr', hE⟩ := refines h
  rw [countBelow_refines hE, cpuSum_refines hE, B_refines hE] at hr
  rw [refines_word rmap hE (w := "live") (by decide)]
  exact ref_live hr' x hx hr

/-! ## An entry mapped writable stays so, of the concrete program -/

/-- A kept word is the same across a stutter of the map. -/
theorem absS_word {s s' : Sys n} (h : rmap.absS s' = rmap.absS s) {w : String} (hw : rmap.keepW w = true)
    (i : Nat) : s'.g w i = s.g w i := by
  have := congrArg (fun t => t.g w i) h
  simpa [RMap.absS, RMap.store, hw] using this

theorem phiTab_length : (lockContract.phiTab (test absAcquire absRelease)).length = 501 := by decide +kernel

/-- The concrete pc of the share's write-protect (abstract 65) and of
the unmap's clear (abstract 181): one each. -/
theorem phi_65 (p : Nat) (hp : rmap.φ p = 65) : p = 156 := by
  by_cases hl : p < 501
  · exact of_decide_eq_true (lockContract.phiT_all (test absAcquire absRelease)
      (fun q v => decide (v = 65 → q = 156)) 501 (by decide +kernel) hl) hp
  · have : rmap.φ p = 196 := (lockContract.phiT_past _ (by rw [phiTab_length]; omega)).trans (by decide +kernel)
    omega

theorem phi_181 (p : Nat) (hp : rmap.φ p = 181) : p = 455 := by
  by_cases hl : p < 501
  · exact of_decide_eq_true (lockContract.phiT_all (test absAcquire absRelease)
      (fun q v => decide (v = 181 → q = 455)) 501 (by decide +kernel) hl) hp
  · have : rmap.φ p = 196 := (lockContract.phiT_past _ (by rw [phiTab_length]; omega)).trans (by decide +kernel)
    omega

/-- An entry mapped writable stays mapped writable, on the same
frame, across a step of the concrete program by any CPU that is not,
on this very entry, at the share's write-protect (concrete pc 156,
abstract 65) or the unmap's clear (455, abstract 181). -/
theorem writable_kept_c (h : Reach progC (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0) (hw : s.g "prm" e = 1)
    (k : Fin n) (v : Nat)
    (hk : ¬ (((s.cpu k).pc = 156 ∨ (s.cpu k).pc = 455) ∧ (s.cpu k).l "e" = e)) :
    (step progC s k v).g "pte" e = s.g "pte" e ∧ (step progC s k v).g "prm" e = 1 := by
  rcases sim_step rmap sim_ok s k v with h1 | h2
  · exact ⟨absS_word h1 (by decide) e, by rw [absS_word h1 (w := "prm") (by decide) e]; exact hw⟩
  · obtain ⟨s', hr, hE⟩ := refines h
    have hp := refines_word rmap hE (w := "pte") (by decide) e
    have hm := refines_word rmap hE (w := "prm") (by decide) e
    have hpc := refines_pc rmap hE k
    have hl := refines_local rmap hE k (x := "e") (by decide)
    have hk' : ¬ (((s'.cpu k).pc = 65 ∨ (s'.cpu k).pc = 181) ∧ (s'.cpu k).l "e" = e) := by
      rintro ⟨h65 | h181, hle⟩
      · exact hk ⟨Or.inl (phi_65 _ (hpc.trans h65)), hl.trans hle⟩
      · exact hk ⟨Or.inr (phi_181 _ (hpc.trans h181)), hl.trans hle⟩
    have hA := writable_kept hr e (by rw [← hp]; exact he) (by rw [← hm]; exact hw) k v hk'
    have h3 : rmap.absS (step progC s k v) = rmap.projS (step progA s' k v) := by
      rw [h2, hE, ← projS_step rmap respects_ok]
    rw [refines_word rmap h3 (w := "pte") (by decide), refines_word rmap h3 (w := "prm") (by decide), hp]
    exact hA

/-- info: 'VM.Cow.writable_kept_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms writable_kept_c


end VM.Cow
