-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_vinv
import concurrency.adaptive_call

/-!
# files/fdg_cinv.lean

The growing table's program with the adaptive lock's real bodies inlined
(`progC`: the text files/fd.c is to be emitted from)
against the same program over the lock's specification (`progP`), by
model/Refine.lean: the pc map constructed from the one statement
(model/Call.lean, `phiTable`), the refinement by the lock's contract
(`sim_ok`: one pass over the abstract program, no check of the
concrete one), and `refines`: every state the concrete
program reaches is, through the map, a state `progP` reaches. With
files/fdg_vinv.lean's `sim` that state stands beside one of the logical
program, which has the invariant (`c_view`); read off it, of the
concrete program: `c_storage_out`, `c_storage_one_table`, `c_sized`,
`c_reserved_empty`.

No pc of `progC` and no length of it is named here, and neither the
listing nor the map is written out: this module does not move when
the lock's bodies do (PLAN.md, "x-seal-lock-2"). The listing and the
map's trie as literals, which the x86-TSO check evaluates, are
files/fdg_ctab.lean's.
-/

set_option warningAsError true

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test true acquire release) 0

variable {n : Nat}

/-! ## The concrete program

The pc map is constructed from the program's one statement
(model/Call.lean, `Contract.phiTab`): an acquire's or a release's
real body maps by the lock's tables (concurrency/adaptive_call.lean),
everything else one to one. -/

/-- The pc map as a list: the constructed one, tabulated in one pass
over the statement. -/
def phiTable : List Nat := lockContract.phiTab (test true absAcquire absRelease)

/-- The words and locals the abstract program has: the client's, and
the lock's interface (`owner`, `current`, `me`, `self`, `old`). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pslot" || w == "pclx" || w == "prsv" ||
                      w == "refs" || w == "fcnt" || w == "tlive" || w == "box" || w == "stor" ||
                      w == "cap" || w == "slive"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" ||
                      x == "tab" || x == "nt" || x == "ok" || x == "src" || x == "i" || x == "f" ||
                      x == "e" || x == "bx" || x == "pt" || x == "fdt" || x == "nf" ||
                      x == "cloexec" || x == "minfd" || x == "r" || x == "s" || x == "fd" ||
                      x == "oldfd" || x == "newfd" || x == "of" || x == "on" || x == "pf" ||
                      x == "ov" || x == "sn" || x == "rv" || x == "ra" || x == "rb" || x == "two" ||
                      x == "go" || x == "hf" || x == "cmd" || x == "rf" || x == "fa" || x == "fb" ||
                      x == "pr" || x == "fl" || x == "kT" || x == "kA" || x == "kB" || x == "kRd" ||
                      x == "kWr" || x == "sl" || x == "n" || x == "ns" || x == "os" || x == "gr" ||
                      x == "j" || x == "gf" || x == "ge" || x == "gv" || x == "nsl" || x == "sk"
    φ := fun p => phiTable.getD p 1251 }

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap progP = true := by decide

set_option maxRecDepth 100000 in
/-- The test's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test true absAcquire absRelease)) progP = true := by
  decide +kernel
set_option maxRecDepth 100000 in
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test true absAcquire absRelease) = test true acquire release := by
  decide +kernel
set_option maxRecDepth 100000 in
/-- The map's pc map is the one constructed from the statement
(model/Call.lean, `Contract.phiT_eq`). -/
theorem rmap_phi : rmap.φ = lockContract.phi (test true absAcquire absRelease) := by
  rw [← lockContract.phiT_eq lockContract_ok _ (by decide +kernel)]
  funext p
  show phiTable.getD p 1251 = phiTable.getD p (test true absAcquire absRelease).size
  rw [show (test true absAcquire absRelease).size = 1251 by decide +kernel]
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 3211 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progP = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test true absAcquire absRelease) rmap rmap_phi (by decide)
    respects_lock respects_ok
  rwa [test_inline] at h

/-! ## The theorems, read off the concrete program -/

/-- Every state the concrete program reaches is, through the map, one
the program over the lock's specification reaches. -/
theorem refines {s : Sys n} (h : Reach progC (init n) s) :
    ∃ sP, Reach progP (init n) sP ∧ (∀ w i, rmap.keepW w = true → s.g w i = sP.g w i) ∧
      ∀ c, rmap.abs (s.cpu c) = rmap.proj (sP.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok
    (by rw [rmap_phi]; exact lockContract.phi_zero lockContract_ok _) h
  exact ⟨s', hr, fun w i hw => refines_word rmap he hw i, fun c => congrArg (fun t => t.cpu c) he⟩

/-- **The concrete program through its tables.** Every state it
reaches stands, through the lock's pc map and then through each
table's storage and size, beside a state of the logical program,
which has the invariant: the kept words that are not a table's or a
storage's are the same, and a table's slot, flag and mark there is
the word of its storage here, below its size. -/
theorem c_view {s : Sys n} (h : Reach progC (init n) s) :
    ∃ sA : Sys n, Inv sA ∧
      (∀ w, rmap.keepW w = true → ¬ isP w → ∀ i, s.g w i = sA.g w i) ∧
      ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → sA.g lw (t * 1024 + j) = viewAt s.g pw t j := by
  obtain ⟨sP, hr, hw, -⟩ := refines h
  obtain ⟨sA, hi, -, ho, hv⟩ := p_view hr
  refine ⟨sA, hi, fun w hk hp i => ?_, fun lw pw hc t j hj => ?_⟩
  · rw [hw w i hk]
    refine ho w (fun hl => ?_) hp i
    rcases hl with e | e | e <;> (rw [e] at hk; exact absurd hk (by decide))
  · rw [hv lw pw hc t j hj]
    have e1 : rmap.keepW pw = true := by
      rcases hc with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> (rw [e]; decide)
    unfold viewAt
    rw [hw "stor" _ (by decide), hw "cap" _ (by decide), hw pw _ e1]

/-- A table's storage is out. -/
theorem c_storage_out {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (h0 : s.g "stor" t ≠ 0) :
    s.g "slive" (s.g "stor" t) = 1 := by
  obtain ⟨sP, hr, hw, -⟩ := refines h
  rw [hw "stor" _ (by decide)] at h0 ⊢
  rw [hw "slive" _ (by decide)]
  exact p_storage_out hr t h0

/-- No two tables have one storage. -/
theorem c_storage_one_table {s : Sys n} (h : Reach progC (init n) s) {t t' : Nat} (hne : t ≠ t')
    (h0 : s.g "stor" t ≠ 0) : s.g "stor" t ≠ s.g "stor" t' := by
  obtain ⟨sP, hr, hw, -⟩ := refines h
  rw [hw "stor" _ (by decide)] at h0 ⊢
  rw [hw "stor" _ (by decide)]
  exact p_storage_one_table hr hne h0

/-- A table with a share has one of the two sizes and a storage. -/
theorem c_sized {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (ht : 1 ≤ t) (hr : 1 ≤ s.g "refs" t) :
    (s.g "cap" t = 64 ∨ s.g "cap" t = 1024) ∧ s.g "stor" t ≠ 0 := by
  obtain ⟨sP, hrp, hw, -⟩ := refines h
  rw [hw "refs" _ (by decide)] at hr
  rw [hw "cap" _ (by decide), hw "stor" _ (by decide)]
  exact p_sized hrp t ht hr

/-- A reserved slot of a table's storage names no file. -/
theorem c_reserved_empty {s : Sys n} (h : Reach progC (init n) s) (t j : Nat) (h0 : s.g "stor" t ≠ 0)
    (hj : j < s.g "cap" t) (hj' : j < 1024) (hr : s.g "prsv" (s.g "stor" t * 1024 + j) ≠ 0) :
    s.g "pslot" (s.g "stor" t * 1024 + j) = 0 := by
  obtain ⟨sP, hrp, hw, -⟩ := refines h
  rw [hw "stor" _ (by decide)] at h0 hr ⊢
  rw [hw "cap" _ (by decide)] at hj
  rw [hw "prsv" _ (by decide)] at hr
  rw [hw "pslot" _ (by decide)]
  exact p_reserved_empty hrp t j h0 hj hj' hr

/-- info: 'Files.Fdg.refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refines
/-- info: 'Files.Fdg.c_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_view
/-- info: 'Files.Fdg.c_reserved_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_reserved_empty

end Files.Fdg
