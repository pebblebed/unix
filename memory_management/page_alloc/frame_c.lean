-- Copyright 2026 Pebblebed Management Company, LLC.
import memory_management.page_alloc.frame
import concurrency.adaptive_call

/-!
# memory_management/page_alloc/frame_c.lean

The frame allocator with the adaptive lock's real bodies (PLAN.md,
"x-seal-lock"): the carry. memory_management/page_alloc/frame.lean
proves the allocator's invariant over the lock's abstract bodies and
imports nothing of the real lock; this module has the program with
the real bodies inlined (`progC`), its refinement to the abstract one
by the lock's contract (`sim_ok`: model/Call.lean,
`Contract.simOK_inline_of`, no instruction of `progC` examined) and
the theorems read off through it (`frames`, `one_owner`,
`freed_once`). Until x-seal-lock these were frame.lean's last
section; the names and statements are as they were. A change of the
lock's real bodies builds this module again and not the invariant.
-/

set_option linter.unusedSimpArgs false

namespace MemoryManagement.Frame
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0

/-! ## The theorems, read off the concrete program -/

/-- The map: the allocator's words and locals, the owner word and
`current` kept, and the pc map constructed from the test's statement
(model/Call.lean, `Contract.phi`): the allocator's own instructions
go to themselves, moved by the bodies' sizes, and the lock's bodies
by their maps (concurrency/adaptive_spec.lean). Concrete 10..47 and
96..133 are `acquire`, 58..89, 136..167 and 175..206 are `release`. -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "fhead" || w == "fnext" || w == "fowner" || w == "nfree"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "f" || x == "n" || x == "h" ||
                      x == "c" || x == "o" || x == "owner" || x == "op" || x == "held"
    φ := lockContract.phi (test absAcquire absRelease) }

theorem respects_ok : respects rmap progA = true := by decide
/-- The allocator's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test absAcquire absRelease)) progA = true := by
  decide
/-- The test with the real bodies is the test with each call of the
lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test absAcquire absRelease) = test acquire release := by
  decide
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 214 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap rfl
    (by decide) respects_lock respects_ok
  rwa [test_inline] at h

/-- A concrete CPU's roles, read through the pc map. -/
abbrev absCpu (c : Cpu) : Cpu := rmap.abs c

theorem ownsF_proj (c : Cpu) (f : Nat) : ownsF (rmap.proj c) f ↔ ownsF c f := by
  simp [ownsF, RMap.proj, RMap.locals, rmap]
theorem cntLow_proj (c : Cpu) : cntLow (rmap.proj c) ↔ cntLow c := by simp [cntLow, RMap.proj]
theorem cntHigh_proj (c : Cpu) : cntHigh (rmap.proj c) ↔ cntHigh c := by simp [cntHigh, RMap.proj]

/-- The frame allocator, as the C has it (the adaptive lock's real
bodies inlined): the free list is a `fnext` chain from the head
without repeats, whose members have owner 0; a frame with a nonzero
owner is off the list and the owner names exactly the CPU that holds
it, in `held`, between its allocation's owner store and return, or at
its birth; and the count is the list's length when no CPU is between
a head store and the count store after it. -/
theorem frames {s : Sys n} (h : Reach progC (init n) s) :
    ∃ L : List Nat,
      Chain (Nxt s.g) (s.g "fhead" 0) L ∧ L.Nodup ∧
      (∀ f ∈ L, s.g "fowner" f = 0) ∧
      (∀ f, s.g "fowner" f ≠ 0 → f ∉ L ∧ ∃ c : Fin n, s.g "fowner" f = (s.cpu c).id + 1 ∧ ownsF (absCpu (s.cpu c)) f) ∧
      ((∀ c, ¬ cntLow (absCpu (s.cpu c))) → (∀ c, ¬ cntHigh (absCpu (s.cpu c))) → s.g "nfree" 0 = L.length) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hi := inv_reach hr
  obtain ⟨L, hL⟩ := hi.lists
  have hw : ∀ w i, rmap.keepW w = true → s.g w i = s'.g w i := fun w i hk => refines_word rmap he hk i
  have hcpu : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := fun c => congrArg (fun t => t.cpu c) he
  have hid : ∀ c, (s.cpu c).id = (s'.cpu c).id := fun c => by
    have := congrArg Cpu.id (hcpu c); simpa [RMap.abs, RMap.proj] using this
  refine ⟨L, ?_, hL.nodup, fun f hf => ?_, fun f hf => ?_, fun h1 h2 => ?_⟩
  · rw [hw "fhead" 0 (by decide)]
    exact hL.chain.congr_on fun a _ b => by simp only [Nxt, hw "fnext" a (by decide)]
  · rw [hw "fowner" f (by decide)]; exact hL.listed f hf
  · rw [hw "fowner" f (by decide)] at hf ⊢
    obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf
    refine ⟨hnl, c, by rw [htag, hid c], ?_⟩
    show ownsF (rmap.abs (s.cpu c)) f
    rw [hcpu c, ownsF_proj]; exact how
  · rw [hw "nfree" 0 (by decide)]
    refine hL.cnt (fun c hc => h1 c ?_) (fun c hc => h2 c ?_)
    · show cntLow (rmap.abs (s.cpu c)); rw [hcpu c, cntLow_proj]; exact hc
    · show cntHigh (rmap.abs (s.cpu c)); rw [hcpu c, cntHigh_proj]; exact hc

/-- One owner per frame: a frame with a nonzero owner is on no free
list and its owner names exactly one CPU, which holds it. -/
theorem one_owner {s : Sys n} (h : Reach progC (init n) s) (f : Nat) (hf : s.g "fowner" f ≠ 0) :
    ∃ c : Fin n, s.g "fowner" f = (s.cpu c).id + 1 ∧ ownsF (absCpu (s.cpu c)) f ∧
      ∀ c' : Fin n, s.g "fowner" f = (s.cpu c').id + 1 → c' = c := by
  obtain ⟨L, -, -, -, howned, -⟩ := frames h
  obtain ⟨-, c, htag, how⟩ := howned f hf
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have hi := inv_reach hr
  have hid : ∀ c, (s.cpu c).id = c.val := fun c => by
    have := congrArg (fun t => (t.cpu c).id) he; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj] at this
    rw [this]; exact hi.ids c
  exact ⟨c, htag, how, fun c' h' => by rw [htag, hid, hid] at h'; exact Fin.ext (by omega)⟩

/-- Freed once: the free list has no repeats and its members have
owner 0, so a frame on it is not freed again until allocated. -/
theorem freed_once {s : Sys n} (h : Reach progC (init n) s) :
    ∃ L : List Nat, Chain (Nxt s.g) (s.g "fhead" 0) L ∧ L.Nodup ∧ ∀ f ∈ L, s.g "fowner" f = 0 := by
  obtain ⟨L, hc, hnd, hl, -, -⟩ := frames h
  exact ⟨L, hc, hnd, hl⟩

/-- info: 'MemoryManagement.Frame.frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frames

/-- info: 'MemoryManagement.Frame.one_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_owner

/-- info: 'MemoryManagement.Frame.freed_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_once

end MemoryManagement.Frame
