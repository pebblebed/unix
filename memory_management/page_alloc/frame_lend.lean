-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import memory_management.page_alloc.frame

/-!
# memory_management/page_alloc/frame_lend.lean

memory_management/page_alloc/frame.lean's theorems of the frame
allocator, of the program with the HAND-OFF acquire and release
inlined (`progLend`; PEB-1099, S4b; at the hand-off bodies since PEB-1144), carried from the program over
the lock's specification by the hand-off bodies' contract
(concurrency/adaptive_gate2.lean, `gate2_frame`), as
frame_c.lean carries them to the previous bodies (`frames_lend`,
`one_owner_lend`, `freed_once_lend`). One pass over the abstract
program (`respects_lend`: it reads nothing that is the lock's own,
the hand-off bodies' names among them); no instruction of the
program with the hand-off bodies is examined, and no pc of it is
named by its number: a CPU's roles are read through the contract's
map (`absCpuL`).

`test_inline_lend`: `progLend` is the test written with the hand-off
bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was).

This module imports the hand-off leaf and the abstract program only:
it reaches nothing of the previous bodies (tools/sealcheck.py) and
changes no statement of frame_c.lean, which is the theorem of
the previous lock. Sequential consistency only:
the x86-TSO theorems are of the previous bodies (PEB-1125, part 2).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace MemoryManagement.Frame
open Model Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- The program with the hand-off lock's bodies inlined. -/
def progLend : List Instr := compile (gate2Contract.inline (test absAcquire absRelease)) 0

set_option maxRecDepth 100000 in
/-- The program with the hand-off bodies is the abstract one with
each call of the lock made the call of its hand-off body. -/
theorem test_inline_lend : gate2Contract.inline (test absAcquire absRelease) = test gate2Acquire gate2Release := by
  decide +kernel

/-- The hand-off contract's map for this program: every word and local
but the lock's own kept, the pc map constructed from the statement. -/
abbrev lmap : RMap := gate2Contract.rmap (test absAcquire absRelease)

set_option maxRecDepth 100000 in
/-- The allocator's instructions read nothing that is the lock's own,
the hand-off bodies' names among them: the one pass the hand-off
contract asks (concurrency/adaptive_gate2.lean, `gate2_client`). -/
theorem respects_lend : respects gate2Keep progA = true := by decide +kernel

/-- The program with the hand-off bodies refines the one over the
specification, by the contract. -/
theorem sim_lend : simOK lmap progLend progA = true :=
  gate2_client (test absAcquire absRelease) respects_lend

/-- A CPU's roles in the program with the hand-off bodies, read
through the pc map. -/
abbrev absCpuL (c : Cpu) : Cpu := lmap.abs c

theorem ownsF_proj_lend (c : Cpu) (f : Nat) : ownsF (lmap.proj c) f ↔ ownsF c f := by
  simp [ownsF, RMap.proj, RMap.locals, show lmap.keepL "held" = true by decide,
    show lmap.keepL "f" = true by decide]
theorem cntLow_proj_lend (c : Cpu) : cntLow (lmap.proj c) ↔ cntLow c := by simp [cntLow, RMap.proj]
theorem cntHigh_proj_lend (c : Cpu) : cntHigh (lmap.proj c) ↔ cntHigh c := by simp [cntHigh, RMap.proj]

/-- The frame allocator, with the hand-off lock's bodies
inlined: the free list is a `fnext` chain from the head
without repeats, whose members have owner 0; a frame with a nonzero
owner is off the list and the owner names exactly the CPU that holds
it, in `held`, between its allocation's owner store and return, or at
its birth; and the count is the list's length when no CPU is between
a head store and the count store after it. -/
theorem frames_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ L : List Nat,
      Chain (Nxt s.g) (s.g "fhead" 0) L ∧ L.Nodup ∧
      (∀ f ∈ L, s.g "fowner" f = 0) ∧
      (∀ f, s.g "fowner" f ≠ 0 → f ∉ L ∧ ∃ c : Fin n, s.g "fowner" f = (s.cpu c).id + 1 ∧ ownsF (absCpuL (s.cpu c)) f) ∧
      ((∀ c, ¬ cntLow (absCpuL (s.cpu c))) → (∀ c, ¬ cntHigh (absCpuL (s.cpu c))) → s.g "nfree" 0 = L.length) := by
  obtain ⟨s', hr, he⟩ := gate2_frame (test absAcquire absRelease) respects_lend h
  have hi := inv_reach hr
  obtain ⟨L, hL⟩ := hi.lists
  have hw : ∀ w i, lmap.keepW w = true → s.g w i = s'.g w i := fun w i hk => refines_word lmap he hk i
  have hcpu : ∀ c, lmap.abs (s.cpu c) = lmap.proj (s'.cpu c) := fun c => congrArg (fun t => t.cpu c) he
  have hid : ∀ c, (s.cpu c).id = (s'.cpu c).id := fun c => by
    have := congrArg Cpu.id (hcpu c); simpa [RMap.abs, RMap.proj] using this
  refine ⟨L, ?_, hL.nodup, fun f hf => ?_, fun f hf => ?_, fun h1 h2 => ?_⟩
  · rw [hw "fhead" 0 (by decide)]
    exact hL.chain.congr_on fun a _ b => by simp only [Nxt, hw "fnext" a (by decide)]
  · rw [hw "fowner" f (by decide)]; exact hL.listed f hf
  · rw [hw "fowner" f (by decide)] at hf ⊢
    obtain ⟨hnl, c, htag, how⟩ := hL.owned f hf
    refine ⟨hnl, c, by rw [htag, hid c], ?_⟩
    show ownsF (lmap.abs (s.cpu c)) f
    rw [hcpu c, ownsF_proj_lend]; exact how
  · rw [hw "nfree" 0 (by decide)]
    refine hL.cnt (fun c hc => h1 c ?_) (fun c hc => h2 c ?_)
    · show cntLow (lmap.abs (s.cpu c)); rw [hcpu c, cntLow_proj_lend]; exact hc
    · show cntHigh (lmap.abs (s.cpu c)); rw [hcpu c, cntHigh_proj_lend]; exact hc

/-- One owner per frame: a frame with a nonzero owner is on no free
list and its owner names exactly one CPU, which holds it. -/
theorem one_owner_lend {s : Sys n} (h : Reach progLend (init n) s) (f : Nat) (hf : s.g "fowner" f ≠ 0) :
    ∃ c : Fin n, s.g "fowner" f = (s.cpu c).id + 1 ∧ ownsF (absCpuL (s.cpu c)) f ∧
      ∀ c' : Fin n, s.g "fowner" f = (s.cpu c').id + 1 → c' = c := by
  obtain ⟨L, -, -, -, howned, -⟩ := frames_lend h
  obtain ⟨-, c, htag, how⟩ := howned f hf
  obtain ⟨s', hr, he⟩ := gate2_frame (test absAcquire absRelease) respects_lend h
  have hi := inv_reach hr
  have hid : ∀ c, (s.cpu c).id = c.val := fun c => by
    have := congrArg (fun t => (t.cpu c).id) he; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj] at this
    rw [this]; exact hi.ids c
  exact ⟨c, htag, how, fun c' h' => by rw [htag, hid, hid] at h'; exact Fin.ext (by omega)⟩

/-- Freed once: the free list has no repeats and its members have
owner 0, so a frame on it is not freed again until allocated. -/
theorem freed_once_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ L : List Nat, Chain (Nxt s.g) (s.g "fhead" 0) L ∧ L.Nodup ∧ ∀ f ∈ L, s.g "fowner" f = 0 := by
  obtain ⟨L, hc, hnd, hl, -, -⟩ := frames_lend h
  exact ⟨L, hc, hnd, hl⟩

/-- info: 'MemoryManagement.Frame.frames_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frames_lend

/-- info: 'MemoryManagement.Frame.one_owner_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_owner_lend

/-- info: 'MemoryManagement.Frame.freed_once_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_once_lend

end MemoryManagement.Frame
