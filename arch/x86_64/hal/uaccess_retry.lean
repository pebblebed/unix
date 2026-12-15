-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.uaccess
import vm.cow_thm
import arch.x86_64.hal.uaccess_wrap

/-!
# arch/x86_64/hal/uaccess_retry.lean

The copy out's retry, joined to the two models on either side of it.
Proof-only: no C comes from this file.

hal/uaccess_wrap.lean's loop makes a raw copy, and after a residue
asks vm to make the range the thread's own and copies again, whole.
hal/uaccess.lean's machine is one raw copy, in which a user address
may fault at every byte: the user mappings are the environment's.
vm/cow_thm.lean's model is the entries: `writable_kept`, an entry
mapped writable stays so across every step of every CPU but a
write-protect of a share (a fork's) or an unmap's clear, made on that
entry in a section of its own space's lock.

Proved here:

* `copy_out_whole`: a raw copy out from a kernel buffer that returns,
  none of whose landed faults is at an address of a set that holds
  its whole destination, copied every byte and returns 0.
* `writable_window`: over any run of the copy-on-write program's
  steps in which no CPU makes one of those two stores on an entry of
  a set, an entry of the set mapped writable at the start is mapped
  writable, on the same frame, at the end.
* `retry_whole`: the two together. If every page of the destination
  is mapped writable when the fault-in returns, and a fault the raw
  copy lands at an address means that address's entry was not
  writable in some state of such a run from there, then the copy
  after the fault-in is whole: it returns 0 with every byte moved, so
  the wrapper's loop ends at it (hal/uaccess_wrap.lean,
  `result_is_last`).

## What remains a hypothesis, and why

1. That `uaccess_fault_in` answering 1 leaves every entry of the
   range mapped writable (`hfi`). vm/cow_thm.lean has it for one
   page at the last store of each successful path (`fault_private`,
   `fault_widen`); its model has no return value and no loop over a
   range, so "true means every page" is space_fault_in's C, read.
2. That the processor faults a write at CPL 0 to a user address only
   if the address's entry was not mapped writable at some moment of
   the copy (`hhw`). vm's model has no TLB and no bytes, and its
   lock is a specification: a stale read-only translation faulting
   spuriously is where vm/tlb.lean's machine would answer, and the
   retry is safe against it (the loop copies again), only not
   bounded by this theorem.
3. That between the fault-in and the copy's end the space's own
   operations do not fork, unmap or protect a page of the range (the
   run's side condition). When they do, the copy may leave a residue
   again and the loop asks again: `raw_calls_bounded` is the bound
   that holds with no hypothesis at all.
4. `ent`, the entry an address has in the thread's space: the
   model's entries are numbered by space and page, and the walk from
   an address to its entry is vm/space.lean's.
-/

set_option warningAsError true

namespace Arch.UaccessRetry
open Arch.Uaccess

/-! ## One raw copy with its destination writable -/

/-- A copy out from a kernel buffer that returns, with no landed
fault at an address of `W`, a set that holds the whole destination:
every byte copied, 0 returned, no fault. -/
theorem copy_out_whole {E : Env} {n src dst k : Nat} {m0 : Nat → Nat} {m m' : Machine}
    (W : Nat → Prop) (P : Pre E src dst n) (hk : KERNEL_BASE ≤ src)
    (he : Entry copyOut n src dst m0 m) (hr : Run E image k m m') (hret : m'.st = .returned)
    (hW : ∀ a, dst ≤ a → a < dst + n → W a) (hf : ∀ a ∈ m'.faults, ¬ W a) :
    m'.rax = 0 ∧ m'.mem = copied m0 src dst n ∧ m'.faults = [] := by
  obtain ⟨hle, hmem, -, h | ⟨h0, a, hfa, hlt, ha⟩⟩ := copy_returns routine_out P he hr hret
  · refine ⟨h.1, ?_, h.2⟩
    rw [hmem, h.1, Nat.sub_zero]
  · exfalso
    rcases ha with ha | ha
    · unfold USER_TOP at hlt
      unfold KERNEL_BASE at hk
      omega
    · exact hf a (by rw [hfa]; exact List.mem_singleton.mpr rfl) (hW a (by omega) (by omega))

/-! ## The entries between the fault-in and the copy's end -/

open Model VM.Cow

variable {nc : Nat}

/-- An entry mapped writable, in vm/cow.lean's words. -/
def Writable (s : Sys nc) (e : Nat) : Prop := s.g "pte" e ≠ 0 ∧ s.g "prm" e = 1

/-- CPU `k` is at one of the two stores that take a writable entry
away, on entry `e`: the write-protect of a share (pc 65) or an
unmap's clear (pc 181). -/
def Takes (s : Sys nc) (k : Fin nc) (e : Nat) : Prop :=
  ((s.cpu k).pc = 65 ∨ (s.cpu k).pc = 181) ∧ (s.cpu k).l "e" = e

/-- A run of the program's steps, none of them one of the two stores
on an entry of `R`. -/
inductive Window (R : Nat → Prop) : Sys nc → Sys nc → Prop where
  | refl (s) : Window R s s
  | next {s s'} (k : Fin nc) (v : Nat) : Window R s s' → (∀ e, R e → ¬ Takes s' k e) →
      Window R s (step progA s' k v)

theorem Window.reach {R : Nat → Prop} {s s' : Sys nc} (h : Reach progA (init nc) s)
    (hw : Window R s s') : Reach progA (init nc) s' := by
  induction hw with
  | refl => exact h
  | next k v _ _ ih => exact Reach.next k v ih

/-- Over such a run an entry of `R` mapped writable stays mapped
writable, on the same frame. -/
theorem writable_window {R : Nat → Prop} {s s' : Sys nc} (h : Reach progA (init nc) s)
    (hw : Window R s s') (e : Nat) (hR : R e) (hW : Writable s e) :
    Writable s' e ∧ s'.g "pte" e = s.g "pte" e := by
  induction hw with
  | refl => exact ⟨hW, rfl⟩
  | next k v hw' hq ih =>
    have hk := writable_kept (hw'.reach h) e ih.1.1 ih.1.2 k v (hq e hR)
    exact ⟨⟨by rw [hk.1]; exact ih.1.1, hk.2⟩, by rw [hk.1]; exact ih.2⟩

/-! ## The copy after a fault-in -/

/-- The entries of a destination range. -/
def Range (ent : Nat → Nat) (dst n : Nat) (e : Nat) : Prop := ∃ a, dst ≤ a ∧ a < dst + n ∧ ent a = e

/-- The copy made after a fault-in that answered 1 is whole, under
the three hypotheses of this file's head: `hfi`, the fault-in's
answer; `hhw`, the processor's; and the run's side condition inside
`hhw`'s `Window`, the space's own operations. -/
theorem retry_whole {E : Env} {n src dst k : Nat} {m0 : Nat → Nat} {m m' : Machine}
    (ent : Nat → Nat) {s : Sys nc} (h : Reach progA (init nc) s)
    (P : Pre E src dst n) (hk : KERNEL_BASE ≤ src)
    (he : Entry copyOut n src dst m0 m) (hr : Run E image k m m') (hret : m'.st = .returned)
    (hfi : ∀ a, dst ≤ a → a < dst + n → Writable s (ent a))
    (hhw : ∀ a ∈ m'.faults, ∃ s', Window (Range ent dst n) s s' ∧ ¬ Writable s' (ent a)) :
    m'.rax = 0 ∧ m'.mem = copied m0 src dst n ∧ m'.faults = [] := by
  refine copy_out_whole (fun a => dst ≤ a ∧ a < dst + n) P hk he hr hret (fun a h1 h2 => ⟨h1, h2⟩) ?_
  intro a ha ⟨h1, h2⟩
  obtain ⟨s', hw, hn⟩ := hhw a ha
  exact hn (writable_window h hw (ent a) ⟨a, h1, h2, rfl⟩ (hfi a h1 h2)).1

/-- info: 'Arch.UaccessRetry.copy_out_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_out_whole
/-- info: 'Arch.UaccessRetry.writable_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms writable_window
/-- info: 'Arch.UaccessRetry.retry_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms retry_whole

/-- An attempt includes the whole bracket, through call_end. The
    progress count includes earlier vectors. -/
def again (used kept committed left : Nat) (locked : Bool) : Bool :=
  decide (used < 2 ∧ kept + committed = 0 ∧ 0 < left ∧ locked = false)

theorem retry_boundary {u k c l : Nat} {held : Bool}
    (h : again u k c l held) :
    u + 1 ≤ 2 ∧ k = 0 ∧ c = 0 ∧ held = false ∧ 0 < l := by
  simp [again] at h
  exact ⟨by omega, by omega, by omega, h.2.2.2, h.2.2.1⟩

open Arch.UaccessWrap in
theorem attempt_bound {n : Nat} {s : Sys n} (h : Reach prog (init n) s)
    (c : Fin n) {u : Nat} (hu : u ≤ 2) :
    ((s.cpu c).pc = siteDone ∨ (s.cpu c).pc = siteInDone →
      (u + 1) * (s.cpu c).l "calls" ≤ 15) ∧
    ((s.cpu c).pc = siteFaultIn ∨ (s.cpu c).pc = siteFaultInRead →
      (s.cpu c).l "left" ≠ 0) := by
  constructor
  · intro hp
    have hb := (raw_calls_bounded n h c).2
    have hi := (raw_in_calls_bounded n h c).2
    exact Nat.mul_le_mul (show u + 1 ≤ 3 by omega) (show (s.cpu c).l "calls" ≤ 5 by omega)
  · rintro (hp|hp)
    · exact (fault_in_asked n h c hp).1
    · exact (fault_in_read_asked n h c hp).1

end Arch.UaccessRetry
