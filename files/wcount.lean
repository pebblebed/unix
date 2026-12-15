-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
One vnode at the atomic updates of files/wcount.h. A refused
acquisition, a failed CAS, dup and CLONE_VM leave all counts alone.
The C sites and the pairing with the vnode references in proc/mm
are trusted. The word is modeled without overflow.
-/
set_option warningAsError true

namespace Files.WCount

/-- The signed word, writers (including transient ones), images
in hand during exec, and mm image holds. A fork counts its new
hold from the successful CAS through the child's last put. -/
inductive Reach : Int → Nat → Nat → Nat → Prop where
  | empty : Reach 0 0 0 0
  | write {c w e m} : Reach c w e m → c ≥ 0 → Reach (c + 1) (w + 1) e m
  | close {c w e m} : Reach c (w + 1) e m → Reach (c - 1) w e m
  | image {c w e m} : Reach c w e m → c ≤ 0 → Reach (c - 1) w (e + 1) m
  | fail {c w e m} : Reach c w (e + 1) m → Reach (c + 1) w e m
  | new {c w e m} : Reach c w (e + 1) m → Reach c w e (m + 1)
  | fork {c w e m} : Reach c w e (m + 1) → c ≤ 0 → Reach (c - 1) w e (m + 2)
  | last {c w e m} : Reach c w e (m + 1) → Reach (c + 1) w e m

variable {c : Int} {w e m : Nat}

theorem conservation (h : Reach c w e m) :
    c = (w : Int) - e - m ∧ (w = 0 ∨ e + m = 0) := by
  induction h <;> omega

/-- A parent hold suffices for the fork CAS sign check, even
while other holders come and go. -/
theorem fork_allowed (h : Reach c w e (m + 1)) : c < 0 := by
  have := conservation h
  omega

/-- info: 'Files.WCount.conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conservation
/-- info: 'Files.WCount.fork_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fork_allowed
end Files.WCount
