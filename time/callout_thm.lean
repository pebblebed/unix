-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_loc
import time.callout_st
import time.callout_rmw

/-!
# time/callout_thm.lean

The callouts' theorems (time/callout.lean has the program,
time/callout_inv.lean the invariant). `inv_step`: every step of every
CPU keeps the invariant, with the lists it is of (a pop, a link, an
unlink change one); `inv_reach`: it holds in every reachable state.
Then what callers read:

* `fn_due`: a callout's function runs only past its deadline, on a
  callout that is off every list and disarmed, under its CPU's lock.
* `fn_alone`: no two CPUs are at one callout's function.
* `listed`: a listed callout is armed, names its list's CPU, and the
  list is in deadline order without repetition.
* `armed_listed`: an armed callout is on the list its cpu word names,
  or in the window of the lock holder that is moving it.
* `cancel_sync`: when `callout_cancel` returns the callout is
  disarmed, on no list, and no CPU is at its function or about to be.
* `set_unarmed`: `callout_set` never finds its callout armed (its
  panic is dead), given what the test gives: the owner knows it
  unarmed.
* `lock_exclusive`: two CPUs inside one list's section are one CPU.

The lists are stated of memory: a list is any chain of `cnext` from a
CPU's `chead`, and there is one (`Chain.unique`).

Not here, and owed (PLAN.md): the count (every arming ends once, by
its function or by a cancel that found it), which is of a history and
wants ghost counters; the generator. time/callout_tso.lean has the
x86-TSO form.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

theorem progL_length : progL.length = 136 := by rfl

/-- Every step keeps the invariant. -/
theorem inv_step {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) :
    ∃ Q', Inv (step prog s k v) Q' := by
  pc_cases (s.cpu k).pc : 136 with hp
  · exact ⟨Q, st_0 h k v hp⟩
  · exact ⟨Q, st_1 h k v hp⟩
  · exact ⟨Q, st_2 h k v hp⟩
  · exact ⟨Q, st_3 h k v hp⟩
  · exact ⟨Q, st_4 h k v hp⟩
  · exact ⟨Q, st_5 h k v hp⟩
  · exact ⟨Q, st_6 h k v hp⟩
  · exact ⟨Q, st_7 h k v hp⟩
  · exact ⟨Q, st_8 h k v hp⟩
  · exact ⟨Q, st_9 h k v hp⟩
  · exact ⟨Q, st_10 h k v hp⟩
  · exact ⟨Q, st_11 h k v hp⟩
  · exact ⟨Q, st_12 h k v hp⟩
  · exact ⟨Q, st_13 h k v hp⟩
  · exact ⟨Q, st_14 h k v hp⟩
  · exact ⟨Q, st_15 h k v hp⟩
  · exact ⟨Q, st_16 h k v hp⟩
  · exact ⟨Q, st_17 h k v hp⟩
  · exact ⟨Q, st_18 h k v hp⟩
  · exact ⟨Q, st_19 h k v hp⟩
  · exact ⟨Q, st_20 h k v hp⟩
  · exact ⟨Q, st_21 h k v hp⟩
  · exact ⟨Q, st_22 h k v hp⟩
  · exact ⟨Q, st_23 h k v hp⟩
  · exact ⟨Q, st_24 h k v hp⟩
  · exact ⟨Q, st_25 h k v hp⟩
  · exact ⟨Q, st_26 h k v hp⟩
  · exact ⟨Q, st_27 h k v hp⟩
  · exact ⟨Q, st_28 h k v hp⟩
  · exact ⟨Q, st_29 h k v hp⟩
  · exact ⟨Q, st_30 h k v hp⟩
  · exact ⟨Q, st_31 h k v hp⟩
  · exact ⟨Q, st_32 h k v hp⟩
  · exact ⟨Q, st_33 h k v hp⟩
  · exact ⟨Q, st_34 h k v hp⟩
  · exact ⟨Q, st_35 h k v hp⟩
  · exact ⟨Q, st_36 h k v hp⟩
  · exact ⟨Q, st_37 h k v hp⟩
  · exact ⟨Q, st_38 h k v hp⟩
  · exact ⟨Q, st_39 h k v hp⟩
  · exact st_40 h k v hp
  · exact ⟨Q, st_41 h k v hp⟩
  · exact ⟨Q, st_42 h k v hp⟩
  · exact ⟨Q, st_43 h k v hp⟩
  · exact ⟨Q, st_44 h k v hp⟩
  · exact ⟨Q, st_45 h k v hp⟩
  · exact ⟨Q, st_46 h k v hp⟩
  · exact ⟨Q, st_47 h k v hp⟩
  · exact ⟨Q, st_48 h k v hp⟩
  · exact ⟨Q, st_49 h k v hp⟩
  · exact ⟨Q, st_50 h k v hp⟩
  · exact ⟨Q, st_51 h k v hp⟩
  · exact ⟨Q, st_52 h k v hp⟩
  · exact ⟨Q, st_53 h k v hp⟩
  · exact ⟨Q, st_54 h k v hp⟩
  · exact ⟨Q, st_55 h k v hp⟩
  · exact ⟨Q, st_56 h k v hp⟩
  · exact ⟨Q, st_57 h k v hp⟩
  · exact ⟨Q, st_58 h k v hp⟩
  · exact ⟨Q, st_59 h k v hp⟩
  · exact ⟨Q, st_60 h k v hp⟩
  · exact ⟨Q, st_61 h k v hp⟩
  · exact ⟨Q, st_62 h k v hp⟩
  · exact ⟨Q, st_63 h k v hp⟩
  · exact ⟨Q, st_64 h k v hp⟩
  · exact ⟨Q, st_65 h k v hp⟩
  · exact ⟨Q, st_66 h k v hp⟩
  · exact ⟨Q, st_67 h k v hp⟩
  · exact ⟨Q, st_68 h k v hp⟩
  · exact ⟨Q, st_69 h k v hp⟩
  · exact ⟨Q, st_70 h k v hp⟩
  · exact ⟨Q, st_71 h k v hp⟩
  · exact ⟨Q, st_72 h k v hp⟩
  · exact ⟨Q, st_73 h k v hp⟩
  · exact ⟨Q, st_74 h k v hp⟩
  · exact ⟨Q, st_75 h k v hp⟩
  · exact ⟨Q, st_76 h k v hp⟩
  · exact ⟨Q, st_77 h k v hp⟩
  · exact ⟨Q, st_78 h k v hp⟩
  · exact ⟨Q, st_79 h k v hp⟩
  · exact ⟨Q, st_80 h k v hp⟩
  · exact ⟨Q, st_81 h k v hp⟩
  · exact ⟨Q, st_82 h k v hp⟩
  · exact ⟨Q, st_83 h k v hp⟩
  · exact ⟨Q, st_84 h k v hp⟩
  · exact ⟨Q, st_85 h k v hp⟩
  · exact ⟨Q, st_86 h k v hp⟩
  · exact ⟨Q, st_87 h k v hp⟩
  · exact ⟨Q, st_88 h k v hp⟩
  · exact st_89 h k v hp
  · exact ⟨Q, st_90 h k v hp⟩
  · exact st_91 h k v hp
  · exact ⟨Q, st_92 h k v hp⟩
  · exact ⟨Q, st_93 h k v hp⟩
  · exact ⟨Q, st_94 h k v hp⟩
  · exact ⟨Q, st_95 h k v hp⟩
  · exact ⟨Q, st_96 h k v hp⟩
  · exact ⟨Q, st_97 h k v hp⟩
  · exact ⟨Q, st_98 h k v hp⟩
  · exact ⟨Q, st_99 h k v hp⟩
  · exact ⟨Q, st_100 h k v hp⟩
  · exact ⟨Q, st_101 h k v hp⟩
  · exact ⟨Q, st_102 h k v hp⟩
  · exact ⟨Q, st_103 h k v hp⟩
  · exact ⟨Q, st_104 h k v hp⟩
  · exact ⟨Q, st_105 h k v hp⟩
  · exact ⟨Q, st_106 h k v hp⟩
  · exact ⟨Q, st_107 h k v hp⟩
  · exact ⟨Q, st_108 h k v hp⟩
  · exact ⟨Q, st_109 h k v hp⟩
  · exact ⟨Q, st_110 h k v hp⟩
  · exact ⟨Q, st_111 h k v hp⟩
  · exact ⟨Q, st_112 h k v hp⟩
  · exact ⟨Q, st_113 h k v hp⟩
  · exact ⟨Q, st_114 h k v hp⟩
  · exact ⟨Q, st_115 h k v hp⟩
  · exact ⟨Q, st_116 h k v hp⟩
  · exact ⟨Q, st_117 h k v hp⟩
  · exact ⟨Q, st_118 h k v hp⟩
  · exact st_119 h k v hp
  · exact ⟨Q, st_120 h k v hp⟩
  · exact st_121 h k v hp
  · exact ⟨Q, st_122 h k v hp⟩
  · exact ⟨Q, st_123 h k v hp⟩
  · exact ⟨Q, st_124 h k v hp⟩
  · exact ⟨Q, st_125 h k v hp⟩
  · exact ⟨Q, st_126 h k v hp⟩
  · exact ⟨Q, st_127 h k v hp⟩
  · exact ⟨Q, st_128 h k v hp⟩
  · exact ⟨Q, st_129 h k v hp⟩
  · exact ⟨Q, st_130 h k v hp⟩
  · exact ⟨Q, st_131 h k v hp⟩
  · exact ⟨Q, st_132 h k v hp⟩
  · exact ⟨Q, st_133 h k v hp⟩
  · exact ⟨Q, st_134 h k v hp⟩
  · exact ⟨Q, st_135 h k v hp⟩
  · have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; rw [progL_length]; omega
    exact ⟨Q, by simp only [step, hnone]; exact h⟩

/-- The invariant holds in every reachable state. -/
theorem inv_reach (hr : Reach prog (init n) s) : ∃ Q, Inv s Q := by
  induction hr with
  | refl => exact ⟨_, inv_init⟩
  | next i v _ ih => obtain ⟨Q, h⟩ := ih; exact inv_step h i v

/-! ## What callers read -/

/-- The invariant's lists are memory's. -/
theorem list_is {Q : Nat → List Nat} (h : Inv s Q) {c : Nat} {M : List Nat}
    (hc : Chain (Nxt s.g) (s.g "chead" c) M) : M = Q c :=
  Chain.unique (R := Nxt s.g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hc (h.chain c)

section thms
variable (hr : Reach prog (init n) s)
include hr

/-- A callout's function runs only past its deadline, on a callout
that is disarmed, off every list, and its CPU's, inside that CPU's
lock section. -/
theorem fn_due (k : Fin n) (hp : (s.cpu k).pc = 42) :
    s.g "dl" ((s.cpu k).l "rc") ≤ s.g "ticks" k.val ∧
    s.g "armed" ((s.cpu k).l "rc") = 0 ∧ s.g "ccpu" ((s.cpu k).l "rc") = k.val ∧
    (∀ c M, Chain (Nxt s.g) (s.g "chead" c) M → (s.cpu k).l "rc" ∉ M) ∧ inCrit (s.cpu k) := by
  obtain ⟨Q, h⟩ := inv_reach hr
  have hc := h.cpu k
  obtain ⟨p1, p2, -, p4⟩ := hc.pop (by omega)
  refine ⟨h.ids k ▸ hc.isDue (by omega), p4 (by omega), h.ids k ▸ p2, fun c M hM => ?_,
    Or.inl ⟨by omega, by omega⟩⟩
  rw [list_is h hM]; exact p1 c

/-- No two CPUs are at one callout's function. -/
theorem fn_alone (k k' : Fin n) (hp : (s.cpu k).pc = 42) (hp' : (s.cpu k').pc = 42)
    (he : (s.cpu k).l "rc" = (s.cpu k').l "rc") : k = k' := by
  obtain ⟨Q, h⟩ := inv_reach hr
  have h1 := ((h.cpu k).pop (by omega)).2.1
  have h2 := ((h.cpu k').pop (by omega)).2.1
  rw [he, h2, h.ids k, h.ids k'] at h1
  exact Fin.ext h1.symm

/-- A list is in deadline order, without repetition, of armed callouts
that name its CPU. -/
theorem listed (c : Nat) (M : List Nat) (hM : Chain (Nxt s.g) (s.g "chead" c) M) :
    M.Nodup ∧ SortedBy (s.g "dl") M ∧ ∀ x ∈ M, s.g "armed" x = 1 ∧ s.g "ccpu" x = c := by
  obtain ⟨Q, h⟩ := inv_reach hr
  rw [list_is h hM]
  exact ⟨h.nodup c, h.sorted c, h.mem c⟩

/-- An armed callout is on the list its cpu word names, or in the
window of the lock holder that is moving it. -/
theorem armed_listed (x : Nat) (hx : s.g "armed" x = 1) :
    (∃ M, Chain (Nxt s.g) (s.g "chead" (s.g "ccpu" x)) M ∧ x ∈ M) ∨ ∃ k, offWin (s.cpu k) x := by
  obtain ⟨Q, h⟩ := inv_reach hr
  rcases h.armedOn x hx with h1 | h1
  · exact Or.inl ⟨_, h.chain _, h1⟩
  · exact Or.inr h1

/-- `callout_cancel` is synchronous: where it returns (pc 133, its
lock released) the callout is disarmed, on no list, and no CPU has
popped it: its function is not running and will not run. -/
theorem cancel_sync (k : Fin n) (hp : (s.cpu k).pc = 133) :
    s.g "armed" ((s.cpu k).l "co") = 0 ∧
    (∀ c M, Chain (Nxt s.g) (s.g "chead" c) M → (s.cpu k).l "co" ∉ M) ∧
    ∀ j, ¬ popped (s.cpu j) ((s.cpu k).l "co") := by
  obtain ⟨Q, h⟩ := inv_reach hr
  obtain ⟨h1, h2⟩ := h.cancDone k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
    (Or.inr (Or.inl ⟨by omega, by omega⟩))
  refine ⟨h1, fun c M hM => ?_, h2⟩
  rw [list_is h hM]; exact h.unlisted h1 c

/-- `callout_set` never finds its callout armed: its panic is dead. -/
theorem set_unarmed (k : Fin n) : (s.cpu k).pc ≠ 67 := by
  obtain ⟨Q, h⟩ := inv_reach hr
  exact (h.cpu k).dead.1

/-- Two CPUs inside one list's lock section are one CPU. -/
theorem lock_exclusive (k k' : Fin n) (hk : inCrit (s.cpu k)) (hk' : inCrit (s.cpu k'))
    (hq : lq (s.cpu k) = lq (s.cpu k')) : k = k' := by
  obtain ⟨Q, h⟩ := inv_reach hr
  exact h.lock.mutex k k' hk hk' hq

end thms

/-! No `sorry` and no axiom beyond Lean's own beneath the theorems. -/

/-- info: 'Time.Callout.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach

/-- info: 'Time.Callout.fn_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fn_due

/-- info: 'Time.Callout.cancel_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_sync

end Time.Callout
