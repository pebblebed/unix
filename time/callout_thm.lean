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
  callout that is off every list and disarmed, named by its CPU's
  `crun`, and outside every lock section (before 2026-11-15: under
  its CPU's lock; PLAN.md, X12a (i)).
* `fn_alone`: no two CPUs have one callout popped at once (before:
  no two at one callout's function; the window is the wider one).
* `run_named`: a popped callout is named by its CPU's `crun` from
  the exchange to the clearing.
* `listed`: a listed callout is armed, names its list's CPU, and the
  list is in deadline order without repetition.
* `armed_listed`: an armed callout is on the list its cpu word names,
  or in the window of the lock holder that is moving it.
* `cancel_sync`: when `callout_cancel` returns the callout is
  disarmed, on no list, and no CPU is at its function or about to be
  (the statement as it was; `popped` now reaches past the lock's
  release to the clearing of `crun`, and the proof is the cancel's
  reading of that word, `Inv.no_run`, where it was the lock).
* `cancel_round`: at the test that sends a cancel round the callout
  is disarmed, and if `crun` did not name it no CPU has it popped.
* `set_fresh`: a re-arm stores into a callout that is disarmed and
  that no CPU has popped: no function of an earlier arming is
  running, given what the test gives (the owner arms after a cancel
  that returned).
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

theorem progL_length : progL.length = 152 := by rfl

/-- Every step keeps the invariant. -/
theorem inv_step {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) :
    ∃ Q', Inv (step prog s k v) Q' := by
  pc_cases (s.cpu k).pc : 152 with hp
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
  · exact ⟨Q, st_89 h k v hp⟩
  · exact ⟨Q, st_90 h k v hp⟩
  · exact ⟨Q, st_91 h k v hp⟩
  · exact ⟨Q, st_92 h k v hp⟩
  · exact ⟨Q, st_93 h k v hp⟩
  · exact ⟨Q, st_94 h k v hp⟩
  · exact ⟨Q, st_95 h k v hp⟩
  · exact ⟨Q, st_96 h k v hp⟩
  · exact st_97 h k v hp
  · exact ⟨Q, st_98 h k v hp⟩
  · exact st_99 h k v hp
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
  · exact ⟨Q, st_119 h k v hp⟩
  · exact ⟨Q, st_120 h k v hp⟩
  · exact ⟨Q, st_121 h k v hp⟩
  · exact ⟨Q, st_122 h k v hp⟩
  · exact ⟨Q, st_123 h k v hp⟩
  · exact ⟨Q, st_124 h k v hp⟩
  · exact ⟨Q, st_125 h k v hp⟩
  · exact ⟨Q, st_126 h k v hp⟩
  · exact ⟨Q, st_127 h k v hp⟩
  · exact ⟨Q, st_128 h k v hp⟩
  · exact ⟨Q, st_129 h k v hp⟩
  · exact st_130 h k v hp
  · exact ⟨Q, st_131 h k v hp⟩
  · exact st_132 h k v hp
  · exact ⟨Q, st_133 h k v hp⟩
  · exact ⟨Q, st_134 h k v hp⟩
  · exact ⟨Q, st_135 h k v hp⟩
  · exact ⟨Q, st_136 h k v hp⟩
  · exact ⟨Q, st_137 h k v hp⟩
  · exact ⟨Q, st_138 h k v hp⟩
  · exact ⟨Q, st_139 h k v hp⟩
  · exact ⟨Q, st_140 h k v hp⟩
  · exact ⟨Q, st_141 h k v hp⟩
  · exact ⟨Q, st_142 h k v hp⟩
  · exact ⟨Q, st_143 h k v hp⟩
  · exact ⟨Q, st_144 h k v hp⟩
  · exact ⟨Q, st_145 h k v hp⟩
  · exact ⟨Q, st_146 h k v hp⟩
  · exact ⟨Q, st_147 h k v hp⟩
  · exact ⟨Q, st_148 h k v hp⟩
  · exact ⟨Q, st_149 h k v hp⟩
  · exact ⟨Q, st_150 h k v hp⟩
  · exact ⟨Q, st_151 h k v hp⟩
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
that is disarmed, off every list, and its CPU's, named by that CPU's
`crun`, and outside every lock section: the list's lock is released
and the mask restored before the call (pcs 48 to 50). -/
theorem fn_due (k : Fin n) (hp : (s.cpu k).pc = 52) :
    s.g "dl" ((s.cpu k).l "rc") ≤ s.g "ticks" k.val ∧
    s.g "armed" ((s.cpu k).l "rc") = 0 ∧ s.g "ccpu" ((s.cpu k).l "rc") = k.val ∧
    (∀ c M, Chain (Nxt s.g) (s.g "chead" c) M → (s.cpu k).l "rc" ∉ M) ∧
    s.g "crun" k.val = (s.cpu k).l "rc" ∧ ¬ holding (s.cpu k) := by
  obtain ⟨Q, h⟩ := inv_reach hr
  have hc := h.cpu k
  have hat : popAt (s.cpu k) := Or.inr (Or.inr (Or.inl hp))
  obtain ⟨p1, p2, -, p4⟩ := hc.pop hat
  refine ⟨h.ids k ▸ hc.isDue (Or.inr (Or.inr (Or.inr (Or.inl hat)))), p4 (by omega), h.ids k ▸ p2,
    fun c M hM => ?_, h.ids k ▸ hc.run hat (by omega) (by omega), by unfold holding; omega⟩
  rw [list_is h hM]; exact p1 c

/-- No two CPUs have one callout popped at once: from the unlink to
the clearing of `crun`, the function's call between them. -/
theorem fn_alone (k k' : Fin n) (x : Nat) (hp : popped (s.cpu k) x) (hp' : popped (s.cpu k') x) :
    k = k' := by
  obtain ⟨Q, h⟩ := inv_reach hr
  have h1 := ((h.cpu k).pop hp.2).2.1
  have h2 := ((h.cpu k').pop hp'.2).2.1
  rw [hp.1] at h1; rw [hp'.1, h1, h.ids k, h.ids k'] at h2
  exact Fin.ext h2

/-- While a timer thread has a callout popped past its exchange (43
on: the rest of the section, the release, the call, to the clearing
exchange at 53) its CPU's `crun` names the callout. This is what
`callout_cancel` reads under the list's lock. -/
theorem run_named (k : Fin n) (x : Nat) (hp : popped (s.cpu k) x) (h41 : (s.cpu k).pc ≠ 41)
    (h42 : (s.cpu k).pc ≠ 42) : s.g "crun" k.val = x := by
  obtain ⟨Q, h⟩ := inv_reach hr
  rw [← hp.1]; exact h.ids k ▸ (h.cpu k).run hp.2 h41 h42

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

/-- `callout_cancel` is synchronous: where it returns (pc 149, its
lock released) the callout is disarmed, on no list, and no CPU has it
popped: its function is not running and will not run. The function
runs outside the list's lock, so this is the cancel's own wait: it
goes round while the arming CPU's `crun` names its callout. -/
theorem cancel_sync (k : Fin n) (hp : (s.cpu k).pc = 149) :
    s.g "armed" ((s.cpu k).l "co") = 0 ∧
    (∀ c M, Chain (Nxt s.g) (s.g "chead" c) M → (s.cpu k).l "co" ∉ M) ∧
    ∀ j, ¬ popped (s.cpu j) ((s.cpu k).l "co") := by
  obtain ⟨Q, h⟩ := inv_reach hr
  obtain ⟨h1, h2⟩ := h.cancDone k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (Or.inr (Or.inl hp))
  refine ⟨h1, fun c M hM => ?_, h2⟩
  rw [list_is h hM]; exact h.unlisted h1 c

/-- What a cancel that goes round has seen: at the test that sends it
round (pc 142, inside the section of the arming CPU's lock, the word
just read) the callout is disarmed, and if the word does not name it
no CPU has it popped. So a round is made only while a function may
still be running, and the cancel leaves the loop by its own reading,
not by a count. -/
theorem cancel_round (k : Fin n) (hp : (s.cpu k).pc = 142) :
    s.g "armed" ((s.cpu k).l "co") = 0 ∧
    ((s.cpu k).l "rn" ≠ (s.cpu k).l "co" → ∀ j, ¬ popped (s.cpu j) ((s.cpu k).l "co")) := by
  obtain ⟨Q, h⟩ := inv_reach hr
  refine ⟨(h.cpu k).cA0 (by omega), fun hne => ?_⟩
  exact (h.cancDone k _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hne⟩))))).2

/-- A re-arm: where `callout_set` stores into its callout (to pc 83,
the arming store) the callout is disarmed and no CPU has it popped.
The owner arms only what it knows unarmed, and it knows that from a
cancel that returned: so no function of an earlier arming is running
when the callout is armed again. -/
theorem set_fresh (k : Fin n) (hlo : 63 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc ≤ 83) :
    s.g "armed" ((s.cpu k).l "co") = 0 ∧ ∀ j, ¬ popped (s.cpu j) ((s.cpu k).l "co") := by
  obtain ⟨Q, h⟩ := inv_reach hr
  exact h.setFresh k _ ⟨rfl, Or.inr ⟨hlo, by omega⟩⟩ hhi

/-- `callout_set` never finds its callout armed: its panic is dead. -/
theorem set_unarmed (k : Fin n) : (s.cpu k).pc ≠ 75 := by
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
