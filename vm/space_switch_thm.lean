-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_switch_step

/-!
# vm/space_switch_thm.lean

What vm/space_switch.lean's program does, read off its invariant
(PLAN.md, v7c, step 2). Of every state a run under the interrupt
discipline reaches (`IReach masked`: the switch masked, a stub
starting only where its thread level is unmasked), with `n ≤ 4096`
CPUs:

* `evicted`: once thread level `r`'s eviction of its space `S` has
  returned (pcs 86 to 94: the destroy's check and the ghost mark), no
  CPU has to do with `S`. No bit of `S`'s mask is set, no CPU has `S`
  as CR3 or as ccb.space, and neither level of any CPU is in a switch
  to or from `S` (from the read of ccb.space to the leave's exchange,
  the last instruction that names the old space). This is
  vm/space_evict.lean's `evicted`, of the program an instruction a
  step, the mask's read a cell at a time and the handler interleaved
  with every other CPU.
* `mask_empty`: the first of those alone, what `space_destroy_check`
  reads.
* `check_dead`: no agent is ever at pc 90, the destroy's panic.

What these assume is in vm/space_switch.lean's head: the cross-call
as its interface (`owe`), one thread a space (the callers' proviso as
the test's token), sequential consistency. Owed: the mask-off program
reaching the panic as a schedule of this text (the protocol's is
vm/space_evict.lean's `unmasked_refuted` and `unmasked_owes`, and
this text's is vm/space_evict_sim.py's `mutant` and `directed`: the
loops to MAX_CPUS make a schedule here some tens of thousands of
steps); the same after the destroy for ever (the ghost `gone`); the
x86-TSO form; the join with concurrency/xcall2.lean's program.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Switch
open Model

variable {n : Nat}

/-- A level is in a copy of the switch (at `base`) that has to do
with `S`: from after the read of ccb.space to the leave's exchange,
with `S` its target or the space it came from. -/
def InSw (A : Cpu) (base S : Nat) : Prop :=
  base + 2 ≤ A.pc ∧ A.pc ≤ base + 7 ∧ (A.l "T" = S ∨ A.l "old" = S)

/-- CPU `c` has to do with space `S`. -/
def Touches (s : Sys (n + n)) (S : Nat) (c : Fin n) : Prop :=
  s.g "cpus" (S * 4096 + c.val) ≠ 0 ∨ s.g "cr3" c.val = S ∨ s.g "space" c.val = S ∨
  InSw (s.cpu (thr c)) 27 S ∨ InSw (s.cpu (thr c)) 65 S ∨ InSw (s.cpu (stub c)) 105 S

/-- After the wait, no bit of the space's mask is set. -/
theorem Inv.row_zero (hn : n ≤ 4096) {s : Sys (n + n)} (h : Inv s) (r : Fin n)
    (h1 : 86 ≤ (s.cpu (thr r)).pc) (h2 : (s.cpu (thr r)).pc ≤ 94) (d : Fin n) :
    s.g "cpus" ((s.cpu (thr r)).l "S" * 4096 + d.val) = 0 := by
  refine Decidable.byContradiction (fun hc => ?_)
  have hS := (h.thrs r).sN (by omega) h2
  have hpu := (h.evs r).pu (by omega) h2 d.val d.isLt hc
  have hsf := (h.evs r).sf (by omega) h2
  have hwt := (h.evs r).wt (by omega) h2 d.val d.isLt
  simp only [pf, wf] at hpu hwt
  have e1 : ¬ (s.cpu (thr r)).pc ≤ 51 := by omega
  have e2 : ¬ (s.cpu (thr r)).pc ≤ 55 := by omega
  have e3 : ¬ (s.cpu (thr r)).pc ≤ 57 := by omega
  have e4 : ¬ (s.cpu (thr r)).pc = 58 := by omega
  have e5 : ¬ (s.cpu (thr r)).pc ≤ 77 := by omega
  have e6 : ¬ (s.cpu (thr r)).pc ≤ 83 := by omega
  have e7 : ¬ (s.cpu (thr r)).pc = 84 := by omega
  have e8 : ¬ (s.cpu (thr r)).pc = 85 := by omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, ite_false] at hpu hwt
  have hw := hwt (by have := d.isLt; omega)
  rcases hpu with hpu | hpu | hpu
  · have := d.isLt; omega
  · rw [hpu] at hc; exact hc hsf
  · omega

/-- The space of an eviction in flight is two or more, and its thread
is the initiator's. -/
theorem Inv.ev_own {s : Sys (n + n)} (h : Inv s) (r : Fin n)
    (h1 : 43 ≤ (s.cpu (thr r)).pc) (h2 : (s.cpu (thr r)).pc ≤ 94) :
    s.g "own" ((s.cpu (thr r)).l "S") = r.val + 1 ∧ 2 ≤ (s.cpu (thr r)).l "S" :=
  (h.thrs r).hold _ ⟨(h.thrs r).sN h1 h2, Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl⟩)))⟩

/-- A column with the two bits of a switch, neither the space's. -/
theorem two_not {g : Store} {c T old S : Nat} (h2 : Two g c T old) (hS : 1 ≤ S)
    (hz : g "cpus" (S * 4096 + c) = 0) : S ≠ old ∧ S ≠ T := by
  have := h2 S hS
  rw [hz] at this
  by_cases e : S = old ∨ S = T
  · simp [e] at this
  · exact ⟨fun a => e (Or.inl a), fun a => e (Or.inr a)⟩

/-- When the eviction of `S` has returned, no CPU has to do with
`S`. -/
theorem evicted (hn : n ≤ 4096) {s : Sys (n + n)} (hr : IReach masked s) (r : Fin n)
    (h1 : 86 ≤ (s.cpu (thr r)).pc) (h2 : (s.cpu (thr r)).pc ≤ 94) (c : Fin n) :
    ¬ Touches s ((s.cpu (thr r)).l "S") c := by
  have h := IReach.inv hn hr
  have hz := h.row_zero hn r h1 h2 c
  obtain ⟨hown, hS2⟩ := h.ev_own r (by omega) h2
  have kT := h.thrs c
  have kS := h.stubs c
  have kP := h.pairs c
  -- the thread level's target in the copy's switch is not `S`
  have hTE : 27 ≤ (s.cpu (thr c)).pc → (s.cpu (thr c)).pc ≤ 36 →
      (s.cpu (thr c)).l "T" ≠ (s.cpu (thr r)).l "S" := by
    intro a b e
    have hatt := kT.attN (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hc := (kT.hold _ ⟨hatt, Or.inl rfl⟩).1
    rw [← kT.tE a b, e, hown] at hc
    have hcr : c = r := Fin.ext (by omega)
    subst hcr; omega
  have hdisc := kP.disc
  simp only [masked] at hdisc
  by_cases hI : 109 ≤ (s.cpu (stub c)).pc ∧ (s.cpu (stub c)).pc ≤ 112
  · -- the stub in its switch's middle
    have hm := hdisc (by omega)
    have hsw := kS.okI
    have ht := kS.tI (by omega) (by omega)
    have key : s.g "space" c.val ≠ (s.cpu (thr r)).l "S" ∧ s.g "cr3" c.val ≠ (s.cpu (thr r)).l "S" ∧
        (s.cpu (thr r)).l "S" ≠ (s.cpu (stub c)).l "old" := by
      have hk : (s.cpu (stub c)).pc - 105 = 4 ∨ (s.cpu (stub c)).pc - 105 = 5 ∨
          (s.cpu (stub c)).pc - 105 = 6 ∨ (s.cpu (stub c)).pc - 105 = 7 := by omega
      rcases hk with hk | hk | hk | hk
      · obtain ⟨a, b, t2⟩ := hsw.o4 hk
        have := two_not t2 (by omega) hz; omega
      · obtain ⟨a, b, t2⟩ := hsw.o5 hk
        have := two_not t2 (by omega) hz; omega
      · obtain ⟨a, b, t2⟩ := hsw.o67 (Or.inl hk)
        have := two_not t2 (by omega) hz; omega
      · obtain ⟨a, b, t2⟩ := hsw.o67 (Or.inr hk)
        have := two_not t2 (by omega) hz; omega
    rintro (a | a | a | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, e⟩)
    · exact a hz
    · exact key.2.1 a
    · exact key.1 a
    · omega
    · omega
    · omega
  by_cases hE : 31 ≤ (s.cpu (thr c)).pc ∧ (s.cpu (thr c)).pc ≤ 34
  · have hB : (s.cpu (stub c)).pc = 0 := Decidable.byContradiction (fun e => hdisc e (by omega))
    have hsw := kT.okE
    have ht := hTE (by omega) (by omega)
    have key : s.g "space" c.val ≠ (s.cpu (thr r)).l "S" ∧ s.g "cr3" c.val ≠ (s.cpu (thr r)).l "S" ∧
        (s.cpu (thr r)).l "S" ≠ (s.cpu (thr c)).l "old" := by
      have hk : (s.cpu (thr c)).pc - 27 = 4 ∨ (s.cpu (thr c)).pc - 27 = 5 ∨
          (s.cpu (thr c)).pc - 27 = 6 ∨ (s.cpu (thr c)).pc - 27 = 7 := by omega
      rcases hk with hk | hk | hk | hk
      · obtain ⟨a, b, t2⟩ := hsw.o4 hk
        have := two_not t2 (by omega) hz; omega
      · obtain ⟨a, b, t2⟩ := hsw.o5 hk
        have := two_not t2 (by omega) hz; omega
      · obtain ⟨a, b, t2⟩ := hsw.o67 (Or.inl hk)
        have := two_not t2 (by omega) hz; omega
      · obtain ⟨a, b, t2⟩ := hsw.o67 (Or.inr hk)
        have := two_not t2 (by omega) hz; omega
    rintro (a | a | a | ⟨a, b, e⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩)
    · exact a hz
    · exact key.2.1 a
    · exact key.1 a
    · omega
    · omega
    · omega
  by_cases hSc : 69 ≤ (s.cpu (thr c)).pc ∧ (s.cpu (thr c)).pc ≤ 72
  · have hB : (s.cpu (stub c)).pc = 0 := Decidable.byContradiction (fun e => hdisc e (by omega))
    have hsw := kT.okS
    have ht := kT.tS (by omega) (by omega)
    have key : s.g "space" c.val ≠ (s.cpu (thr r)).l "S" ∧ s.g "cr3" c.val ≠ (s.cpu (thr r)).l "S" ∧
        (s.cpu (thr r)).l "S" ≠ (s.cpu (thr c)).l "old" := by
      have hk : (s.cpu (thr c)).pc - 65 = 4 ∨ (s.cpu (thr c)).pc - 65 = 5 ∨
          (s.cpu (thr c)).pc - 65 = 6 ∨ (s.cpu (thr c)).pc - 65 = 7 := by omega
      rcases hk with hk | hk | hk | hk
      · obtain ⟨a, b, t2⟩ := hsw.o4 hk
        have := two_not t2 (by omega) hz; omega
      · obtain ⟨a, b, t2⟩ := hsw.o5 hk
        have := two_not t2 (by omega) hz; omega
      · obtain ⟨a, b, t2⟩ := hsw.o67 (Or.inl hk)
        have := two_not t2 (by omega) hz; omega
      · obtain ⟨a, b, t2⟩ := hsw.o67 (Or.inr hk)
        have := two_not t2 (by omega) hz; omega
    rintro (a | a | a | ⟨a, b, _⟩ | ⟨a, b, e⟩ | ⟨a, b, _⟩)
    · exact a hz
    · exact key.2.1 a
    · exact key.1 a
    · omega
    · omega
    · omega
  · -- outside every switch's middle: the column has one bit, at ccb.space
    have hout := kP.okO (by omega) (by omega) (by omega)
    have hsp : s.g "space" c.val ≠ (s.cpu (thr r)).l "S" := by
      intro e
      have := hout.2 _ (show 1 ≤ (s.cpu (thr r)).l "S" by omega)
      rw [hz, e] at this; simp at this
    rintro (a | a | a | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩)
    · exact a hz
    · rw [hout.1] at a; exact hsp a
    · exact hsp a
    · have ho := kT.okE.o23 (by omega)
      have ht := hTE (by omega) (by omega)
      omega
    · have ho := kT.okS.o23 (by omega)
      have ht := kT.tS (by omega) (by omega)
      omega
    · have ho := kS.okI.o23 (by omega)
      have ht := kS.tI (by omega) (by omega)
      omega

/-- What the destroy's check reads: the mask is empty. -/
theorem mask_empty (hn : n ≤ 4096) {s : Sys (n + n)} (hr : IReach masked s) (r : Fin n)
    (h1 : 86 ≤ (s.cpu (thr r)).pc) (h2 : (s.cpu (thr r)).pc ≤ 94) (c : Fin n) :
    s.g "cpus" ((s.cpu (thr r)).l "S" * 4096 + c.val) = 0 :=
  (IReach.inv hn hr).row_zero hn r h1 h2 c

/-- The destroy's panic is never reached. -/
theorem check_dead (hn : n ≤ 4096) {s : Sys (n + n)} (hr : IReach masked s) (a : Fin (n + n)) :
    (s.cpu a).pc ≠ 90 := by
  have h := IReach.inv hn hr
  rcases thr_or_stub a with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact (h.evs c).dead
  · have := (h.stubs c).at_; omega

/-- info: 'VM.Switch.evicted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evicted

/-- info: 'VM.Switch.check_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_dead

end VM.Switch
