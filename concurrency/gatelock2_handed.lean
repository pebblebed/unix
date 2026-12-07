-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_hold
import concurrency.gatelock2_ws

/-!
# concurrency/gatelock2_handed.lean

The first three statements of concurrency/gatelock2_ws.lean, of
concurrency/gatelock2.lean's listing, on every state and step
reached on at most 8 CPUs under SC (Linear PEB-1144).

* `waiter_handed` (W1): a sleeper that has lost and is off the
  queue has the gate, or the release that popped it holds the gate
  and has it in hand.
* `waiter_wakes` (W2): it leaves its sleep only holding the gate.
* `waiter_exit` (W3): its wait ends only by its own
  compare-and-swap of the owner word, which wins.
* `wk_is_t`, `inHand_popped`: the thread `inHand` reads off a
  release (`wk` on 496 to 503, `t` elsewhere on 485 to 543) is the
  thread that release popped at 484, concurrency/gatelock2_sleep.lean's
  `pT`.

W1 is an invariant of its own (`HandInv`), stated of a sleeper from
its enrolment on (57 to 250), which is wider than `LostAsleep`. It
is made by the pop's clear of the `on` word (484), where the release
holds the gate (gatelock2_gate.lean, `hgK`); kept by the release to
its hand-off (543), which it reaches because the popped thread's
`lost` word, read at 541, is the thread's own to write and the
thread is asleep; and kept after the hand-off because no other
thread writes a gate it does not hold or a gate that is taken.

W2 adds the sleeper's side: a thread that reads its state not
blocked is off the queue and not blocked (`st_on`), and a thread in
a release's hand is blocked (`popped`), so it has been handed.

W3 adds whom a gate names (gatelock2_hold.lean, `gate_back`): a
thread whose gate it is, the lock not owned and the thread short of
its taking, is in the acquire of THAT lock, at its end or just
woken, where its next steps lead to the one compare-and-swap.

NOT SAID: that the sleeper is ever popped, or how long it waits;
anything of a sleeper whose `lost` word is clear.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n}

/-! ## Who writes the four words -/

set_option maxRecDepth 100000 in
theorem ownerWTbl : allPcs progL.1 598 (fun p => p == 254 || p == 271)
    (fun _ ins => ins.keepsW "owner") = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lostWTbl : allPcs progL.1 598 (fun p => p == 54)
    (fun _ ins => ins.keepsW "lost") = true := by decide +kernel

theorem gwF {p : Nat}
    (h : ¬ (p = 22 ∨ p = 48 ∨ p = 275 ∨ p = 307 ∨ p = 465 ∨ p = 543 ∨ p = 545)) :
    (p == 22 || p == 48 || p == 275 || p == 307 || p == 465 || p == 543 || p == 545) = false := by
  cases hx : (p == 22 || p == 48 || p == 275 || p == 307 || p == 465 || p == 543 || p == 545) with
  | false => rfl
  | true => exact absurd (by simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx) h

theorem owF {p : Nat} (h : ¬ (p = 254 ∨ p = 271)) : (p == 254 || p == 271) = false := by
  cases hx : (p == 254 || p == 271) with
  | false => rfl
  | true => exact absurd (by simpa [Bool.or_eq_true, beq_iff_eq] using hx) h

theorem onF {p : Nat} (h : ¬ (p = 56 ∨ p = 484)) : (p == 56 || p == 484) = false := by
  cases hx : (p == 56 || p == 484) with
  | false => rfl
  | true => exact absurd (by simpa [Bool.or_eq_true, beq_iff_eq] using hx) h

theorem loF {p : Nat} (h : p ≠ 54) : (p == 54) = false := by
  cases hx : (p == 54) with
  | false => rfl
  | true => exact absurd (by simpa using hx) h

/-- Into the block path (57 to 250) only from the enrolment (56)
or from inside, and `l` is not assigned on the way. -/
def bOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q =>
    !rg 57 250 q || (rg 56 250 p && ins.def? != some "l")

set_option maxRecDepth 100000 in
theorem tblB : allPcs progL.1 598 (fun _ => false) bOK = true := by decide +kernel

/-- From the block path past the link (95 to 250) only on, or out
by the sleep loop's test (247 to 251); `l` is kept. -/
def fOKw (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.def? != some "l" && (ins.nextPcs p).all fun q =>
    rg 95 250 q || (p == 247 && q == 251)

set_option maxRecDepth 100000 in
theorem tblFw : allPcs progL.1 598 (fun p => !rg 95 250 p) fOKw = true := by decide +kernel

/-- A release with a popped thread in hand goes on to its hand-off:
`l` is kept, and the popped thread's name, in `wk` from 495 to 503
and in `t` outside 496 to 503. -/
def hOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.def? != some "l" && (ins.nextPcs p).all fun q =>
    rg 485 541 q && (!rg 495 503 q || (rg 495 503 p && ins.def? != some "wk")) &&
    (rg 496 503 q || (!rg 496 503 p && ins.def? != some "t"))

set_option maxRecDepth 100000 in
theorem tblH : allPcs progL.1 598 (fun p => !(rg 485 539 p && p != 494 && p != 503)) hOK = true := by
  decide +kernel

/-- Where a holder short of its taking stands, its steps stay short
of it or at it. -/
def acqOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => decide (q ≤ 254)

set_option maxRecDepth 100000 in
theorem tblA' : allPcs progL.1 598
    (fun p => !(rg 21 25 p || rg 49 53 p || rg 246 253 p)) acqOK = true := by decide +kernel

theorem step_own (k : Fin n) (v : Nat) {ins : Instr}
    (hi : prog[(s.cpu k).pc]? = some ins) (he : execOK ins = true) :
    (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
  rw [step_execOK hi he]; exact upd_same _ _ _

theorem step_big (k : Fin n) (v : Nat) (h : 598 ≤ (s.cpu k).pc) : step prog s k v = s :=
  step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)

/-! ## The invariant -/

/-- Thread `w` has lost, is in its block path on `l` from its
enrolment on, and is off the queue. -/
def LostOff (s : Sys n) (l : Nat) (w : Fin n) : Prop :=
  (s.cpu w).l "l" = l ∧ 57 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 250 ∧
    s.g "lost" (w.val + 1) ≠ 0 ∧ s.g "on" (w.val + 1) = 0

/-- A release has popped thread `τ` of `l` and not yet written the
gate; at its test of the popped thread's `lost` word (542) it has
read the word set. -/
def handP (c : Cpu) (τ l : Nat) : Prop :=
  484 < c.pc ∧ c.pc ≤ 543 ∧ c.l "l" = l ∧
    ((495 ≤ c.pc ∧ c.pc ≤ 503) → c.l "wk" = τ) ∧
    (¬ (496 ≤ c.pc ∧ c.pc ≤ 503) → c.l "t" = τ) ∧
    (c.pc = 542 → c.l "ro" ≠ 0)

/-- **W1 as an invariant.** -/
def HandInv (s : Sys n) : Prop :=
  ∀ (w : Fin n) (l : Nat), LostOff s l w →
    Handed s l w ∨ ∃ r : Fin n, handP (s.cpu r) (w.val + 1) l ∧
      s.g "gate" l = r.val + 1 ∧ s.g "owner" l = 0

theorem handP_inHand {c : Cpu} {τ l : Nat} (h : handP c τ l) : inHand c τ l := by
  obtain ⟨a, b, e, hw, ht, -⟩ := h
  refine ⟨a, b, e, ?_⟩
  by_cases hr : 496 ≤ c.pc ∧ c.pc ≤ 503
  · exact Or.inl ⟨hr, hw (by omega)⟩
  · exact Or.inr ⟨hr, ht hr⟩

theorem handP_pT {c : Cpu} {τ l : Nat} (h : handP c τ l) : popP c.pc ∧ pT c = τ := by
  obtain ⟨a, b, -, hw, ht, -⟩ := h
  refine ⟨by unfold popP; omega, ?_⟩
  unfold pT
  split
  · rename_i hr; exact hw hr
  · rename_i hr; exact ht (by omega)

/-! ## Another thread's step keeps a gate that names a thread -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- A gate that names thread `x`, its lock not owned, is not written
by another thread's step, and the lock is not taken by it: a gate is
written by its holder alone or where it is free, and the owner word
by the gate's holder alone. -/
theorem gate_frame (hr : Reach prog (init n) s) {x k : Fin n} (hkx : k ≠ x) {l : Nat} (v : Nat)
    (hg : s.g "gate" l = x.val + 1) (ho : s.g "owner" l = 0) :
    (step prog s k v).g "gate" l = x.val + 1 ∧ (step prog s k v).g "owner" l = 0 := by
  have hI := inv_reach hr
  have hG := ginv_reach hr
  have hidk := hI.ids k
  have hne : ∀ {y : Nat}, s.g "gate" y = (s.cpu k).id + 1 → y ≠ l := fun a e => by
    rw [e, hg, hidk] at a; exact hkx (Fin.ext (by omega))
  constructor
  · cases hx : ((s.cpu k).pc == 22 || (s.cpu k).pc == 48 || (s.cpu k).pc == 275 ||
        (s.cpu k).pc == 307 || (s.cpu k).pc == 465 || (s.cpu k).pc == 543 ||
        (s.cpu k).pc == 545) with
    | false => rw [step_keeps_w gateWTbl k v hx l]; exact hg
    | true =>
      have hx' : (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 275 ∨
          (s.cpu k).pc = 307 ∨ (s.cpu k).pc = 465 ∨ (s.cpu k).pc = 543 ∨ (s.cpu k).pc = 545 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      have hcas : ∀ (hp : (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 307),
          (s.cpu k).l "l" = l → s.g "gate" ((s.cpu k).l "l") ≠ 0 := fun _ e => by
        rw [e, hg]; omega
      rcases hx' with hp | hp | hp | hp | hp | hp | hp
      · by_cases e : (s.cpu k).l "l" = l
        · have h0 := hcas (Or.inl hp) e
          step_simp hp prog_eq; simp [h0, hg]
        · step_simp hp prog_eq
          by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0 <;> simp [h0, Store.set_def, Ne.symm e, hg]
      · by_cases e : (s.cpu k).l "l" = l
        · have h0 := hcas (Or.inr (Or.inl hp)) e
          step_simp hp prog_eq; simp [h0, hg]
        · step_simp hp prog_eq
          by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0 <;> simp [h0, Store.set_def, Ne.symm e, hg]
      · have e := hne ((hG.cpu k).gateR (by omega)).1
        step_simp hp prog_eq; simp [Store.set_def, Ne.symm e, hg]
      · by_cases e : (s.cpu k).l "l" = l
        · have h0 := hcas (Or.inr (Or.inr hp)) e
          step_simp hp prog_eq; simp [h0, hg]
        · step_simp hp prog_eq
          by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0 <;> simp [h0, Store.set_def, Ne.symm e, hg]
      · have e := hne ((hG.cpu k).gateS (by omega) ((hG.cpu k).hgP (by omega))).1
        step_simp hp prog_eq; simp [Store.set_def, Ne.symm e, hg]
      · have e := hne ((hG.cpu k).gateS (by omega) ((hG.cpu k).hgP (by omega))).1
        step_simp hp prog_eq; simp [Store.set_def, Ne.symm e, hg]
      · have e := hne ((hG.cpu k).gateS (by omega) ((hG.cpu k).hgP (by omega))).1
        step_simp hp prog_eq; simp [Store.set_def, Ne.symm e, hg]
  · cases hx : ((s.cpu k).pc == 254 || (s.cpu k).pc == 271) with
    | false => rw [step_keeps_w ownerWTbl k v hx l]; exact ho
    | true =>
      have hx' : (s.cpu k).pc = 254 ∨ (s.cpu k).pc = 271 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using hx
      rcases hx' with hp | hp
      · obtain ⟨a, h0⟩ := (hG.cpu k).gateH (by omega)
        have e := hne a
        step_simp hp prog_eq; simp [h0, Store.set_def, Ne.symm e, ho]
      · by_cases e : l = (s.cpu k).l "l"
        · step_simp hp prog_eq; simp [Store.set_def, e]
        · step_simp hp prog_eq; simp [Store.set_def, e, ho]

/-! ## The release's own steps, a thread in hand -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The release goes on to its hand-off with the thread in hand. -/
theorem hand_own (hr : Reach prog (init n) s) {r : Fin n} (v : Nat) {τ l : Nat}
    (hh : handP (s.cpu r) τ l) (hlost : s.g "lost" τ ≠ 0) (h543 : (s.cpu r).pc ≠ 543) :
    handP ((step prog s r v).cpu r) τ l := by
  have hG := ginv_reach hr
  obtain ⟨a, b, e, hw, ht, hro⟩ := hh
  by_cases htab : (485 ≤ (s.cpu r).pc ∧ (s.cpu r).pc ≤ 539) ∧ (s.cpu r).pc ≠ 494 ∧
      (s.cpu r).pc ≠ 503
  · obtain ⟨ins, hi, ho⟩ := allPcs_get tblH (p := (s.cpu r).pc) (by omega)
      (by simp [rg] <;> omega)
    rw [← progL.2] at hi
    simp only [hOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at ho
    obtain ⟨⟨he, hd⟩, hnx⟩ := ho
    rw [step_own r v hi he]
    have hq := hnx _ (Wait.exec_pc_mem s.g (s.cpu r) v ins)
    simp only [rg, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, bne_iff_ne, ne_eq] at hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
    have hl := exec_frame s.g (s.cpu r) v ins
    refine ⟨by omega, by omega, by rw [hl _ hd]; exact e, fun hA => ?_, fun hB => ?_,
      fun h542 => by omega⟩
    · rcases hq2 with hq2 | hq2
      · omega
      · rw [hl _ hq2.2]; exact hw hq2.1
    · rcases hq3 with hq3 | hq3
      · omega
      · rw [hl _ hq3.2]; exact ht hq3.1
  have hcases : (s.cpu r).pc = 494 ∨ (s.cpu r).pc = 503 ∨ (s.cpu r).pc = 540 ∨
      (s.cpu r).pc = 541 ∨ (s.cpu r).pc = 542 := by omega
  rcases hcases with hp | hp | hp | hp | hp
  · have h1 := ht (by omega)
    step_simp hp prog_eq
    simp [handP, upd_apply, e, h1]
  · have h1 := hw (by omega)
    step_simp hp prog_eq
    simp [handP, upd_apply, e, h1]
  · have h1 := ht (by omega)
    have hg := (hG.cpu r).hgK (by omega)
    step_simp hp prog_eq
    simp [handP, upd_apply, e, h1, hg]
  · have h1 := ht (by omega)
    step_simp hp prog_eq
    simp [handP, upd_apply, e, h1, hlost]
  · have h1 := ht (by omega)
    have h2 := hro hp
    step_simp hp prog_eq
    simp [handP, upd_apply, e, h1, h2]

/-! ## One step -/

theorem own_back (k : Fin n) (v : Nat)
    (hq : 57 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 250) :
    (56 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 250) ∧
      ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_big k v hN'] at hq; omega
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblB (p := (s.cpu k).pc) (by omega) rfl
  rw [← progL.2] at hi
  simp only [bOK, Bool.and_eq_true, List.all_eq_true] at ho
  obtain ⟨he, hnx⟩ := ho
  rw [step_own k v hi he] at hq ⊢
  have h1 := hnx _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  simp only [rg, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_false_iff_not, bne_iff_ne, ne_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd hq h1
  · exact ⟨h1.1, exec_frame s.g (s.cpu k) v ins "l" h1.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem on_56 (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56) :
    (step prog s k v).g "on" (k.val + 1) ≠ 0 := by
  have hI := inv_reach hr
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (hI.cpu k).selfId (by omega)
  have hl := (hI.cpu k).lRange (by omega)
  have hidk := hI.ids k
  step_simp hp prog_eq
  simp [Store.set_def, hself, hidk]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Another thread's step leaves a thread's `lost` word, and its
`on` word unless it is the pop of that thread. -/
theorem words_other (hr : Reach prog (init n) s) {k w : Fin n} (hkw : k ≠ w) (v : Nat) :
    (step prog s k v).g "lost" (w.val + 1) = s.g "lost" (w.val + 1) ∧
    ((step prog s k v).g "on" (w.val + 1) = 0 →
      s.g "on" (w.val + 1) = 0 ∨ ((s.cpu k).pc = 484 ∧ (s.cpu k).l "t" = w.val + 1)) := by
  have hI := inv_reach hr
  have hidk := hI.ids k
  have hne : (s.cpu k).id + 1 ≠ w.val + 1 := by rw [hidk]; exact fun e => hkw (Fin.ext (by omega))
  have hne2 : ¬ (w.val = (s.cpu k).id) := by omega
  constructor
  · cases hx : ((s.cpu k).pc == 54) with
    | false => exact step_keeps_w lostWTbl k v hx _
    | true =>
      have hp : (s.cpu k).pc = 54 := by simpa using hx
      have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (hI.cpu k).selfId (by omega)
      step_simp hp prog_eq; simp [Store.set_def, hself, Ne.symm hne, hne2]
  · cases hx : ((s.cpu k).pc == 56 || (s.cpu k).pc == 484) with
    | false => intro h; rw [step_keeps_w onWTbl k v hx _] at h; exact Or.inl h
    | true =>
      have hx' : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 484 := by
        simpa [Bool.or_eq_true, beq_iff_eq] using hx
      rcases hx' with hp | hp
      · have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (hI.cpu k).selfId (by omega)
        step_simp hp prog_eq
        intro h; exact Or.inl (by simpa [Store.set_def, hself, Ne.symm hne, hne2] using h)
      · by_cases e : (s.cpu k).l "t" = w.val + 1
        · intro _; exact Or.inr ⟨hp, e⟩
        · step_simp hp prog_eq
          intro h; exact Or.inl (by simpa [Store.set_def, Ne.symm e] using h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem cpu_484 (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 484) :
    ((step prog s k v).cpu k).pc = 485 ∧
      ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" ∧
      ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t" := by
  step_simp hp prog_eq; simp [upd_apply]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem gate_543 (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 543) :
    (step prog s k v).g "gate" ((s.cpu k).l "l") = (s.cpu k).l "t" := by
  step_simp hp prog_eq; simp [Store.set_def]

/-- A step outside the writers of the gate and the owner word. -/
theorem keeps_go (k : Fin n) (v : Nat) (l : Nat)
    (h1 : ((s.cpu k).pc == 22 || (s.cpu k).pc == 48 || (s.cpu k).pc == 275 ||
      (s.cpu k).pc == 307 || (s.cpu k).pc == 465 || (s.cpu k).pc == 543 ||
      (s.cpu k).pc == 545) = false)
    (h2 : ((s.cpu k).pc == 254 || (s.cpu k).pc == 271) = false) :
    (step prog s k v).g "gate" l = s.g "gate" l ∧ (step prog s k v).g "owner" l = s.g "owner" l :=
  ⟨step_keeps_w gateWTbl k v h1 l, step_keeps_w ownerWTbl k v h2 l⟩

theorem hand_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (ih : HandInv s)
    (k : Fin n) (v : Nat) : HandInv (step prog s k v) := by
  intro w l hpost
  obtain ⟨hl', hp1, hp2, hlost', hon'⟩ := hpost
  have hI := inv_reach hr
  have hG := ginv_reach hr
  by_cases hkw : k = w
  · subst hkw
    obtain ⟨hb, hleq⟩ := own_back k v ⟨hp1, hp2⟩
    by_cases h56 : (s.cpu k).pc = 56
    · exact absurd hon' (on_56 hr k v h56)
    have hgo := keeps_go (s := s) k v l (gwF (by omega)) (owF (by omega))
    have hlo : (step prog s k v).g "lost" (k.val + 1) = s.g "lost" (k.val + 1) :=
      step_keeps_w lostWTbl k v (loF (by omega)) _
    have hon : (step prog s k v).g "on" (k.val + 1) = s.g "on" (k.val + 1) :=
      step_keeps_w onWTbl k v (onF (by omega)) _
    have hpre : LostOff s l k :=
      ⟨by rw [← hleq]; exact hl', by omega, hb.2, by rw [← hlo]; exact hlost',
        by rw [← hon]; exact hon'⟩
    rcases ih k l hpre with ⟨a1, a2, -⟩ | ⟨r, hh, a1, a2⟩
    · exact Or.inl ⟨by rw [hgo.2]; exact a1, by rw [hgo.1]; exact a2, by omega⟩
    · have hrk : r ≠ k := fun e => by rw [e] at hh; have := hh.1; omega
      exact Or.inr ⟨r, by rw [step_cpu_other prog s k r v hrk]; exact hh,
        by rw [hgo.1]; exact a1, by rw [hgo.2]; exact a2⟩
  · have hcw : (step prog s k v).cpu w = s.cpu w := step_cpu_other prog s k w v (Ne.symm hkw)
    rw [hcw] at hl' hp1 hp2
    obtain ⟨hlo, hon⟩ := words_other hr hkw v
    rw [hlo] at hlost'
    rcases hon hon' with hon0 | ⟨h484, ht⟩
    · have hpre : LostOff s l w := ⟨hl', hp1, hp2, hlost', hon0⟩
      rcases ih w l hpre with ⟨a1, a2, a3⟩ | ⟨r, hh, a1, a2⟩
      · obtain ⟨b1, b2⟩ := gate_frame hr hkw v a2 a1
        exact Or.inl ⟨b2, b1, by rw [hcw]; exact a3⟩
      · by_cases hkr : k = r
        · subst hkr
          by_cases h543 : (s.cpu k).pc = 543
          · have ht := hh.2.2.2.2.1 (by omega)
            have hlk := hh.2.2.1
            have hg' := gate_543 k v h543
            rw [hlk, ht] at hg'
            have ho' : (step prog s k v).g "owner" l = s.g "owner" l :=
              step_keeps_w ownerWTbl k v (owF (by omega)) _
            exact Or.inl ⟨by rw [ho']; exact a2, hg', by rw [hcw]; omega⟩
          · have hlo1 := hh.1
            have hhi1 := hh.2.1
            have hgo := keeps_go (s := s) k v l (gwF (by omega)) (owF (by omega))
            exact Or.inr ⟨k, hand_own hr v hh hlost' h543, by rw [hgo.1]; exact a1,
              by rw [hgo.2]; exact a2⟩
        · obtain ⟨b1, b2⟩ := gate_frame hr hkr v a1 a2
          exact Or.inr ⟨r, by rw [step_cpu_other prog s k r v (Ne.symm hkr)]; exact hh, b1, b2⟩
    · -- the pop of `w` by `k`
      obtain ⟨c1, c2, c3⟩ := cpu_484 k v h484
      have hnw : ¬ (495 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 503) := by omega
      have hpt : w.val + 1 = pT (s.cpu k) := by simp [pT, hnw, ht]
      have hll := popl_reach hn hr k w (by unfold popP; omega) hpt
      obtain ⟨g1, g2⟩ := (hG.cpu k).gateS (by omega) ((hG.cpu k).hgK (by omega))
      rw [hI.ids k] at g1
      have hgo := keeps_go (s := s) k v l (gwF (by omega)) (owF (by omega))
      refine Or.inr ⟨k, ⟨by omega, by omega, by rw [c2, ← hll]; exact hl', fun h => by omega,
        fun _ => by rw [c3]; exact ht, fun h => by omega⟩, ?_, ?_⟩
      · rw [hgo.1, ← hl', hll]; exact g1
      · rw [hgo.2, ← hl', hll]; exact g2

theorem hand_init : HandInv (init n) := fun w l h => by
  have := h.2.1; simp [init] at this

/-- **W1 as an invariant, of every reachable state.** -/
theorem hand_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : HandInv s := by
  induction h with
  | refl => exact hand_init
  | next i v hr ih => exact hand_step hn hr ih i v

/-! ## W1 -/

/-- **W1.** -/
theorem waiter_handed (n : Nat) : WaiterHanded n := by
  intro hn s hr w l hla hon
  obtain ⟨e, a, b, c⟩ := hla
  rcases hand_reach hn hr w l ⟨e, by omega, b, c, hon⟩ with h | ⟨r, hh, a1, a2⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, handP_inHand hh, a1, a2⟩

/-! ## W2 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem at_247 (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 247)
    (hst : (s.cpu k).l "st2" = BLOCKED) : ((step prog s k v).cpu k).pc = 248 := by
  step_simp hp prog_eq; simp [upd_apply, hst, BLOCKED]

/-- The sleeper's own step in its block path past the link. -/
theorem fwd_own (k : Fin n) (v : Nat) (hp : 95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 250) :
    ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" ∧
    ((95 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 250) ∨
      ((s.cpu k).pc = 247 ∧ ((step prog s k v).cpu k).pc = 251)) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblFw (p := (s.cpu k).pc) (by omega)
    (by simp [rg]; omega)
  rw [← progL.2] at hi
  simp only [fOKw, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at ho
  obtain ⟨⟨he, hd⟩, hnx⟩ := ho
  rw [step_own k v hi he]
  have hq := hnx _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  simp only [rg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  exact ⟨exec_frame s.g (s.cpu k) v ins "l" hd, hq⟩

/-- **W2.** -/
theorem waiter_wakes (n : Nat) : WaiterWakes n := by
  intro hn s hr w l k v hla hnot
  obtain ⟨e, a, b, c⟩ := hla
  by_cases hkw : k = w
  · subst hkw
    obtain ⟨f1, f2⟩ := fwd_own k v ⟨a, b⟩
    have hlo : (step prog s k v).g "lost" (k.val + 1) = s.g "lost" (k.val + 1) :=
      step_keeps_w lostWTbl k v (loF (by omega)) _
    rcases f2 with f2 | ⟨h247, h251⟩
    · exact absurd ⟨by rw [f1]; exact e, f2.1, f2.2, by rw [hlo]; exact c⟩ hnot
    · by_cases hst : (s.cpu k).l "st2" = BLOCKED
      · have := at_247 k v h247 hst; omega
      · obtain ⟨hon, hnb⟩ := st_on hn hr k (Or.inl h247) hst
        have hgo := keeps_go (s := s) k v l (gwF (by omega)) (owF (by omega))
        rcases hand_reach hn hr k l ⟨e, by omega, b, c, hon⟩ with ⟨a1, a2, -⟩ | ⟨r, hh, -, -⟩
        · exact ⟨by rw [hgo.2]; exact a1, by rw [hgo.1]; exact a2, by omega⟩
        · obtain ⟨hpop, hpt⟩ := handP_pT hh
          obtain ⟨j, -, -, -, -, hbl⟩ := popped hn hr r hpop
          rw [hpt] at hbl
          exact absurd hbl hnb
  · have hcw : (step prog s k v).cpu w = s.cpu w := step_cpu_other prog s k w v (Ne.symm hkw)
    obtain ⟨hlo, -⟩ := words_other hr hkw v
    exact absurd ⟨by rw [hcw]; exact e, by rw [hcw]; exact a, by rw [hcw]; exact b,
      by rw [hlo]; exact c⟩ hnot

/-! ## W3 -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem gate_22 (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 22) {l : Nat}
    (hg : s.g "gate" l ≠ 0) : (step prog s k v).g "gate" l = s.g "gate" l := by
  by_cases e : (s.cpu k).l "l" = l
  · rw [← e] at hg ⊢
    step_simp hp prog_eq; simp [hg]
  · step_simp hp prog_eq
    by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0 <;> simp [h0, Store.set_def, Ne.symm e]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem owner_254 (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 254) (ho : s.g "owner" ((s.cpu k).l "l") = 0) :
    (step prog s k v).g "owner" ((s.cpu k).l "l") = k.val + 1 := by
  have hI := inv_reach hr
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  step_simp hp prog_eq; simp [ho, Store.set_def, hself, hidk]

/-- A holder short of its taking, at its own step. -/
theorem acq_own (k : Fin n) (v : Nat)
    (hp : (21 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 25) ∨ (49 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 53) ∨
      (246 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 253)) :
    ((step prog s k v).cpu k).pc ≤ 254 := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblA' (p := (s.cpu k).pc) (by omega)
    (by simp [rg]; omega)
  rw [← progL.2] at hi
  simp only [acqOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
  obtain ⟨he, hnx⟩ := ho
  rw [step_own k v hi he]
  exact hnx _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)

/-- **W3.** -/
theorem waiter_exit (n : Nat) : WaiterExit n := by
  intro hn s hr w l k v hw hnot
  rcases hw with hla | ⟨o0, g0, p0⟩
  · by_cases hla' : LostAsleep (step prog s k v) l w
    · exact absurd (Or.inl hla') hnot
    · exact absurd (Or.inr (waiter_wakes n hn s hr w l k v hla hla')) hnot
  · by_cases hkw : k = w
    · subst hkw
      rcases gate_back hn hr k l g0 with a | ⟨el, hh⟩
      · omega
      · by_cases h254 : (s.cpu k).pc = 254
        · refine ⟨rfl, h254, ?_⟩
          have := owner_254 hr k v h254 (by rw [el]; exact o0)
          rw [el] at this; exact this
        · have hpc : (21 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 25) ∨
              (49 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 53) ∨
              (246 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 253) := by
            dsimp only [holdP] at hh; omega
          have hle := acq_own k v hpc
          have ho' : (step prog s k v).g "owner" l = s.g "owner" l :=
            step_keeps_w ownerWTbl k v (owF (by omega)) _
          have hg' : (step prog s k v).g "gate" l = s.g "gate" l := by
            by_cases h22 : (s.cpu k).pc = 22
            · exact gate_22 k v h22 (by rw [g0]; omega)
            · exact step_keeps_w gateWTbl k v (gwF (by omega)) _
          exact absurd (Or.inr ⟨by rw [ho']; exact o0, by rw [hg']; exact g0, hle⟩) hnot
    · obtain ⟨b1, b2⟩ := gate_frame hr hkw v g0 o0
      have hcw : (step prog s k v).cpu w = s.cpu w := step_cpu_other prog s k w v (Ne.symm hkw)
      exact absurd (Or.inr ⟨b2, b1, by rw [hcw]; exact p0⟩) hnot

/-! ## The thread `inHand` reads is the thread popped -/

/-- At 495 the release has just kept the popped thread in `wk`. -/
def WkT (s : Sys n) : Prop := ∀ c : Fin n, (s.cpu c).pc = 495 → (s.cpu c).l "wk" = (s.cpu c).l "t"

def wkOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (ins.nextPcs p).all fun q => stayOK (fun p => p == 495) ["wk", "t"] p q ins.def?

set_option maxRecDepth 100000 in
theorem tblWk : allPcs progL.1 598 (fun p => p == 494) wkOK = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem wk_494 (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 494) :
    ((step prog s k v).cpu k).l "wk" = ((step prog s k v).cpu k).l "t" := by
  step_simp hp prog_eq; simp [upd_apply]

/-- **`wk` at 495 is `t`.** -/
theorem wk_is_t (h : Reach prog (init n) s) : WkT s := by
  induction h with
  | refl => intro c hc; simp [init] at hc
  | @next s' k v hr ih =>
    intro c hc
    by_cases hck : c = k
    · subst hck
      by_cases hN' : 598 ≤ (s'.cpu c).pc
      · rw [step_big c v hN'] at hc ⊢; exact ih c hc
      cases hx : ((s'.cpu c).pc == 494) with
      | true => exact wk_494 c v (by simpa using hx)
      | false =>
        obtain ⟨ins, hi, ho⟩ := allPcs_get tblWk (p := (s'.cpu c).pc) (by omega) hx
        rw [← progL.2] at hi
        simp only [wkOK, Bool.and_eq_true, List.all_eq_true] at ho
        obtain ⟨he, hnx⟩ := ho
        rw [step_own c v hi he] at hc ⊢
        obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 495)
          (hnx _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)) (by simpa using hc)
        have hl := exec_frame s'.g (s'.cpu c) v ins
        rw [hl _ (a2 "wk" (by simp)), hl _ (a2 "t" (by simp))]
        exact ih c (by simpa using a1)
    · rw [step_cpu_other prog s' k c v hck] at hc ⊢; exact ih c hc

/-- **The thread `inHand` reads off a release is the thread that
release popped** (`pT`, of which gatelock2_sleep.lean's `popped`
says where it sleeps). -/
theorem inHand_popped (h : Reach prog (init n) s) {r : Fin n} {τ l : Nat}
    (hh : inHand (s.cpu r) τ l) : popP (s.cpu r).pc ∧ pT (s.cpu r) = τ := by
  obtain ⟨a, b, -, hc⟩ := hh
  refine ⟨by unfold popP; omega, ?_⟩
  rcases hc with ⟨hr, e⟩ | ⟨hr, e⟩
  · have hw : 495 ≤ (s.cpu r).pc ∧ (s.cpu r).pc ≤ 503 := by omega
    simp [pT, hw, e]
  · by_cases h495 : (s.cpu r).pc = 495
    · simp [pT, h495, wk_is_t h r h495, e]
    · have hw : ¬ (495 ≤ (s.cpu r).pc ∧ (s.cpu r).pc ≤ 503) := by omega
      simp [pT, hw, e]

/-- info: 'Concurrency.GateLock2.waiter_handed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiter_handed

/-- info: 'Concurrency.GateLock2.waiter_wakes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiter_wakes

/-- info: 'Concurrency.GateLock2.waiter_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiter_exit

/-- info: 'Concurrency.GateLock2.inHand_popped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inHand_popped

end Concurrency.GateLock2
