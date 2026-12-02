-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_progress

/-!
# concurrency/lendlock2_chain.lean

The lending lock's acquire bound when the holder of the wanted lock
is itself inside an acquire of another lock (Linear PEB-1139): A
waits on L1, held by B, who waits on L2, held by C.

concurrency/lendlock2_progress.lean's `Want s l` has the clause
`NoNest s l`: where the holder of `l` is inside a nested acquire it
is false and `acquire_bounded_from` promises nothing. Here is the
bound with no such clause.

## The chain

`Hop s l l'`: the holder of `l` is inside `adaptive_acquire(l')`
(pcs 15 to 243, its compare-and-swap not yet won). Locks are taken
upward in class, so `l'` is of a class above `l`'s (`hop_cls`) and a
chain of hops has at most NCLASS locks. The chain from `l` ends at a
lock that is free, or whose holder is in no acquire: its LAST lock.

## What is proved

* `acquire_chain_bounded`: `Live prog Sound WantN NAw
  (ACQ_CHAIN_MAX n)`. While `WantN s l` holds, the CPUs awaited
  take at most `ACQ_CHAIN_MAX n S D = NCLASS * (ACQ_MAX n S D + 8)`
  steps between them. The awaited CPU (`NAw`, `CAw`) is the one
  lendlock2_progress.lean's `AAw` names for the chain's last lock:
  that lock's holder, or the CPU its release or wake protocol waits
  on, or the candidate nearest its compare-and-swap. The measure
  (`CMeas`) is the old measure at the last lock and `ACQ_MAX + 1`
  for each blocked holder above it, which is what that holder's
  unwinding costs once it has its lock.
* `chain_awaited`: every `WantN` state has an awaited CPU.
* `wantN_exit`: a step that ends `WantN` (the discipline `GoodOp`
  still holding) ends at a state where a compare-and-swap has just
  taken a lock ON the chain from `l`: `l` itself, or a lock further
  down while a chain member still wants it.
* `want_wantN`, `naw_noNest`: every state the old theorem covered is
  covered, with the same awaited CPUs.
* `nobarge_bounded`: WITH NO BARGE the bound is of the whole wait.
  Along a run that keeps `GoodOp`, on which no compare-and-swap
  takes a lock further down `l`'s chain while its waiter wants it
  (`Barge`, `NoBargeRun`), and up to the taking of `l`, `WantN`
  holds throughout and the awaited CPUs take at most
  `ACQ_CHAIN_MAX n S D` steps in all.
* `nest_reached`, `nest_wantN`: on three CPUs a reached state in
  which CPU 0 sleeps on lock 1, lock 1's holder CPU 1 sleeps on lock
  2 (of class 1) and CPU 2 holds lock 2; `WantN` holds of lock 1
  there and the old `Want` does not.

## What `WantN` assumes, and what is NOT proved

1. **`GoodOp`**, unchanged: a CPU that holds a lock chooses
   "release" at the test's two choice points (pcs 7 and 251). It
   stands for the client's promise that a holder's section is
   bounded, the `S` of the bound: the test's section is its trip
   back to the choice point, and without the clause a holder could
   go round the loop for ever (or go off its CPU for ever) and never
   release. A holder that is inside an acquire already is not at a
   choice point, so `GoodOp` says nothing of it: nested holders are
   reachable states in which `GoodOp` holds (`nest_wantN`).
2. **`Fresh`**, in the place of `¬ acq s l`: no compare-and-swap has
   just taken `l` OR A LOCK DOWN THE CHAIN FROM IT. A chain holder's
   own taking of the lock it waits on does not end `WantN` (once it
   has won, that lock is no longer on the chain: the chain ends at
   the holder, which unwinds); the bound runs across it. What ends
   `WantN` early is a BARGE: a CPU that is not the chain's waiter
   takes a lock on the chain, by its fast compare-and-swap, between
   that lock's release and its waiter's wake.

**Not proved, and false of this lock**: that a wanted lock whose
holder waits on another lock is itself taken within a bound,
whatever the other CPUs do. That needs a particular thread (the
holder) to take the lock it waits on, and the adaptive lock barges:
a release clears the owner word and then wakes, and a CPU that holds
nothing may take the lock before the woken thread has moved, release
it, and take it again, without end. The single-lock bound does not
meet this because there the goal is that ANYBODY takes the lock:
"taken" in lendlock2_progress.lean's `Want` and in the present
lock's (concurrency/adaptive_progress.lean, `Want`, `acq`) is a
compare-and-swap of ANY CPU, so neither lock bounds the wait of a
particular thread while others may barge, and that was so before
this file.
After a barge the count begins again with the whole bound before
it (the barger is then the chain's last holder; this restart is the
reading of the proof, not a theorem here), so the awaited steps
before `l` is taken are at most `ACQ_CHAIN_MAX` for each barge on
its chain and one more, and no theorem bounds the barges. A lock that hands itself to its waiter would; that is a
change of the lock, not of this proof.

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.LendLock2
open Model

variable {n : Nat} {s : Sys n}

/-! ## Section 1: The chain -/

/-- Inside `adaptive_acquire`, past the test's preamble, the
compare-and-swap not yet won. -/
def nest15 (c : Cpu) : Prop := 15 ≤ c.pc ∧ c.pc ≤ 243 ∧ ¬ pushing c

/-- The holder of `l` is inside an acquire of `l'`. -/
def Hop (s : Sys n) (l l' : Nat) : Prop :=
  ∃ h : Fin n, s.g "owner" l = h.val + 1 ∧ nest15 (s.cpu h) ∧ (s.cpu h).l "l" = l'

/-- `l` is the last lock of its chain: free, or its holder is inside
no acquire. -/
def NoHop (s : Sys n) (l : Nat) : Prop :=
  ∀ h : Fin n, s.g "owner" l = h.val + 1 → ¬ nest15 (s.cpu h)

/-- No compare-and-swap has just taken `l` or a lock down the chain
from `l`. -/
inductive Fresh (s : Sys n) : Nat → Prop
  | leaf {l : Nat} : ¬ acq s l → NoHop s l → Fresh s l
  | hop {l l' : Nat} : ¬ acq s l → Hop s l l' → Fresh s l' → Fresh s l

/-- The locks on the chain from `l`. -/
inductive OnChain (s : Sys n) : Nat → Nat → Prop
  | here (l : Nat) : OnChain s l l
  | hop {l l' m : Nat} : Hop s l l' → OnChain s l' m → OnChain s l m

/-- Lock `l` is wanted and neither it nor a lock down its chain has
just been taken, under `GoodOp`. `Want` without `NoNest`. -/
structure WantN (s : Sys n) (l : Nat) : Prop where
  lock : 1 ≤ l ∧ l ≤ NLOCKS
  good : GoodOp s
  some : ∃ c : Fin n, wants (s.cpu c) l
  fresh : Fresh s l

/-- The CPU awaited for `l`: `AAw`'s for the last lock of `l`'s
chain. -/
inductive CAw (S D : Nat) (s : Sys n) : Nat → Fin n → Prop
  | leaf {l : Nat} {m : Fin n} : NoHop s l → AAw S D l s m → CAw S D s l m
  | hop {l l' : Nat} {m : Fin n} : Hop s l l' → CAw S D s l' m → CAw S D s l m

/-- `CAw` in the argument order `Live` asks. -/
def NAw (S D l : Nat) (s : Sys n) (m : Fin n) : Prop := CAw S D s l m

/-- What one lock of a chain adds to the bound: the single-lock
bound, and the test's preamble. -/
def CH_STEP (n S D : Nat) : Nat := ACQ_MAX n S D + 8

/-- The bound for a chain that begins at a lock of class `c`. -/
def chainB (n S D c : Nat) : Nat := (NCLASS - c) * CH_STEP n S D

/-- **Total symbolic bound on awaited steps to take a wanted lock,
its holders' nested acquires included**: the single-lock bound and
eight steps for each lock a chain can have. -/
def ACQ_CHAIN_MAX (n S D : Nat) : Nat := NCLASS * (ACQ_MAX n S D + 8)

/-- The ranking: `AMeas` at the chain's last lock, and `ACQ_MAX + 1`
for each blocked holder above it. `pre` is a holder in the test's
preamble (pcs 8 to 14), which may yet join a chain below. -/
inductive CMeas (S D : Nat) (s : Sys n) : Nat → Nat → Prop
  | leaf {l r : Nat} : NoNest s l → AMeas S D l s r → CMeas S D s l r
  | pre {l r : Nat} {h : Fin n} : s.g "owner" l = h.val + 1 →
      8 ≤ (s.cpu h).pc → (s.cpu h).pc ≤ 14 →
      chainB n S D (s.g "cls" l + 1) + ACQ_MAX n S D + 1 + (15 - (s.cpu h).pc) ≤ r →
      CMeas S D s l r
  | hop {l l' r r' : Nat} : Hop s l l' → CMeas S D s l' r' →
      ACQ_MAX n S D + 1 + r' ≤ r → CMeas S D s l r

/-- `CMeas` in the argument order `Ranked` asks. -/
def NMeas (S D l : Nat) (s : Sys n) (r : Nat) : Prop := CMeas S D s l r

theorem chainB_succ (n S D : Nat) {c : Nat} (hc : c < NCLASS) :
    chainB n S D c = chainB n S D (c + 1) + CH_STEP n S D := by
  unfold chainB
  have h1 : NCLASS - c = (NCLASS - (c + 1)) + 1 := by omega
  rw [h1, Nat.add_mul, Nat.one_mul]

theorem chainB_anti (n S D : Nat) {a b : Nat} (h : a ≤ b) :
    chainB n S D b ≤ chainB n S D a :=
  Nat.mul_le_mul_right _ (by omega)

/-! ## Section 2: A chain's holder -/

theorem nest15_wants {c : Cpu} (h : nest15 c) : wants c (c.l "l") := by
  unfold nest15 pushing at h
  unfold wants
  refine ⟨rfl, ?_⟩
  omega

theorem wants_inUse {c : Cpu} {l : Nat} (h : wants c l) : inUse c := by
  unfold wants at h
  unfold inUse
  omega

theorem noNest_noHop {l : Nat} (h : NoNest s l) : NoHop s l :=
  fun c hc hn => h c hc ⟨by have := hn.1; omega, hn.2.1, hn.2.2⟩

theorem hop_det {l a : Nat} {h : Fin n} (hh : Hop s l a) (ho : s.g "owner" l = h.val + 1) :
    a = (s.cpu h).l "l" := by
  obtain ⟨h1, ho1, -, rfl⟩ := hh
  have e : h1 = h := Fin.ext (by omega)
  rw [e]

theorem fresh_nacq {l : Nat} (hf : Fresh s l) : ¬ acq s l := by
  cases hf with
  | leaf h _ => exact h
  | hop h _ _ => exact h

theorem fresh_hop {l : Nat} {h : Fin n} (hf : Fresh s l) (ho : s.g "owner" l = h.val + 1)
    (hn : nest15 (s.cpu h)) : Fresh s ((s.cpu h).l "l") := by
  cases hf with
  | leaf _ hnh => exact absurd hn (hnh h ho)
  | hop _ hh hf' => rw [← hop_det hh ho]; exact hf'

/-- **The classes rise along a chain**: the lock a holder waits on is
alive, a lock, and of a class above every lock it holds. -/
theorem hop_cls (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (ho : s.g "owner" l = h.val + 1) (hn15 : nest15 (s.cpu h)) :
    s.g "cls" l < s.g "cls" ((s.cpu h).l "l") ∧
    s.g "gets" ((s.cpu h).l "l") % 2 = 0 ∧
    (1 ≤ (s.cpu h).l "l" ∧ (s.cpu h).l "l" ≤ NLOCKS) := by
  have hI := inv_reach hr
  have hC := hI.cpu h
  have ho' : s.g "owner" l = (s.cpu h).id + 1 := by rw [hI.ids h]; exact ho
  have hw := nest15_wants hn15
  have hpc : 15 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 243 := ⟨hn15.1, hn15.2.1⟩
  have hown : (s.cpu h).l "top" ≠ 0 ∧ s.g "cls" l ≤ s.g "cls" ((s.cpu h).l "top") := by
    by_cases h19 : (s.cpu h).pc = 19 ∨ (s.cpu h).pc = 41
    · have hold : (s.cpu h).l "old" ≠ 0 := by unfold nest15 pushing at hn15; omega
      have h1 := hC.ownsC h19 hold l ho'
      exact ⟨h1.1, h1.2.1⟩
    · have h1 := hC.ownsA (by unfold nest15 pushing at hn15; omega) l ho'
      exact ⟨h1.1, h1.2.1⟩
  have hnc := hC.ncK (by omega)
  have hlab := hC.lAbove (by omega)
  have htc := (hC.tcK (Or.inl (by omega))).2 hown.1
  have hal : s.g "gets" ((s.cpu h).l "l") % 2 = 0 := inUse_alive hI (wants_inUse hw)
  exact ⟨by omega, hal, hC.lRange (by omega)⟩

/-! ## Section 3: Steps of a chain's holder -/

private def ownT (_ : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "owner"

set_option maxRecDepth 100000 in
private theorem tblOwnT :
    allPcs progL.1 412 (fun p => p == 18 || p == 40 || p == 256) ownT = true := by
  decide +kernel

/-- An owner word is written only by the two compare-and-swaps and
the release's clear. -/
theorem owner_plain (k : Fin n) (v : Nat) (h18 : (s.cpu k).pc ≠ 18) (h40 : (s.cpu k).pc ≠ 40)
    (h256 : (s.cpu k).pc ≠ 256) (y : Nat) :
    (step prog s k v).g "owner" y = s.g "owner" y := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
  have hN : (s.cpu k).pc < 412 := by omega
  have hx : ((s.cpu k).pc == 18 || (s.cpu k).pc == 40 || (s.cpu k).pc == 256) = false := by
    simp [h18, h40, h256]
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblOwnT hN hx
  rw [← progL.2] at hi
  simp only [ownT, Bool.and_eq_true] at ho
  rw [step_execOK hi ho.1]
  dsimp only
  rw [congrFun (exec_keepsW ho.2 s.g (s.cpu k) v) y]

private def wcB (p : Nat) : Bool := rg 15 19 p || rg 21 41 p || rg 45 243 p

private def wcOK (p : Nat) (ins : Instr) : Bool :=
  execOK ins && (!wcB p || (ins.def? != some "l" &&
    (ins.nextPcs p).all fun q => wcB q && q != 19 && q != 41))

set_option maxRecDepth 100000 in
private theorem tblWC :
    allPcs progL.1 412 (fun p => p == 17 || p == 18 || p == 19 || p == 40 || p == 41) wcOK = true := by
  decide +kernel

/-- A waiting holder's own step: it waits still, on the same lock,
and no owner word has changed; or its compare-and-swap has won. -/
theorem nest15_step {h : Fin n} (hn15 : nest15 (s.cpu h)) (v : Nat) :
    ((step prog s h v).cpu h).l "l" = (s.cpu h).l "l" ∧
    ((nest15 ((step prog s h v).cpu h) ∧
        ∀ y, (step prog s h v).g "owner" y = s.g "owner" y) ∨
     (pushing ((step prog s h v).cpu h) ∧ s.g "owner" ((s.cpu h).l "l") = 0 ∧
        ∀ y, y ≠ (s.cpu h).l "l" → (step prog s h v).g "owner" y = s.g "owner" y)) := by
  have hN : (s.cpu h).pc < 412 := by have := hn15.2.1; omega
  cases hx : ((s.cpu h).pc == 17 || (s.cpu h).pc == 18 || (s.cpu h).pc == 19 ||
      (s.cpu h).pc == 40 || (s.cpu h).pc == 41) with
  | false =>
    have hne : (s.cpu h).pc ≠ 18 ∧ (s.cpu h).pc ≠ 40 := by
      have hx2 := hx
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hx2
      exact ⟨hx2.1.1.1.2, hx2.1.2⟩
    have hown : ∀ y, (step prog s h v).g "owner" y = s.g "owner" y :=
      owner_plain h v hne.1 hne.2 (by have := hn15.2.1; omega)
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblWC hN hx
    rw [← progL.2] at hi
    simp only [wcOK, Bool.and_eq_true] at ho
    have hwb : wcB (s.cpu h).pc = true := by
      simp only [wcB, rg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      unfold nest15 pushing at hn15
      omega
    have ho2 := ho.2
    simp only [hwb, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.all_eq_true] at ho2
    have hq := ho2.2 _ (Wait.exec_pc_mem s.g (s.cpu h) v ins)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, wcB, rg, Bool.or_eq_true,
      decide_eq_true_eq] at hq
    refine ⟨?_, Or.inl ⟨?_, hown⟩⟩
    · rw [step_execOK hi ho.1]
      simp only [upd_same]
      exact exec_frame _ _ _ _ "l" ho2.1
    · rw [step_execOK hi ho.1]
      simp only [upd_same]
      unfold nest15 pushing
      omega
  | true =>
    have hx' : (s.cpu h).pc = 17 ∨ (s.cpu h).pc = 18 ∨ (s.cpu h).pc = 19 ∨
        (s.cpu h).pc = 40 ∨ (s.cpu h).pc = 41 := by
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
    rcases hx' with hp | hp | hp | hp | hp
    · refine ⟨?_, Or.inl ⟨?_, owner_plain h v (by omega) (by omega) (by omega)⟩⟩
      · step_simp hp prog_eq; simp
      · step_simp hp prog_eq; simp [nest15, pushing]
    · by_cases h0 : s.g "owner" ((s.cpu h).l "l") = 0
      · refine ⟨?_, Or.inr ⟨?_, h0, ?_⟩⟩
        · step_simp hp prog_eq; simp [upd_apply]
        · step_simp hp prog_eq; simp [pushing, upd_apply, h0]
        · intro y hy
          step_simp hp prog_eq
          simp [h0, Store.set_def, hy]
      · refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
        · step_simp hp prog_eq; simp [upd_apply]
        · step_simp hp prog_eq; simp [nest15, pushing, upd_apply, h0]
        · intro y
          step_simp hp prog_eq
          simp [h0]
    · have hne : (s.cpu h).l "old" ≠ 0 := by unfold nest15 pushing at hn15; omega
      refine ⟨?_, Or.inl ⟨?_, owner_plain h v (by omega) (by omega) (by omega)⟩⟩
      · step_simp hp prog_eq; simp [hne]
      · step_simp hp prog_eq; simp [hne, nest15, pushing]
    · by_cases h0 : s.g "owner" ((s.cpu h).l "l") = 0
      · refine ⟨?_, Or.inr ⟨?_, h0, ?_⟩⟩
        · step_simp hp prog_eq; simp [upd_apply]
        · step_simp hp prog_eq; simp [pushing, upd_apply, h0]
        · intro y hy
          step_simp hp prog_eq
          simp [h0, Store.set_def, hy]
      · refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
        · step_simp hp prog_eq; simp [upd_apply]
        · step_simp hp prog_eq; simp [nest15, pushing, upd_apply, h0]
        · intro y
          step_simp hp prog_eq
          simp [h0]
    · have hne : (s.cpu h).l "old" ≠ 0 := by unfold nest15 pushing at hn15; omega
      refine ⟨?_, Or.inl ⟨?_, owner_plain h v (by omega) (by omega) (by omega)⟩⟩
      · step_simp hp prog_eq; simp [hne]
      · step_simp hp prog_eq; simp [hne, nest15, pushing]

/-- **A hop under any step**: the holder holds its lock still, and
waits still on the same lock, or has won that lock and is in no
acquire. -/
theorem hop_step (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (ho : s.g "owner" l = h.val + 1) (hn15 : nest15 (s.cpu h)) (k : Fin n) (v : Nat) :
    (step prog s k v).g "owner" l = h.val + 1 ∧
    ((nest15 ((step prog s k v).cpu h) ∧
        ((step prog s k v).cpu h).l "l" = (s.cpu h).l "l") ∨
      NoNest (step prog s k v) l) := by
  by_cases hkh : k = h
  · rw [hkh]
    obtain ⟨hl, hcase⟩ := nest15_step hn15 v
    rcases hcase with ⟨hn', hown⟩ | ⟨hpush, h0, hown⟩
    · exact ⟨by rw [hown]; exact ho, Or.inl ⟨hn', hl⟩⟩
    · have hne : l ≠ (s.cpu h).l "l" := fun e => by rw [e] at ho; omega
      have ho' : (step prog s h v).g "owner" l = h.val + 1 := by rw [hown l hne]; exact ho
      refine ⟨ho', Or.inr ?_⟩
      intro c hco hnest
      have e : c = h := Fin.ext (by omega)
      rw [e] at hnest
      exact hnest.2.2 hpush
  · refine ⟨owner_other_held hr v ho hkh, Or.inl ?_⟩
    rw [step_other k h v (fun e => hkh e.symm)]
    exact ⟨hn15, rfl⟩

/-- **A holder in the test's preamble, its own step**: one
instruction on, or out of the acquire it had chosen, or into it. -/
theorem pre_step {l : Nat} {h : Fin n} (ho : s.g "owner" l = h.val + 1)
    (h8 : 8 ≤ (s.cpu h).pc) (h14 : (s.cpu h).pc ≤ 14) (v : Nat) :
    (step prog s h v).g "owner" l = h.val + 1 ∧
    ((8 ≤ ((step prog s h v).cpu h).pc ∧ ((step prog s h v).cpu h).pc ≤ 14 ∧
        ((step prog s h v).cpu h).pc = (s.cpu h).pc + 1) ∨
      NoNest (step prog s h v) l ∨ nest15 ((step prog s h v).cpu h)) := by
  have ho' : (step prog s h v).g "owner" l = h.val + 1 := by
    rw [owner_plain h v (by omega) (by omega) (by omega)]; exact ho
  have nn : 243 < ((step prog s h v).cpu h).pc → NoNest (step prog s h v) l := by
    intro hp' c hco hnest
    have e : c = h := Fin.ext (by omega)
    rw [e] at hnest
    have := hnest.2.1
    omega
  refine ⟨ho', ?_⟩
  have hcases : (s.cpu h).pc = 8 ∨ (s.cpu h).pc = 9 ∨ (s.cpu h).pc = 10 ∨ (s.cpu h).pc = 11 ∨
      (s.cpu h).pc = 12 ∨ (s.cpu h).pc = 13 ∨ (s.cpu h).pc = 14 := by omega
  rcases hcases with hp | hp | hp | hp | hp | hp | hp
  · left; step_simp hp prog_eq; simp [hp]
  · left; step_simp hp prog_eq; simp [hp]
  · left; step_simp hp prog_eq; simp [hp]
  · by_cases hu : (s.cpu h).l "u" % 2 = 0
    · left; step_simp hp prog_eq; simp [hp, hu]
    · right; left
      apply nn
      step_simp hp prog_eq; simp [hu]
  · left; step_simp hp prog_eq; simp [hp]
  · left; step_simp hp prog_eq; simp [hp]
  · by_cases htc : (s.cpu h).l "tc" < (s.cpu h).l "nc"
    · right; right
      step_simp hp prog_eq; simp [htc, nest15, pushing]
    · right; left
      apply nn
      step_simp hp prog_eq; simp [htc]

/-! ## Section 4: The measure exists, within the bound -/

/-- The single-lock measure of a `Want` state, within `ACQ_MAX`. -/
theorem leaf_meas (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (S D : Nat) {l : Nat}
    (hW : Want s l) : ∃ r, AMeas S D l s r ∧ r ≤ ACQ_MAX n S D := by
  by_cases h0 : s.g "owner" l = 0
  · obtain ⟨c0, hc0⟩ := phaseB_exists hn hr hW h0
    have hbd := (brk_bd hn hr hc0).2
    exact ⟨brk s (s.cpu c0), Or.inr ⟨h0, c0, hc0, Nat.le_refl _⟩, by unfold ACQ_MAX; omega⟩
  · obtain ⟨h, hh⟩ := owner_real hr l h0
    exact ⟨holdRk S D s l h, Or.inl ⟨h, hh, Nat.le_refl _⟩, (holdRk_bd hn hr S D hh hW.nest).2⟩

/-- A last lock whose holder is not in the preamble is a `Want`
state of lendlock2_progress.lean. -/
theorem leaf_want {l : Nat} (hg : GoodOp s) (hlk : 1 ≤ l ∧ l ≤ NLOCKS)
    (hsome : ∃ c : Fin n, wants (s.cpu c) l) (hna : ¬ acq s l) (hnh : NoHop s l)
    (hpre : ¬ ∃ h : Fin n, s.g "owner" l = h.val + 1 ∧ 8 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 14) :
    Want s l := by
  refine ⟨hlk, hg, ?_, hsome, hna⟩
  intro c hco hnest
  by_cases h14 : (s.cpu c).pc ≤ 14
  · exact hpre ⟨c, hco, hnest.1, h14⟩
  · exact hnh c hco ⟨by omega, hnest.2.1, hnest.2.2⟩

/-- **Every chain has a measure within the bound of its first lock's
class.** -/
theorem cmeas_bound (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (S D : Nat)
    (hg : GoodOp s) {y : Nat} (hf : Fresh s y) :
    (1 ≤ y ∧ y ≤ NLOCKS) → (∃ c : Fin n, wants (s.cpu c) y) →
    ∃ r, CMeas S D s y r ∧ r ≤ chainB n S D (s.g "cls" y) := by
  have hI := inv_reach hr
  induction hf with
  | @leaf l hna hnh =>
    intro hlk hsome
    by_cases hpre : ∃ h : Fin n, s.g "owner" l = h.val + 1 ∧ 8 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 14
    · obtain ⟨h, ho, h8, h14⟩ := hpre
      have hc : s.g "cls" l < NCLASS := hI.life.clsB _ (owned_alive hI (by omega))
      have hs := chainB_succ n S D hc
      refine ⟨_, CMeas.pre ho h8 h14 (Nat.le_refl _), ?_⟩
      unfold CH_STEP at hs
      omega
    · have hW := leaf_want hg hlk hsome hna hnh hpre
      obtain ⟨r, hm, hle⟩ := leaf_meas hn hr S D hW
      obtain ⟨c, hc⟩ := hsome
      have hal : s.g "gets" l % 2 = 0 := by
        have h1 := inUse_alive hI (wants_inUse hc)
        rw [hc.1] at h1
        exact h1
      have hs := chainB_succ n S D (hI.life.clsB _ hal)
      refine ⟨r, CMeas.leaf hW.nest hm, ?_⟩
      unfold CH_STEP at hs
      omega
  | @hop l l' hna hhop _ ih =>
    intro hlk hsome
    obtain ⟨h, ho, hn15, rfl⟩ := hhop
    obtain ⟨hlt, hal, hrg⟩ := hop_cls hr ho hn15
    obtain ⟨r', hC, hle⟩ := ih hrg ⟨h, nest15_wants hn15⟩
    have hcl : s.g "cls" l < NCLASS := by
      have := hI.life.clsB _ hal
      omega
    have hs := chainB_succ n S D hcl
    have ha := chainB_anti n S D (a := s.g "cls" l + 1) (b := s.g "cls" ((s.cpu h).l "l")) (by omega)
    refine ⟨ACQ_MAX n S D + 1 + r', CMeas.hop ⟨h, ho, hn15, rfl⟩ hC (Nat.le_refl _), ?_⟩
    unfold CH_STEP at hs
    omega

/-! ## Section 5: The awaited CPU -/

theorem caw_leaf {S D l : Nat} {m : Fin n} (hnn : NoNest s l) (ha : CAw S D s l m) :
    AAw S D l s m := by
  cases ha with
  | leaf _ h => exact h
  | hop hh _ =>
    obtain ⟨h, ho, hn15, -⟩ := hh
    exact absurd hn15 (noNest_noHop hnn h ho)

theorem caw_pre {S D l : Nat} {m h : Fin n} (ho : s.g "owner" l = h.val + 1)
    (h14 : (s.cpu h).pc ≤ 14) (ha : CAw S D s l m) : m = h := by
  cases ha with
  | leaf _ hA =>
    rcases hA with ⟨h1, hh1, haw⟩ | ⟨h0, -⟩
    · have e : h1 = h := Fin.ext (by omega)
      have hno : ¬ (257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369) := by omega
      rw [e] at haw
      unfold holdAw at haw
      simp only [eq_false hno, ↓reduceIte] at haw
      exact haw
    · omega
  | hop hh _ =>
    obtain ⟨h1, hh1, hn15, -⟩ := hh
    have e : h1 = h := Fin.ext (by omega)
    rw [e] at hn15
    have := hn15.1
    omega

theorem caw_hop {S D l : Nat} {m h : Fin n} (ho : s.g "owner" l = h.val + 1)
    (hn15 : nest15 (s.cpu h)) (ha : CAw S D s l m) : CAw S D s ((s.cpu h).l "l") m := by
  cases ha with
  | leaf hnh _ => exact absurd hn15 (hnh h ho)
  | hop hh ha' => rw [← hop_det hh ho]; exact ha'

/-- **Every chain names an awaited CPU.** -/
theorem caw_exists (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (S D : Nat)
    (hg : GoodOp s) {y : Nat} (hf : Fresh s y) :
    (1 ≤ y ∧ y ≤ NLOCKS) → (∃ c : Fin n, wants (s.cpu c) y) → ∃ m : Fin n, CAw S D s y m := by
  induction hf with
  | @leaf l hna hnh =>
    intro hlk hsome
    by_cases hpre : ∃ h : Fin n, s.g "owner" l = h.val + 1 ∧ 8 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 14
    · obtain ⟨h, ho, h8, h14⟩ := hpre
      have hno : ¬ (257 ≤ (s.cpu h).pc ∧ (s.cpu h).pc ≤ 369) := by omega
      refine ⟨h, CAw.leaf hnh (Or.inl ⟨h, ho, ?_⟩)⟩
      unfold holdAw
      simp only [eq_false hno, ↓reduceIte]
    · obtain ⟨m, hm⟩ := acq_awaited hn hr S D (leaf_want hg hlk hsome hna hnh hpre)
      exact ⟨m, CAw.leaf hnh hm⟩
  | @hop l l' hna hhop _ ih =>
    intro hlk hsome
    obtain ⟨h, ho, hn15, rfl⟩ := hhop
    obtain ⟨m, hm⟩ := ih (hop_cls hr ho hn15).2.2 ⟨h, nest15_wants hn15⟩
    exact ⟨m, CAw.hop ⟨h, ho, hn15, rfl⟩ hm⟩

/-! ## Section 6: The step, the ranking and `Live` -/

/-- The preamble's holder, its own step: the measure falls. -/
theorem pre_own (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (S D : Nat) {l : Nat}
    {h : Fin n} (ho : s.g "owner" l = h.val + 1) (h8 : 8 ≤ (s.cpu h).pc)
    (h14 : (s.cpu h).pc ≤ 14) (v : Nat) (hg' : GoodOp (step prog s h v))
    (hf' : Fresh (step prog s h v) l) :
    ∃ r', CMeas S D (step prog s h v) l r' ∧
      r' < chainB n S D (s.g "cls" l + 1) + ACQ_MAX n S D + 1 + (15 - (s.cpu h).pc) := by
  have hI := inv_reach hr
  have hcls' : (step prog s h v).g "cls" l = s.g "cls" l :=
    alive_keeps_cls hI h v (owned_alive hI (by omega))
  obtain ⟨ho', hcase⟩ := pre_step ho h8 h14 v
  rcases hcase with ⟨h8', h14', hpc'⟩ | hnn' | hn15'
  · refine ⟨_, CMeas.pre ho' h8' h14' (Nat.le_refl _), ?_⟩
    rw [hcls', hpc']
    omega
  · have hb := (holdRk_bd hn (hr.next h v) S D ho' hnn').2
    exact ⟨_, CMeas.leaf hnn' (Or.inl ⟨h, ho', Nat.le_refl _⟩), by omega⟩
  · have hfl := fresh_hop hf' ho' hn15'
    obtain ⟨hlt, -, hrg⟩ := hop_cls (hr.next h v) ho' hn15'
    obtain ⟨r2, hC, hle⟩ := cmeas_bound hn (hr.next h v) S D hg' hfl hrg
      ⟨h, nest15_wants hn15'⟩
    have ha := chainB_anti n S D (a := s.g "cls" l + 1)
      (b := (step prog s h v).g "cls" (((step prog s h v).cpu h).l "l")) (by omega)
    refine ⟨ACQ_MAX n S D + 1 + r2, CMeas.hop ⟨h, ho', hn15', rfl⟩ hC (Nat.le_refl _), ?_⟩
    omega

/-- **The chain's step**: any step that keeps the chain fresh does
not raise the measure, and a step of the awaited CPU lowers it. -/
theorem chain_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {S D : Nat}
    (hS : 0 < S) (hD : 0 < D) (hg : GoodOp s) (k : Fin n) (v : Nat)
    (hg' : GoodOp (step prog s k v)) {l r : Nat} (hm : CMeas S D s l r) :
    (1 ≤ l ∧ l ≤ NLOCKS) → (∃ c : Fin n, wants (s.cpu c) l) → Fresh s l →
    Fresh (step prog s k v) l →
    ∃ r', CMeas S D (step prog s k v) l r' ∧ r' ≤ r ∧ (CAw S D s l k → r' < r) := by
  have hI := inv_reach hr
  induction hm with
  | @leaf l r hnn hA =>
    intro hlk hsome hf hf'
    have hW : Want s l := ⟨hlk, hg, hnn, hsome, fresh_nacq hf⟩
    have hnn' := noNest_step hr hg hnn k v
    obtain ⟨c, hc⟩ := hsome
    have hW' : Want (step prog s k v) l :=
      ⟨hlk, hg', hnn', ⟨c, (wants_step hc k v).resolve_right (fresh_nacq hf')⟩, fresh_nacq hf'⟩
    obtain ⟨r', hm', hle, hlt⟩ := (ranked_acquire hn hS hD l).step k v hr hW hA hW'
    exact ⟨r', CMeas.leaf hnn' hm', hle, fun ha => hlt (caw_leaf hnn ha)⟩
  | @pre l r h ho h8 h14 hle =>
    intro hlk hsome hf hf'
    by_cases hkh : k = h
    · subst hkh
      obtain ⟨r', h1, h2⟩ := pre_own hn hr S D ho h8 h14 v hg' hf'
      exact ⟨r', h1, by omega, fun _ => by omega⟩
    · have hcls' : (step prog s k v).g "cls" l = s.g "cls" l :=
        alive_keeps_cls hI k v (owned_alive hI (by omega))
      have hcpu : (step prog s k v).cpu h = s.cpu h := step_other k h v (fun e => hkh e.symm)
      refine ⟨r, CMeas.pre (owner_other_held hr v ho hkh) (by rw [hcpu]; exact h8)
        (by rw [hcpu]; exact h14) (by rw [hcls', hcpu]; exact hle), Nat.le_refl _, fun ha => ?_⟩
      exact absurd (caw_pre ho h14 ha) hkh
  | @hop l l' r r1 hhop _ hle ih =>
    intro hlk hsome hf hf'
    obtain ⟨h, ho, hn15, rfl⟩ := hhop
    have hfl := fresh_hop hf ho hn15
    obtain ⟨ho', hcase⟩ := hop_step hr ho hn15 k v
    rcases hcase with ⟨hn15', hl'⟩ | hnn'
    · have hfl' : Fresh (step prog s k v) ((s.cpu h).l "l") := by
        have h1 := fresh_hop hf' ho' hn15'
        rwa [hl'] at h1
      obtain ⟨r1', hC', hle', hlt'⟩ :=
        ih (hop_cls hr ho hn15).2.2 ⟨h, nest15_wants hn15⟩ hfl hfl'
      refine ⟨ACQ_MAX n S D + 1 + r1', CMeas.hop ⟨h, ho', hn15', hl'⟩ hC' (Nat.le_refl _),
        by omega, fun ha => ?_⟩
      have h1 := hlt' (caw_hop ho hn15 ha)
      omega
    · have hb := (holdRk_bd hn (hr.next k v) S D ho' hnn').2
      exact ⟨_, CMeas.leaf hnn' (Or.inl ⟨h, ho', Nat.le_refl _⟩), by omega, fun _ => by omega⟩

theorem cmeas_pos (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {S D : Nat}
    (hS : 0 < S) (hD : 0 < D) (hg : GoodOp s) {l r : Nat} (hm : CMeas S D s l r) :
    (1 ≤ l ∧ l ≤ NLOCKS) → (∃ c : Fin n, wants (s.cpu c) l) → Fresh s l → 0 < r := by
  cases hm with
  | leaf hnn hA =>
    intro hlk hsome hf
    exact (ranked_acquire hn hS hD l).pos hr ⟨hlk, hg, hnn, hsome, fresh_nacq hf⟩ hA
  | pre _ _ _ hle => intro _ _ _; omega
  | hop _ _ hle => intro _ _ _; omega

theorem ranked_chain (hn : n ≤ MAX_CPUS) {S D : Nat} (hS : 0 < S) (hD : 0 < D) (l : Nat) :
    Ranked prog (init n) (fun s => WantN s l) (NAw S D l) (NMeas S D l) where
  pos := fun hr hW hm => cmeas_pos hn hr hS hD hW.good hm hW.lock hW.some hW.fresh
  step := fun k v hr hW hm hW' =>
    chain_step hn hr hS hD hW.good k v hW'.good hm hW.lock hW.some hW.fresh hW'.fresh

/-- **Bounded lock-taking liveness (`Live`) for `lendlock2.prog`, the
holders' nested acquires included.** From any reachable state on
`n ≤ MAX_CPUS` CPUs, while lock `l` is wanted and no lock on its
chain has just been taken (`WantN s l`), the CPUs awaited by
`NAw S D l` take at most `ACQ_CHAIN_MAX n S D` steps between them.
It is NOT a bound on the steps before `l` is taken if other CPUs
barge on the chain's locks: each barge ends `WantN` for a state and
the count begins again (this file's head). -/
theorem acquire_chain_bounded :
    Concurrency.Adaptive.Spec.Live prog (Sound (n := n)) WantN NAw (ACQ_CHAIN_MAX n) := by
  intro S D s0 s hS0 hS hD l σ c hr ha
  have hrInit : Reach prog (init n) s := reach_trans hS0.2 hr
  by_cases hW : WantN s l
  · obtain ⟨r, hm, hle⟩ := cmeas_bound hS0.1 hrInit S D hW.good hW.fresh hW.lock hW.some
    have h1 := (ranked_chain hS0.1 hS hD l).bound hrInit hm ha
    have h2 := chainB_anti n S D (Nat.zero_le (s.g "cls" l))
    have h3 : chainB n S D 0 = ACQ_CHAIN_MAX n S D := rfl
    omega
  · have := ha.zero_of_done hW; omega

/-- Every `WantN` state has an awaited CPU. -/
theorem chain_awaited (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (S D : Nat) {l : Nat}
    (hW : WantN s l) : ∃ m : Fin n, NAw S D l s m :=
  caw_exists hn hr S D hW.good hW.fresh hW.lock hW.some

/-! ## Section 7: What ends `WantN`, and the old `Want` -/

/-- On a reached state a live lock's chain is fresh, or a lock on it
has just been taken: the chain is never too long for `Fresh`. -/
theorem fresh_or_acq (hr : Reach prog (init n) s) :
    ∀ (d l : Nat), s.g "gets" l % 2 = 0 → NCLASS - s.g "cls" l ≤ d →
      Fresh s l ∨ ∃ m, OnChain s l m ∧ acq s m := by
  have hI := inv_reach hr
  intro d
  induction d with
  | zero =>
    intro l hal hd
    have := hI.life.clsB _ hal
    omega
  | succ d ih =>
    intro l hal hd
    by_cases ha : acq s l
    · exact Or.inr ⟨l, OnChain.here l, ha⟩
    by_cases hh : ∃ l', Hop s l l'
    · obtain ⟨l', hh⟩ := hh
      have hh0 := hh
      obtain ⟨h, ho, hn15, rfl⟩ := hh
      obtain ⟨hlt, hal', -⟩ := hop_cls hr ho hn15
      rcases ih _ hal' (by omega) with hf | ⟨m, hoc, hacq⟩
      · exact Or.inl (Fresh.hop ha hh0 hf)
      · exact Or.inr ⟨m, OnChain.hop hh0 hoc, hacq⟩
    · exact Or.inl (Fresh.leaf ha (fun h ho hn15 => hh ⟨_, h, ho, hn15, rfl⟩))

/-- **A step that ends `WantN` (while `GoodOp` still holds) ends where
a compare-and-swap has just taken a lock on the chain from `l`.** -/
theorem wantN_exit (hr : Reach prog (init n) s) {l : Nat} (hW : WantN s l)
    (k : Fin n) (v : Nat) (hg : GoodOp (step prog s k v))
    (hd : ¬ WantN (step prog s k v) l) :
    ∃ m, OnChain (step prog s k v) l m ∧ acq (step prog s k v) m := by
  obtain ⟨c, hc⟩ := hW.some
  rcases wants_step hc k v with hw | ha
  · have hal : (step prog s k v).g "gets" l % 2 = 0 := by
      have h1 := inUse_alive (inv_reach (hr.next k v)) (wants_inUse hw)
      rw [hw.1] at h1
      exact h1
    rcases fresh_or_acq (hr.next k v) NCLASS l hal (Nat.sub_le _ _) with hf | hx
    · exact absurd (WantN.mk hW.lock hg ⟨c, hw⟩ hf) hd
    · exact hx
  · exact ⟨l, OnChain.here l, ha⟩

/-- Every state lendlock2_progress.lean's theorem covered is covered
here. -/
theorem want_wantN {l : Nat} (hW : Want s l) : WantN s l :=
  ⟨hW.lock, hW.good, hW.some, Fresh.leaf hW.fresh (noNest_noHop hW.nest)⟩

/-- And there the awaited CPUs are the same. -/
theorem naw_noNest {S D l : Nat} {m : Fin n} (hnn : NoNest s l) :
    NAw S D l s m ↔ AAw S D l s m :=
  ⟨caw_leaf hnn, CAw.leaf (noNest_noHop hnn)⟩

/-! ### With no barge -/

/-- **A barge on `l`'s chain**: a compare-and-swap has just taken a
lock further down the chain from `l`, which its waiter, a holder on
the chain, still wants. -/
def Barge (s : Sys n) (l : Nat) : Prop :=
  ∃ m, OnChain s l m ∧ m ≠ l ∧ acq s m

/-- A run on which the discipline `GoodOp` is kept, nobody barges on
`l`'s chain and `l` itself is not yet taken. -/
def NoBargeRun (l : Nat) : Sys n → Trace n → Prop
  | _, [] => True
  | s, x :: σ =>
    GoodOp (step prog s x.1 x.2) ∧ ¬ Barge (step prog s x.1 x.2) l ∧
    ¬ acq (step prog s x.1 x.2) l ∧ NoBargeRun l (step prog s x.1 x.2) σ

/-- On such a run the lock stays wanted: the whole run is one
stretch of the count. -/
theorem nobarge_awaited (S D : Nat) {l : Nat} :
    ∀ (σ : Trace n) (s : Sys n), Reach prog (init n) s → WantN s l → NoBargeRun l s σ →
      WantN (runTrace prog s σ) l ∧
      ∃ c, Awaited prog (fun s => WantN s l) (NAw S D l) s σ c
  | [], s, _, hW, _ => ⟨hW, 0, Awaited.nil s⟩
  | (k, v) :: σ, s, hr, hW, hq => by
    obtain ⟨hg, hnb, hna, hrest⟩ := hq
    have hW' : WantN (step prog s k v) l := by
      refine Classical.byContradiction fun hd => ?_
      obtain ⟨m, hc, ha⟩ := wantN_exit hr hW k v hg hd
      by_cases e : m = l
      · rw [e] at ha
        exact hna ha
      · exact hnb ⟨m, hc, e, ha⟩
    obtain ⟨hend, c, hc⟩ := nobarge_awaited S D σ _ (hr.next k v) hW' hrest
    refine ⟨hend, ?_⟩
    by_cases haw : NAw S D l s k
    · exact ⟨c + 1, Awaited.hit hW haw hc⟩
    · exact ⟨c, Awaited.miss hW haw hc⟩

/-- **With no barge, the bound is of the whole wait.** From a
reached state in which `l` is wanted, along any run that keeps
`GoodOp`, on which no compare-and-swap takes a lock further down
`l`'s chain while its waiter wants it (`Barge`), and up to the
taking of `l`: the CPUs awaited take at most `ACQ_CHAIN_MAX n S D`
steps between them in the whole run, the chain holders' own takings
and unwindings included. -/
theorem nobarge_bounded (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {S D : Nat}
    (hS : 0 < S) (hD : 0 < D) {l : Nat} (hW : WantN s l) {σ : Trace n}
    (hq : NoBargeRun l s σ) :
    ∃ c, Awaited prog (fun s => WantN s l) (NAw S D l) s σ c ∧ c ≤ ACQ_CHAIN_MAX n S D := by
  obtain ⟨-, c, hc⟩ := nobarge_awaited S D σ s hr hW hq
  exact ⟨c, hc, acquire_chain_bounded (n := n) ⟨hn, hr⟩ hS hD l .refl hc⟩

/-! ## Section 8: A waiting holder is reached (`nest_reached`, `nest_wantN`) -/

/-- A 3-CPU trace. CPU 2 retires lock 2 and gives it class 1, takes
it and goes off its CPU (pc `382`). CPU 1 takes lock 1 (class 0),
then sets out for lock 2, finds its holder off its CPU, lends to it
and sleeps (pc `238`). CPU 0 sets out for lock 1, finds its holder
asleep, lends through it to CPU 2 and sleeps (pc `238`). -/
def trNest : Trace 3 :=
  List.replicate 6 (⟨2, by omega⟩, 0) ++
  List.replicate 1 (⟨2, by omega⟩, 4) ++
  List.replicate 4 (⟨2, by omega⟩, 0) ++
  List.replicate 1 (⟨2, by omega⟩, 1) ++
  List.replicate 8 (⟨2, by omega⟩, 0) ++
  List.replicate 1 (⟨2, by omega⟩, 1) ++
  List.replicate 7 (⟨2, by omega⟩, 0) ++
  List.replicate 1 (⟨2, by omega⟩, 1) ++
  List.replicate 20 (⟨2, by omega⟩, 0) ++
  List.replicate 1 (⟨2, by omega⟩, 2) ++
  List.replicate 5 (⟨2, by omega⟩, 0) ++
  List.replicate 31 (⟨1, by omega⟩, 0) ++
  List.replicate 1 (⟨1, by omega⟩, 1) ++
  List.replicate 89 (⟨1, by omega⟩, 0) ++
  List.replicate 116 (⟨0, by omega⟩, 0)

def sNest : Sys 3 := runTrace prog (init 3) trNest

theorem sNest_reach : Reach prog (init 3) sNest :=
  Reach.runTrace .refl trNest

set_option maxRecDepth 400000 in
/-- **The chain is reached**: CPU 0 asleep on lock 1; lock 1's
holder CPU 1 asleep on lock 2, of class 1; lock 2's holder CPU 2 off
its CPU, lock 2's turnstile lending to it. -/
theorem nest_reached :
    (sNest.cpu ⟨0, by omega⟩).pc = 238 ∧
    (sNest.cpu ⟨0, by omega⟩).l "l" = 1 ∧
    sNest.g "state" 1 = BLOCKED ∧
    sNest.g "on" 1 = 1 ∧
    sNest.g "owner" 1 = 2 ∧
    (sNest.cpu ⟨1, by omega⟩).pc = 238 ∧
    (sNest.cpu ⟨1, by omega⟩).l "l" = 2 ∧
    sNest.g "state" 2 = BLOCKED ∧
    sNest.g "on" 2 = 2 ∧
    sNest.g "cls" 2 = 1 ∧
    sNest.g "owner" 2 = 3 ∧
    (sNest.cpu ⟨2, by omega⟩).pc = 382 ∧
    sNest.g "state" 3 = RUNNABLE ∧
    sNest.g "inh" 2 = 3 := by
  decide +kernel

/-- **Non-vacuity of the nested case**: at `sNest` lock 1 is wanted
in the new sense, its holder waits on lock 2 (`Hop`), and the old
`Want` is false. -/
theorem nest_wantN :
    Sound sNest ∧ WantN sNest 1 ∧ Hop sNest 1 2 ∧ ¬ Want sNest 1 := by
  obtain ⟨hp0, hl0, -, -, ho1, hp1, hl1, -, -, -, ho2, hp2, -, -⟩ := nest_reached
  have hna : ∀ y, ¬ acq sNest y := by
    rintro y ⟨c, -, hp, -⟩
    match c with
    | ⟨0, _⟩ => simp only [hp0] at hp; omega
    | ⟨1, _⟩ => simp only [hp1] at hp; omega
    | ⟨2, _⟩ => simp only [hp2] at hp; omega
  have hn1 : nest15 (sNest.cpu ⟨1, by omega⟩) :=
    ⟨by omega, by omega, fun hp => by unfold pushing at hp; omega⟩
  have hhop : Hop sNest 1 2 := ⟨⟨1, by omega⟩, ho1, hn1, hl1⟩
  have hleaf : NoHop sNest 2 := by
    intro h ho hn
    match h with
    | ⟨0, _⟩ => simp only [ho2] at ho; omega
    | ⟨1, _⟩ => simp only [ho2] at ho; omega
    | ⟨2, _⟩ => have := hn.2.1; omega
  refine ⟨⟨by decide, sNest_reach⟩, ⟨⟨by decide, by decide⟩, ?_, ?_, ?_⟩, hhop, ?_⟩
  · intro c hp _
    match c with
    | ⟨0, _⟩ => simp only [hp0] at hp; omega
    | ⟨1, _⟩ => simp only [hp1] at hp; omega
    | ⟨2, _⟩ => simp only [hp2] at hp; omega
  · exact ⟨⟨0, by omega⟩, hl0, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))⟩
  · exact Fresh.hop (hna 1) hhop (Fresh.leaf (hna 2) hleaf)
  · exact fun hW => hW.nest ⟨1, by omega⟩ ho1 ⟨by omega, by omega, hn1.2.2⟩

/-- info: 'Concurrency.LendLock2.acquire_chain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acquire_chain_bounded
/-- info: 'Concurrency.LendLock2.chain_awaited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_awaited
/-- info: 'Concurrency.LendLock2.wantN_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wantN_exit

/-- info: 'Concurrency.LendLock2.nobarge_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nobarge_bounded
/-- info: 'Concurrency.LendLock2.nest_wantN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nest_wantN

end Concurrency.LendLock2
