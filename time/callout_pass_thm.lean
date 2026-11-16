-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_pass_own
import time.callout_cap
import model.Frame

/-!
# time/callout_pass_thm.lean

The pass ends, and a due callout is run by it (PLAN.md, t1): of
time/callout.lean's program as X12c left it, for any number of CPUs,
on every schedule.

* `pass_ends`: one call of `callout_run_due` on CPU `k`, from its
  first instruction (pc 15) to its return (pc 84), takes at most
  `CALLOUT_PASS_MAX n = (CALLOUTS_MAX + 1) * (57 + CALLOUT_WAIT_MAX n)`
  steps of the CPUs awaited: its own, and in each of its sections'
  waits for the list's lock the steps of the CPUs whose tickets are
  served first (time/callout_wait.lean's `AwL`). Whatever the other
  CPUs arm and cancel meanwhile: a set links on the setter's own
  list, and `k` is in its pass, so nothing joins `k`'s list; a cancel
  unlinks, which leaves less to walk. No count of others' arms is in
  the statement. `pass_ends_len` is the same with the list's length
  at the call, `(L + 1) * (57 + CALLOUT_WAIT_MAX n)`.
  Its hypothesis: `k`'s tick count is below CALLOUT_NEVER. Without it
  the statement is false: a CPU whose ticks have reached CALLOUT_NEVER
  never returns from the call, every pass finding the hint, NEVER,
  reached (time/callout_sim.py `never`, a directed schedule). The
  tick count does not move while the CPU is in its pass (only its own
  tick advances it), so the hypothesis at the call is the hypothesis
  throughout. It is the strongest bound this ranking gives, not the
  simulator's: a pass over `L` callouts with `D` due is at most
  `L / CALLOUT_BATCH + D + 1` sections there; the ranking pays a
  section for every callout passed, `L + 1` sections.
* `due_run`: a callout on `k`'s list and due at `k`'s tick count when
  the call starts (pc 15) is off that list when the call returns (pc
  84): popped and its function called by the call, or cancelled by
  another CPU. One pass, not two: in the model a callout cannot fall
  due during its CPU's pass, nor join its list (the tick count is the
  CPU's own and a set the CPU's own), so "within two passes" of
  time/INVARIANTS.md is "within one" here; the second pass is the
  kernel's, whose tick stub may advance the count between two
  sections of a pass, which the model's test does not do
  (time/callout.lean: "the stub's arrival is not modelled").
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

instance (k : Fin n) (s : Sys n) : Decidable (Waiting k s) := by unfold Waiting; infer_instance

/-! ## The wait inside the pass -/

/-- The lock wait's rank (time/callout_wait.lean's `MeasW`). -/
def wv (k : Fin n) (s : Sys n) : Nat :=
  spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) +
    cpuSum s.cpu (term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k))))

/-- The wait's rank is within `CALLOUT_WAIT_MAX n`. -/
theorem wv_le (k : Fin n) : wv k s ≤ CALLOUT_WAIT_MAX n := by
  have hsp := spin_le (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k)
  have hsum : cpuSum s.cpu (term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)))) +
      (6 + CALLOUT_SECTION_MAX) ≤ n * (6 + CALLOUT_SECTION_MAX) := by
    have := sum_le_pred (fun c => term (lq (s.cpu k)) ((s.cpu k).l "tk")
      (s.g "cl_owner" (lq (s.cpu k))) (s.cpu c)) (6 + CALLOUT_SECTION_MAX) k
      (term_zero (fun ha => Nat.lt_irrefl _ ha.2.2)) (List.finRange n) (List.mem_finRange k)
      (fun a _ => term_le _ _ _ _)
    rwa [List.length_finRange] at this
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  unfold wv CALLOUT_WAIT_MAX
  have hmul : n * (6 + CALLOUT_SECTION_MAX) =
      (n - 1) * (6 + CALLOUT_SECTION_MAX) + (6 + CALLOUT_SECTION_MAX) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.succ_mul]
  omega

/-- The pass's rank and its lock wait's. -/
def tot (n : Nat) (k : Fin n) (Q : Nat → List Nat) (s : Sys n) : Nat :=
  prk n (Q k.val) s.g (s.cpu k) + (if Waiting k s then wv k s else 0)

theorem prk_pos (n : Nat) (L : List Nat) (g : Store) (c : Cpu) (hP : inPass c) : 0 < prk n L g c := by
  unfold inPass at hP
  pc_cases c.pc : 15 .. 85 with hp
  · omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · simp [prk, hp] <;> (repeat' split) <;> omega
  · omega

/-- The ticket: the wait's rank is within the budget the rank kept for
it. -/
theorem ticket_prk (k : Fin n) (v : Nat) (L : List Nat) (hp : (s.cpu k).pc = 21) :
    prk n L (step prog s k v).g ((step prog s k v).cpu k) + CALLOUT_WAIT_MAX n <
      prk n L s.g (s.cpu k) := by
  step_simp hp prog_eq with [progL]
  simp [prk, rH, hp, upd_apply, Store.set_def]

/-- In the spin the pass's rank stands still. -/
theorem spin_prk (k : Fin n) (v : Nat) (L : List Nat) (hp : 22 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 26) :
    prk n L (step prog s k v).g ((step prog s k v).cpu k) = prk n L s.g (s.cpu k) := by
  pc_cases (s.cpu k).pc : 22 .. 27 with hq
  · omega
  · step_simp hq prog_eq with [progL]; simp [prk, rH, hq, upd_apply, Store.set_def]
  · by_cases hc0 : (s.cpu k).l "sv" = (s.cpu k).l "tk"
    · step_simp hq prog_eq with [progL]; simp [prk, rH, hq, hc0, upd_apply, Store.set_def]
    · step_simp hq prog_eq with [progL]; simp [prk, rH, hq, hc0, upd_apply, Store.set_def]
  · step_simp hq prog_eq with [progL]; simp [prk, rH, hq, upd_apply, Store.set_def]
  · step_simp hq prog_eq with [progL]; simp [prk, rH, hq, upd_apply, Store.set_def]
  · step_simp hq prog_eq with [progL]; simp [prk, rH, hq, upd_apply, Store.set_def]
  · omega

/-- The pop's unlink (pcs 54, 56): the cursor is past the callout
unlinked, so as much is ahead of it as before. -/
theorem unlink_prk {L L' : List Nat} (k : Fin n) (v : Nat) (hpc : (s.cpu k).pc = 54 ∨ (s.cpu k).pc = 56)
    (hL : fore L' (s.g "cscan" (s.cpu k).id) = fore L (s.g "cscan" (s.cpu k).id)) :
    prk n L' (step prog s k v).g ((step prog s k v).cpu k) < prk n L s.g (s.cpu k) := by
  rcases hpc with hp | hp
  · step_simp hp prog_eq with [progL]; simp [prk, rS, hp, upd_apply, Store.set_def, hL]
  · step_simp hp prog_eq with [progL]; simp [prk, rS, hp, upd_apply, Store.set_def, hL]

/-- Nothing enters the spin but the ticket (pc 21): a check of the
program's text. -/
def spinCheck : Bool :=
  (List.range progL.length).all fun p =>
    (21 ≤ p && p ≤ 26) ||
    match progL[p]? with
    | none => true
    | some ins => ins.plain && (ins.nextPcs p).all fun q => !(22 ≤ q && q ≤ 26)

set_option maxRecDepth 100000 in
theorem spin_check : spinCheck = true := by decide +kernel

theorem next_not_spin (k : Fin n) (v : Nat) (hp : ¬ (21 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 26)) :
    ¬ (22 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 26) := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; intro h; exact hp ⟨by omega, by omega⟩
  · have hins' := hins
    rw [prog_eq] at hins'
    have hlt : (s.cpu k).pc < progL.length := (List.getElem?_eq_some_iff.1 hins').1
    have := List.all_eq_true.1 spin_check _ (List.mem_range.2 hlt)
    have h1 : (21 ≤ (s.cpu k).pc && (s.cpu k).pc ≤ 26) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [h1, hins', Bool.false_or, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨hpl, hnx⟩ := this
    rw [step_cpu hins hpl]
    have hm := Wait.exec_pc_mem s.g (s.cpu k) v ins
    have := hnx _ hm
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
    omega

/-! ## The ranking -/

/-- `k` is in `callout_run_due`. -/
def PassP (k : Fin n) (s : Sys n) : Prop := inPass (s.cpu k)

/-- Whom the pass waits on: itself, or in its lock's spin the CPU the
lock is serving. -/
def AwP (k : Fin n) (s : Sys n) (j : Fin n) : Prop :=
  (Waiting k s ∧ AwL k s j) ∨ (¬ Waiting k s ∧ j = k)

def MeasP (k : Fin n) (s : Sys n) (m : Nat) : Prop :=
  ∃ Q, Inv s Q ∧ PassAux s.g (s.cpu k) ∧ m = tot n k Q s

theorem waiting_spin {k : Fin n} (hP : inPass (s.cpu k)) (hw : Waiting k s) :
    22 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 26 := by
  obtain ⟨h1, h2⟩ := hw; unfold holding at h1; unfold inCrit at h2; unfold inPass at hP; omega

theorem not_waiting {k : Fin n} (hP : inPass (s.cpu k)) (hw : ¬ (22 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 26)) :
    ¬ Waiting k s := fun h => hw (waiting_spin hP h)

/-- The own step's facts, read off the invariant. -/
theorem own_aux' {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hP : inPass (s.cpu k))
    (ha : PassAux s.g (s.cpu k)) : PassAux (step prog s k v).g ((step prog s k v).cpu k) :=
  have hc := h.cpu k
  own_aux k v hP ha (fun e => hc.me (Or.inl e)) (fun e => h.ids k ▸ hc.now e)
    (fun e => h.ids k ▸ hc.eMn (Or.inr e)) hc.due01 hc.dueN

/-- **The pass's ranking** (model/Progress.lean): positive in the
pass, raised by no step of any CPU, lowered by every step of the CPU
awaited. -/
theorem pass_ranked (k : Fin n) : Ranked prog (init n) (PassP k) (AwP k) (MeasP k) where
  pos := by
    intro s m _ hP hm
    obtain ⟨Q, -, -, rfl⟩ := hm
    unfold tot; have := prk_pos n (Q k.val) s.g (s.cpu k) hP; omega
  step := by
    intro s m j v hr hP hm hP'
    obtain ⟨Q, hQ, ha, rfl⟩ := hm
    obtain ⟨Q', hQ'⟩ := inv_step hQ j v
    unfold PassP at hP hP'
    by_cases hjk : j = k
    · subst hjk
      have ha' := own_aux' hQ j v hP ha
      refine ⟨tot n j Q' (step prog s j v), ⟨Q', hQ', ha', rfl⟩, ?_⟩
      unfold tot
      by_cases h21 : (s.cpu j).pc = 21
      · have hnw : ¬ Waiting j s := fun hw => by have := waiting_spin hP hw; omega
        have hL : Q' j.val = Q j.val := by
          rcases list_step hQ j v hQ' j.val (fun e => by omega) with e | ⟨_, _, _, _, _, _, _, _, _, hp⟩
          · exact e
          · omega
        have ht := ticket_prk (n := n) j v (Q j.val) h21
        have hw := wv_le (s := step prog s j v) j
        rw [hL]; simp only [hnw, ↓reduceIte]
        split <;> exact ⟨by omega, fun _ => by omega⟩
      by_cases hsp : 22 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 26
      · have hL : Q' j.val = Q j.val := by
          rcases list_step hQ j v hQ' j.val (fun e => by omega) with e | ⟨_, _, _, _, _, _, _, _, _, hp⟩
          · exact e
          · omega
        have hw : Waiting j s := ⟨by unfold holding; omega, by unfold inCrit; omega⟩
        rw [hL, spin_prk j v (Q j.val) hsp]
        simp only [hw, ↓reduceIte]
        by_cases hw' : Waiting j (step prog s j v)
        · obtain ⟨m', hm', hle, hlt⟩ := (wait_ranked j).step j v hr hw rfl hw'
          simp only [hw', ↓reduceIte]
          unfold MeasW at hm'
          refine ⟨by unfold wv; omega, fun hA => ?_⟩
          rcases hA with ⟨-, hA⟩ | ⟨hA, -⟩
          · have := hlt hA; unfold wv; omega
          · exact absurd hw hA
        · simp only [hw', ↓reduceIte]
          have := spin_pos (s.g "cl_owner" (lq (s.cpu j))) (s.cpu j)
          unfold wv; exact ⟨by omega, fun _ => by omega⟩
      · have hnw := not_waiting hP hsp
        have hnw' : ¬ Waiting j (step prog s j v) :=
          not_waiting hP' (next_not_spin j v (fun e => by omega))
        simp only [hnw, hnw', ↓reduceIte, Nat.add_zero]
        by_cases h5456 : (s.cpu j).pc = 54 ∨ (s.cpu j).pc = 56
        · have hsc := ha.scNx (by omega)
          have hL : fore (Q' j.val) (s.g "cscan" (s.cpu j).id) =
              fore (Q j.val) (s.g "cscan" (s.cpu j).id) := by
            rcases list_step hQ j v hQ' j.val (fun e => by omega) with e |
                ⟨A, x, B, hold, hnew, -, -, -, hnx, -⟩
            · rw [e]
            · rw [hsc, hnx]
              rw [hQ.fore_of_cut (q := j.val) (A := A ++ [x]) (B := B) ⟨by rw [hold]; simp, rfl⟩,
                hQ'.fore_of_cut (q := j.val) (A := A) (B := B) ⟨hnew, rfl⟩]
          have := unlink_prk (n := n) j v h5456 hL
          exact ⟨by omega, fun _ => this⟩
        · have hL : Q' j.val = Q j.val := by
            rcases list_step hQ j v hQ' j.val (fun e => by unfold inPass at hP; omega) with e |
                ⟨_, _, _, _, _, _, _, _, _, hp⟩
            · exact e
            · unfold inPass at hP; omega
          rw [hL]
          have := own_rank hQ j v hP ha (by omega) (by omega) hP'
          exact ⟨by omega, fun _ => this⟩
    · obtain ⟨hle, ha'⟩ := other_step hQ hjk v hQ' hP ha
      refine ⟨tot n k Q' (step prog s j v), ⟨Q', hQ', ha', rfl⟩, ?_⟩
      unfold tot
      have hk := step_other (s := s) j k v hjk
      by_cases hw : Waiting k s
      · have hw' : Waiting k (step prog s j v) := by unfold Waiting; rw [hk]; exact hw
        obtain ⟨m', hm', hle', hlt⟩ := (wait_ranked k).step j v hr hw rfl hw'
        simp only [hw, hw', ↓reduceIte]
        unfold MeasW at hm'
        refine ⟨by unfold wv; omega, fun hA => ?_⟩
        rcases hA with ⟨-, hA⟩ | ⟨hA, -⟩
        · have := hlt hA; unfold wv; omega
        · exact absurd hw hA
      · have hw' : ¬ Waiting k (step prog s j v) := by unfold Waiting; rw [hk]; exact hw
        simp only [hw, hw', ↓reduceIte, Nat.add_zero]
        refine ⟨hle, fun hA => ?_⟩
        rcases hA with ⟨hA, -⟩ | ⟨-, hA⟩
        · exact absurd hA hw
        · exact absurd hA hjk

/-! ## The bound -/

/-- One call of `callout_run_due`, in steps of the CPUs awaited: a
section's own steps and lock wait, `57 + CALLOUT_WAIT_MAX n`, for each
callout the list can hold and one more. -/
def CALLOUT_PASS_MAX (n : Nat) : Nat := (Threads.CALLOUTS_MAX + 1) * (57 + CALLOUT_WAIT_MAX n)

theorem entry_le (n L : Nat) :
    bR n L + 11 + CALLOUT_WAIT_MAX n + 3 ≤ (L + 1) * (57 + CALLOUT_WAIT_MAX n) := by
  have e1 : (L + 1) * (57 + CALLOUT_WAIT_MAX n) = L * 57 + L * CALLOUT_WAIT_MAX n + (57 + CALLOUT_WAIT_MAX n) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  have e2 : (44 + CALLOUT_WAIT_MAX n) * L = 44 * L + L * CALLOUT_WAIT_MAX n := by
    rw [Nat.add_mul, Nat.mul_comm (CALLOUT_WAIT_MAX n) L]
  unfold bR eR secE
  rw [e1, e2]
  omega

/-- **The pass ends**, with the list's length `L` at the call: from
pc 15, along any execution, while CPU `k` is in `callout_run_due` the
CPUs awaited take at most `(L + 1) * (57 + CALLOUT_WAIT_MAX n)` steps;
given that `k`'s tick count is below CALLOUT_NEVER. -/
theorem pass_ends_len (k : Fin n) (hr : Reach prog (init n) s) (hp : (s.cpu k).pc = 15)
    (htk : s.g "ticks" k.val < NEVER) {Q : Nat → List Nat} (hQ : Inv s Q)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (PassP k) (AwP k) s σ c) :
    c ≤ ((Q k.val).length + 1) * (57 + CALLOUT_WAIT_MAX n) := by
  have hm : MeasP k s (tot n k Q s) := ⟨Q, hQ, aux_entry hp (by rw [hQ.ids k]; exact htk), rfl⟩
  have hb := (pass_ranked k).bound hr hm ha
  have hnw : ¬ Waiting k s := fun hw => by unfold Waiting holding at hw; omega
  have := entry_le n (Q k.val).length
  unfold tot at hb
  simp only [hnw, ↓reduceIte, Nat.add_zero, prk, hp, Nat.reduceLeDiff] at hb
  omega

/-- **The pass ends.** From the first instruction of
`callout_run_due` on CPU `k` (pc 15), along any execution, while `k`
is in the call the CPUs it waits on take at most `CALLOUT_PASS_MAX n`
steps between them: its own steps, and in its lock's spin those of
the CPUs served before it. Given that `k`'s tick count is below
CALLOUT_NEVER, whatever the other CPUs arm and cancel. -/
theorem pass_ends (k : Fin n) (hr : Reach prog (init n) s) (hp : (s.cpu k).pc = 15)
    (htk : s.g "ticks" k.val < NEVER)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (PassP k) (AwP k) s σ c) :
    c ≤ CALLOUT_PASS_MAX n := by
  obtain ⟨Q, hQ⟩ := inv_reach hr
  have h1 := pass_ends_len k hr hp htk hQ ha
  have hL := armed_capped hr k.val (Q k.val) (hQ.chain k.val)
  have h2 : ((Q k.val).length + 1) * (57 + CALLOUT_WAIT_MAX n) ≤ CALLOUT_PASS_MAX n :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## A due callout is run by the pass -/

set_option maxRecDepth 100000 in
theorem def_more : defCheck "more" [17, 71] = true := by decide +kernel

theorem keeps_more (k : Fin n) (v : Nat) (hp : (s.cpu k).pc ∉ [17, 71]) :
    ((step prog s k v).cpu k).l "more" = (s.cpu k).l "more" :=
  keeps_local def_more k v hp

/-- A listed callout's deadline is written by no step. -/
theorem dl_step {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) (v : Nat) {q x : Nat} (hx : x ∈ Q q) :
    (step prog s j v).g "dl" x = s.g "dl" x := by
  by_cases h106 : (s.cpu j).pc = 106
  · rw [step_store (ins_at h106 rfl)]
    simp only [Ref.at_name, Ref.eval_at, Expr.eval, Store.set_def]
    have hun := h.unlisted (h.setFresh j _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)).1
    have : x ≠ (s.cpu j).l "co" := fun e => hun q (e ▸ hx)
    simp [this]
  · exact keeps_frame keeps_dl j v (by simp [h106]) x

/-- What is due at `k`'s call stays due while listed, and once the
pass has decided to return the callout is off the list. -/
def DueX (k : Fin n) (x : Nat) (s : Sys n) : Prop :=
  ∀ Q, Inv s Q → (x ∈ Q k.val → s.g "dl" x ≤ s.g "ticks" k.val) ∧
    ((18 ≤ (s.cpu k).pc ∧ (s.cpu k).l "more" = 0) → x ∉ Q k.val)

theorem due_step {Q : Nat → List Nat} (h : Inv s Q) (k j : Fin n) (v : Nat) (x : Nat)
    (hP : inPass (s.cpu k)) (hP' : inPass ((step prog s j v).cpu k)) (ha : PassAux s.g (s.cpu k))
    (hd : DueX k x s) : DueX k x (step prog s j v) := by
  intro Q' h'
  have hsub : x ∈ Q' k.val → x ∈ Q k.val := by
    have h121 : (s.cpu j).pc = 121 → (s.cpu j).l "me" ≠ k.val := by
      intro e he
      by_cases hjk : j = k
      · subst hjk; unfold inPass at hP; omega
      · have := (h.cpu j).me (by omega); rw [this, h.ids j] at he; exact hjk (Fin.ext he)
    rcases list_step h j v h' k.val h121 with e | ⟨A, y, B, hold, hnew, -⟩
    · rw [e]; exact id
    · rw [hold, hnew]; intro hm; exact mem_mid hm
  have hti : (step prog s j v).g "ticks" k.val = s.g "ticks" k.val := by
    by_cases hjk : j = k
    · subst hjk; exact keeps_frame keeps_ticks j v (by unfold inPass at hP; simp; omega) _
    · exact other_ticks h hjk v
  obtain ⟨d1, d2⟩ := hd Q h
  refine ⟨fun hx => ?_, fun hm hx => ?_⟩
  · have hx0 := hsub hx
    rw [dl_step h j v hx0, hti]; exact d1 hx0
  · have hx0 := hsub hx
    by_cases hjk : j = k
    · subst hjk
      unfold inPass at hP
      by_cases h71 : (s.cpu j).pc = 71
      · have hcl := (h.cpu j).clean (Or.inl h71) x (by rw [h.ids j]; exact hx0)
        have hnow := ha.now70 (by omega)
        have hdl := d1 hx0
        rw [h.ids j] at hnow
        omega
      by_cases hlo : (s.cpu j).pc ≤ 17
      · exfalso
        have h15 : (s.cpu j).pc = 15 ∨ (s.cpu j).pc = 16 ∨ (s.cpu j).pc = 17 := by omega
        rcases h15 with hq | hq | hq
        · have : ((step prog s j v).cpu j).pc = 16 := by step_simp hq prog_eq with [progL]; simp
          omega
        · have : ((step prog s j v).cpu j).pc = 17 := by step_simp hq prog_eq with [progL]; simp
          omega
        · have : ((step prog s j v).cpu j).l "more" = 1 := by
            step_simp hq prog_eq with [progL]; simp [upd_apply]
          omega
      · have := keeps_more (s := s) j v (by simp; omega)
        exact d2 ⟨by omega, by omega⟩ hx0
    · have hk := step_other (s := s) j k v hjk
      rw [hk] at hm
      exact d2 hm hx0

/-- Along an execution on which `k` stays in its call, what the call's
CPU knows and what is due stand. -/
theorem due_along (k : Fin n) (x : Nat) {s : Sys n} {σ : Trace n} {c : Nat}
    (hw : Awaited prog (PassP k) (fun _ _ => True) s σ c) : Reach prog (init n) s →
    PassAux s.g (s.cpu k) → DueX k x s → PassP k (runTrace prog s σ) →
    PassAux (runTrace prog s σ).g ((runTrace prog s σ).cpu k) ∧ DueX k x (runTrace prog s σ) := by
  induction hw with
  | nil s => intro _ ha hd _; exact ⟨ha, hd⟩
  | @hit s j v σ c hP _ hrest ih =>
    intro hr ha hd hend
    have hP' : PassP k (step prog s j v) := hrest.pending hend
    obtain ⟨Q, hQ⟩ := inv_reach hr
    obtain ⟨Q', hQ'⟩ := inv_step hQ j v
    have ha' : PassAux (step prog s j v).g ((step prog s j v).cpu k) := by
      by_cases hjk : j = k
      · subst hjk; exact own_aux' hQ j v hP ha
      · exact (other_step hQ hjk v hQ' hP ha).2
    exact ih (hr.next j v) ha' (due_step hQ k j v x hP hP' ha hd) hend
  | @miss s j v σ c hP _ hrest ih =>
    intro hr ha hd hend
    have hP' : PassP k (step prog s j v) := hrest.pending hend
    obtain ⟨Q, hQ⟩ := inv_reach hr
    obtain ⟨Q', hQ'⟩ := inv_step hQ j v
    have ha' : PassAux (step prog s j v).g ((step prog s j v).cpu k) := by
      by_cases hjk : j = k
      · subst hjk; exact own_aux' hQ j v hP ha
      · exact (other_step hQ hjk v hQ' hP ha).2
    exact ih (hr.next j v) ha' (due_step hQ k j v x hP hP' ha hd) hend

/-- **A due callout is run by the pass.** CPU `k` calls
`callout_run_due` (pc 15) with its tick count below CALLOUT_NEVER and
at or past callout `x`'s deadline. Along any execution on which `k`
stays in the call, where the call returns (pc 84) `x` is on no list
the invariant has for `k`: it was popped by the call, its function
called and its running word cleared (pcs 54 to 80), or another CPU's
cancel unlinked it. One pass: nothing joins `k`'s list while `k` is
in the call, and its tick count stands still. -/
theorem due_run (k : Fin n) (x : Nat) (hr : Reach prog (init n) s) (hp : (s.cpu k).pc = 15)
    (htk : s.g "ticks" k.val < NEVER) (hdl : s.g "dl" x ≤ s.g "ticks" k.val)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (PassP k) (fun _ _ => True) s σ c)
    (hend : ((runTrace prog s σ).cpu k).pc = 84) :
    ∀ Q, Inv (runTrace prog s σ) Q → x ∉ Q k.val := by
  obtain ⟨Q0, hQ0⟩ := inv_reach hr
  have ha0 := aux_entry (g := s.g) hp (by rw [hQ0.ids k]; exact htk)
  have hd0 : DueX k x s := fun _ _ => ⟨fun _ => hdl, fun h => by omega⟩
  obtain ⟨ha', hd'⟩ := due_along k x ha hr ha0 hd0 (by unfold PassP inPass; omega)
  intro Q hQ
  exact (hd' Q hQ).2 ⟨by omega, ha'.m74 (Or.inr (Or.inr hend))⟩

/-! No `sorry` beneath the theorems. -/

/-- info: 'Time.Callout.pass_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pass_ends

/-- info: 'Time.Callout.due_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms due_run

end Time.Callout
