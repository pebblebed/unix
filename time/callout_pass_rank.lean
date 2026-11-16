-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_pass

/-!
# time/callout_pass_rank.lean

The pass's rank (PLAN.md, t1): one call of `callout_run_due` on CPU
`k`, from its first instruction (pc 15) to its return (pc 84), as a
number no step of any CPU raises and every step of the CPU awaited
lowers. The CPU awaited is `k` itself, or, while `k` spins for its
list's lock, the CPU whose ticket the lock is serving
(time/callout_wait.lean's `AwL`), whose steps lower the wait's own
rank `MeasW`, which the pass's rank includes there.

The rank (`prk`) counts, from where `k` stands, a section's own
steps and its lock wait, `secE n = 44 + CALLOUT_WAIT_MAX n`, for
each section still to come, and thirteen steps for each callout the
pass has not examined (`fore` of the list at the pass's place: its
cursor `cu` inside a section, `cscan` between, the head before the
first). Every section but the last examines a callout or pops one:
a section's budget is paid for by the callouts it passes, which is
why a section that has examined one (`n ≠ 0`, `wk`) holds its next
section's budget already. So the pass is at most `L + 1` sections
for a list of `L`.

What the rank needs beside the invariant is `PassAux`: the CPU's
tick count is below CALLOUT_NEVER, and the hint is above it once the
pass has reset it. Then the pass, finding the list's end, finds the
hint not reached (pc 70) and returns: the model's tick count is the
CPU's own, which only its own tick advances, so it does not move
while the CPU is in its pass. With the tick count at CALLOUT_NEVER
the pass goes round for ever (time/callout_sim.py, `never`).

Nothing another CPU does raises the rank: it may unlink a callout
from `k`'s list or move its cursor on (a cancel, holding the list's
lock, so only while `k` is between sections), and nothing links one
into it but `k`'s own set (`list_step`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-! ## The rank's pieces -/

/-- A section's own steps and its wait for the lock, at most. -/
def secE (n : Nat) : Nat := 44 + CALLOUT_WAIT_MAX n

/-- `secE n` sections for `R`, as an atom `omega` keeps. -/
def eR (n R : Nat) : Nat := secE n * R

theorem eR_succ (n R : Nat) : eR n (R + 1) = eR n R + secE n := by
  unfold eR; rw [Nat.mul_succ]
theorem eR_mono {n R R' : Nat} (h : R ≤ R') : eR n R ≤ eR n R' := Nat.mul_le_mul_left _ h
theorem eR_zero (n : Nat) : eR n 0 = 0 := by simp [eR]

/-- At a section's head with `R` callouts ahead: the walk, `R`
sections more, and this section's tail. -/
def bR (n R : Nat) : Nat := 13 * R + eR n R + 33
/-- At the walk's test, `m` examined in this section: a section that
has examined one holds the next one's budget too. -/
def wk (n R m : Nat) : Nat := 13 * R + (if m = 0 then eR n R else eR n R + secE n)
/-- Past a pop, the cursor ahead of the popped callout. -/
def t1 (n R : Nat) : Nat := 13 * R + eR n R + 13 + secE n
/-- Past a walk that ended at the list's end (`c = 0`) or the
batch's. -/
def t0 (n R c : Nat) : Nat := 13 * R + eR n R + (if c = 0 then 0 else secE n)

theorem bR_mono {n R R' : Nat} (h : R ≤ R') : bR n R ≤ bR n R' := by
  unfold bR; have := eR_mono (n := n) h; omega
theorem t1_mono {n R R' : Nat} (h : R ≤ R') : t1 n R ≤ t1 n R' := by
  unfold t1; have := eR_mono (n := n) h; omega
theorem t0_mono {n R R' c : Nat} (h : R ≤ R') : t0 n R c ≤ t0 n R' c := by
  unfold t0; have := eR_mono (n := n) h; split <;> omega

/-- The pass's place in the list at its section's head: the head
before the first section, the cursor after. -/
def rH (L : List Nat) (g : Store) (c : Cpu) : Nat :=
  if c.l "st" = 0 then L.length else fore L (g "cscan" c.id)
/-- At the walk's cursor. -/
def rC (L : List Nat) (c : Cpu) : Nat := fore L (c.l "cu")
/-- At the list's cursor word. -/
def rS (L : List Nat) (g : Store) (c : Cpu) : Nat := fore L (g "cscan" c.id)
def cz (c : Cpu) : Nat := if c.l "cu" = 0 then 0 else 1

/-- **The pass's rank** of CPU `c` over its list `L`, by pc. -/
def prk (n : Nat) (L : List Nat) (g : Store) (c : Cpu) : Nat :=
  if c.pc ≤ 17 then bR n L.length + 11 + CALLOUT_WAIT_MAX n + (18 - c.pc)
  else if c.pc = 18 then (if c.l "more" = 0 then 2 else bR n (rH L g c) + 11 + CALLOUT_WAIT_MAX n)
  else if c.pc ≤ 21 then bR n (rH L g c) + (29 - c.pc) + CALLOUT_WAIT_MAX n
  else if c.pc ≤ 27 then bR n (rH L g c) + 7
  else if c.pc = 28 then bR n L.length + 6
  else if c.pc ≤ 31 then bR n (rC L c) + (34 - c.pc)
  else if c.pc = 32 then bR n (rS L g c) + 3
  else if c.pc ≤ 34 then bR n (rC L c) + (35 - c.pc)
  else if c.pc = 35 then wk n (rC L c) (c.l "n") + (if c.l "due" = 1 then 27 else 33)
  else if c.pc ≤ 43 then wk n (rC L c) (c.l "n") + (68 - c.pc)
  else if c.pc = 44 then wk n (rC L c + 1) (c.l "n") + 24
  else if c.pc = 45 then wk n (rC L c + 1) (c.l "n" - 1) + 23
  else if c.pc = 46 then wk n (rC L c) (c.l "n") + 29
  else if c.pc = 47 then
    (if c.l "due" = 1 then wk n (rC L c) (c.l "n") + 28 else wk n (rC L c + 1) (c.l "n" - 1) + 22)
  else if c.pc ≤ 52 then
    (if c.l "due" = 1 then wk n (rC L c) (c.l "n") + (74 - c.pc) else t0 n (rC L c) (cz c) + 32)
  else if c.pc ≤ 55 then t1 n (rS L g c) + (74 - c.pc)
  else if c.pc ≤ 65 then t1 n (rS L g c) + (75 - c.pc)
  else if c.pc = 66 then t0 n (rC L c) (cz c) + 31
  else if c.pc ≤ 71 then t0 n (rS L g c) (cz c) + (97 - c.pc)
  else if c.l "more" = 0 then
    (if c.pc ≤ 72 then 9 else if c.pc ≤ 74 then 8 else if c.pc ≤ 78 then 82 - c.pc
     else if c.pc ≤ 83 then 3 else 1)
  else if c.pc ≤ 83 then
    (if c.l "due" = 1 then t1 n (rS L g c) + (84 - c.pc)
     else t0 n (rS L g c) 1 + (if c.pc ≤ 78 then 84 - c.pc else 5))
  else 1

/-! ## What the pass's CPU knows beside the invariant -/

/-- In `callout_run_due`. -/
def inPass (c : Cpu) : Prop := 15 ≤ c.pc ∧ c.pc ≤ 84

instance (c : Cpu) : Decidable (inPass c) := by unfold inPass; infer_instance

structure PassAux (g : Store) (c : Cpu) : Prop where
  /-- The hypothesis: no tick count reaches CALLOUT_NEVER. -/
  tk : g "ticks" c.id < NEVER
  /-- Once the pass has reset the hint, the hint is above the tick
  count: it is lowered only to deadlines not yet reached. -/
  hint : ((c.l "st" = 1 ∧ 18 ≤ c.pc ∧ c.pc ≤ 83) ∨ c.pc = 30) → g "ticks" c.id < g "cmin" c.id
  rdLt : (39 ≤ c.pc ∧ c.pc ≤ 41) → c.l "now" < c.l "rd"
  rdTk : (39 ≤ c.pc ∧ c.pc ≤ 41) → c.l "now" = g "ticks" c.id
  now70 : (70 ≤ c.pc ∧ c.pc ≤ 72) → c.l "now" = g "ticks" c.id
  st1 : (31 ≤ c.pc ∧ c.pc ≤ 83) → c.l "st" = 1
  st01 : (18 ≤ c.pc ∧ c.pc ≤ 27) → c.l "st" = 0 ∨ c.l "st" = 1
  st0 : (c.pc = 17 ∨ (28 ≤ c.pc ∧ c.pc ≤ 30)) → c.l "st" = 0
  /-- The pass has decided to return only at the pcs past that
  decision, and then nothing was due. -/
  more : (18 ≤ c.pc ∧ c.pc ≤ 84) → c.l "more" = 1 ∨
    (c.l "more" = 0 ∧ c.l "due" = 0 ∧
      (c.pc = 18 ∨ c.pc = 72 ∨ (74 ≤ c.pc ∧ c.pc ≤ 78) ∨ c.pc = 83 ∨ c.pc = 84))
  m74 : (c.pc = 72 ∨ c.pc = 74 ∨ c.pc = 84) → c.l "more" = 0
  not73 : c.pc ≠ 73
  dueF : (79 ≤ c.pc ∧ c.pc ≤ 82) → c.l "due" = 1
  due83 : c.pc = 83 → c.l "due" = 0 ∨ c.l "due" = 1
  /-- Past the pop's store of the cursor, the cursor is the popped
  callout's next. -/
  scNx : (53 ≤ c.pc ∧ c.pc ≤ 56) → g "cscan" c.id = c.l "nx"

theorem aux_entry {g : Store} {c : Cpu} (hp : c.pc = 15) (htk : g "ticks" c.id < NEVER) :
    PassAux g c := by
  constructor <;> first | exact htk | (intro h; omega) | (simp [hp]) | (intro h; simp [hp] at h)


/-! ## Facts the own steps use -/

theorem secE_eq (n : Nat) : secE n = 44 + CALLOUT_WAIT_MAX n := rfl

theorem fore_zero {Q : Nat → List Nat} (h : Inv s Q) (q : Nat) : fore (Q q) 0 = 0 := by
  have := h.fore_of_cut (q := q) (A := Q q) (B := []) ⟨by simp, rfl⟩
  simpa [head0] using this

theorem fore_head {Q : Nat → List Nat} (h : Inv s Q) (q : Nat) :
    fore (Q q) (s.g "chead" q) = (Q q).length := by
  have := h.fore_of_cut (q := q) (A := []) (B := Q q) ⟨by simp, (h.chain q).head_eq⟩
  simpa using this

/-- The walk's next callout: one fewer ahead. -/
theorem fore_succ {Q : Nat → List Nat} (h : Inv s Q) {q x : Nat} {A B : List Nat}
    (hc : Cut (Q q) x A B) (hx : x ≠ 0) : fore (Q q) x = fore (Q q) (s.g "cnext" x) + 1 := by
  obtain ⟨r, hB, hc'⟩ := h.cut_next hc hx
  rw [h.fore_of_cut hc, h.fore_of_cut hc', hB]; simp

/-! ## The ranking's frame: another CPU's step -/

/-- The words another CPU writes at `k`'s index: none of the tick
count, the hint, and of the cursor only by a cancel holding `k`'s
lock. -/
theorem other_ticks {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k) (v : Nat) :
    (step prog s j v).g "ticks" k.val = s.g "ticks" k.val := by
  by_cases h4 : (s.cpu j).pc = 4
  · rw [step_store (ins_at h4 rfl)]
    simp only [Ref.at_name, Ref.eval_at, Expr.eval, Store.set_def]
    have : k.val ≠ (s.cpu j).id := by rw [h.ids j]; exact fun e => hjk (Fin.ext e).symm
    simp [this]
  · exact keeps_frame keeps_ticks j v (by simp [h4]) _

theorem other_cmin {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k) (v : Nat) :
    (step prog s j v).g "cmin" k.val = s.g "cmin" k.val := by
  have hid : k.val ≠ (s.cpu j).id := by rw [h.ids j]; exact fun e => hjk (Fin.ext e).symm
  have hc := h.cpu j
  by_cases h29 : (s.cpu j).pc = 29
  · rw [step_store (ins_at h29 rfl)]
    simp only [Ref.at_name, Ref.eval_at, Expr.eval, Store.set_def, hc.me (by omega)]; simp [hid]
  by_cases h41 : (s.cpu j).pc = 41
  · rw [step_store (ins_at h41 rfl)]
    simp only [Ref.at_name, Ref.eval_at, Expr.eval, Store.set_def, hc.me (by omega)]; simp [hid]
  by_cases h112 : (s.cpu j).pc = 112
  · rw [step_store (ins_at h112 rfl)]
    simp only [Ref.at_name, Ref.eval_at, Expr.eval, Store.set_def, hc.me (by omega)]; simp [hid]
  exact keeps_frame keeps_cmin j v (by simp [h29, h41, h112]) _

/-- Another CPU's step leaves `k`'s cursor, or is a cancel's move of
it from the callout it unlinks next to the one after, holding `k`'s
lock. -/
theorem other_cscan {Q : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k) (v : Nat) :
    (step prog s j v).g "cscan" k.val = s.g "cscan" k.val ∨
    ((s.cpu j).pc = 149 ∧ (s.cpu j).l "cc" = k.val ∧
      (step prog s j v).g "cscan" k.val = s.g "cnext" (s.g "cscan" k.val) ∧
      s.g "cscan" k.val ∈ Q k.val) := by
  have hid : k.val ≠ (s.cpu j).id := by rw [h.ids j]; exact fun e => hjk (Fin.ext e).symm
  have hc := h.cpu j
  by_cases h52 : (s.cpu j).pc = 52
  · left; rw [step_store (ins_at h52 rfl)]
    simp only [Ref.at_name, Ref.eval_at, Expr.eval, Store.set_def, hc.me (by omega)]; simp [hid]
  by_cases h66 : (s.cpu j).pc = 66
  · left; rw [step_store (ins_at h66 rfl)]
    simp only [Ref.at_name, Ref.eval_at, Expr.eval, Store.set_def, hc.me (by omega)]; simp [hid]
  by_cases h149 : (s.cpu j).pc = 149
  · rw [step_store (ins_at h149 rfl)]
    simp only [Ref.at_name, Ref.eval_at, Expr.eval, Store.set_def]
    by_cases hq : (s.cpu j).l "cc" = k.val
    · right
      have heq := hc.cScEq h149
      refine ⟨h149, hq, ?_, ?_⟩
      · simp only [hq, and_self, ↓reduceIte]
        rw [hc.cNx (by omega), ← heq, hq]
      · rw [← hq, heq]; exact hc.cOn (by omega)
    · left; simp [Ne.symm hq]
  left; exact keeps_frame keeps_cscan j v (by simp [h52, h66, h149]) _

/-- `fore` across a cancel's move of the cursor: the callout after is
no further. -/
theorem fore_next {Q : Nat → List Nat} (h : Inv s Q) {q x : Nat} (hx : x ∈ Q q) :
    fore (Q q) (s.g "cnext" x) ≤ fore (Q q) x := by
  obtain ⟨A, B, hQ⟩ := List.append_of_mem hx
  have hch := h.chain q
  rw [hQ] at hch
  have hn : s.g "cnext" x = head0 B := (chain_next hch : Nxt s.g x (head0 B))
  have h1 := h.fore_of_cut (q := q) (A := A ++ [x]) (B := B) ⟨by rw [hQ]; simp, hn⟩
  have h2 := h.fore_of_cut (q := q) (A := A) (B := x :: B) ⟨hQ, rfl⟩
  simp only [head0] at h2; rw [h1, h2]; simp

/-- The rank reads the list, the cursor word, and its CPU; between
sections, less of each is no more rank. -/
theorem prk_mono (n : Nat) {L L' : List Nat} {g g' : Store} (c : Cpu)
    (hpc : (15 ≤ c.pc ∧ c.pc ≤ 26) ∨ (76 ≤ c.pc ∧ c.pc ≤ 84))
    (hl : L'.length ≤ L.length) (hf : fore L' (g' "cscan" c.id) ≤ fore L (g "cscan" c.id)) :
    prk n L' g' c ≤ prk n L g c := by
  have hrh : rH L' g' c ≤ rH L g c := by
    unfold rH; split
    · exact hl
    · exact hf
  have b1 := bR_mono (n := n) hl
  have b2 := bR_mono (n := n) hrh
  have b3 := t1_mono (n := n) hf
  have b4 := t0_mono (n := n) (c := 1) hf
  unfold rS at b3 b4
  rcases hpc with hpc | hpc
  · by_cases h17 : c.pc ≤ 17
    · simp only [prk, h17, ↓reduceIte]; omega
    by_cases h18 : c.pc = 18
    · by_cases hm : c.l "more" = 0
      · simp only [prk, h18, hm, ↓reduceIte, Nat.reduceLeDiff] <;> omega
      · simp only [prk, h18, hm, ↓reduceIte, Nat.reduceLeDiff] <;> omega
    by_cases h21 : c.pc ≤ 21
    · simp only [prk, h17, h18, h21, ↓reduceIte]; omega
    · have h26 : c.pc ≤ 27 := by omega
      simp only [prk, h17, h18, h21, h26, ↓reduceIte]; omega
  · have e : ¬ c.pc ≤ 17 ∧ ¬ c.pc = 18 ∧ ¬ c.pc ≤ 21 ∧ ¬ c.pc ≤ 27 ∧ ¬ c.pc = 28 ∧ ¬ c.pc ≤ 31 ∧
        ¬ c.pc = 32 ∧ ¬ c.pc ≤ 34 ∧ ¬ c.pc = 35 ∧ ¬ c.pc ≤ 43 ∧ ¬ c.pc = 44 ∧ ¬ c.pc = 45 ∧
        ¬ c.pc = 46 ∧ ¬ c.pc = 47 ∧ ¬ c.pc ≤ 52 ∧ ¬ c.pc ≤ 55 ∧ ¬ c.pc ≤ 65 ∧ ¬ c.pc = 66 ∧
        ¬ c.pc ≤ 71 := by omega
    simp only [prk, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1,
      e.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.1,
      e.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
    by_cases hm : c.l "more" = 0
    · simp only [hm, ↓reduceIte]; exact Nat.le_refl _
    · by_cases h83 : c.pc ≤ 83
      · by_cases hd : c.l "due" = 1
        · simp only [hm, h83, hd, rS, ↓reduceIte]; omega
        · simp only [hm, h83, hd, rS, ↓reduceIte]; omega
      · simp only [hm, h83, ↓reduceIte]; exact Nat.le_refl _

/-- **Another CPU's step does not raise the pass's rank**, and keeps
what the pass's CPU knows. -/
theorem other_step {Q Q' : Nat → List Nat} (h : Inv s Q) {j k : Fin n} (hjk : j ≠ k) (v : Nat)
    (h' : Inv (step prog s j v) Q') (hP : inPass (s.cpu k)) (ha : PassAux s.g (s.cpu k)) :
    prk n (Q' k.val) (step prog s j v).g ((step prog s j v).cpu k) ≤
      prk n (Q k.val) s.g (s.cpu k) ∧
    PassAux (step prog s j v).g ((step prog s j v).cpu k) := by
  have hk := step_other (s := s) j k v hjk
  have hid : (s.cpu k).id = k.val := h.ids k
  rw [hk]
  have hti := other_ticks h hjk v
  have hmi := other_cmin h hjk v
  refine ⟨?_, ?_⟩
  · have hjid : (s.cpu j).id ≠ k.val := by rw [h.ids j]; exact fun e => hjk (Fin.ext e)
    rcases list_step h j v h' k.val (fun _ e => hjid ((h.cpu j).me (by omega) ▸ e)) with hQ | hU
    · rcases other_cscan h hjk v with hc | ⟨h149, hcc, hc, hmem⟩
      · unfold prk rH rC rS cz; rw [hQ, hid, hc]; exact Nat.le_refl _
      · -- a cancel moves the cursor on: `k` is between sections
        have hcj : inCrit (s.cpu j) := Or.inr (Or.inr ⟨by omega, by omega⟩)
        have hnk : ¬ inCrit (s.cpu k) := fun hck =>
          hjk (h.lock.mutex j k hcj hck (by
            rw [lq_cc (by omega) (by omega), hcc, lq_me (by unfold inPass at hP; omega),
              (h.cpu k).me (by unfold inCrit at hck; unfold inPass at hP; omega), hid]))
        refine prk_mono n (s.cpu k) (by unfold inPass at hP; unfold inCrit at hnk; omega)
          (by rw [hQ]; exact Nat.le_refl _) ?_
        rw [hQ, hid, hc]; exact fore_next h hmem
    · obtain ⟨A, x, B, hold, hnew, hcj, hlq, hsc, -, hpcs⟩ := hU
      have hnk : ¬ inCrit (s.cpu k) := fun hck =>
        hjk (h.lock.mutex j k hcj hck (by
          rw [hlq, lq_me (by unfold inPass at hP; omega),
            (h.cpu k).me (by unfold inCrit at hck; unfold inPass at hP; omega), hid]))
      have hsc' : (step prog s j v).g "cscan" k.val = s.g "cscan" k.val := by
        rcases other_cscan h hjk v with hc | ⟨h149, -⟩
        · exact hc
        · omega
      refine prk_mono n (s.cpu k) (by unfold inPass at hP; unfold inCrit at hnk; omega)
        (by rw [hold, hnew]; simp) ?_
      rw [hid, hsc', hnew, hold]; exact fore_unlink (Ne.symm hsc) A B
  · obtain ⟨a1, a2, a3, a3', a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := ha
    rw [hid] at a1 a2 a3' a4 a13
    refine ⟨by rw [hid, hti]; exact a1, fun e => by rw [hid, hti, hmi]; exact a2 e, a3,
      fun e => by rw [hid, hti]; exact a3' e, fun e => by rw [hid, hti]; exact a4 e, a5, a6, a7, a8,
      a9, a10, a11, a12, fun e => ?_⟩
    rw [hid]
    rcases other_cscan h hjk v with hc | ⟨h149, hcc, -⟩
    · rw [hc]; exact a13 e
    · exfalso
      have hcj : inCrit (s.cpu j) := Or.inr (Or.inr ⟨by omega, by omega⟩)
      have hck : inCrit (s.cpu k) := Or.inl ⟨by omega, by omega⟩
      exact hjk (h.lock.mutex j k hcj hck (by
        rw [lq_cc (by omega) (by omega), hcc, lq_me (by omega), (h.cpu k).me (by omega), hid]))

end Time.Callout
