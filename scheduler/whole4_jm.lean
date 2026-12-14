-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jv
import scheduler.whole4_limit

/-!
# scheduler/whole4_jm.lean

WHAT THE PICK'S LIMIT IS WITH LENDERS BESIDE THE LOOP (Linear
PEB-1201, PEB-726). scheduler/whole4_limit.lean's `limit_is` is of
the loop ALONE: there nothing writes a lending count, and the limit
a pass computes is its running thread's level. Beside lenders
(scheduler/whole4_la.lean's `Joint n m`) a lender adds to a thread's
counts while a pass scans them with no lock, and the scan is not a
snapshot. This module says what the limit then is: what
concurrency/lend_scan.lean proves of `lend_epri` in its own test
(`scan_bounds`, `scan_covers`), proved here of the fifteen
instructions of the loop's limit (pcs 142 to 156) in the joined
system's runs.

## The statements

A pass of CPU `d` is at the limit's first instruction in a reached
state `x0` and reaches the limit's end (pc 157) at the end of the
run `σ`. Let `t` be its `cur`. Then (`joint_limit`):

* if `t` is the CPU's `idl` or the pass was not entered with
  SCHED_YIELD, the limit is the last level, 3;
* else the limit `lw` is at most the base the pass read (`lbs`,
  which was `prio[t]` at an instant of the run);
* if it is a level (`lw < lbs`), then at some instant of the run
  `t`'s two counts at `lw` DIFFERED (a loan stood there): the limit
  is never better than the truth at some instant;
* and, on runs where what is given back was lent (`Ordered`, below),
  every better level `q < lw` had its two counts EQUAL at some
  instant of the run (no loan stood there): the limit is never
  worse than what held throughout.

So (`joint_limit_covers`) a level at which a loan stood from the
limit's first instruction to its last is at or below the limit; and
(`joint_limit_quiet`) if none of `t`'s counts at the levels below
the base read moved during the limit, the limit is the first of
those levels at which `t`'s counts differ, or the base read: the
level `limit_is` concludes (`RunQueue3.Lvl`), of that pass and with
the base as read.

And (`joint_limit_base`) for such a pass the base read IS the
base: `prio[t]` is one number at every instant of the run and `lbs`
is it. No step of the joined system writes the base of a thread a
pass holds (`base_kept`): the one store of `prio` is the wake's, to
the thread in its hand, and a held thread is in no wake's hand
(scheduler/whole4_lm.lean, `placed_all`). So the only reads of the
limit that can be stale are of the two counts.

## What is assumed: `Ordered`

"What is given back was lent": at every instant of the run,
`back[i] <= lent[i]` at every index. It is a HYPOTHESIS on the run,
not a theorem of the joined system: a lender of that system
(scheduler/runqueue3.lean, `bump`) adds to either count as it
chooses, which is more than the kernel's writers do. Of the
kernel's writers it is concurrency/lend.lean's `lent_counts`
(`back_le_lent`); no theorem joins that program to this one. Only
the last statement uses it (reading `back` then `lent` equal says
nothing if `back` may run ahead); the first three hold of every
run.

## What this is not

Not a bound on the stale read's two windows (PEB-1201: a loan that
arrives or is taken back between the limit's end and the pick),
which are after the run these statements are of. Not that the
joined system's lenders keep `Ordered`. Nothing of more than
NCPU = 4 CPUs or of x86-TSO.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Scheduler.Whole4
open Model
open Scheduler.RunQueue3 (eqAt)

variable {n m : Nat}

/-! ## The counts only grow, one array at a step -/

/-- A fetch-and-add grows its word and writes no other. -/
theorem fetchAdd_words (g : Store) (c : Cpu) (v : Nat) (x : String) (r : Ref) (e : Expr) :
    (∀ w i, g w i ≤ (execInstr g c v (.fetchAdd x r e)).1 w i) ∧
    (∀ w i, w ≠ r.name → (execInstr g c v (.fetchAdd x r e)).1 w i = g w i) := by
  refine ⟨fun w i => ?_, fun w i hw => ?_⟩
  · simp only [execInstr, Store.set_def]
    split
    · rename_i h; rw [h.1, h.2]; exact Nat.le_add_right _ _
    · exact Nat.le_refl _
  · simp only [execInstr, Store.set_def]
    rw [ite_eq_right (fun h => hw h.1)]

/-- An instruction that keeps both arrays of counts, or adds to one
of them. -/
def countsOK (i : Instr) : Bool :=
  i.plain &&
  ((i.keepsW "back" && i.keepsW "lent") ||
   (match i with
    | .fetchAdd _ r _ => r.name == "lent" || r.name == "back"
    | _ => false))

/-- Every instruction on a lender's path is one. -/
theorem lender_counts :
    allPcs RunQueue3.prog 150 (fun p => !lenderPc p) (fun _ i => countsOK i) = true := by
  decide +kernel

/-- What one step does to the two arrays. -/
def Grows (g g' : Store) : Prop :=
  (∀ i, g "back" i ≤ g' "back" i) ∧ (∀ i, g "lent" i ≤ g' "lent" i) ∧
  ((∀ i, g' "back" i = g "back" i) ∨ (∀ i, g' "lent" i = g "lent" i))

theorem Grows.refl (g : Store) : Grows g g :=
  ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Or.inl fun _ => rfl⟩

/-- A lender's step. -/
theorem lstep_grows (x : Joint n m) (j : Fin m) (v : Nat) (hl : LPath (x.ag j)) :
    Grows x.p.g (lstep x j v).p.g := by
  have hp := lpath_pc hl
  obtain ⟨i, hi, chk⟩ := allPcs_get lender_counts hp.2 (by simp [hp.1])
  have hi' : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
  simp only [countsOK, Bool.and_eq_true, Bool.or_eq_true] at chk
  obtain ⟨hpl, hk⟩ := chk
  have hg : (lstep x j v).p.g = (execInstr x.p.g (x.ag j) v i).1 := by
    show (step RunQueue3.prog x.sa j v).g = _
    rw [step_plain hi' hpl]; rfl
  rcases hk with hk | hk
  · have e1 : ∀ a, (lstep x j v).p.g "back" a = x.p.g "back" a := fun a =>
      step_keepsW (prog := RunQueue3.prog) (s := x.sa) (k := j) (v := v)
        (fun ins h => by rw [hi'] at h; cases h; exact hk.1) a
    have e2 : ∀ a, (lstep x j v).p.g "lent" a = x.p.g "lent" a := fun a =>
      step_keepsW (prog := RunQueue3.prog) (s := x.sa) (k := j) (v := v)
        (fun ins h => by rw [hi'] at h; cases h; exact hk.2) a
    exact ⟨fun a => Nat.le_of_eq (e1 a).symm, fun a => Nat.le_of_eq (e2 a).symm, Or.inl e1⟩
  · cases i with
    | fetchAdd y r e =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hk
      obtain ⟨hle, hne⟩ := fetchAdd_words x.p.g (x.ag j) v y r e
      rw [hg]
      refine ⟨fun a => hle _ a, fun a => hle _ a, ?_⟩
      rcases hk with hk | hk
      · exact Or.inl fun a => hne "back" a (by rw [hk]; decide)
      · exact Or.inr fun a => hne "lent" a (by rw [hk]; decide)
    | _ => simp at hk

/-- Any step of the joined system. -/
theorem jact_grows (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x)
    (a : Fin n ⊕ Fin m) (v : Nat) : Grows x.p.g (jact x a v).p.g := by
  cases a with
  | inl k =>
    obtain ⟨e1, e2⟩ := counts_keep (s := x.p) k v (jpc_lt hn hr k)
    exact ⟨fun i => Nat.le_of_eq (e1 i).symm, fun i => Nat.le_of_eq (e2 i).symm, Or.inl e1⟩
  | inr j =>
    show Grows x.p.g (if (x.ag j).pc = LRET then lcall x j else lstep x j v).p.g
    by_cases hp : (x.ag j).pc = LRET
    · rw [ite_eq_left hp]; exact Grows.refl _
    · rw [ite_eq_right hp]; exact lstep_grows x j v (lpath_reach hr j)

/-! ## A run of the joined system, and what was seen in it -/

/-- The state after a schedule of CPUs and lenders. -/
abbrev jrun (x : Joint n m) (σ : Actors.Trace (Fin n ⊕ Fin m)) : Joint n m :=
  Actors.runTrace jact x σ

theorem jrun_reach {x : Joint n m} (hr : JReach x) :
    ∀ σ : Actors.Trace (Fin n ⊕ Fin m), JReach (jrun x σ) := by
  intro σ
  induction σ generalizing x with
  | nil => exact hr
  | cons e σ ih => exact ih (jact_reach hr e.1 e.2)

/-- Over a run neither array falls. -/
theorem jrun_grows (hn : n ≤ Scheduler.Loop.NCPU) :
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (x : Joint n m), JReach x →
      (∀ i, x.p.g "back" i ≤ (jrun x σ).p.g "back" i) ∧
      (∀ i, x.p.g "lent" i ≤ (jrun x σ).p.g "lent" i) := by
  intro σ
  induction σ with
  | nil => intro x _; exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | cons e σ ih =>
    intro x hr
    obtain ⟨a, b, -⟩ := jact_grows hn hr e.1 e.2
    obtain ⟨c, d⟩ := ih (jact x e.1 e.2) (jact_reach hr e.1 e.2)
    exact ⟨fun i => Nat.le_trans (a i) (c i), fun i => Nat.le_trans (b i) (d i)⟩

/-- What is given back was lent: `back` is at most `lent` at every
index. A hypothesis on a run where it is used; see the header. -/
def Ordered (x : Joint n m) : Prop := ∀ i, x.p.g "back" i ≤ x.p.g "lent" i

/-- At some instant of the run `σ` from `x0`, the two counts of `t`
at level `q` differ: a loan stands there. -/
def NeSeen (x0 : Joint n m) (σ : Actors.Trace (Fin n ⊕ Fin m)) (t q : Nat) : Prop :=
  ∃ τ, τ <+: σ ∧ ¬ eqAt (jrun x0 τ).p.g t q

/-- At some instant of the run, `lent` of `t` at `q` is not above
`back`: no loan stands there. On an `Ordered` run the two are then
equal (`FreeSeen.eq`). -/
def FreeSeen (x0 : Joint n m) (σ : Actors.Trace (Fin n ⊕ Fin m)) (t q : Nat) : Prop :=
  ∃ τ, τ <+: σ ∧ (jrun x0 τ).p.g "lent" (t * 4 + q) ≤ (jrun x0 τ).p.g "back" (t * 4 + q)

theorem NeSeen.mono {x0 : Joint n m} {σ : Actors.Trace (Fin n ⊕ Fin m)} {t q : Nat}
    (h : NeSeen x0 σ t q) (ρ : Actors.Trace (Fin n ⊕ Fin m)) : NeSeen x0 (σ ++ ρ) t q := by
  obtain ⟨τ, a, b⟩ := h; exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), b⟩

theorem FreeSeen.mono {x0 : Joint n m} {σ : Actors.Trace (Fin n ⊕ Fin m)} {t q : Nat}
    (h : FreeSeen x0 σ t q) (ρ : Actors.Trace (Fin n ⊕ Fin m)) : FreeSeen x0 (σ ++ ρ) t q := by
  obtain ⟨τ, a, b⟩ := h; exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), b⟩

/-- On a run where what is given back was lent, "no loan stands" is
"the counts are equal". -/
theorem FreeSeen.eq {x0 : Joint n m} {σ : Actors.Trace (Fin n ⊕ Fin m)} {t q : Nat}
    (h : FreeSeen x0 σ t q) (hord : ∀ τ, τ <+: σ → Ordered (jrun x0 τ)) :
    ∃ τ, τ <+: σ ∧ eqAt (jrun x0 τ).p.g t q := by
  obtain ⟨τ, a, b⟩ := h
  refine ⟨τ, a, ?_⟩
  have := hord τ a (t * 4 + q)
  show (jrun x0 τ).p.g "back" (t * 4 + q) = (jrun x0 τ).p.g "lent" (t * 4 + q)
  omega

/-- **Between a `back` and a later, different `lent` the two counts
differ at some instant.** While they are equal a step that moves
either breaks the equality, since a step moves one array. -/
theorem ne_between (hn : n ≤ Scheduler.Loop.NCPU) (i : Nat) :
    ∀ (ρ : Actors.Trace (Fin n ⊕ Fin m)) (y : Joint n m), JReach y →
      y.p.g "back" i ≠ (jrun y ρ).p.g "lent" i →
      ∃ τ, τ <+: ρ ∧ (jrun y τ).p.g "back" i ≠ (jrun y τ).p.g "lent" i := by
  intro ρ
  induction ρ with
  | nil => intro y _ h; exact ⟨[], List.prefix_refl _, h⟩
  | cons e ρ ih =>
    intro y hr h
    by_cases h0 : y.p.g "back" i = y.p.g "lent" i
    · obtain ⟨-, -, hone⟩ := jact_grows hn hr e.1 e.2
      by_cases hb : (jact y e.1 e.2).p.g "back" i = y.p.g "back" i
      · obtain ⟨τ, hτ, hne⟩ := ih (jact y e.1 e.2) (jact_reach hr e.1 e.2) (by rw [hb]; exact h)
        exact ⟨e :: τ, List.cons_prefix_cons.2 ⟨rfl, hτ⟩, hne⟩
      · refine ⟨[e], List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩, ?_⟩
        show (jact y e.1 e.2).p.g "back" i ≠ (jact y e.1 e.2).p.g "lent" i
        rcases hone with e1 | e1
        · exact absurd (e1 i) hb
        · rw [e1 i, ← h0]; exact hb
    · exact ⟨[], List.nil_prefix, h0⟩

/-! ## The limit, from its first instruction -/

/-- What a limit has to show at its end, of thread `t`. -/
structure Res (x0 : Joint n m) (σ : Actors.Trace (Fin n ⊕ Fin m)) (t : Nat) (c : Cpu) : Prop where
  le : c.l "lw" ≤ c.l "lbs"
  base : ∃ τ, τ <+: σ ∧ c.l "lbs" = (jrun x0 τ).p.g "prio" t
  upper : c.l "lw" < c.l "lbs" → NeSeen x0 σ t (c.l "lw")
  lower : ∀ q, q < c.l "lw" → FreeSeen x0 σ t q

/-- What the limit of a pass whose `cur` is `t`, begun in `x0`, knows
after the run `σ`, by the pc of its CPU `c`. -/
structure JL (x0 : Joint n m) (t : Nat) (σ : Actors.Trace (Fin n ⊕ Fin m)) (c : Cpu) : Prop where
  lo : 142 ≤ c.pc
  hi : c.pc ≤ 157
  cE : c.l "cur" = t
  l3 : c.pc = 143 → c.l "lw" = 3
  on : (144 ≤ c.pc ∧ c.pc ≤ 156) → c.l "cur" ≠ c.l "idl" ∧ c.l "st" = 1
  bs : (145 ≤ c.pc ∧ c.pc ≤ 156) → ∃ τ, τ <+: σ ∧ c.l "lbs" = (jrun x0 τ).p.g "prio" t
  passed : (146 ≤ c.pc ∧ c.pc ≤ 155) → ∀ q, q < c.l "lsq" → FreeSeen x0 σ t q
  lt : ((147 ≤ c.pc ∧ c.pc ≤ 150) ∨ c.pc = 152 ∨ c.pc = 153) → c.l "lsq" < c.l "lbs"
  rd1 : c.pc = 148 → ∃ τ, τ <+: σ ∧ c.l "lbk" = (jrun x0 τ).p.g "back" (t * 4 + c.l "lsq")
  rd2 : c.pc = 149 → (c.l "lbk" ≠ c.l "lln" → NeSeen x0 σ t (c.l "lsq")) ∧
                     (c.l "lbk" = c.l "lln" → FreeSeen x0 σ t (c.l "lsq"))
  hit : c.pc = 150 → NeSeen x0 σ t (c.l "lsq")
  free : (c.pc = 152 ∨ c.pc = 153) → FreeSeen x0 σ t (c.l "lsq")
  ge : c.pc = 155 → c.l "lbs" ≤ c.l "lsq"
  res : (c.pc = 151 ∨ c.pc = 156) → Res x0 σ t c
  fin : c.pc = 157 → ((c.l "cur" = c.l "idl" ∨ c.l "st" ≠ 1) → c.l "lw" = 3) ∧
                     ((c.l "cur" ≠ c.l "idl" ∧ c.l "st" = 1) → Res x0 σ t c)

theorem Res.mono {x0 : Joint n m} {σ : Actors.Trace (Fin n ⊕ Fin m)} {t : Nat} {c : Cpu}
    (h : Res x0 σ t c) (ρ : Actors.Trace (Fin n ⊕ Fin m)) : Res x0 (σ ++ ρ) t c where
  le := h.le
  base := by
    obtain ⟨τ, a, e⟩ := h.base
    exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), e⟩
  upper := fun x => (h.upper x).mono ρ
  lower := fun q hq => (h.lower q hq).mono ρ

theorem JL.mono {x0 : Joint n m} {σ : Actors.Trace (Fin n ⊕ Fin m)} {t : Nat} {c : Cpu}
    (h : JL x0 t σ c) (ρ : Actors.Trace (Fin n ⊕ Fin m)) : JL x0 t (σ ++ ρ) c where
  lo := h.lo
  hi := h.hi
  cE := h.cE
  l3 := h.l3
  on := h.on
  bs := fun hp => by
    obtain ⟨τ, a, e⟩ := h.bs hp
    exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), e⟩
  passed := fun hp q hq => (h.passed hp q hq).mono ρ
  lt := h.lt
  rd1 := fun hp => by
    obtain ⟨τ, a, e⟩ := h.rd1 hp
    exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), e⟩
  rd2 := fun hp => ⟨fun x => ((h.rd2 hp).1 x).mono ρ, fun x => ((h.rd2 hp).2 x).mono ρ⟩
  hit := fun hp => (h.hit hp).mono ρ
  free := fun hp => (h.free hp).mono ρ
  ge := h.ge
  res := fun hp => (h.res hp).mono ρ
  fin := fun hp => ⟨(h.fin hp).1, fun x => ((h.fin hp).2 x).mono ρ⟩

/-- A pair read: `bk` was `back` at an earlier instant `τ1` of the
run, and `lent` is read at its end. If they differ a loan stood at
some instant between; if they agree none stood at `τ1`. -/
theorem read_pair (hn : n ≤ Scheduler.Loop.NCPU) {x0 : Joint n m} (hr0 : JReach x0)
    {σ τ1 : Actors.Trace (Fin n ⊕ Fin m)} (hτ1 : τ1 <+: σ) (t q bk : Nat)
    (hbk : bk = (jrun x0 τ1).p.g "back" (t * 4 + q)) :
    (bk ≠ (jrun x0 σ).p.g "lent" (t * 4 + q) → NeSeen x0 σ t q) ∧
    (bk = (jrun x0 σ).p.g "lent" (t * 4 + q) → FreeSeen x0 σ t q) := by
  obtain ⟨ρ, rfl⟩ := hτ1
  have hrun : jrun x0 (τ1 ++ ρ) = jrun (jrun x0 τ1) ρ := Actors.runTrace_append jact x0 τ1 ρ
  constructor
  · intro hne
    obtain ⟨τ, hτ, hd⟩ := ne_between hn (t * 4 + q) ρ (jrun x0 τ1) (jrun_reach hr0 τ1)
      (by rw [← hbk, ← hrun]; exact hne)
    refine ⟨τ1 ++ τ, List.prefix_append_right_inj τ1 |>.2 hτ, ?_⟩
    have e : jrun x0 (τ1 ++ τ) = jrun (jrun x0 τ1) τ := Actors.runTrace_append jact x0 τ1 τ
    rw [e]
    exact hd
  · intro heq
    refine ⟨τ1, List.prefix_append _ _, ?_⟩
    have := (jrun_grows hn ρ (jrun x0 τ1) (jrun_reach hr0 τ1)).2 (t * 4 + q)
    rw [← hrun, ← heq, hbk] at this
    exact this

set_option hygiene false in
/-- One step of the limit: the clauses the old ones and arithmetic
settle; the rest are left, by name. -/
macro "jl_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq with [progL]
  constructor <;> first
    | (intro hh; simp [upd_apply, $hp:ident] at hh; done)
    | (simp [upd_apply, $hp:ident]; done)
    | (intro hh; simp [upd_apply, $hp:ident] at hh ⊢; assumption)
    | (simp [upd_apply, $hp:ident]; assumption)
    | (intro hh; simp [upd_apply, $hp:ident] at hh ⊢; omega)
    | (simp [upd_apply, $hp:ident]; omega)
    | skip))

set_option hygiene false in
/-- The same after the step is computed by hand. -/
macro "jl_c" : tactic => `(tactic| (
  constructor <;> first
    | (intro hh; simp [upd_apply] at hh; done)
    | (simp [upd_apply]; done)
    | (intro hh; simp [upd_apply] at hh ⊢; assumption)
    | (simp [upd_apply]; assumption)
    | (intro hh; simp [upd_apply] at hh ⊢; omega)
    | (simp [upd_apply]; omega)
    | skip))

set_option hygiene false in
/-- The same at a test, its outcome `hc` given. -/
macro "jl_k2 " hp:ident hc:ident : tactic => `(tactic| (
  step_simp $hp prog_eq with [progL]
  constructor <;> first
    | (intro hh; simp [upd_apply, $hp:ident, $hc:ident] at hh; done)
    | (simp [upd_apply, $hp:ident, $hc:ident]; done)
    | (intro hh; simp [upd_apply, $hp:ident, $hc:ident] at hh ⊢; assumption)
    | (simp [upd_apply, $hp:ident, $hc:ident]; assumption)
    | (intro hh; simp [upd_apply, $hp:ident, $hc:ident] at hh ⊢; omega)
    | (simp [upd_apply, $hp:ident, $hc:ident]; omega)
    | skip))

/-- `Res` reads the CPU's locals alone. -/
theorem Res.of_l {x0 : Joint n m} {σ : Actors.Trace (Fin n ⊕ Fin m)} {t : Nat} {c c' : Cpu}
    (h : Res x0 σ t c) (e : c'.l = c.l) : Res x0 σ t c' :=
  ⟨by rw [e]; exact h.le, by rw [e]; exact h.base, by rw [e]; exact h.upper,
   by rw [e]; exact h.lower⟩

set_option maxHeartbeats 2000000 in
/-- A step of the limit's CPU keeps what the limit knows. -/
theorem JL.own (hn : n ≤ Scheduler.Loop.NCPU) {x0 : Joint n m} (hr0 : JReach x0) {t : Nat}
    {σ : Actors.Trace (Fin n ⊕ Fin m)} (d : Fin n) (v : Nat)
    (h : JL x0 t σ ((jrun x0 σ).p.cpu d)) (hlt : ((jrun x0 σ).p.cpu d).pc ≤ 156) :
    JL x0 t (σ ++ [(.inl d, v)]) ((jrun x0 (σ ++ [(.inl d, v)])).p.cpu d) := by
  have e : (jrun x0 (σ ++ [(.inl d, v)])).p = step prog (jrun x0 σ).p d v := by
    show (Actors.runTrace jact x0 (σ ++ [(.inl d, v)])).p = _
    rw [Actors.runTrace_append]; rfl
  rw [e]
  have h' := h.mono [(.inl d, v)]
  have hpre : σ <+: σ ++ [(Sum.inl d, v)] := List.prefix_append _ _
  have hpair := fun (τ1 : Actors.Trace (Fin n ⊕ Fin m)) (hτ1 : τ1 <+: σ) (q bk : Nat)
      (hbk : bk = (jrun x0 τ1).p.g "back" (t * 4 + q)) => read_pair hn hr0 hτ1 t q bk hbk
  have hlo := h.lo
  have hcE := h.cE
  generalize hs : (jrun x0 σ).p = s at h h' hlt hpair hlo hcE ⊢
  have hprio : ∀ i, s.g "prio" i = (jrun x0 σ).p.g "prio" i := fun i => by rw [hs]
  have hback : ∀ i, s.g "back" i = (jrun x0 σ).p.g "back" i := fun i => by rw [hs]
  pc_cases (s.cpu d).pc : 142 .. 157 with hp
  · omega
  · jl_k hp   -- 142
  · have h3 := h.l3 hp   -- 143
    by_cases hc : (s.cpu d).l "cur" ≠ (s.cpu d).l "idl" ∧ (s.cpu d).l "st" = 1
    · have e1 : step prog s d v = { s with cpu := upd s.cpu d { s.cpu d with pc := 144 } } := by
        step_simp hp prog_eq with [progL]
        simp [hc.1, hc.2]
      rw [e1]
      jl_c
    · have hc' : (s.cpu d).l "cur" = (s.cpu d).l "idl" ∨ (s.cpu d).l "st" ≠ 1 := by
        by_cases h1 : (s.cpu d).l "cur" = (s.cpu d).l "idl"
        · exact Or.inl h1
        · exact Or.inr (fun h2 => hc ⟨h1, h2⟩)
      have e1 : step prog s d v = { s with cpu := upd s.cpu d { s.cpu d with pc := 157 } } := by
        rcases hc' with h1 | h1 <;> (step_simp hp prog_eq with [progL]; simp [h1])
      rw [e1]
      jl_c
  · have hon := h'.on (by omega)   -- 144
    jl_k hp
    case bs => intro _; exact ⟨σ, hpre, by simp [upd_apply, hcE, hprio]⟩
  · have hon := h'.on (by omega)   -- 145
    have hbs := h'.bs (by omega)
    jl_k hp
  · have hon := h'.on (by omega)   -- 146
    have hbs := h'.bs (by omega)
    have hpassed := h'.passed (by omega)
    by_cases hc : (s.cpu d).l "lsq" < (s.cpu d).l "lbs"
    · jl_k2 hp hc
    · jl_k2 hp hc
  · have hon := h'.on (by omega)   -- 147
    have hbs := h'.bs (by omega)
    have hpassed := h'.passed (by omega)
    have hlt' := h'.lt (Or.inl (by omega))
    jl_k hp
    case rd1 => intro _; exact ⟨σ, hpre, by simp [upd_apply, hcE, hback]⟩
  · have hon := h'.on (by omega)   -- 148
    have hbs := h'.bs (by omega)
    have hpassed := h'.passed (by omega)
    have hlt' := h'.lt (Or.inl (by omega))
    obtain ⟨τ1, hτ1, hbk⟩ := h.rd1 hp
    have hp2 := hpair τ1 hτ1 _ _ hbk
    jl_k hp
    case rd2 =>
      intro _
      simp only [upd_apply, hcE]
      exact ⟨fun x => (hp2.1 (by simpa using x)).mono _, fun x => (hp2.2 (by simpa using x)).mono _⟩
  · have hon := h'.on (by omega)   -- 149
    have hbs := h'.bs (by omega)
    have hpassed := h'.passed (by omega)
    have hlt' := h'.lt (Or.inl (by omega))
    have hrd2 := h'.rd2 hp
    by_cases hc : (s.cpu d).l "lbk" = (s.cpu d).l "lln"
    · have hfree := hrd2.2 hc
      jl_k2 hp hc
    · have hhit := hrd2.1 hc
      jl_k2 hp hc
  · have hon := h'.on (by omega)   -- 150
    have hbs := h'.bs (by omega)
    have hpassed := h'.passed (by omega)
    have hlt' := h'.lt (Or.inl (by omega))
    have hhit := h'.hit hp
    jl_k hp
    case res =>
      intro _
      exact ⟨by simp [upd_apply]; omega, by simpa [upd_apply] using hbs,
        fun _ => by simpa [upd_apply] using hhit, by simpa [upd_apply] using hpassed⟩
  · have hon := h'.on (by omega)   -- 151
    have hbs := h'.bs (by omega)
    have hres := h'.res (Or.inl hp)
    jl_k hp
    case res => intro _; exact hres.of_l (by simp [upd_apply])
  · have hon := h'.on (by omega)   -- 152
    have hbs := h'.bs (by omega)
    have hpassed := h'.passed (by omega)
    have hlt' := h'.lt (Or.inr (Or.inl hp))
    have hfree := h'.free (Or.inl hp)
    jl_k hp
  · have hon := h'.on (by omega)   -- 153
    have hbs := h'.bs (by omega)
    have hpassed := h'.passed (by omega)
    have hfree := h'.free (Or.inr hp)
    jl_k hp
    case passed =>
      intro _ q hq
      simp only [upd_apply] at hq ⊢
      by_cases e2 : q = (s.cpu d).l "lsq"
      · rw [e2]; exact hfree
      · exact hpassed q (by simp at hq; omega)
  · have hon := h'.on (by omega)   -- 154
    have hbs := h'.bs (by omega)
    have hpassed := h'.passed (by omega)
    jl_k hp
  · have hon := h'.on (by omega)   -- 155
    have hbs := h'.bs (by omega)
    have hpassed := h'.passed (by omega)
    have hge := h'.ge hp
    jl_k hp
    case res =>
      intro _
      exact ⟨by simp [upd_apply], by simpa [upd_apply] using hbs,
        fun hx => by simp [upd_apply] at hx,
        fun q hq => by simp [upd_apply] at hq ⊢; exact hpassed q (by omega)⟩
  · have hon := h'.on (by omega)   -- 156
    have hres := h'.res (Or.inr hp)
    jl_k hp
    case fin =>
      intro _
      exact ⟨fun hx => by
          simp [upd_apply] at hx
          rcases hx with hx | hx
          · exact absurd hx hon.1
          · exact absurd hon.2 hx,
        fun _ => hres.of_l (by simp [upd_apply])⟩
  · omega

/-- A step of anyone else leaves the limit's CPU as it was. -/
theorem jrun_cpu_other (x0 : Joint n m) (σ : Actors.Trace (Fin n ⊕ Fin m)) (d : Fin n)
    (e : (Fin n ⊕ Fin m) × Nat) (he : e.1 ≠ .inl d) :
    (jrun x0 (σ ++ [e])).p.cpu d = (jrun x0 σ).p.cpu d := by
  show (Actors.runTrace jact x0 (σ ++ [e])).p.cpu d = _
  rw [Actors.runTrace_append]
  exact jact_cpu_other e.2 he

/-- The limit, from its first instruction, for as long as its CPU
has not reached its end. -/
theorem limit_JL (hn : n ≤ Scheduler.Loop.NCPU) {x0 : Joint n m} (hr0 : JReach x0) (d : Fin n)
    {t : Nat} : ∀ (ρ σ : Actors.Trace (Fin n ⊕ Fin m)), JL x0 t σ ((jrun x0 σ).p.cpu d) →
      (∀ τ, τ <+: ρ → τ ≠ ρ → ((jrun x0 (σ ++ τ)).p.cpu d).pc ≤ 156) →
      JL x0 t (σ ++ ρ) ((jrun x0 (σ ++ ρ)).p.cpu d) := by
  intro ρ
  induction ρ with
  | nil => intro σ h _; simpa using h
  | cons e ρ ih =>
    intro σ h hin
    have hlt : ((jrun x0 σ).p.cpu d).pc ≤ 156 := by
      have := hin [] List.nil_prefix (by simp)
      simpa using this
    have h1 : JL x0 t (σ ++ [e]) ((jrun x0 (σ ++ [e])).p.cpu d) := by
      by_cases he : e.1 = .inl d
      · obtain ⟨e1, e2⟩ := e
        simp only at he; subst he
        exact h.own hn hr0 d e2 hlt
      · rw [jrun_cpu_other x0 σ d e he]; exact h.mono [e]
    have := ih (σ ++ [e]) h1 (fun τ hτ hne => by
      have := hin (e :: τ) (List.cons_prefix_cons.2 ⟨rfl, hτ⟩) (by simpa using hne)
      simpa [List.append_assoc] using this)
    simpa [List.append_assoc] using this

/-! ## The theorems -/

/-- **What the limit is, with lenders beside the loop.** A pass of
CPU `d` is at the limit's first instruction (pc 142) in a reached
state `x0`, and at its end (pc 157) after the run `σ`, not before.
Its `cur`, `t`, is the same local at the end. If `t` is the CPU's
`idl` or the pass was not entered with SCHED_YIELD the limit is the
last level. Else (`Res`): the limit is at most the base the pass
read, which was `prio[t]` at an instant of the run; if it is a
level, `t`'s two counts at it differed at some instant of the run;
and at every better level, at some instant of the run, `lent` was
not above `back`. -/
theorem joint_limit (hn : n ≤ Scheduler.Loop.NCPU) {x0 : Joint n m} (hr0 : JReach x0) (d : Fin n)
    (hp0 : (x0.p.cpu d).pc = 142) (σ : Actors.Trace (Fin n ⊕ Fin m))
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((jrun x0 τ).p.cpu d).pc ≤ 156)
    (hend : ((jrun x0 σ).p.cpu d).pc = 157) :
    ((jrun x0 σ).p.cpu d).l "cur" = (x0.p.cpu d).l "cur" ∧
    ((((jrun x0 σ).p.cpu d).l "cur" = ((jrun x0 σ).p.cpu d).l "idl" ∨
        ((jrun x0 σ).p.cpu d).l "st" ≠ 1) → ((jrun x0 σ).p.cpu d).l "lw" = 3) ∧
    ((((jrun x0 σ).p.cpu d).l "cur" ≠ ((jrun x0 σ).p.cpu d).l "idl" ∧
        ((jrun x0 σ).p.cpu d).l "st" = 1) →
      Res x0 σ ((x0.p.cpu d).l "cur") ((jrun x0 σ).p.cpu d)) := by
  have h0 : JL x0 ((x0.p.cpu d).l "cur") [] ((jrun x0 []).p.cpu d) := by
    constructor <;> simp [hp0]
  have hJ := limit_JL hn hr0 d σ [] h0 (by simpa using hin)
  simp only [List.nil_append] at hJ
  exact ⟨hJ.cE, (hJ.fin hend).1, (hJ.fin hend).2⟩

/-- **A level at which a loan stood throughout the limit is at or
below it**, on a run where what is given back was lent: the limit is
never worse than what held from its first instruction to its last. -/
theorem joint_limit_covers (hn : n ≤ Scheduler.Loop.NCPU) {x0 : Joint n m} (hr0 : JReach x0)
    (d : Fin n) (hp0 : (x0.p.cpu d).pc = 142) (σ : Actors.Trace (Fin n ⊕ Fin m))
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((jrun x0 τ).p.cpu d).pc ≤ 156)
    (hend : ((jrun x0 σ).p.cpu d).pc = 157)
    (hy : ((jrun x0 σ).p.cpu d).l "cur" ≠ ((jrun x0 σ).p.cpu d).l "idl" ∧
      ((jrun x0 σ).p.cpu d).l "st" = 1)
    (hord : ∀ τ, τ <+: σ → Ordered (jrun x0 τ)) (q : Nat)
    (hq : ∀ τ, τ <+: σ → ¬ eqAt (jrun x0 τ).p.g ((x0.p.cpu d).l "cur") q) :
    ((jrun x0 σ).p.cpu d).l "lw" ≤ q := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨τ, hτ, he⟩ := (((joint_limit hn hr0 d hp0 σ hin hend).2.2 hy).lower q hlt).eq hord
  exact hq τ hτ he

/-- **A limit read while the thread's counts are quiet is the
thread's level.** If, at the levels better than the base read, each
pair of `t`'s counts is equal at every instant of the run or
different at every instant (nothing was lent or given back there
during the limit), then the limit is the first of those levels at
which they differ, or the base read: `limit_is`'s conclusion
(scheduler/whole4_limit.lean), of this pass, with the base as read. -/
theorem joint_limit_quiet (hn : n ≤ Scheduler.Loop.NCPU) {x0 : Joint n m} (hr0 : JReach x0)
    (d : Fin n) (hp0 : (x0.p.cpu d).pc = 142) (σ : Actors.Trace (Fin n ⊕ Fin m))
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((jrun x0 τ).p.cpu d).pc ≤ 156)
    (hend : ((jrun x0 σ).p.cpu d).pc = 157)
    (hy : ((jrun x0 σ).p.cpu d).l "cur" ≠ ((jrun x0 σ).p.cpu d).l "idl" ∧
      ((jrun x0 σ).p.cpu d).l "st" = 1)
    (hord : ∀ τ, τ <+: σ → Ordered (jrun x0 τ))
    (hquiet : ∀ τ, τ <+: σ → ∀ q, q < ((jrun x0 σ).p.cpu d).l "lbs" →
      (eqAt (jrun x0 τ).p.g ((x0.p.cpu d).l "cur") q ↔ eqAt x0.p.g ((x0.p.cpu d).l "cur") q)) :
    ((jrun x0 σ).p.cpu d).l "lw" ≤ ((jrun x0 σ).p.cpu d).l "lbs" ∧
    (∀ q, q < ((jrun x0 σ).p.cpu d).l "lw" → eqAt x0.p.g ((x0.p.cpu d).l "cur") q) ∧
    (((jrun x0 σ).p.cpu d).l "lw" < ((jrun x0 σ).p.cpu d).l "lbs" →
      ¬ eqAt x0.p.g ((x0.p.cpu d).l "cur") (((jrun x0 σ).p.cpu d).l "lw")) := by
  have hR := (joint_limit hn hr0 d hp0 σ hin hend).2.2 hy
  refine ⟨hR.le, fun q hq => ?_, fun hlt => ?_⟩
  · obtain ⟨τ, hτ, he⟩ := (hR.lower q hq).eq hord
    exact (hquiet τ hτ q (Nat.lt_of_lt_of_le hq hR.le)).1 he
  · obtain ⟨τ, hτ, hne⟩ := hR.upper hlt
    exact fun he => hne ((hquiet τ hτ _ hlt).2 he)

/-! ## The base read is the thread's base -/

/-- Of the loop's instructions only the wake's store, at pc 31. -/
theorem loop_prio :
    allPcs prog 299 (fun p => p == 31) (fun _ i => i.keepsW "prio") = true := by
  decide +kernel

/-- **No step writes the base of a thread a pass holds.** A CPU of
the loop between its load of `idl` and its switch, its `cur` not
its idle thread: no step of the joined system, of a CPU or of a
lender, changes `prio[cur]`. The one store of `prio` is the wake's,
to the thread in its hand, and a thread a CPU holds is in no wake's
hand (scheduler/whole4_lm.lean, `placed_all`, P3). -/
theorem base_kept (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) (d : Fin n)
    (hp : 21 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 231)
    (hne : (x.p.cpu d).l "cur" ≠ (x.p.cpu d).l "idl") (a : Fin n ⊕ Fin m) (v : Nat) :
    (jact x a v).p.g "prio" ((x.p.cpu d).l "cur") = x.p.g "prio" ((x.p.cpu d).l "cur") := by
  cases a with
  | inl k =>
    show (step prog x.p k v).g "prio" _ = _
    by_cases h31 : (x.p.cpu k).pc = 31
    · have own := own_jreach hr d
      have hcur : (x.p.cpu d).l "cur" = x.p.g "current" (x.p.cpu d).id :=
        own.cur (by simp [curR]; omega)
      have hidl : (x.p.cpu d).l "idl" = (x.p.cpu d).id + 1 := own.idl (by simp [idlR]; omega)
      have h0 : x.p.g "current" (x.p.cpu d).id ≠ 0 :=
        (more_jreach hn hr d).cur (by simp [rCur]; omega)
      have hold : cpuHolds x.p.g (x.p.cpu d) ((x.p.cpu d).l "cur") :=
        ⟨by rw [hcur]; exact h0, by rw [← hidl]; exact hne, Or.inl ⟨hcur.symm, Or.inl hp.2⟩⟩
      obtain ⟨Q, L, -, -, -, -, hheld, -⟩ := placed_all hn hr
      have ht : (x.p.cpu k).l "t" ≠ (x.p.cpu d).l "cur" := fun e =>
        ((hheld d _ hold).2.2.2.1 k).2 (Or.inl ⟨by omega, by omega, e, by omega⟩)
      have hi : prog[(x.p.cpu k).pc]? = some (.store (Ref.at "prio" (.var "t")) (.var "bp")) := by
        rw [h31, prog_eq]; rfl
      rw [step_plain hi rfl]
      simp [execInstr, Ref.eval, Ref.at, Expr.eval, upd_apply, Ne.symm ht]
    · obtain ⟨i, hi, chk⟩ := allPcs_get loop_prio (jpc_lt hn hr k) (by simp [h31])
      exact step_keepsW (fun ins h => by rw [hi] at h; cases h; exact chk) _
  | inr j =>
    show (if (x.ag j).pc = LRET then lcall x j else lstep x j v).p.g "prio" _ = _
    by_cases hq : (x.ag j).pc = LRET
    · rw [ite_eq_left hq]; rfl
    · rw [ite_eq_right hq]
      have hl := lpath_pc (lpath_reach hr j)
      obtain ⟨i, hi, chk⟩ := allPcs_get lender_prio hl.2 (by simp [hl.1])
      have hi' : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
      exact step_keepsW (prog := RunQueue3.prog) (s := x.sa) (k := j) (v := v)
        (fun ins h => by rw [hi'] at h; cases h; exact chk) _

/-- **The base the limit read is the thread's base, at every
instant of the limit.** Of the pass `joint_limit` speaks of, entered
with SCHED_YIELD and not of the idle thread: `prio[t]` is one number
from the limit's first instruction to its last, and `lbs` is it. So
`Res`'s "the base the pass read" is the base, not a stale read: the
limit's only reads that can be stale are of the two counts. -/
theorem joint_limit_base (hn : n ≤ Scheduler.Loop.NCPU) {x0 : Joint n m} (hr0 : JReach x0)
    (d : Fin n) (hp0 : (x0.p.cpu d).pc = 142) (σ : Actors.Trace (Fin n ⊕ Fin m))
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((jrun x0 τ).p.cpu d).pc ≤ 156)
    (hend : ((jrun x0 σ).p.cpu d).pc = 157)
    (hy : ((jrun x0 σ).p.cpu d).l "cur" ≠ ((jrun x0 σ).p.cpu d).l "idl" ∧
      ((jrun x0 σ).p.cpu d).l "st" = 1) :
    (∀ τ, τ <+: σ →
      (jrun x0 τ).p.g "prio" ((x0.p.cpu d).l "cur") = x0.p.g "prio" ((x0.p.cpu d).l "cur")) ∧
    ((jrun x0 σ).p.cpu d).l "lbs" = x0.p.g "prio" ((x0.p.cpu d).l "cur") := by
  have h0 : JL x0 ((x0.p.cpu d).l "cur") [] ((jrun x0 []).p.cpu d) := by
    constructor <;> simp [hp0]
  have hJ : ∀ τ, τ <+: σ → JL x0 ((x0.p.cpu d).l "cur") τ ((jrun x0 τ).p.cpu d) := by
    intro τ hτ
    have := limit_JL hn hr0 d τ [] h0 (fun τ' hτ' hne' => by
      have hlt : τ' ≠ σ := fun e => hne' (List.IsPrefix.eq_of_length_le hτ' (by
        rw [e]; exact hτ.length_le))
      simpa using hin τ' (hτ'.trans hτ) hlt)
    simpa using this
  have hidl : ∀ τ, τ <+: σ → ((jrun x0 τ).p.cpu d).l "idl" = d.val + 1 := by
    intro τ hτ
    have hr := jrun_reach hr0 τ
    rw [← (boot_jreach hr).1 d]
    exact (own_jreach hr d).idl (by have := (hJ τ hτ).lo; have := (hJ τ hτ).hi; simp [idlR]; omega)
  have hne : (x0.p.cpu d).l "cur" ≠ d.val + 1 := by
    rw [← hidl σ (List.prefix_refl _), ← (hJ σ (List.prefix_refl _)).cE]; exact hy.1
  have hkeep : ∀ τ, τ <+: σ →
      (jrun x0 τ).p.g "prio" ((x0.p.cpu d).l "cur") = x0.p.g "prio" ((x0.p.cpu d).l "cur") := by
    have go : ∀ (ρ τ : Actors.Trace (Fin n ⊕ Fin m)), τ ++ ρ <+: σ →
        (jrun x0 (τ ++ ρ)).p.g "prio" ((x0.p.cpu d).l "cur") =
          (jrun x0 τ).p.g "prio" ((x0.p.cpu d).l "cur") := by
      intro ρ
      induction ρ with
      | nil => intro τ _; simp
      | cons e ρ ih =>
        intro τ hτ
        have hpre : τ <+: σ := (List.prefix_append τ (e :: ρ)).trans hτ
        have hJτ := hJ τ hpre
        have hpc : ((jrun x0 τ).p.cpu d).pc ≤ 156 := hin τ hpre (fun e' => by
          have := hτ.length_le; rw [e'] at this; simp at this; omega)
        have h1 := ih (τ ++ [e]) (by simpa [List.append_assoc] using hτ)
        simp only [List.append_assoc, List.singleton_append] at h1
        rw [h1]
        show (Actors.runTrace jact x0 (τ ++ [e])).p.g "prio" _ = _
        rw [Actors.runTrace_append]
        have := base_kept hn (jrun_reach hr0 τ) d (by have := hJτ.lo; omega)
          (by rw [hJτ.cE, hidl τ hpre]; exact hne) e.1 e.2
        rw [hJτ.cE] at this
        exact this
    intro τ hτ
    simpa using go τ [] (by simpa using hτ)
  refine ⟨hkeep, ?_⟩
  obtain ⟨τ, hτ, hb⟩ := ((hJ σ (List.prefix_refl _)).fin hend).2 hy |>.base
  rw [hb, hkeep τ hτ]

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4.joint_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joint_limit

/-- info: 'Scheduler.Whole4.joint_limit_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joint_limit_covers

/-- info: 'Scheduler.Whole4.joint_limit_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joint_limit_quiet

/-- info: 'Scheduler.Whole4.joint_limit_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joint_limit_base

end Scheduler.Whole4
