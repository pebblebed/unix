-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_fair
import scheduler.whole4_thm
import scheduler.runqueue3_lent

/-!
# scheduler/whole4_limit.lean

What the pick's limit is (Linear PEB-726), of the loop the kernel
runs, scheduler/whole4.lean, ALONE (no lender beside it).

A pass computes `lw`, the worst level it may pick at, between its
drain and its selection (pcs 142 to 156; scheduler/runqueue3.lean,
`limit`), with no lock held, and every pick of the pass scans the
levels 0 to `lw` only. This module says what `lw` then holds, from
the limit's end to the selection's (157 to 206):

* `limit_is`: the last level, 3, if the thread the CPU runs is its
  idle thread or the pass was not entered with SCHED_YIELD (the
  thread blocks); else THE LEVEL OF THE THREAD THE CPU RUNS, NOW, by
  its base and its lending counts (`RunQueue3.Lvl`, the level the
  enqueue will link it at after the switch).
* `limit_yields`: so every level the running thread yields to
  (`Yields`: any, of the idle thread; its own level or a better one,
  of any other) is within the limit. scheduler/root_live4.lean's
  liveness is stated with `Yields`.

## Why the read is exact here, with no lock

The limit reads the base (`prio`) and the two lending counts of the
running thread. In this program nothing writes a lending count, and
a base is written only at an arrival, of the thread the arrival has
just made WAKING (pc 31), which is not a thread a CPU is running
(RUNNING). So the words the scan reads do not change under it, and
its answer is the thread's level for the rest of the pass. That is a
fact of the loop alone. With lenders beside it the counts of a
running thread do move, by a lender's add under a chain lock the
pass does not hold; what the scan then returns is
concurrency/lend_scan.lean's (the base, or a level lent at some
instant of the scan), and the theorems with lenders are to be
stated of the value read: NOT in this module.

## How

Three facts are read across the two refinements from the abstract
loop's invariant (scheduler/loop.lean, `Inv`), at each reachable
state (`across`): in a pass `cur` is the thread whose context the
CPU is on, a CPU's `idle` word is its index plus one, and a thread
in an arrival's hand at its store of the base is WAKING. The rest is
an invariant of the limit's fifteen instructions and of the stretch
that keeps `lw` (`LimAt`), by a table over the listing and the
limit's own steps.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Scheduler.Whole4
open Model
open Threads (RUNNING RUNNABLE WAKING)
open Scheduler.RunQueue3 (Lvl eqAt)

variable {n : Nat} {s : Sys n}

/-! ## Read across the two refinements -/

private def Phi2 (p : Nat) : Prop :=
  ((20 ≤ p ∧ p ≤ 231) → 20 ≤ Whole3.phi (phi p) ∧ Whole3.phi (phi p) ≤ 90) ∧
  (p = 31 → 27 ≤ Whole3.phi (phi p) ∧ Whole3.phi (phi p) ≤ 31) ∧
  (6 ≤ p → 6 ≤ Whole3.phi (phi p)) ∧
  ((18 ≤ p ∧ p ≤ 231) → 1 ≤ Whole3.phi (phi p) ∧ Whole3.phi (phi p) ≤ 90)

private instance (p : Nat) : Decidable (Phi2 p) := by unfold Phi2; infer_instance

set_option maxRecDepth 100000 in
private theorem phi2_tbl : ∀ p : Fin 299, Phi2 p.val := by decide +kernel

/-- What the abstract loop's invariant says of this program's CPUs. -/
structure Across (s : Sys n) : Prop where
  ids  : ∀ k : Fin n, (s.cpu k).id = k.val
  cur  : ∀ k : Fin n, (20 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 231) →
    (s.cpu k).l "cur" = runQ (s.cpu k)
  me   : ∀ k : Fin n, (18 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 231) → (s.cpu k).l "me" = k.val
  idle : ∀ k : Fin n, 6 ≤ (s.cpu k).pc → s.g "idle" k.val = k.val + 1
  wak  : ∀ k : Fin n, (s.cpu k).pc = 31 → s.g "state" ((s.cpu k).l "t") = WAKING
  run  : ∀ k : Fin n, 4 ≤ (s.cpu k).pc → s.g "state" (runQ (s.cpu k)) = RUNNING

theorem across (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) : Across s := by
  obtain ⟨a3, ha3, he3⟩ := refines h
  obtain ⟨a, ha, he, -, Q, L, -, -, hS, -, -⟩ := Whole3.rel_reach hn ha3
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hpc : ∀ k, (a.cpu k).pc = Whole3.phi (phi (s.cpu k).pc) := fun k => by
    rw [he.pc k, pc_eq he3 k]
  have hphi : ∀ k, Phi2 (s.cpu k).pc := fun k => phi2_tbl ⟨_, pc_lt hn h k⟩
  have hid : ∀ k : Fin n, (s.cpu k).id = k.val := fun k =>
    (rel_id rm he3 k).symm.trans ((he.id k).symm.trans (hI.ids k))
  have hida : ∀ k : Fin n, (a.cpu k).id = k.val := fun k => hI.ids k
  refine ⟨hid, ?_, ?_, ?_, ?_, fun k hp => context_running hn h k hp⟩
  · intro k hp
    have := (hI.cpu k).curLocal (by rw [hpc k]; exact (hphi k).1 hp)
    rw [he.locNe k (x := "cur") (by decide) (by decide), local_eq he3 k "cur" (by decide),
      Whole3.run_eq he k, runQ_eq he3 k] at this
    exact this
  · intro k hp
    have := (hI.cpu k).me (Or.inl (by rw [hpc k]; exact (hphi k).2.2.2 hp))
    rw [he.locNe k (x := "me") (by decide) (by decide), local_eq he3 k "me" (by decide),
      hida k] at this
    exact this
  · intro k hp
    have := (hI.cpu k).idleSlot (by rw [hpc k]; exact (hphi k).2.2.1 hp)
    rw [hida k, he.word (w := "idle") (by decide), word_eq he3 "idle" (by decide)] at this
    exact this
  · intro k hp
    have hcr : Scheduler.Loop.creating (a.cpu k) ((a.cpu k).l "t") :=
      ⟨rfl, Or.inr (by rw [hpc k]; exact (hphi k).2.1 hp)⟩
    have h3 := Whole3.state_of_abs hS (hI.crS k _ hcr) (by decide)
    rw [he.locNe k (x := "t") (by decide) (by decide), local_eq he3 k "t" (by decide),
      word_eq he3 "state" (by decide)] at h3
    exact h3

/-! ## The levels a running thread yields to -/

/-- The thread CPU `d` runs gives its CPU up to a thread of level
`j`, while it stays runnable: it is the CPU's idle thread, which
gives it up to any; or `j` is its own level NOW, by its base and its
lending counts, or a better one. -/
def Yields (s : Sys n) (d : Fin n) (j : Nat) : Prop :=
  runQ (s.cpu d) = d.val + 1 ∨ ∀ r, Lvl s.g (runQ (s.cpu d)) r → j ≤ r

/-! ## What the level reads -/

theorem eqAt_frame {g g' : Store} {τ q : Nat} (hb : ∀ i, g' "back" i = g "back" i)
    (hl : ∀ i, g' "lent" i = g "lent" i) : eqAt g' τ q ↔ eqAt g τ q := by
  unfold eqAt; rw [hb, hl]

theorem Lvl_frame {g g' : Store} {τ r : Nat} (hp : g' "prio" τ = g "prio" τ)
    (hb : ∀ i, g' "back" i = g "back" i) (hl : ∀ i, g' "lent" i = g "lent" i) :
    Lvl g' τ r ↔ Lvl g τ r := by
  unfold Lvl
  rw [hp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun q hq => (eqAt_frame hb hl).1 (h2 q hq), fun hr he =>
      h3 hr ((eqAt_frame hb hl).2 he)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun q hq => (eqAt_frame hb hl).2 (h2 q hq), fun hr he =>
      h3 hr ((eqAt_frame hb hl).1 he)⟩

/-! ## The limit's invariant -/

/-- One CPU's locals in the limit and from its end to the
selection's, against the base and the counts of its `cur`. -/
structure LimAt (g : Store) (c : Cpu) : Prop where
  idl  : (21 ≤ c.pc ∧ c.pc ≤ 231) → c.l "idl" = c.id + 1
  l3   : c.pc = 143 → c.l "lw" = 3
  lim  : (144 ≤ c.pc ∧ c.pc ≤ 156) → c.l "cur" ≠ c.l "idl" ∧ c.l "st" = 1
  bs   : (145 ≤ c.pc ∧ c.pc ≤ 155) → c.l "lbs" = g "prio" (c.l "cur")
  eqs  : (146 ≤ c.pc ∧ c.pc ≤ 155) → ∀ q, q < c.l "lsq" → eqAt g (c.l "cur") q
  le   : (c.pc = 146 ∨ c.pc = 154) → c.l "lsq" ≤ c.l "lbs"
  lt   : ((147 ≤ c.pc ∧ c.pc ≤ 150) ∨ c.pc = 152 ∨ c.pc = 153) → c.l "lsq" < c.l "lbs"
  bk   : (c.pc = 148 ∨ c.pc = 149) → c.l "lbk" = g "back" (c.l "cur" * 4 + c.l "lsq")
  ln   : c.pc = 149 → c.l "lln" = g "lent" (c.l "cur" * 4 + c.l "lsq")
  ne   : c.pc = 150 → ¬ eqAt g (c.l "cur") (c.l "lsq")
  eq   : (c.pc = 152 ∨ c.pc = 153) → eqAt g (c.l "cur") (c.l "lsq")
  ge   : c.pc = 155 → c.l "lbs" ≤ c.l "lsq"
  lvl  : (c.pc = 151 ∨ c.pc = 156) → Lvl g (c.l "cur") (c.l "lw")
  fin  : (157 ≤ c.pc ∧ c.pc ≤ 206) →
    ((c.l "cur" = c.l "idl" ∨ c.l "st" ≠ 1) → c.l "lw" = 3) ∧
    ((c.l "cur" ≠ c.l "idl" ∧ c.l "st" = 1) → Lvl g (c.l "cur") (c.l "lw"))

theorem LimAt.out {g : Store} {c : Cpu} (h : ¬ (21 ≤ c.pc ∧ c.pc ≤ 231)) : LimAt g c := by
  constructor <;> intro hh <;> omega

/-- The clauses read the base and the counts of `cur` alone. -/
theorem LimAt.congr {g g' : Store} {c : Cpu} (h : LimAt g c)
    (hp : (145 ≤ c.pc ∧ c.pc ≤ 206) → g' "prio" (c.l "cur") = g "prio" (c.l "cur"))
    (hb : ∀ i, g' "back" i = g "back" i) (hl : ∀ i, g' "lent" i = g "lent" i) : LimAt g' c where
  idl := h.idl
  l3 := h.l3
  lim := h.lim
  bs := fun hh => by rw [hp (by omega)]; exact h.bs hh
  eqs := fun hh q hq => (eqAt_frame hb hl).2 (h.eqs hh q hq)
  le := h.le
  lt := h.lt
  bk := fun hh => by rw [hb]; exact h.bk hh
  ln := fun hh => by rw [hl]; exact h.ln hh
  ne := fun hh he => h.ne hh ((eqAt_frame hb hl).1 he)
  eq := fun hh => (eqAt_frame hb hl).2 (h.eq hh)
  ge := h.ge
  lvl := fun hh => (Lvl_frame (hp (by omega)) hb hl).2 (h.lvl hh)
  fin := fun hh => ⟨(h.fin hh).1, fun hc =>
    (Lvl_frame (hp (by omega)) hb hl).2 ((h.fin hh).2 hc)⟩

/-! ## The table -/

/-- No instruction writes a lending count. -/
private theorem counts_tbl : allPcs prog 299 (fun _ => false)
    (fun _ i => i.keepsW "back" && i.keepsW "lent") = true := by decide +kernel

/-- Only the arrival's store writes a base. -/
private theorem prio_tbl : allPcs prog 299 (fun p => p == 31)
    (fun _ i => i.keepsW "prio") = true := by decide +kernel

theorem counts_keep (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 299) :
    (∀ i, (step prog s k v).g "back" i = s.g "back" i) ∧
    (∀ i, (step prog s k v).g "lent" i = s.g "lent" i) := by
  obtain ⟨i, hi, chk⟩ := allPcs_get counts_tbl hlt rfl
  simp only [Bool.and_eq_true] at chk
  exact ⟨fun x => step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact chk.1) x,
    fun x => step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact chk.2) x⟩

theorem prio_keep (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 299) (τ : Nat)
    (h31 : (s.cpu k).pc = 31 → τ ≠ (s.cpu k).l "t") :
    (step prog s k v).g "prio" τ = s.g "prio" τ := by
  by_cases hp : (s.cpu k).pc = 31
  · have hne := h31 hp
    step_simp hp prog_eq with [progL]
    simp [Store.set_def, hne]
  · obtain ⟨i, hi, chk⟩ := allPcs_get prio_tbl hlt (by simpa using hp)
    exact step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact chk) τ

/-- The pcs argued by name: the load of `idl`, the context's two, and
the limit's fifteen. -/
private def named : List Nat :=
  [20, 28, 231, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156]

private def inA (p : Nat) : Bool := decide (21 ≤ p) && decide (p ≤ 231)
private def inB (p : Nat) : Bool := decide (143 ≤ p) && decide (p ≤ 156)
private def inC (p : Nat) : Bool := decide (157 ≤ p) && decide (p ≤ 206)

/-- Every other instruction: it lands in the pass only from the pass,
with `idl` kept; never in the limit; and in the stretch that keeps
`lw` only from that stretch, with `lw`, `cur`, `idl` and `st` kept
and no base written. -/
private def keeps (p : Nat) (i : Instr) : Bool :=
  i.plain &&
  (i.succs p).all (fun q =>
    (!inA q || (inA p && i.def? != some "idl")) && !inB q &&
    (!inC q || (inC p && i.def? != some "lw" && i.def? != some "cur" && i.def? != some "idl" &&
      i.def? != some "st" && i.keepsW "prio")))

set_option maxRecDepth 100000 in
private theorem keeps_tbl : allPcs prog 299 named.contains keeps = true := by decide +kernel

private theorem named_cases : ∀ p ∈ named,
    p = 20 ∨ p = 28 ∨ p = 231 ∨ (142 ≤ p ∧ p ≤ 156) := by decide

/-- A step of the CPU itself. -/
theorem lim_own (hA : Across s) (hL : LinkFacts s) (d : Fin n) (v : Nat)
    (hlt : (s.cpu d).pc < 299) (h : LimAt s.g (s.cpu d)) :
    LimAt (step prog s d v).g ((step prog s d v).cpu d) := by
  have hcnt := counts_keep (s := s) d v hlt
  by_cases sp : named.contains (s.cpu d).pc = true
  · rcases named_cases _ (by simpa using sp) with hp | hp | hp | hr
    · -- 20: the load of `idl`
      have hme := hA.me d (by omega)
      have hidle := hA.idle d (by omega)
      have hid := hA.ids d
      step_simp hp prog_eq with [progL]
      constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;> first | omega | skip
      rw [hme, hidle, hid]
    · -- 28: the context prepared; the CPU goes on in the arrival
      have hi := h.idl (by omega)
      have hpc : ((step prog s d v).cpu d).pc = 29 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
      have hl : ((step prog s d v).cpu d).l "idl" = (s.cpu d).l "idl" := by
        step_simp hp prog_eq with [progL]; simp [upd_apply]
      have hid' : ((step prog s d v).cpu d).id = (s.cpu d).id := by
        step_simp hp prog_eq with [progL]; simp [upd_apply]
      constructor <;> intro hh <;> rw [hpc] at hh <;> first | omega | skip
      all_goals (rw [hl, hid']; exact hi)
    · -- 231: the switch
      have := hL.land d v hp
      exact LimAt.out (by omega)
    · -- the limit's own steps
      have hidl := h.idl (by omega)
      pc_cases (s.cpu d).pc : 142 .. 157 with hp
      · omega
      · -- 142
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;> first | omega | exact hidl
      · -- 143: the limit's test
        have h3 := h.l3 hp
        by_cases hc : (s.cpu d).l "cur" ≠ (s.cpu d).l "idl" ∧ (s.cpu d).l "st" = 1
        · have e : step prog s d v =
              { s with cpu := upd s.cpu d { s.cpu d with pc := 144 } } := by
            step_simp hp prog_eq with [progL]
            simp [hc.1, hc.2]
          rw [e]
          constructor <;> intro hh <;> simp [upd_apply] at hh ⊢ <;>
            first | omega | exact hidl | exact hc
        · have hc' : (s.cpu d).l "cur" = (s.cpu d).l "idl" ∨ (s.cpu d).l "st" ≠ 1 := by
            by_cases h1 : (s.cpu d).l "cur" = (s.cpu d).l "idl"
            · exact Or.inl h1
            · exact Or.inr (fun h2 => hc ⟨h1, h2⟩)
          have e : step prog s d v =
              { s with cpu := upd s.cpu d { s.cpu d with pc := 157 } } := by
            rcases hc' with h1 | h1 <;>
              (step_simp hp prog_eq with [progL]; simp [h1])
          rw [e]
          constructor <;> intro hh <;> simp [upd_apply] at hh ⊢ <;>
            first | omega | exact hidl | skip
          all_goals exact ⟨fun _ => h3, fun hx => absurd hx hc⟩
      · -- 144: the load of the base
        have hl := h.lim (by omega)
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl
      · -- 145
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl | exact hb
      · -- 146: the scan's test
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        have he := h.eqs (by omega)
        by_cases hc : (s.cpu d).l "lsq" < (s.cpu d).l "lbs"
        · step_simp hp prog_eq with [progL]
          constructor <;> intro hh <;> simp [upd_apply, hp, hc] at hh ⊢ <;>
            first | omega | exact hidl | exact hl | exact hb | exact he
        · step_simp hp prog_eq with [progL]
          constructor <;> intro hh <;> simp [upd_apply, hp, hc] at hh ⊢ <;>
            first | omega | exact hidl | exact hl | exact hb | exact he
      · -- 147
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        have he := h.eqs (by omega)
        have hlt' := h.lt (Or.inl (by omega))
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl | exact hb | exact he | exact hlt'
      · -- 148
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        have he := h.eqs (by omega)
        have hlt' := h.lt (Or.inl (by omega))
        have hk := h.bk (Or.inl hp)
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl | exact hb | exact he | exact hlt' | exact hk
      · -- 149: the counts compared
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        have he := h.eqs (by omega)
        have hlt' := h.lt (Or.inl (by omega))
        have hk := h.bk (Or.inr hp)
        have hn' := h.ln hp
        by_cases hc : (s.cpu d).l "lbk" = (s.cpu d).l "lln"
        · have heq : eqAt s.g ((s.cpu d).l "cur") ((s.cpu d).l "lsq") := by
            unfold eqAt RunQueue3.NPRIO; rw [← hk, ← hn']; exact hc
          step_simp hp prog_eq with [progL]
          constructor <;> intro hh <;> simp [upd_apply, hp, hc] at hh ⊢ <;>
            first | omega | exact hidl | exact hl | exact hb | exact he | exact hlt' | exact heq
        · have hne : ¬ eqAt s.g ((s.cpu d).l "cur") ((s.cpu d).l "lsq") := by
            unfold eqAt RunQueue3.NPRIO; rw [← hk, ← hn']; exact hc
          step_simp hp prog_eq with [progL]
          constructor <;> intro hh <;> simp [upd_apply, hp, hc] at hh ⊢ <;>
            first | omega | exact hidl | exact hl | exact hb | exact he | exact hlt' | exact hne
      · -- 150: a level lent
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        have he := h.eqs (by omega)
        have hlt' := h.lt (Or.inl (by omega))
        have hne := h.ne hp
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl | skip
        exact ⟨by omega, he, fun _ => hne⟩
      · -- 151
        have hl := h.lim (by omega)
        have hv := h.lvl (Or.inl hp)
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl | exact hv
      · -- 152: no path lands here; it carries what 153 has
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        have he := h.eqs (by omega)
        have hlt' := h.lt (Or.inr (Or.inl hp))
        have heq := h.eq (Or.inl hp)
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl | exact hb | exact he | exact hlt' | exact heq
      · -- 153: the next level
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        have he := h.eqs (by omega)
        have hlt' := h.lt (Or.inr (Or.inr hp))
        have heq := h.eq (Or.inr hp)
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl | exact hb | skip
        intro q hq
        by_cases hq' : q = (s.cpu d).l "lsq"
        · subst hq'; exact heq
        · exact he q (by omega)
      · -- 154
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        have he := h.eqs (by omega)
        have hle := h.le (Or.inr hp)
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl | exact hb | exact he | exact hle
      · -- 155: nothing lent, the base
        have hl := h.lim (by omega)
        have hb := h.bs (by omega)
        have he := h.eqs (by omega)
        have hge := h.ge hp
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | exact hl | skip
        exact ⟨by omega, fun q hq => he q (by omega), fun hx => by omega⟩
      · -- 156: the limit's end
        have hl := h.lim (by omega)
        have hv := h.lvl (Or.inr hp)
        step_simp hp prog_eq with [progL]
        constructor <;> intro hh <;> simp [upd_apply, hp] at hh ⊢ <;>
          first | omega | exact hidl | skip
        all_goals exact ⟨fun hx => hx.elim (fun hx => absurd hx hl.1) (fun hx => absurd hl.2 hx),
          fun _ _ => hv⟩
      · omega
  · -- every other instruction
    obtain ⟨i, hi, chk⟩ := allPcs_get keeps_tbl hlt (by simpa using sp)
    simp only [keeps, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at chk
    obtain ⟨hpl, hall⟩ := chk
    have hsucc := hall _ (step_pc_succs (v := v) hi hpl)
    obtain ⟨⟨hsA, hsB⟩, hsC⟩ := hsucc
    have hns : ∀ x y, i ≠ Instr.switch x y := fun x y e => by
      subst e; exact absurd hpl (by simp [Instr.plain])
    have hid' : ((step prog s d v).cpu d).id = (s.cpu d).id := by
      rw [step_cpu hi hpl]; exact exec_id _ _ _ _
    have hnB : ¬ (143 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 156) := by
      simp only [inB, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hsB; omega
    have hAin : (21 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 231) →
        (21 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 231) ∧
        ((step prog s d v).cpu d).l "idl" = (s.cpu d).l "idl" := fun hh => by
      rcases hsA with h0 | h1
      · simp only [inA, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h0; omega
      · simp only [inA, Bool.and_eq_true, decide_eq_true_eq] at h1
        exact ⟨h1.1, step_keeps_local prog s d v hi hns h1.2⟩
    constructor
    · intro hh
      obtain ⟨hin, hl⟩ := hAin hh
      rw [hl, hid']; exact h.idl hin
    all_goals first | (intro hh; omega) | skip
    · intro hh
      rcases hsC with h0 | h1
      · simp only [inC, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h0; omega
      · simp only [inC, Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨⟨⟨⟨hin, hlw⟩, hcur⟩, hidl⟩, hst⟩, hpr⟩ := h1
        rw [step_keeps_local prog s d v hi hns hlw, step_keeps_local prog s d v hi hns hcur,
          step_keeps_local prog s d v hi hns hidl, step_keeps_local prog s d v hi hns hst]
        have hf := h.fin hin
        refine ⟨hf.1, fun hc => ?_⟩
        exact (Lvl_frame (step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hpr) _)
          hcnt.1 hcnt.2).2 (hf.2 hc)

/-- A step of another CPU: it writes no count, and a base only of a
thread it has just made WAKING, which no CPU is running. -/
theorem lim_other (hA : Across s) (d k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 299) (h : LimAt s.g (s.cpu d)) :
    LimAt (step prog s k v).g (s.cpu d) := by
  have hcnt := counts_keep (s := s) k v hlt
  refine h.congr (fun hp => prio_keep k v hlt _ (fun h31 e => ?_)) hcnt.1 hcnt.2
  have h1 := hA.wak k h31
  have h2 := hA.run d (by omega)
  rw [← hA.cur d (by omega), e, h1] at h2
  exact absurd h2 (by decide)

/-- **The limit's invariant**, of every reachable state. -/
theorem lim_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n) :
    LimAt s.g (s.cpu d) := by
  induction h with
  | refl => exact LimAt.out (by simp [init])
  | @next s j v hr ih =>
    have hA := across hn hr
    by_cases hjd : d = j
    · subst hjd
      exact lim_own hA (link_reach hn hr) d v (pc_lt hn hr d) ih
    · rw [step_cpu_other prog s j d v hjd]
      exact lim_other hA d j v (pc_lt hn hr j) ih

/-! ## The theorems -/

/-- **What the limit is.** From the limit's end to the selection's,
`lw` is the last level if the thread the CPU runs is its idle thread
or the pass was not entered with SCHED_YIELD; else it is the level
of the thread the CPU runs, by its base and its lending counts as
they stand. -/
theorem limit_is (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n)
    (hp : 157 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 206) :
    ((runQ (s.cpu d) = d.val + 1 ∨ (s.cpu d).l "st" ≠ 1) → (s.cpu d).l "lw" = 3) ∧
    ((runQ (s.cpu d) ≠ d.val + 1 ∧ (s.cpu d).l "st" = 1) →
      Lvl s.g (runQ (s.cpu d)) ((s.cpu d).l "lw")) := by
  have hA := across hn h
  have hL := lim_reach hn h d
  have hcur := hA.cur d (by omega)
  have hidl : (s.cpu d).l "idl" = d.val + 1 := by rw [hL.idl (by omega), hA.ids d]
  have hf := hL.fin hp
  rw [hcur, hidl] at hf
  exact hf

/-- **Every level the running thread yields to is within the limit.** -/
theorem limit_yields (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (d : Fin n)
    (hp : 157 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 206) {j : Nat} (hj : j < 4) (hy : Yields s d j) :
    j ≤ (s.cpu d).l "lw" := by
  obtain ⟨h1, h2⟩ := limit_is hn h d hp
  by_cases hc : runQ (s.cpu d) = d.val + 1 ∨ (s.cpu d).l "st" ≠ 1
  · rw [h1 hc]; omega
  · have hc' : runQ (s.cpu d) ≠ d.val + 1 ∧ (s.cpu d).l "st" = 1 :=
      ⟨fun e => hc (Or.inl e), Classical.byContradiction fun e => hc (Or.inr e)⟩
    rcases hy with hy | hy
    · exact absurd hy hc'.1
    · exact hy _ (h2 hc')

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4.limit_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms limit_is

/-- info: 'Scheduler.Whole4.limit_yields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms limit_yields

end Scheduler.Whole4
