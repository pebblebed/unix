-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend
import model.Progress
import model.Sim
import model.TSORun

/-!
# concurrency/lend_scan.lean

What the scan of a thread's lending counts returns (PLAN.md,
"Lending", (a) and (d); concurrency/INVARIANTS.md, "Priority is
lent"). Proof-only, over concurrency/lend.lean's program, whose test
runs `lend_epri` beside the two procedures that move the counts.

`lend_epri(t, b)` reads, for each level `q` below the base `b` in
turn, `back[t][q]` and then `lent[t][q]`, and returns the first level
at which the two differ, or `b`. It holds no lock, and turnstiles on
any chain add to those words while it runs. So it is not a snapshot:
there need be no instant at which memory said what it returns
(a level lent when its words were read may be given back before a
better one, already passed, is lent). lend.lean's `best` is the
function of one memory; this is what a run of the scan is worth.

What is proved, of a scan from its first instruction to its return
(`scan_bounds`), with "lent" meaning `back[t][q] < lent[t][q]` in
memory at an instant of the run:

* the result is never better than the truth at some instant: it is
  the base, or a level that was lent to `t` at some instant of the
  scan (`upper`);
* and never worse than what held throughout: every level above the
  result was, at some instant of the scan, not lent to `t` (`lower`);
  so a level lent to `t` from the scan's first instruction to its
  last is at or below the result (`scan_covers`).

Both need the order of the two reads. The counts only grow, and
`back` never passes `lent` (lend.lean, `lent_counts`). Reading `back`
first: if the level is lent when `back` is read, `lent` read later is
larger still and the two differ (`lower`'s step); and if they differ,
`lent` at the second read is above `back` at the first, so some
lending had begun by the second read and was not over at the first,
and between the two there is an instant at which it stands
(`lent_between`). Reading `lent` first loses the lower bound: a level
lent throughout by two lendings, one ending and one beginning between
the reads, reads equal. concurrency/lend_scan_sim.py shows both
orders on executions; it was run first.

The bounds are as strong as a scan without a lock can have. The
caller that needs more (the scheduler's requeue, PLAN.md, "Lending",
(d)) reads again under its own lock, or is told again:
`lend_changed` is called after every change, so a result made stale
by a change is followed by a call.

Under x86-TSO (`scan_bounds_tso`): the counts are written by
fetch-and-add and the scan's reads are plain loads, and the program
has no plain store, so no bridge is needed beyond model/TSO.lean's
all-RMW reduction: nothing is ever buffered, and a TSO run is the SC
run of its instructions (model/TSORun.lean, `runT_sc`).

Assumptions: lend.lean's. In the C the counts are 64-bit; `bk != ln`
is exact while fewer than 2^64 lendings at one level are outstanding.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Lend
open Model

variable {n : Nat} {s : Sys n}

/-- Thread `t` is lent level `p` in memory `g`. -/
def Lent (g : Store) (t p : Nat) : Prop := g "back" (t * NPRIO + p) < g "lent" (t * NPRIO + p)

/-! ## The counts only grow, one word at a step -/

/-- One conjunct of `words_step` after `step_simp`. -/
macro "wd_le" : tactic => `(tactic| (
  first
  | (intro i; exact Nat.le_refl _)
  | (intro i; simp [Store.set_def]; done)
  | (intro i; simp only [Store.set_def]; split <;> simp_all <;> omega)))

macro "wd_or" : tactic => `(tactic| (
  first
  | (simp; done)
  | (left; intro i; simp [Store.set_def]; done)
  | (right; intro i; simp [Store.set_def]; done)))

set_option hygiene false in
macro "wd_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  first
  | (refine ⟨?_, ?_, ?_⟩ <;> first | wd_le | wd_or)
  | (split <;> refine ⟨?_, ?_, ?_⟩ <;> first | wd_le | wd_or)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A step lowers no count, and moves `back` or `lent`, not both. -/
theorem words_step (s : Sys n) (k : Fin n) (v : Nat) :
    (∀ i, s.g "back" i ≤ (step prog s k v).g "back" i) ∧
    (∀ i, s.g "lent" i ≤ (step prog s k v).g "lent" i) ∧
    ((∀ i, (step prog s k v).g "back" i = s.g "back" i) ∨
     (∀ i, (step prog s k v).g "lent" i = s.g "lent" i)) := by
  by_cases h55 : 69 ≤ (s.cpu k).pc
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have e : step prog s k v = s := by simp only [step, hnone]
    rw [e]; exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Or.inl fun _ => rfl⟩
  pc_cases (s.cpu k).pc : 69 with hp
  all_goals first | omega | wd_k hp

theorem words_run (σ : Trace n) : ∀ s : Sys n,
    (∀ i, s.g "back" i ≤ (runTrace prog s σ).g "back" i) ∧
    (∀ i, s.g "lent" i ≤ (runTrace prog s σ).g "lent" i) := by
  induction σ with
  | nil => intro s; exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | cons x σ ih =>
    intro s
    obtain ⟨a, b, -⟩ := words_step s x.1 x.2
    obtain ⟨c, d⟩ := ih (step prog s x.1 x.2)
    exact ⟨fun i => Nat.le_trans (a i) (c i), fun i => Nat.le_trans (b i) (d i)⟩

/-- What is given back was lent. -/
theorem back_le_lent (h : Inv s) {t p : Nat} (ht : t ≠ 0) (hp : p < NPRIO) :
    s.g "back" (t * NPRIO + p) ≤ s.g "lent" (t * NPRIO + p) := by
  have := h.cnt t p ht hp; omega

/-- **Between a `back` and a later, larger `lent` the level stands
lent.** If `lent[t][p]` at the end of a run is above `back[t][p]` at
its start, then at some instant of the run `t` is lent `p`: a lending
that had begun by the end and was not over at the start. -/
theorem lent_between {t p : Nat} (ht : t ≠ 0) (hp : p < NPRIO) (σ : Trace n) :
    ∀ s : Sys n, Reach prog (init n) s →
      s.g "back" (t * NPRIO + p) < (runTrace prog s σ).g "lent" (t * NPRIO + p) →
      ∃ τ, τ <+: σ ∧ Lent (runTrace prog s τ).g t p := by
  induction σ with
  | nil => intro s _ h; exact ⟨[], List.prefix_refl _, h⟩
  | cons x σ ih =>
    intro s hr h
    by_cases hl : Lent s.g t p
    · exact ⟨[], List.nil_prefix, hl⟩
    · have hI := inv_reach hr
      have hI' := inv_reach (hr.next x.1 x.2)
      have h1 := back_le_lent hI ht hp
      have h2 := back_le_lent hI' ht hp
      obtain ⟨a, b, hone⟩ := words_step s x.1 x.2
      have hb : (step prog s x.1 x.2).g "back" (t * NPRIO + p) = s.g "back" (t * NPRIO + p) := by
        rcases hone with e | e
        · exact e _
        · have := e (t * NPRIO + p); have := a (t * NPRIO + p)
          unfold Lent at hl; omega
      obtain ⟨τ, hτ, hL⟩ := ih (step prog s x.1 x.2) (hr.next x.1 x.2) (by rw [hb]; exact h)
      exact ⟨x :: τ, List.cons_prefix_cons.2 ⟨rfl, hτ⟩, hL⟩

/-! ## A scan, from its first instruction -/

/-- At some instant of the run `σ` from `s0`, `t` is lent `p`. -/
def LentAt (s0 : Sys n) (σ : Trace n) (t p : Nat) : Prop :=
  ∃ τ, τ <+: σ ∧ Lent (runTrace prog s0 τ).g t p
/-- At some instant of the run, `t` is not lent `p`. -/
def FreeAt (s0 : Sys n) (σ : Trace n) (t p : Nat) : Prop :=
  ∃ τ, τ <+: σ ∧ ¬ Lent (runTrace prog s0 τ).g t p

theorem LentAt.mono {s0 : Sys n} {σ : Trace n} {t p : Nat} (h : LentAt s0 σ t p) (ρ : Trace n) :
    LentAt s0 (σ ++ ρ) t p := by
  obtain ⟨τ, a, b⟩ := h; exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), b⟩
theorem FreeAt.mono {s0 : Sys n} {σ : Trace n} {t p : Nat} (h : FreeAt s0 σ t p) (ρ : Trace n) :
    FreeAt s0 (σ ++ ρ) t p := by
  obtain ⟨τ, a, b⟩ := h; exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), b⟩

/-- What a scan of thread `t` with base `b`, begun in `s0`, knows
after the run `σ`, by the pc of its CPU `c`: the levels it has passed
were each seen not lent at some instant; a `back` it has read was
`back` at some instant; a pair it has read decides the level; and its
result, once it has one. -/
structure J (s0 : Sys n) (t b : Nat) (σ : Trace n) (c : Cpu) : Prop where
  pcs : 42 ≤ c.pc ∧ c.pc ≤ 53
  tE : c.l "t" = t
  bE : c.l "b" = b
  qB : (44 ≤ c.pc ∧ c.pc ≤ 50) → c.l "q" < b
  qLe : (c.pc = 43 ∨ c.pc = 51) → c.l "q" ≤ b
  q52 : c.pc = 52 → c.l "q" = b
  passed : (43 ≤ c.pc ∧ c.pc ≤ 52) → ∀ q', q' < c.l "q" → FreeAt s0 σ t q'
  rd1 : c.pc = 45 → ∃ τ, τ <+: σ ∧ c.l "bk" = (runTrace prog s0 τ).g "back" (t * NPRIO + c.l "q")
  rd2 : c.pc = 46 → (c.l "bk" ≠ c.l "ln" → LentAt s0 σ t (c.l "q")) ∧
                    (c.l "bk" = c.l "ln" → FreeAt s0 σ t (c.l "q"))
  hit : c.pc = 47 → LentAt s0 σ t (c.l "q")
  free : c.pc = 50 → FreeAt s0 σ t (c.l "q")
  res : (c.pc = 48 ∨ c.pc = 53) → c.l "r" ≤ b ∧ (c.l "r" < b → LentAt s0 σ t (c.l "r")) ∧
          ∀ q', q' < c.l "r" → FreeAt s0 σ t q'

theorem J.mono {s0 : Sys n} {t b : Nat} {σ : Trace n} {c : Cpu} (h : J s0 t b σ c) (ρ : Trace n) :
    J s0 t b (σ ++ ρ) c where
  pcs := h.pcs
  tE := h.tE
  bE := h.bE
  qB := h.qB
  qLe := h.qLe
  q52 := h.q52
  passed := fun hp q' hq => (h.passed hp q' hq).mono ρ
  rd1 := fun hp => by
    obtain ⟨τ, a, e⟩ := h.rd1 hp
    exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), e⟩
  rd2 := fun hp => ⟨fun x => ((h.rd2 hp).1 x).mono ρ, fun x => ((h.rd2 hp).2 x).mono ρ⟩
  hit := fun hp => (h.hit hp).mono ρ
  free := fun hp => (h.free hp).mono ρ
  res := fun hp => ⟨(h.res hp).1, fun x => ((h.res hp).2.1 x).mono ρ,
    fun q' hq => ((h.res hp).2.2 q' hq).mono ρ⟩

/-! ## The scan's own steps -/

set_option hygiene false in
/-- A clause of `J` at the new pc that the old clauses and arithmetic
settle. -/
macro "j_auto" : tactic => `(tactic| (
  first
  | (simp [upd_apply, htE, hbE]; done)
  | (simp [upd_apply, htE, hbE] <;> omega)
  | (intro hx; simp at hx; done)
  | (intro hx; simp [upd_apply] at hx ⊢; simp_all; done)
  | (intro hx; simp [upd_apply] at hx ⊢ <;> omega)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A step of the scanning CPU keeps what the scan knows. -/
theorem J.own {s0 : Sys n} {t b : Nat} {σ : Trace n} (hr0 : Reach prog (init n) s0) (k : Fin n)
    (v : Nat) (ht : t ≠ 0) (hb : b ≤ NPRIO) (h : J s0 t b σ ((runTrace prog s0 σ).cpu k))
    (hlt : ((runTrace prog s0 σ).cpu k).pc ≤ 52) :
    J s0 t b (σ ++ [(k, v)]) ((runTrace prog s0 (σ ++ [(k, v)])).cpu k) := by
  have hrs : Reach prog (init n) (runTrace prog s0 σ) := hr0.runTrace σ
  have hI := inv_reach hrs
  have hpre : σ <+: σ ++ [(k, v)] := List.prefix_append _ _
  obtain ⟨hpcs, htE, hbE, hqB, hqLe, hq52, hpas, hrd1, hrd2, hhit, hfree, hres⟩ := h.mono [(k, v)]
  have hrd1' := h.rd1
  rw [runTrace_append]
  simp only [runTrace_cons, runTrace_nil]
  generalize hs : runTrace prog s0 σ = s at *
  pc_cases (s.cpu k).pc : 42 .. 53 with hp
  · omega
  · step_simp hp prog_eq   -- 42: q := 0
    simp only [upd_same]
    constructor <;> j_auto
  · step_simp hp prog_eq   -- 43: the loop's test
    have hq := hqLe (Or.inl hp)
    have hp' := hpas (by omega)
    split <;> rename_i hc <;> (try simp at hc) <;> simp only [upd_same]
    · constructor
      case passed => intro _; exact hp'
      all_goals j_auto
    · constructor
      case passed => intro _; exact hp'
      case q52 =>
        intro _
        have hc' : ¬ (s.cpu k).l "q" < (s.cpu k).l "b" := of_decide_eq_false hc
        show (s.cpu k).l "q" = b; omega
      all_goals j_auto
  · step_simp hp prog_eq   -- 44: the read of `back`
    have hq := hqB (by omega)
    have hp' := hpas (by omega)
    simp only [upd_same]
    constructor
    case qB => intro _; simpa [upd_apply] using hq
    case passed => intro _; simpa [upd_apply] using hp'
    case rd1 =>
      intro _
      refine ⟨σ, hpre, ?_⟩
      rw [hs]
      simp [upd_apply, htE, NPRIO]
    all_goals j_auto
  · -- 45: the read of `lent`, which decides the level
    have hq := hqB (by omega)
    have hp' := hpas (by omega)
    obtain ⟨τ1, hτ1, hbk⟩ := hrd1' hp
    obtain ⟨ρ, hρ⟩ := hτ1
    have hqn : (s.cpu k).l "q" < NPRIO := by omega
    have hr1 : Reach prog (init n) (runTrace prog s0 τ1) := hr0.runTrace τ1
    have hsρ : runTrace prog (runTrace prog s0 τ1) ρ = s := by
      rw [← runTrace_append, hρ]; exact hs
    have hmono := words_run ρ (runTrace prog s0 τ1)
    rw [hsρ] at hmono
    have hle := back_le_lent hI ht hqn
    have h1 := hmono.1 (t * NPRIO + (s.cpu k).l "q")
    have h2 := hmono.2 (t * NPRIO + (s.cpu k).l "q")
    have hle1 := back_le_lent (inv_reach hr1) ht hqn
    step_simp hp prog_eq
    simp only [upd_same]
    constructor
    case qB => intro _; simpa [upd_apply] using hq
    case passed => intro _; simpa [upd_apply] using hp'
    case rd2 =>
      intro _
      have eln : (upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "q"))) "ln" =
          s.g "lent" (t * NPRIO + (s.cpu k).l "q") := by simp [upd_apply, htE, NPRIO]
      have ebk : (upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "q"))) "bk" =
          (runTrace prog s0 τ1).g "back" (t * NPRIO + (s.cpu k).l "q") := by
        simp [upd_apply, hbk]
      have eq' : (upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "q"))) "q" =
          (s.cpu k).l "q" := by simp [upd_apply]
      dsimp only
      rw [eln, ebk, eq']
      refine ⟨fun hne => ?_, fun he => ?_⟩
      · obtain ⟨τ', hτ', hL⟩ := lent_between ht hqn ρ (runTrace prog s0 τ1) hr1
          (by rw [hsρ]; omega)
        refine ⟨τ1 ++ τ', ?_, by rw [runTrace_append]; exact hL⟩
        rw [← hρ, List.append_assoc]
        exact (List.prefix_append_right_inj τ1).2
          (List.IsPrefix.trans hτ' (List.prefix_append _ _))
      · refine ⟨τ1, List.IsPrefix.trans ⟨ρ, hρ⟩ hpre, ?_⟩
        unfold Lent; omega
    all_goals j_auto
  · step_simp hp prog_eq   -- 46: the test of the pair
    have hq := hqB (by omega)
    have hp' := hpas (by omega)
    have h2 := hrd2 hp
    split <;> rename_i hc <;> (try simp at hc) <;> simp only [upd_same]
    · constructor
      case qB => intro _; exact hq
      case passed => intro _; exact hp'
      case hit => intro _; exact h2.1 hc
      all_goals j_auto
    · constructor
      case qB => intro _; exact hq
      case passed => intro _; exact hp'
      case free => intro _; exact h2.2 hc
      all_goals j_auto
  · step_simp hp prog_eq   -- 47: r := q
    have hq := hqB (by omega)
    have hp' := hpas (by omega)
    have h1 := hhit hp
    simp only [upd_same]
    constructor
    case res =>
      intro _
      refine ⟨by simp [upd_apply]; omega, fun _ => by simpa [upd_apply] using h1, ?_⟩
      intro q' hq'; exact hp' q' (by simpa [upd_apply] using hq')
    all_goals j_auto
  · step_simp hp prog_eq   -- 48: return
    have h1 := hres (Or.inl hp)
    simp only [upd_same]
    constructor
    case res => intro _; exact h1
    all_goals j_auto
  · exact absurd hp (hI.cpu k).dead.2.2.1   -- 49
  · step_simp hp prog_eq   -- 50: q := q + 1
    have hq := hqB (by omega)
    have hp' := hpas (by omega)
    have h1 := hfree hp
    simp only [upd_same]
    constructor
    case qLe => intro _; simp [upd_apply]; omega
    case passed =>
      intro _ q' hq'
      have hq'' : q' < (s.cpu k).l "q" + 1 := by simpa [upd_apply] using hq'
      by_cases e : q' = (s.cpu k).l "q"
      · rw [e]; exact h1
      · exact hp' q' (by omega)
    all_goals j_auto
  · step_simp hp prog_eq   -- 51: back to the test
    have hq := hqLe (Or.inr hp)
    have hp' := hpas (by omega)
    simp only [upd_same]
    constructor
    case qLe => intro _; exact hq
    case passed => intro _; exact hp'
    all_goals j_auto
  · step_simp hp prog_eq   -- 52: r := b
    have hq := hq52 hp
    have hp' := hpas (by omega)
    simp only [upd_same]
    constructor
    case res =>
      intro _
      refine ⟨by simp [upd_apply, hbE], fun hx => by simp [upd_apply, hbE] at hx, ?_⟩
      intro q' hq'
      exact hp' q' (by rw [hq]; simpa [upd_apply, hbE] using hq')
    all_goals j_auto
  · omega

/-- The scan, from its first instruction, for as long as its CPU has
not returned from it. -/
theorem scan_J {s0 : Sys n} {t b : Nat} (hr0 : Reach prog (init n) s0) (k : Fin n) (ht : t ≠ 0)
    (hb : b ≤ NPRIO) : ∀ (ρ σ : Trace n), J s0 t b σ ((runTrace prog s0 σ).cpu k) →
      (∀ τ, τ <+: ρ → τ ≠ ρ → ((runTrace prog s0 (σ ++ τ)).cpu k).pc ≤ 52) →
      J s0 t b (σ ++ ρ) ((runTrace prog s0 (σ ++ ρ)).cpu k) := by
  intro ρ
  induction ρ with
  | nil => intro σ h _; simpa using h
  | cons x ρ ih =>
    intro σ h hin
    have hlt : ((runTrace prog s0 σ).cpu k).pc ≤ 52 := by
      have := hin [] List.nil_prefix (by simp)
      simpa using this
    have h1 : J s0 t b (σ ++ [x]) ((runTrace prog s0 (σ ++ [x])).cpu k) := by
      by_cases e : x.1 = k
      · obtain ⟨x1, x2⟩ := x
        simp only at e; subst e
        exact h.own hr0 x1 x2 ht hb hlt
      · have ec : (runTrace prog s0 (σ ++ [x])).cpu k = (runTrace prog s0 σ).cpu k := by
          rw [runTrace_append]
          simp only [runTrace_cons, runTrace_nil]
          exact step_cpu_other prog _ x.1 k x.2 (fun e' => e e'.symm)
        rw [ec]; exact h.mono [x]
    have := ih (σ ++ [x]) h1 (fun τ hτ hne => by
      have := hin (x :: τ) (List.cons_prefix_cons.2 ⟨rfl, hτ⟩) (by simpa using hne)
      simpa [List.append_assoc] using this)
    simpa [List.append_assoc] using this

/-! ## The theorems -/

/-- **What a scan returns.** A scan of thread `t` with base `b`
begins in a reached state `s0` (its CPU `k` at the scan's first
instruction) and returns at the end of the run `σ`, `k` not having
returned before. Its result `r` is at most `b`; if it is a level
(`r < b`), `t` was lent `r` at some instant of the run (`upper`); and
every level above it (`q < r`) was not lent to `t` at some instant of
the run (`lower`). -/
theorem scan_bounds {s0 : Sys n} (hr0 : Reach prog (init n) s0) (k : Fin n)
    (hp0 : (s0.cpu k).pc = 42) (σ : Trace n)
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((runTrace prog s0 τ).cpu k).pc ≤ 52)
    (hend : ((runTrace prog s0 σ).cpu k).pc = 53) :
    ((runTrace prog s0 σ).cpu k).l "r" ≤ (s0.cpu k).l "b" ∧
    (((runTrace prog s0 σ).cpu k).l "r" < (s0.cpu k).l "b" →
      LentAt s0 σ ((s0.cpu k).l "t") (((runTrace prog s0 σ).cpu k).l "r")) ∧
    ∀ q, q < ((runTrace prog s0 σ).cpu k).l "r" → FreeAt s0 σ ((s0.cpu k).l "t") q := by
  have hc := (inv_reach hr0).cpu k
  have ht := hc.sT (by omega)
  have hb := hc.sB (by omega)
  have h0 : J s0 ((s0.cpu k).l "t") ((s0.cpu k).l "b") [] ((runTrace prog s0 []).cpu k) := by
    constructor <;> simp [hp0]
  have hJ := scan_J hr0 k ht hb σ [] h0 (by simpa using hin)
  simp only [List.nil_append] at hJ
  exact hJ.res (Or.inr hend)

/-- **A level lent throughout the scan is at or below its result**:
the result is never worse than what held from the scan's first
instruction to its last. -/
theorem scan_covers {s0 : Sys n} (hr0 : Reach prog (init n) s0) (k : Fin n)
    (hp0 : (s0.cpu k).pc = 42) (σ : Trace n)
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((runTrace prog s0 τ).cpu k).pc ≤ 52)
    (hend : ((runTrace prog s0 σ).cpu k).pc = 53) (q : Nat)
    (hq : ∀ τ, τ <+: σ → Lent (runTrace prog s0 τ).g ((s0.cpu k).l "t") q) :
    ((runTrace prog s0 σ).cpu k).l "r" ≤ q := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨τ, hτ, hn⟩ := (scan_bounds hr0 k hp0 σ hin hend).2.2 q hlt
  exact hn (hq τ hτ)

/-- The same under x86-TSO: a TSO run from a reached state is the SC
run of its instructions, nothing being buffered, so the scan's bounds
are of the instants of that run. -/
theorem scan_bounds_tso {T0 : SysT n} (hr0 : ReachT prog (initT n) T0) (k : Fin n)
    (hp0 : (T0.cpu k).pc = 42) (ρ : TraceT n)
    (hin : ∀ τ, τ <+: instrs ρ → τ ≠ instrs ρ → ((runTrace prog T0.toSC τ).cpu k).pc ≤ 52)
    (hend : ((runT prog T0 ρ).cpu k).pc = 53) :
    ((runT prog T0 ρ).cpu k).l "r" ≤ (T0.cpu k).l "b" ∧
    (((runT prog T0 ρ).cpu k).l "r" < (T0.cpu k).l "b" →
      LentAt T0.toSC (instrs ρ) ((T0.cpu k).l "t") (((runT prog T0 ρ).cpu k).l "r")) ∧
    ∀ q, q < ((runT prog T0 ρ).cpu k).l "r" → FreeAt T0.toSC (instrs ρ) ((T0.cpu k).l "t") q := by
  obtain ⟨hsc, hbuf⟩ := ReachT_storeFree prog_storeFree hr0
  have e := (runT_sc prog_storeFree T0 ρ hbuf).1
  have ec : (runT prog T0 ρ).cpu k = (runTrace prog T0.toSC (instrs ρ)).cpu k :=
    congrArg (fun s => s.cpu k) e
  rw [ec] at hend ⊢
  exact scan_bounds hsc k hp0 (instrs ρ) hin hend

/-- info: 'Concurrency.Lend.lent_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_between
/-- info: 'Concurrency.Lend.scan_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_bounds
/-- info: 'Concurrency.Lend.scan_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_covers
/-- info: 'Concurrency.Lend.scan_bounds_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_bounds_tso

end Concurrency.Lend
