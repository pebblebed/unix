-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_count
import model.Progress
import model.Sim
import model.TSORun
import model.Wait

/-!
# concurrency/lend_walk2_scan.lean

What the scan inlined in the block path returns, in the walk's
program under the release that wakes one
(CONFIRMED by the owner, 2026-11-12, PLAN.md,
"Lending"): concurrency/lend_scan.lean carried from lend.lean's pcs
42 to 53 to lend_walk2.lean's 45 to 56. Proof-only.

The body is lend.lean's `Concurrency.Lend.scan`, `r = lend_epri(t,
b)`, with the locals t, b, q, bk, ln, r; here `t` is the blocker's
own thread (`self`, assigned at pc 35) and `b` its base (pc 44). For
each level `q` below `b` in turn it reads `back[t][q]` and then
`lent[t][q]`, and returns the first level at which the two differ,
or `b`. It holds no lock (the blocker holds its own lock's chain,
and turnstiles on other chains add to `t`'s words meanwhile), so,
as in lend_scan.lean, it is not a snapshot: lend.lean's `best` is the
function of one memory, and this is what a run of the scan is worth.

What is proved, of a scan from its first instruction (pc 45) to its
end (pc 56), with "lent" meaning `back[t][q] < lent[t][q]` in memory
at an instant of the run (`scan_bounds`):

* the result is the base, or a level that was lent to `t` at some
  instant of the scan (`upper`);
* every level above the result was, at some instant of the scan, not
  lent to `t` (`lower`); so a level lent to `t` from the scan's first
  instruction to its last is at or below the result (`scan_covers`).

and the same under x86-TSO (`scan_bounds_tso`; the program has no
plain store, so a TSO run is the SC run of its instructions). The
scan's thread is the scanning CPU's own (`scan_self`).

What lend_scan.lean took from lend.lean's invariant comes here from
this program's: that the counts only grow and one word moves at a
step (`words_step`), by a check of the program's text (every write to
`back` or `lent` is a fetch-add, `prog_countsAdd`) rather than a case
per pc; that `back` never passes `lent` (`back_le_lent`, from
lend_walk2_count.lean's `Cnt`); and the bounds on `b` and `q`
(`CntOK`). One fact is new: lend_walk2_cover.lean's `tSelf` says
`t = self` only up to pc 43, so `TS` carries it over 44 to 56,
again by a check of the text (`prog_tsOK`: control enters those pcs
only from 38, 43 or within, by instructions that assign neither).

Assumptions: lend_walk2.lean's. In the C the counts are 64-bit; `bk
!= ln` is exact while fewer than 2^64 lendings at one level are
outstanding.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Base
open Model

variable {n : Nat} {s : Sys n}

/-- Thread `t` is lent level `p` in memory `g`. -/
def Lent (g : Store) (t p : Nat) : Prop := g "back" (t * NPRIO + p) < g "lent" (t * NPRIO + p)

/-! ## Two checks of the program's text -/

/-- The instruction is a fetch-add. -/
def isAdd : Instr → Bool
  | .fetchAdd .. => true
  | _ => false

/-- An instruction `step` runs through `execInstr`, and one that
writes `back` or `lent` adds to it. -/
def countsAdd (ins : Instr) : Bool :=
  ins.plain &&
    match ins.wref? with
    | some r => (r.name != "back" && r.name != "lent") || isAdd ins
    | none => true

set_option maxRecDepth 16000 in
theorem prog_countsAdd : prog0.all countsAdd = true := by decide

/-- Control enters pcs 44 to 56 only from pcs 36 to 55, by an
instruction that assigns neither `t` nor `self`. -/
def tsOK (p : Nat) (ins : Instr) : Bool :=
  (ins.nextPcs p).all fun q =>
    decide ((44 ≤ q ∧ q ≤ 56) → 36 ≤ p ∧ p ≤ 55 ∧ ins.def? ≠ some "t" ∧ ins.def? ≠ some "self")

/-- `tsOK` at every instruction of a listing that begins at `p`. -/
def tsAll : List Instr → Nat → Bool
  | [], _ => true
  | ins :: l, p => tsOK p ins && tsAll l (p + 1)

theorem tsAll_get : ∀ (l : List Instr) (p i : Nat) {ins : Instr}, tsAll l p = true →
    l[i]? = some ins → tsOK (p + i) ins = true
  | [], _, _, _, _, h => by simp at h
  | a :: l, p, 0, _, h, hi => by
    simp only [tsAll, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; simpa using h.1
  | a :: l, p, i + 1, _, h, hi => by
    simp only [tsAll, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hi
    have := tsAll_get l (p + 1) i h.2 hi
    rw [show p + (i + 1) = p + 1 + i by omega]; exact this

set_option maxRecDepth 16000 in
theorem prog_tsOK : tsAll prog0 0 = true := by decide

theorem countsAdd_of {p : Nat} {ins : Instr} (h : prog0[p]? = some ins) : countsAdd ins = true :=
  List.all_eq_true.1 prog_countsAdd ins (List.mem_of_getElem? h)

theorem tsOK_of {p : Nat} {ins : Instr} (h : prog0[p]? = some ins) : tsOK p ins = true := by
  simpa using tsAll_get prog0 0 p prog_tsOK h

/-- A fetch-add lowers no word. -/
theorem set_add_ge (g : Store) (w : String) (j a : Nat) (w' : String) (i : Nat) :
    g w' i ≤ (g.set w j (g w j + a)) w' i := by
  simp only [Store.set_def]
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; omega
  · exact Nat.le_refl _

/-! ## The counts only grow, one word at a step -/

/-- A step lowers no count, and moves `back` or `lent`, not both. -/
theorem words_step (s : Sys n) (k : Fin n) (v : Nat) :
    (∀ i, s.g "back" i ≤ (step prog0 s k v).g "back" i) ∧
    (∀ i, s.g "lent" i ≤ (step prog0 s k v).g "lent" i) ∧
    ((∀ i, (step prog0 s k v).g "back" i = s.g "back" i) ∨
     (∀ i, (step prog0 s k v).g "lent" i = s.g "lent" i)) := by
  cases hins : prog0[(s.cpu k).pc]? with
  | none =>
    rw [step_none hins]
    exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Or.inl fun _ => rfl⟩
  | some ins =>
    have hc := countsAdd_of hins
    simp only [countsAdd, Bool.and_eq_true] at hc
    obtain ⟨hpl, hc⟩ := hc
    rw [step_plain hins hpl]
    simp only
    have frame : ∀ w, (∀ r, ins.wref? = some r → r.name ≠ w) →
        ∀ i, (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i := by
      intro w hr i
      exact Wait.exec_g_frame ins s.g (s.cpu k) v (fun r h ⟨e1, _⟩ => hr r h e1.symm)
    cases hw : ins.wref? with
    | none =>
      have hb := frame "back" (by simp [hw])
      have hl := frame "lent" (by simp [hw])
      exact ⟨fun i => Nat.le_of_eq (hb i).symm, fun i => Nat.le_of_eq (hl i).symm, Or.inl hb⟩
    | some r =>
      rw [hw] at hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      rcases hc with ⟨h1, h2⟩ | hadd
      · have hb := frame "back" (by intro r' e; rw [hw] at e; cases e; exact h1)
        have hl := frame "lent" (by intro r' e; rw [hw] at e; cases e; exact h2)
        exact ⟨fun i => Nat.le_of_eq (hb i).symm, fun i => Nat.le_of_eq (hl i).symm, Or.inl hb⟩
      · cases ins with
        | fetchAdd x r' e =>
          simp only [Instr.wref?, Option.some.injEq] at hw
          subst hw
          simp only [execInstr]
          refine ⟨fun i => set_add_ge _ _ _ _ _ _, fun i => set_add_ge _ _ _ _ _ _, ?_⟩
          by_cases hb : r'.name = "back"
          · right; intro i; simp [Store.set_def, hb]
          · left; intro i; simp [Store.set_def, Ne.symm hb]
        | _ => simp [isAdd] at hadd

theorem words_run (σ : Trace n) : ∀ s : Sys n,
    (∀ i, s.g "back" i ≤ (runTrace prog0 s σ).g "back" i) ∧
    (∀ i, s.g "lent" i ≤ (runTrace prog0 s σ).g "lent" i) := by
  induction σ with
  | nil => intro s; exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | cons x σ ih =>
    intro s
    obtain ⟨a, b, -⟩ := words_step s x.1 x.2
    obtain ⟨c, d⟩ := ih (step prog0 s x.1 x.2)
    exact ⟨fun i => Nat.le_trans (a i) (c i), fun i => Nat.le_trans (b i) (d i)⟩

/-- What is given back was lent. -/
theorem back_le_lent (h : Cnt s) {t p : Nat} (ht : t ≠ 0) (hp : p < NPRIO) :
    s.g "back" (t * NPRIO + p) ≤ s.g "lent" (t * NPRIO + p) := by
  have := h.cnt t p ht hp; simp only [NPRIO, Concurrency.Lend.NPRIO] at this ⊢; omega

/-- **Between a `back` and a later, larger `lent` the level stands
lent.** If `lent[t][p]` at the end of a run is above `back[t][p]` at
its start, then at some instant of the run `t` is lent `p`. -/
theorem lent_between (hn : n ≤ NTHREADS) {t p : Nat} (ht : t ≠ 0) (hp : p < NPRIO)
    (σ : Trace n) : ∀ s : Sys n, Reach prog0 (init n) s →
      s.g "back" (t * NPRIO + p) < (runTrace prog0 s σ).g "lent" (t * NPRIO + p) →
      ∃ τ, τ <+: σ ∧ Lent (runTrace prog0 s τ).g t p := by
  induction σ with
  | nil => intro s _ h; exact ⟨[], List.prefix_refl _, h⟩
  | cons x σ ih =>
    intro s hr h
    by_cases hl : Lent s.g t p
    · exact ⟨[], List.nil_prefix, hl⟩
    · have h1 := back_le_lent (cnt_reach hn hr) ht hp
      have h2 := back_le_lent (cnt_reach hn (hr.next x.1 x.2)) ht hp
      obtain ⟨a, b, hone⟩ := words_step s x.1 x.2
      have hb : (step prog0 s x.1 x.2).g "back" (t * NPRIO + p) = s.g "back" (t * NPRIO + p) := by
        rcases hone with e | e
        · exact e _
        · have := e (t * NPRIO + p); have := a (t * NPRIO + p)
          unfold Lent at hl; omega
      obtain ⟨τ, hτ, hL⟩ := ih (step prog0 s x.1 x.2) (hr.next x.1 x.2) (by rw [hb]; exact h)
      exact ⟨x :: τ, List.cons_prefix_cons.2 ⟨rfl, hτ⟩, hL⟩

/-! ## The scan's thread is the blocker's own -/

/-- Over the scan and the load of the base before it, `t` is `self`. -/
def TS (s : Sys n) : Prop :=
  ∀ c, 44 ≤ (s.cpu c).pc → (s.cpu c).pc ≤ 56 → (s.cpu c).l "t" = (s.cpu c).l "self"

theorem ts_step (hC : Cov s) (h : TS s) (k : Fin n) (v : Nat) : TS (step prog0 s k v) := by
  intro c
  by_cases e : c = k
  · subst e
    cases hins : prog0[(s.cpu c).pc]? with
    | none => rw [step_none hins]; exact h c
    | some ins =>
      have hc := countsAdd_of hins
      have hpl : ins.plain = true := by simp only [countsAdd, Bool.and_eq_true] at hc; exact hc.1
      have ht := tsOK_of hins
      rw [step_plain hins hpl]
      simp only [upd_same]
      intro h1 h2
      have hmem := Wait.exec_pc_mem s.g (s.cpu c) v ins
      obtain ⟨h36, h55, hdt, hds⟩ := of_decide_eq_true (List.all_eq_true.1 ht _ hmem) ⟨h1, h2⟩
      rw [Wait.exec_keeps _ _ _ hdt, Wait.exec_keeps _ _ _ hds]
      by_cases h44 : 44 ≤ (s.cpu c).pc
      · exact h c h44 (by omega)
      · exact (hC.cpu c).tSelf (Or.inl ⟨h36, by omega⟩)
  · rw [step_cpu_other prog0 s k c v e]; exact h c

theorem ts_reach (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : TS s :=
  (Reach.inv (P := fun s => (Inv s ∧ Cov s) ∧ TS s)
    ⟨⟨inv_init hn, cov_init⟩, fun c h1 _ => by simp [init] at h1⟩
    (fun _ i v hP => ⟨⟨inv_step hP.1.1 hP.1.2.lo i v, cov_step hP.1.1 hP.1.2 i v⟩,
      ts_step hP.1.2 hP.2 i v⟩) h).2

/-! ## A scan, from its first instruction -/

/-- At some instant of the run `σ` from `s0`, `t` is lent `p`. -/
def LentAt (s0 : Sys n) (σ : Trace n) (t p : Nat) : Prop :=
  ∃ τ, τ <+: σ ∧ Lent (runTrace prog0 s0 τ).g t p
/-- At some instant of the run, `t` is not lent `p`. -/
def FreeAt (s0 : Sys n) (σ : Trace n) (t p : Nat) : Prop :=
  ∃ τ, τ <+: σ ∧ ¬ Lent (runTrace prog0 s0 τ).g t p

theorem LentAt.mono {s0 : Sys n} {σ : Trace n} {t p : Nat} (h : LentAt s0 σ t p) (ρ : Trace n) :
    LentAt s0 (σ ++ ρ) t p := by
  obtain ⟨τ, a, b⟩ := h; exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), b⟩
theorem FreeAt.mono {s0 : Sys n} {σ : Trace n} {t p : Nat} (h : FreeAt s0 σ t p) (ρ : Trace n) :
    FreeAt s0 (σ ++ ρ) t p := by
  obtain ⟨τ, a, b⟩ := h; exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), b⟩

/-- What a scan of thread `t` with base `b`, begun in `s0`, knows
after the run `σ`, by the pc of its CPU `c` (lend_scan.lean's `J`,
three pcs on; the name `J` is lend_walk2_count.lean's). -/
structure SJ (s0 : Sys n) (t b : Nat) (σ : Trace n) (c : Cpu) : Prop where
  pcs : 45 ≤ c.pc ∧ c.pc ≤ 56
  tE : c.l "t" = t
  bE : c.l "b" = b
  qB : (47 ≤ c.pc ∧ c.pc ≤ 53) → c.l "q" < b
  qLe : (c.pc = 46 ∨ c.pc = 54) → c.l "q" ≤ b
  q55 : c.pc = 55 → c.l "q" = b
  passed : (46 ≤ c.pc ∧ c.pc ≤ 55) → ∀ q', q' < c.l "q" → FreeAt s0 σ t q'
  rd1 : c.pc = 48 → ∃ τ, τ <+: σ ∧ c.l "bk" = (runTrace prog0 s0 τ).g "back" (t * NPRIO + c.l "q")
  rd2 : c.pc = 49 → (c.l "bk" ≠ c.l "ln" → LentAt s0 σ t (c.l "q")) ∧
                    (c.l "bk" = c.l "ln" → FreeAt s0 σ t (c.l "q"))
  hit : c.pc = 50 → LentAt s0 σ t (c.l "q")
  free : c.pc = 53 → FreeAt s0 σ t (c.l "q")
  res : (c.pc = 51 ∨ c.pc = 56) → c.l "r" ≤ b ∧ (c.l "r" < b → LentAt s0 σ t (c.l "r")) ∧
          ∀ q', q' < c.l "r" → FreeAt s0 σ t q'

theorem SJ.mono {s0 : Sys n} {t b : Nat} {σ : Trace n} {c : Cpu} (h : SJ s0 t b σ c) (ρ : Trace n) :
    SJ s0 t b (σ ++ ρ) c where
  pcs := h.pcs
  tE := h.tE
  bE := h.bE
  qB := h.qB
  qLe := h.qLe
  q55 := h.q55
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
/-- A clause of `SJ` at the new pc that the old clauses and arithmetic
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
theorem SJ.own (hn : n ≤ NTHREADS) {s0 : Sys n} {t b : Nat} {σ : Trace n}
    (hr0 : Reach prog0 (init n) s0) (k : Fin n) (v : Nat) (ht : t ≠ 0)
    (h : SJ s0 t b σ ((runTrace prog0 s0 σ).cpu k))
    (hlt : ((runTrace prog0 s0 σ).cpu k).pc ≤ 55) :
    SJ s0 t b (σ ++ [(k, v)]) ((runTrace prog0 s0 (σ ++ [(k, v)])).cpu k) := by
  have hrs : Reach prog0 (init n) (runTrace prog0 s0 σ) := hr0.runTrace σ
  have hI := inv_reach hn hrs
  have hC := cnt_reach hn hrs
  have hpre : σ <+: σ ++ [(k, v)] := List.prefix_append _ _
  obtain ⟨hpcs, htE, hbE, hqB, hqLe, hq55, hpas, hrd1, hrd2, hhit, hfree, hres⟩ := h.mono [(k, v)]
  have hrd1' := h.rd1
  rw [runTrace_append]
  simp only [runTrace_cons, runTrace_nil]
  generalize hs : runTrace prog0 s0 σ = s at *
  pc_cases (s.cpu k).pc : 45 .. 56 with hp
  · omega
  · step_simp hp prog0_eq   -- 45: q := 0
    simp only [upd_same]
    constructor <;> j_auto
  · step_simp hp prog0_eq   -- 46: the loop's test
    have hq := hqLe (Or.inl hp)
    have hp' := hpas (by omega)
    split <;> rename_i hc <;> (try simp at hc) <;> simp only [upd_same]
    · constructor
      case passed => intro _; exact hp'
      all_goals j_auto
    · constructor
      case passed => intro _; exact hp'
      case q55 =>
        intro _
        have hc' : ¬ (s.cpu k).l "q" < (s.cpu k).l "b" := of_decide_eq_false hc
        show (s.cpu k).l "q" = b; omega
      all_goals j_auto
  · step_simp hp prog0_eq   -- 47: the read of `back`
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
      simp [upd_apply, htE, NPRIO, Concurrency.Lend.NPRIO]
    all_goals j_auto
  · -- 48: the read of `lent`, which decides the level
    have hq := hqB (by omega)
    have hp' := hpas (by omega)
    obtain ⟨τ1, hτ1, hbk⟩ := hrd1' hp
    obtain ⟨ρ, hρ⟩ := hτ1
    have hqn : (s.cpu k).l "q" < NPRIO := by
      have := (hC.cpu k).bB ⟨by omega, by omega⟩
      simp only [NPRIO, Concurrency.Lend.NPRIO]; omega
    have hr1 : Reach prog0 (init n) (runTrace prog0 s0 τ1) := hr0.runTrace τ1
    have hsρ : runTrace prog0 (runTrace prog0 s0 τ1) ρ = s := by
      rw [← runTrace_append, hρ]; exact hs
    have hmono := words_run ρ (runTrace prog0 s0 τ1)
    rw [hsρ] at hmono
    have hle := back_le_lent hC ht hqn
    have h1 := hmono.1 (t * NPRIO + (s.cpu k).l "q")
    have h2 := hmono.2 (t * NPRIO + (s.cpu k).l "q")
    have hle1 := back_le_lent (cnt_reach hn hr1) ht hqn
    step_simp hp prog0_eq
    simp only [upd_same]
    constructor
    case qB => intro _; simpa [upd_apply] using hq
    case passed => intro _; simpa [upd_apply] using hp'
    case rd2 =>
      intro _
      have eln : (upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "q"))) "ln" =
          s.g "lent" (t * NPRIO + (s.cpu k).l "q") := by
        simp [upd_apply, htE, NPRIO, Concurrency.Lend.NPRIO]
      have ebk : (upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "q"))) "bk" =
          (runTrace prog0 s0 τ1).g "back" (t * NPRIO + (s.cpu k).l "q") := by
        simp [upd_apply, hbk]
      have eq' : (upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "q"))) "q" =
          (s.cpu k).l "q" := by simp [upd_apply]
      dsimp only
      rw [eln, ebk, eq']
      refine ⟨fun hne => ?_, fun he => ?_⟩
      · obtain ⟨τ', hτ', hL⟩ := lent_between hn ht hqn ρ (runTrace prog0 s0 τ1) hr1
          (by rw [hsρ]; omega)
        refine ⟨τ1 ++ τ', ?_, by rw [runTrace_append]; exact hL⟩
        rw [← hρ, List.append_assoc]
        exact (List.prefix_append_right_inj τ1).2
          (List.IsPrefix.trans hτ' (List.prefix_append _ _))
      · refine ⟨τ1, List.IsPrefix.trans ⟨ρ, hρ⟩ hpre, ?_⟩
        unfold Lent; omega
    all_goals j_auto
  · step_simp hp prog0_eq   -- 49: the test of the pair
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
  · step_simp hp prog0_eq   -- 50: r := q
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
  · step_simp hp prog0_eq   -- 51: the return, a jump to the scan's end
    have h1 := hres (Or.inl hp)
    simp only [upd_same]
    constructor
    case res => intro _; exact h1
    all_goals j_auto
  · exact absurd hp (hI.cpu k).dead.2.2.2.1   -- 52
  · step_simp hp prog0_eq   -- 53: q := q + 1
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
  · step_simp hp prog0_eq   -- 54: back to the test
    have hq := hqLe (Or.inr hp)
    have hp' := hpas (by omega)
    simp only [upd_same]
    constructor
    case qLe => intro _; exact hq
    case passed => intro _; exact hp'
    all_goals j_auto
  · step_simp hp prog0_eq   -- 55: r := b
    have hq := hq55 hp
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
not reached its end. -/
theorem scan_J (hn : n ≤ NTHREADS) {s0 : Sys n} {t b : Nat} (hr0 : Reach prog0 (init n) s0)
    (k : Fin n) (ht : t ≠ 0) : ∀ (ρ σ : Trace n), SJ s0 t b σ ((runTrace prog0 s0 σ).cpu k) →
      (∀ τ, τ <+: ρ → τ ≠ ρ → ((runTrace prog0 s0 (σ ++ τ)).cpu k).pc ≤ 55) →
      SJ s0 t b (σ ++ ρ) ((runTrace prog0 s0 (σ ++ ρ)).cpu k) := by
  intro ρ
  induction ρ with
  | nil => intro σ h _; simpa using h
  | cons x ρ ih =>
    intro σ h hin
    have hlt : ((runTrace prog0 s0 σ).cpu k).pc ≤ 55 := by
      have := hin [] List.nil_prefix (by simp)
      simpa using this
    have h1 : SJ s0 t b (σ ++ [x]) ((runTrace prog0 s0 (σ ++ [x])).cpu k) := by
      by_cases e : x.1 = k
      · obtain ⟨x1, x2⟩ := x
        simp only at e; subst e
        exact h.own hn hr0 x1 x2 ht hlt
      · have ec : (runTrace prog0 s0 (σ ++ [x])).cpu k = (runTrace prog0 s0 σ).cpu k := by
          rw [runTrace_append]
          simp only [runTrace_cons, runTrace_nil]
          exact step_cpu_other prog0 _ x.1 k x.2 (fun e' => e e'.symm)
        rw [ec]; exact h.mono [x]
    have := ih (σ ++ [x]) h1 (fun τ hτ hne => by
      have := hin (x :: τ) (List.cons_prefix_cons.2 ⟨rfl, hτ⟩) (by simpa using hne)
      simpa [List.append_assoc] using this)
    simpa [List.append_assoc] using this

/-! ## The theorems -/

/-- The scan's thread is its CPU's own: at its first instruction `t`
is `self`, CPU `k`'s thread `k + 1`. -/
theorem scan_self (hn : n ≤ NTHREADS) {s0 : Sys n} (hr0 : Reach prog0 (init n) s0) (k : Fin n)
    (hp0 : (s0.cpu k).pc = 45) : (s0.cpu k).l "t" = k.val + 1 := by
  have hI := inv_reach hn hr0
  rw [ts_reach hn hr0 k (by omega) (by omega), (hI.cpu k).self (by omega), hI.ids k]

/-- **What the block path's scan returns.** A scan by CPU `k` begins
in a reached state `s0` (at pc 45, its thread `t`, base `b`) and ends
at the end of the run `σ`, `k` not having reached pc 56 before. Its
result `r` is at most `b`; if it is a level (`r < b`), `t` was lent
`r` at some instant of the run (`upper`); and every level above it
(`q < r`) was not lent to `t` at some instant of the run (`lower`). -/
theorem scan_bounds (hn : n ≤ NTHREADS) {s0 : Sys n} (hr0 : Reach prog0 (init n) s0) (k : Fin n)
    (hp0 : (s0.cpu k).pc = 45) (σ : Trace n)
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((runTrace prog0 s0 τ).cpu k).pc ≤ 55)
    (hend : ((runTrace prog0 s0 σ).cpu k).pc = 56) :
    ((runTrace prog0 s0 σ).cpu k).l "r" ≤ (s0.cpu k).l "b" ∧
    (((runTrace prog0 s0 σ).cpu k).l "r" < (s0.cpu k).l "b" →
      LentAt s0 σ ((s0.cpu k).l "t") (((runTrace prog0 s0 σ).cpu k).l "r")) ∧
    ∀ q, q < ((runTrace prog0 s0 σ).cpu k).l "r" → FreeAt s0 σ ((s0.cpu k).l "t") q := by
  have ht : (s0.cpu k).l "t" ≠ 0 := by rw [scan_self hn hr0 k hp0]; omega
  have h0 : SJ s0 ((s0.cpu k).l "t") ((s0.cpu k).l "b") [] ((runTrace prog0 s0 []).cpu k) := by
    constructor <;> simp [hp0]
  have hJ := scan_J hn hr0 k ht σ [] h0 (by simpa using hin)
  simp only [List.nil_append] at hJ
  exact hJ.res (Or.inr hend)

/-- **A level lent throughout the scan is at or below its result**:
the result is never worse than what held from the scan's first
instruction to its last. -/
theorem scan_covers (hn : n ≤ NTHREADS) {s0 : Sys n} (hr0 : Reach prog0 (init n) s0) (k : Fin n)
    (hp0 : (s0.cpu k).pc = 45) (σ : Trace n)
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((runTrace prog0 s0 τ).cpu k).pc ≤ 55)
    (hend : ((runTrace prog0 s0 σ).cpu k).pc = 56) (q : Nat)
    (hq : ∀ τ, τ <+: σ → Lent (runTrace prog0 s0 τ).g ((s0.cpu k).l "t") q) :
    ((runTrace prog0 s0 σ).cpu k).l "r" ≤ q := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨τ, hτ, hn'⟩ := (scan_bounds hn hr0 k hp0 σ hin hend).2.2 q hlt
  exact hn' (hq τ hτ)

/-- The same under x86-TSO: a TSO run from a reached state is the SC
run of its instructions, nothing being buffered, so the scan's bounds
are of the instants of that run. -/
theorem scan_bounds_tso (hn : n ≤ NTHREADS) {T0 : SysT n} (hr0 : ReachT prog0 (initT n) T0)
    (k : Fin n) (hp0 : (T0.cpu k).pc = 45) (ρ : TraceT n)
    (hin : ∀ τ, τ <+: instrs ρ → τ ≠ instrs ρ → ((runTrace prog0 T0.toSC τ).cpu k).pc ≤ 55)
    (hend : ((runT prog0 T0 ρ).cpu k).pc = 56) :
    ((runT prog0 T0 ρ).cpu k).l "r" ≤ (T0.cpu k).l "b" ∧
    (((runT prog0 T0 ρ).cpu k).l "r" < (T0.cpu k).l "b" →
      LentAt T0.toSC (instrs ρ) ((T0.cpu k).l "t") (((runT prog0 T0 ρ).cpu k).l "r")) ∧
    ∀ q, q < ((runT prog0 T0 ρ).cpu k).l "r" → FreeAt T0.toSC (instrs ρ) ((T0.cpu k).l "t") q := by
  obtain ⟨hsc, hbuf⟩ := ReachT_storeFree prog0_storeFree hr0
  have e := (runT_sc prog0_storeFree T0 ρ hbuf).1
  have ec : (runT prog0 T0 ρ).cpu k = (runTrace prog0 T0.toSC (instrs ρ)).cpu k :=
    congrArg (fun s => s.cpu k) e
  rw [ec] at hend ⊢
  exact scan_bounds hn hsc k hp0 (instrs ρ) hin hend

/-- info: 'Concurrency.LendWalk2.Base.lent_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_between
/-- info: 'Concurrency.LendWalk2.Base.scan_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_self
/-- info: 'Concurrency.LendWalk2.Base.scan_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_bounds
/-- info: 'Concurrency.LendWalk2.Base.scan_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_covers
/-- info: 'Concurrency.LendWalk2.Base.scan_bounds_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_bounds_tso

/-- `TS` across the walk's end at the count's comparison
(lend_walk2.lean's `leave`). -/
theorem ts_leave (h : TS s) (k : Fin n) (hp : (s.cpu k).pc = 151) : TS (leave s k) := by
  intro c
  have hc : (leave s k).cpu c = upd s.cpu k { s.cpu k with pc := 152 } c := rfl
  rw [hc]
  by_cases e : c = k
  · subst e; rw [upd_same]; intro h1 h2
    have h3 : (152 : Nat) ≤ 56 := h2
    omega
  · rw [upd_ne _ _ _ _ e]; exact h c

end Concurrency.LendWalk2.Base
