-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_epoch

/-!
# concurrency/lend_walk2_scan_ep.lean

lend_walk2_scan.lean's run theorems, `scan_bounds` and
`scan_covers` (with `scan_self` and `scan_bounds_tso`), of the walk
with the enrolment count, `prog` (PLAN.md, B1's w14). The originals
are of runs of `prog0`, the walk without it. Proof-only.

The statements are the originals' with `prog` for `prog0`: a scan by
CPU `k` begun at pc 45 in a state `prog` reaches and ended at pc 56
returns at most its base; a level it returns was lent to its thread
at some instant of the run; every level above it was free at some
instant; so a level lent throughout is at or below it.

Not through lend_walk2_view.lean's `seen`. A run of `prog` is, seen,
a run of `prog0` with stutters, except where another CPU takes
`leave` (a walker at 151 put at 152 with `m` equal to `l2`), which
is no step of `prog0`; a scan may run beside such a walker, so a
run of the scan's stretch in `prog` is not, seen, a run of `prog0`,
and `scan_bounds` of `prog0` does not apply to it. The scan's own
argument goes through over `prog` directly, and is the shorter
proof. What it uses of the program:

* the scan's instructions, pcs 45 to 56, are the same in both
  listings (`scan_text`, by the text; the appended pcs are 259 to
  267 and the jumps made at 34, 103, 132 and 151, all outside);
* every write to `back` or `lent` is a fetch-and-add
  (`prog_countsAdd`; the count's own fetch-and-add writes `ep`), so
  the counts only grow, one word at a step (`words_step`);

and of the states `prog` reaches, what lend_walk2_epoch.lean's
`four_reach` gives of them seen, read back: `back` never passes
`lent` (from `Cnt`), the base is a level (`CntOK.bB`), 52 is dead,
`t` is `self` over 44 to 56 (`TS`), and `self` is the CPU's thread.
`seen` keeps `back`, `lent` and every local the scan reads, and
reads pcs below 259 as they are.

Under x86-TSO the same: `prog` has no plain store
(`prog_storeFree`), so a TSO run is the SC run of its instructions.

Assumptions: lend_walk2.lean's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Scan
open Model

variable {n : Nat} {s : Sys n}

/-! ## Two checks of the program's text -/

set_option maxRecDepth 100000 in
/-- The scan's instructions, pcs 45 to 56, are `prog0`'s. -/
theorem scan_text : (prog.drop 45).take 12 = (prog0.drop 45).take 12 := by
  rw [prog_eq, prog0_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem prog_countsAdd : prog.all Base.countsAdd = true := by
  rw [prog_eq]; decide +kernel

theorem countsAdd_of {p : Nat} {ins : Instr} (h : prog[p]? = some ins) :
    Base.countsAdd ins = true :=
  List.all_eq_true.1 prog_countsAdd ins (List.mem_of_getElem? h)

/-! ## The counts only grow, one word at a step -/

/-- A step lowers no count, and moves `back` or `lent`, not both. -/
theorem words_step (s : Sys n) (k : Fin n) (v : Nat) :
    (∀ i, s.g "back" i ≤ (step prog s k v).g "back" i) ∧
    (∀ i, s.g "lent" i ≤ (step prog s k v).g "lent" i) ∧
    ((∀ i, (step prog s k v).g "back" i = s.g "back" i) ∨
     (∀ i, (step prog s k v).g "lent" i = s.g "lent" i)) := by
  cases hins : prog[(s.cpu k).pc]? with
  | none =>
    rw [step_none hins]
    exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Or.inl fun _ => rfl⟩
  | some ins =>
    have hc := countsAdd_of hins
    simp only [Base.countsAdd, Bool.and_eq_true] at hc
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
          refine ⟨fun i => Base.set_add_ge _ _ _ _ _ _, fun i => Base.set_add_ge _ _ _ _ _ _, ?_⟩
          by_cases hb : r'.name = "back"
          · right; intro i; simp [Store.set_def, hb]
          · left; intro i; simp [Store.set_def, Ne.symm hb]
        | _ => simp [Base.isAdd] at hadd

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

/-! ## What the reached states give, read back from `seen` -/

/-- What is given back was lent. -/
theorem back_le_lent (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) {t p : Nat} (ht : t ≠ 0)
    (hp : p < NPRIO) : s.g "back" (t * NPRIO + p) ≤ s.g "lent" (t * NPRIO + p) := by
  have := Base.back_le_lent (four_reach hn h).cnt ht hp
  simpa only [seen_back, seen_lent] using this

/-- Over the scan the pc is not read through `seenPc`. -/
theorem seen_pc_scan (k : Fin n) (h : (s.cpu k).pc < 259) : ((seen s).cpu k).pc = (s.cpu k).pc := by
  rw [seen_cpu, seenC_pc, seenPc_lt h]

@[simp] theorem seenC_t (c : Cpu) : (seenC c).l "t" = c.l "t" :=
  seenC_l c (by decide) (by decide) (by decide)
@[simp] theorem seenC_b (c : Cpu) : (seenC c).l "b" = c.l "b" :=
  seenC_l c (by decide) (by decide) (by decide)

/-- Over the scan and the load of the base before it, `t` is `self`. -/
theorem ts_reach (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Base.TS s := by
  intro c h1 h2
  have := (four_reach hn h).ts c
  rw [seen_pc_scan c (by omega), seen_cpu, seenC_t, seenC_self] at this
  exact this h1 h2

/-- The scan's base is a level. -/
theorem bB (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (k : Fin n)
    (h1 : 45 ≤ (s.cpu k).pc) (h2 : (s.cpu k).pc ≤ 55) : (s.cpu k).l "b" < 4 := by
  have := ((four_reach hn h).cnt.cpu k).bB
  rw [seen_pc_scan k (by omega), seen_cpu, seenC_b] at this
  exact this ⟨h1, h2⟩

/-- No CPU is at 52, the scan's dead jump. -/
theorem not52 (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (k : Fin n) :
    (s.cpu k).pc ≠ 52 := by
  intro hp
  have := ((four_reach hn h).inv.cpu k).dead.2.2.2.1
  rw [seen_pc_scan k (by omega), hp] at this
  exact this rfl

/-- **Between a `back` and a later, larger `lent` the level stands
lent.** -/
theorem lent_between (hn : n ≤ NTHREADS) {t p : Nat} (ht : t ≠ 0) (hp : p < NPRIO)
    (σ : Trace n) : ∀ s : Sys n, Reach prog (init n) s →
      s.g "back" (t * NPRIO + p) < (runTrace prog s σ).g "lent" (t * NPRIO + p) →
      ∃ τ, τ <+: σ ∧ Base.Lent (runTrace prog s τ).g t p := by
  induction σ with
  | nil => intro s _ h; exact ⟨[], List.prefix_refl _, h⟩
  | cons x σ ih =>
    intro s hr h
    by_cases hl : Base.Lent s.g t p
    · exact ⟨[], List.nil_prefix, hl⟩
    · have h1 := back_le_lent hn hr ht hp
      have h2 := back_le_lent hn (hr.next x.1 x.2) ht hp
      obtain ⟨a, b, hone⟩ := words_step s x.1 x.2
      have hb : (step prog s x.1 x.2).g "back" (t * NPRIO + p) = s.g "back" (t * NPRIO + p) := by
        rcases hone with e | e
        · exact e _
        · have := e (t * NPRIO + p); have := a (t * NPRIO + p)
          unfold Base.Lent at hl; omega
      obtain ⟨τ, hτ, hL⟩ := ih (step prog s x.1 x.2) (hr.next x.1 x.2) (by rw [hb]; exact h)
      exact ⟨x :: τ, List.cons_prefix_cons.2 ⟨rfl, hτ⟩, hL⟩

/-! ## A scan, from its first instruction -/

/-- At some instant of the run `σ` of `prog` from `s0`, `t` is lent
`p`. -/
def LentAt (s0 : Sys n) (σ : Trace n) (t p : Nat) : Prop :=
  ∃ τ, τ <+: σ ∧ Base.Lent (runTrace prog s0 τ).g t p
/-- At some instant of the run, `t` is not lent `p`. -/
def FreeAt (s0 : Sys n) (σ : Trace n) (t p : Nat) : Prop :=
  ∃ τ, τ <+: σ ∧ ¬ Base.Lent (runTrace prog s0 τ).g t p

theorem LentAt.mono {s0 : Sys n} {σ : Trace n} {t p : Nat} (h : LentAt s0 σ t p) (ρ : Trace n) :
    LentAt s0 (σ ++ ρ) t p := by
  obtain ⟨τ, a, b⟩ := h; exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), b⟩
theorem FreeAt.mono {s0 : Sys n} {σ : Trace n} {t p : Nat} (h : FreeAt s0 σ t p) (ρ : Trace n) :
    FreeAt s0 (σ ++ ρ) t p := by
  obtain ⟨τ, a, b⟩ := h; exact ⟨τ, List.IsPrefix.trans a (List.prefix_append _ _), b⟩

/-- What a scan of thread `t` with base `b`, begun in `s0`, knows
after the run `σ` of `prog`, by the pc of its CPU `c`
(lend_walk2_scan.lean's `SJ`). -/
structure SJ (s0 : Sys n) (t b : Nat) (σ : Trace n) (c : Cpu) : Prop where
  pcs : 45 ≤ c.pc ∧ c.pc ≤ 56
  tE : c.l "t" = t
  bE : c.l "b" = b
  qB : (47 ≤ c.pc ∧ c.pc ≤ 53) → c.l "q" < b
  qLe : (c.pc = 46 ∨ c.pc = 54) → c.l "q" ≤ b
  q55 : c.pc = 55 → c.l "q" = b
  passed : (46 ≤ c.pc ∧ c.pc ≤ 55) → ∀ q', q' < c.l "q" → FreeAt s0 σ t q'
  rd1 : c.pc = 48 → ∃ τ, τ <+: σ ∧ c.l "bk" = (runTrace prog s0 τ).g "back" (t * NPRIO + c.l "q")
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A step of the scanning CPU keeps what the scan knows
(lend_walk2_scan.lean's `SJ.own`, with its closer `j_auto`). -/
theorem SJ.own (hn : n ≤ NTHREADS) {s0 : Sys n} {t b : Nat} {σ : Trace n}
    (hr0 : Reach prog (init n) s0) (k : Fin n) (v : Nat) (ht : t ≠ 0)
    (h : SJ s0 t b σ ((runTrace prog s0 σ).cpu k))
    (hlt : ((runTrace prog s0 σ).cpu k).pc ≤ 55) :
    SJ s0 t b (σ ++ [(k, v)]) ((runTrace prog s0 (σ ++ [(k, v)])).cpu k) := by
  have hrs : Reach prog (init n) (runTrace prog s0 σ) := hr0.runTrace σ
  have hpre : σ <+: σ ++ [(k, v)] := List.prefix_append _ _
  obtain ⟨hpcs, htE, hbE, hqB, hqLe, hq55, hpas, hrd1, hrd2, hhit, hfree, hres⟩ := h.mono [(k, v)]
  have hrd1' := h.rd1
  have h52 := not52 hn hrs k
  have hbB := bB hn hrs k
  have hbl : ∀ {t p : Nat}, t ≠ 0 → p < NPRIO →
      (runTrace prog s0 σ).g "back" (t * NPRIO + p) ≤ (runTrace prog s0 σ).g "lent" (t * NPRIO + p) :=
    fun ht hp => back_le_lent hn hrs ht hp
  rw [runTrace_append]
  simp only [runTrace_cons, runTrace_nil]
  generalize hs : runTrace prog s0 σ = s at *
  pc_cases (s.cpu k).pc : 45 .. 56 with hp
  · omega
  · step_simp hp prog_eq   -- 45: q := 0
    simp only [upd_same]
    constructor <;> j_auto
  · step_simp hp prog_eq   -- 46: the loop's test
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
  · step_simp hp prog_eq   -- 47: the read of `back`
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
      have := hbB (by omega) (by omega)
      simp only [NPRIO, Concurrency.Lend.NPRIO]; omega
    have hr1 : Reach prog (init n) (runTrace prog s0 τ1) := hr0.runTrace τ1
    have hsρ : runTrace prog (runTrace prog s0 τ1) ρ = s := by
      rw [← runTrace_append, hρ]; exact hs
    have hmono := words_run ρ (runTrace prog s0 τ1)
    rw [hsρ] at hmono
    have hle := hbl ht hqn
    have h1 := hmono.1 (t * NPRIO + (s.cpu k).l "q")
    have h2 := hmono.2 (t * NPRIO + (s.cpu k).l "q")
    have hle1 := back_le_lent hn hr1 ht hqn
    step_simp hp prog_eq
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
          (runTrace prog s0 τ1).g "back" (t * NPRIO + (s.cpu k).l "q") := by
        simp [upd_apply, hbk]
      have eq' : (upd (s.cpu k).l "ln" (s.g "lent" ((s.cpu k).l "t" * 4 + (s.cpu k).l "q"))) "q" =
          (s.cpu k).l "q" := by simp [upd_apply]
      dsimp only
      rw [eln, ebk, eq']
      refine ⟨fun hne => ?_, fun he => ?_⟩
      · obtain ⟨τ', hτ', hL⟩ := lent_between hn ht hqn ρ (runTrace prog s0 τ1) hr1
          (by rw [hsρ]; omega)
        refine ⟨τ1 ++ τ', ?_, by rw [runTrace_append]; exact hL⟩
        rw [← hρ, List.append_assoc]
        exact (List.prefix_append_right_inj τ1).2
          (List.IsPrefix.trans hτ' (List.prefix_append _ _))
      · refine ⟨τ1, List.IsPrefix.trans ⟨ρ, hρ⟩ hpre, ?_⟩
        unfold Base.Lent; omega
    all_goals j_auto
  · step_simp hp prog_eq   -- 49: the test of the pair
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
  · step_simp hp prog_eq   -- 50: r := q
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
  · step_simp hp prog_eq   -- 51: the return, a jump to the scan's end
    have h1 := hres (Or.inl hp)
    simp only [upd_same]
    constructor
    case res => intro _; exact h1
    all_goals j_auto
  · exact absurd hp h52   -- 52
  · step_simp hp prog_eq   -- 53: q := q + 1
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
  · step_simp hp prog_eq   -- 54: back to the test
    have hq := hqLe (Or.inr hp)
    have hp' := hpas (by omega)
    simp only [upd_same]
    constructor
    case qLe => intro _; exact hq
    case passed => intro _; exact hp'
    all_goals j_auto
  · step_simp hp prog_eq   -- 55: r := b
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
theorem scan_J (hn : n ≤ NTHREADS) {s0 : Sys n} {t b : Nat} (hr0 : Reach prog (init n) s0)
    (k : Fin n) (ht : t ≠ 0) : ∀ (ρ σ : Trace n), SJ s0 t b σ ((runTrace prog s0 σ).cpu k) →
      (∀ τ, τ <+: ρ → τ ≠ ρ → ((runTrace prog s0 (σ ++ τ)).cpu k).pc ≤ 55) →
      SJ s0 t b (σ ++ ρ) ((runTrace prog s0 (σ ++ ρ)).cpu k) := by
  intro ρ
  induction ρ with
  | nil => intro σ h _; simpa using h
  | cons x ρ ih =>
    intro σ h hin
    have hlt : ((runTrace prog s0 σ).cpu k).pc ≤ 55 := by
      have := hin [] List.nil_prefix (by simp)
      simpa using this
    have h1 : SJ s0 t b (σ ++ [x]) ((runTrace prog s0 (σ ++ [x])).cpu k) := by
      by_cases e : x.1 = k
      · obtain ⟨x1, x2⟩ := x
        simp only at e; subst e
        exact h.own hn hr0 x1 x2 ht hlt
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

/-- The scan's thread is its CPU's own: at its first instruction `t`
is `self`, CPU `k`'s thread `k + 1`. -/
theorem scan_self (hn : n ≤ NTHREADS) {s0 : Sys n} (hr0 : Reach prog (init n) s0) (k : Fin n)
    (hp0 : (s0.cpu k).pc = 45) : (s0.cpu k).l "t" = k.val + 1 := by
  have hI := (four_reach hn hr0).inv
  have hs := (hI.cpu k).self
  have hid := hI.ids k
  rw [seen_pc_scan k (by omega), seen_cpu, seenC_self, seenC_id] at hs
  rw [seen_cpu, seenC_id] at hid
  rw [ts_reach hn hr0 k (by omega) (by omega), hs (by omega), hid]

/-- **What the block path's scan returns**, in the walk with the
count. A scan by CPU `k` begins in a state `s0` that `prog` reaches
(at pc 45, its thread `t`, base `b`) and ends at the end of the run
`σ`, `k` not having reached pc 56 before. Its result `r` is at most
`b`; if it is a level (`r < b`), `t` was lent `r` at some instant of
the run (`upper`); and every level above it (`q < r`) was not lent
to `t` at some instant of the run (`lower`). -/
theorem scan_bounds (hn : n ≤ NTHREADS) {s0 : Sys n} (hr0 : Reach prog (init n) s0) (k : Fin n)
    (hp0 : (s0.cpu k).pc = 45) (σ : Trace n)
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((runTrace prog s0 τ).cpu k).pc ≤ 55)
    (hend : ((runTrace prog s0 σ).cpu k).pc = 56) :
    ((runTrace prog s0 σ).cpu k).l "r" ≤ (s0.cpu k).l "b" ∧
    (((runTrace prog s0 σ).cpu k).l "r" < (s0.cpu k).l "b" →
      LentAt s0 σ ((s0.cpu k).l "t") (((runTrace prog s0 σ).cpu k).l "r")) ∧
    ∀ q, q < ((runTrace prog s0 σ).cpu k).l "r" → FreeAt s0 σ ((s0.cpu k).l "t") q := by
  have ht : (s0.cpu k).l "t" ≠ 0 := by rw [scan_self hn hr0 k hp0]; omega
  have h0 : SJ s0 ((s0.cpu k).l "t") ((s0.cpu k).l "b") [] ((runTrace prog s0 []).cpu k) := by
    constructor <;> simp [hp0]
  have hJ := scan_J hn hr0 k ht σ [] h0 (by simpa using hin)
  simp only [List.nil_append] at hJ
  exact hJ.res (Or.inr hend)

/-- **A level lent throughout the scan is at or below its result**,
in the walk with the count. -/
theorem scan_covers (hn : n ≤ NTHREADS) {s0 : Sys n} (hr0 : Reach prog (init n) s0) (k : Fin n)
    (hp0 : (s0.cpu k).pc = 45) (σ : Trace n)
    (hin : ∀ τ, τ <+: σ → τ ≠ σ → ((runTrace prog s0 τ).cpu k).pc ≤ 55)
    (hend : ((runTrace prog s0 σ).cpu k).pc = 56) (q : Nat)
    (hq : ∀ τ, τ <+: σ → Base.Lent (runTrace prog s0 τ).g ((s0.cpu k).l "t") q) :
    ((runTrace prog s0 σ).cpu k).l "r" ≤ q := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨τ, hτ, hn'⟩ := (scan_bounds hn hr0 k hp0 σ hin hend).2.2 q hlt
  exact hn' (hq τ hτ)

/-- The same under x86-TSO: a TSO run from a reached state is the SC
run of its instructions, nothing being buffered. -/
theorem scan_bounds_tso (hn : n ≤ NTHREADS) {T0 : SysT n} (hr0 : ReachT prog (initT n) T0)
    (k : Fin n) (hp0 : (T0.cpu k).pc = 45) (ρ : TraceT n)
    (hin : ∀ τ, τ <+: instrs ρ → τ ≠ instrs ρ → ((runTrace prog T0.toSC τ).cpu k).pc ≤ 55)
    (hend : ((runT prog T0 ρ).cpu k).pc = 56) :
    ((runT prog T0 ρ).cpu k).l "r" ≤ (T0.cpu k).l "b" ∧
    (((runT prog T0 ρ).cpu k).l "r" < (T0.cpu k).l "b" →
      LentAt T0.toSC (instrs ρ) ((T0.cpu k).l "t") (((runT prog T0 ρ).cpu k).l "r")) ∧
    ∀ q, q < ((runT prog T0 ρ).cpu k).l "r" → FreeAt T0.toSC (instrs ρ) ((T0.cpu k).l "t") q := by
  obtain ⟨hsc, hbuf⟩ := ReachT_storeFree prog_storeFree hr0
  have e := (runT_sc prog_storeFree T0 ρ hbuf).1
  have ec : (runT prog T0 ρ).cpu k = (runTrace prog T0.toSC (instrs ρ)).cpu k :=
    congrArg (fun s => s.cpu k) e
  rw [ec] at hend ⊢
  exact scan_bounds hn hsc k hp0 (instrs ρ) hin hend

/-- info: 'Concurrency.LendWalk2.Scan.lent_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_between
/-- info: 'Concurrency.LendWalk2.Scan.scan_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_self
/-- info: 'Concurrency.LendWalk2.Scan.scan_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_bounds
/-- info: 'Concurrency.LendWalk2.Scan.scan_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_covers
/-- info: 'Concurrency.LendWalk2.Scan.scan_bounds_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_bounds_tso

end Concurrency.LendWalk2.Scan
