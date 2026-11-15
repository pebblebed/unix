-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_epoch

/-!
# concurrency/lend_walk2_lends.lean

A lock with sleepers lends (PLAN.md, B1's row, w5's clause (3) and
w13): the last statement of the cover with no chain lock held.

  `lends_or_busy`  Of every state the walk reaches and every lock
                   `b` with a thread enrolled on it: b's turnstile
                   lends; or a releaser of `b` stands between its
                   clear of the owner word and b's chain lock
                   (`Clr`); or a CPU holding b's chain is in a
                   window (`unWin`): a blocker of `b` not yet at its
                   walk (33 to 58), a walk standing at `b` that has
                   not lent (59 to 122), a releaser of `b` that has
                   not lent to the thread it popped (192 to 235 and
                   239 to 242).
  `quiet_lends`    So with no chain lock held on `b` and no releaser
                   of `b` clearing, a thread enrolled on `b` means
                   b's turnstile lends.
  `cover_whole`    The row's theorem, whole: with no chain lock held
                   on `b` and no releaser of `b` clearing, if a
                   thread is asleep on `b` then b's turnstile lends,
                   and the thread it lends to has an effective
                   priority (lend.lean's `best`, from any base) at
                   least as good as that sleeper's level. It is
                   `quiet_lends` and lend_walk2_epoch.lean's
                   `quiet_covers`; the walk's hop, `lent_queued`,
                   is the third part and has its own window.

Under x86-TSO the same (`*_tso`).

The window of a releaser is narrower than PLAN's (192 to 242): a
releaser whose lend to the popped thread is refused (236) leaves the
turnstile lending to the thread that refused it.

Why it holds is a sixth invariant of `prog0`, `Un`, kept by `leave`
(so of `prog`, by lend_walk2_view.lean's `seen_reach`). The clause
is the first statement above; the per-CPU clauses (`UcOK`) are what
closes each window:

  `busy`    a blocker that lost the compare-and-swap under its chain
            (26 with `old` not 0, 33 to 164): its lock has an owner,
            or a releaser of it is clearing. The owner word is
            cleared only by a release (183), whose CPU is then
            clearing, and cannot leave that state while the blocker
            holds the chain (`Chains.one` of the state after).
  `clrx`    a walk that found neither owner nor inheritor (61 to 70
            and, at its own lock, to 167): a releaser of the lock it
            stands at is clearing. At its own lock that is `busy`;
            at a hop it is `hop2`.
  `hop1`,   a walk that has raised a sleeper of the next lock (163,
  `hop2`    164) and arrived there (59 to 62): that lock's turnstile
            lends or a releaser of it is clearing: the clause itself,
            of the lock the raised sleeper is enrolled on, whose
            chain the walker holds.
  `noEnr`   a release whose pop found nobody (219 with `wk` 0): no
            thread is enrolled on its lock. With `tpB`, every level
            written is below NPRIO, the pop's scan (lend_walk2_level's
            `popped`) and `bq4`, `wPos`: a scan that returns NPRIO
            found nobody. The release's second scan (232) the same.
  `wkPos`   past the pop with a thread in hand, `wk` is a thread, so
            the release's lend (242) lends.

The step is lend_walk2_warr_step.lean's shape: `Un.frame`, a table
of the text for the instructions that touch nothing the invariant
reads (`uOK`), and a case each for the rest.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Base
open Model

variable {n : Nat} {s : Sys n}

/-! ## The invariant -/

/-- A releaser of `b` is between its clear of the owner word and b's
chain lock. -/
def Clr (s : Sys n) (b : Nat) : Prop := ∃ c : Fin n, clearing (s.cpu c) ∧ (s.cpu c).l "l" = b

/-- CPU `c`, holding b's chain, has not finished what leaves b's
turnstile lending: a blocker of `b` not yet at its walk, a walk
standing at `b` that has not lent, a releaser of `b` that has not
lent to the thread it popped. -/
def unWin (c : Cpu) (b : Nat) : Prop :=
  (33 ≤ c.pc ∧ c.pc ≤ 58 ∧ c.l "l" = b) ∨
  (59 ≤ c.pc ∧ c.pc ≤ 122 ∧ c.l "x" = b ∧ (c.l "x" = c.l "l" ∨ c.pc ≤ 67 ∨ 72 ≤ c.pc)) ∨
  (((192 ≤ c.pc ∧ c.pc ≤ 235) ∨ (239 ≤ c.pc ∧ c.pc ≤ 242)) ∧ c.l "l" = b)

/-- The per-CPU clauses (the header). `clr b` is `Clr s b`. -/
structure UcOK (g : Store) (clr : Nat → Prop) (c : Cpu) : Prop where
  busy : ((c.pc = 26 ∧ c.l "old" ≠ 0) ∨ (33 ≤ c.pc ∧ c.pc ≤ 164)) →
    g "owner" (c.l "l") ≠ 0 ∨ clr (c.l "l")
  o62 : c.pc = 62 → c.l "o" = 0
  clrx : (((61 ≤ c.pc ∧ c.pc ≤ 62) ∧ c.l "o" = 0 ∧ c.l "x" = c.l "l") ∨
      ((63 ≤ c.pc ∧ c.pc ≤ 64) ∧ c.l "o" = 0) ∨ (65 ≤ c.pc ∧ c.pc ≤ 67) ∨
      (c.pc = 70 ∧ c.l "x" = c.l "l") ∨
      ((165 ≤ c.pc ∧ c.pc ≤ 167) ∧ c.l "x" = c.l "l" ∧ c.l "o" = 0)) → clr (c.l "x")
  hop1 : (163 ≤ c.pc ∧ c.pc ≤ 164) → g "inh" (c.l "l2") ≠ 0 ∨ clr (c.l "l2")
  hop2 : ((59 ≤ c.pc ∧ c.pc ≤ 62) ∧ c.l "x" ≠ c.l "l") → g "inh" (c.l "x") ≠ 0 ∨ clr (c.l "x")
  wkPos : ((217 ≤ c.pc ∧ c.pc ≤ 218) ∨ (220 ≤ c.pc ∧ c.pc ≤ 253)) → c.l "wk" ≠ 0
  bq4 : ((204 ≤ c.pc ∧ c.pc ≤ 210) ∨ (212 ≤ c.pc ∧ c.pc ≤ 216)) → c.l "wk" = 0 → c.l "bq" = 4
  wPos : (205 ≤ c.pc ∧ c.pc ≤ 215) → 1 ≤ c.l "w"
  noEnr : (c.pc = 219 ∧ c.l "wk" = 0) → ∀ t, g "on" t ≠ c.l "l"

/-- The sixth invariant. -/
structure Un (s : Sys n) : Prop where
  tpB : ∀ t, s.g "tpri" t < 4
  cpu : ∀ c, UcOK s.g (Clr s) (s.cpu c)
  lends : ∀ b t, b ≠ 0 → s.g "on" t = b →
    s.g "inh" b ≠ 0 ∨ Clr s b ∨ ∃ c : Fin n, unWin (s.cpu c) b

/-! ## Who holds what -/

theorem unWin_holds {c : Cpu} {b : Nat} (h : unWin c b) : Holds c b := by
  unfold Holds outer rel hopNew hopOld
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h3⟩
  · exact Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), h3.symm⟩
  · by_cases e : c.l "x" = c.l "l"
    · exact Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), by rw [← e]; exact h3.symm⟩
    · exact Or.inr (Or.inr ⟨⟨by omega, e⟩, h3.symm⟩)
  · exact Or.inl ⟨Or.inr ⟨by omega, by omega⟩, h3.symm⟩

/-- The lock a per-CPU clause speaks of is one whose chain its CPU
holds. -/
theorem busy_holds {c : Cpu} (h : (c.pc = 26 ∧ c.l "old" ≠ 0) ∨ (33 ≤ c.pc ∧ c.pc ≤ 164)) :
    Holds c (c.l "l") := by
  unfold Holds outer
  exact Or.inl ⟨Or.inl (by omega), rfl⟩

theorem clrx_holds {c : Cpu}
    (h : ((61 ≤ c.pc ∧ c.pc ≤ 62) ∧ c.l "o" = 0 ∧ c.l "x" = c.l "l") ∨
      ((63 ≤ c.pc ∧ c.pc ≤ 64) ∧ c.l "o" = 0) ∨ (65 ≤ c.pc ∧ c.pc ≤ 67) ∨
      (c.pc = 70 ∧ c.l "x" = c.l "l") ∨
      ((165 ≤ c.pc ∧ c.pc ≤ 167) ∧ c.l "x" = c.l "l" ∧ c.l "o" = 0)) : Holds c (c.l "x") := by
  unfold Holds outer rel hopNew hopOld
  by_cases e : c.l "x" = c.l "l"
  · exact Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), e⟩
  · exact Or.inr (Or.inr ⟨⟨by omega, e⟩, rfl⟩)

theorem hop2_holds {c : Cpu} (h : (59 ≤ c.pc ∧ c.pc ≤ 62) ∧ c.l "x" ≠ c.l "l") :
    Holds c (c.l "x") := by
  unfold Holds hopOld
  exact Or.inr (Or.inr ⟨⟨by omega, h.2⟩, rfl⟩)

theorem hop1_holds (hC : Cov s) (hL : Lvl s) (c : Fin n)
    (h : 163 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 164) : Holds (s.cpu c) ((s.cpu c).l "l2") := by
  unfold Holds hopNew hopOld
  by_cases e : (s.cpu c).pc = 163
  · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
  · have h4 : (s.cpu c).pc = 164 := by omega
    have e1 := (hL.cpu c).xL2 h4
    have e2 := (hC.cpu c).moved h4
    exact Or.inr (Or.inr ⟨⟨by omega, e2⟩, e1.symm⟩)

/-! ## The frame -/

/-- **The invariant across a step.** The step may write an `on` word
to 0, or to a lock whose chain its CPU holds and in whose window it
then is; a turnstile's inheritor only under the lock's chain, and
then to a thread or leaving its CPU in the window; the owner word to
a thread, or to nobody leaving its CPU clearing. Of the stepping CPU
the caller says what its clearing and its window become (`kK`,
`kW`) and shows its own clauses (`kcpu`). -/
theorem Un.frame (h : Un s) (hI : Inv s) (hC : Cov s) (hL : Lvl s) (k : Fin n) (c' : Cpu)
    (g' : Store)
    (htp : ∀ t, g' "tpri" t < 4)
    (hon : ∀ t, g' "on" t = s.g "on" t ∨ g' "on" t = 0 ∨
      (unWin c' (g' "on" t) ∧ Holds (s.cpu k) (g' "on" t)))
    (hinh : ∀ y, g' "inh" y = s.g "inh" y ∨
      (Holds (s.cpu k) y ∧ (g' "inh" y ≠ 0 ∨ unWin c' y)))
    (howner : ∀ y, s.g "owner" y ≠ 0 → g' "owner" y ≠ 0 ∨ (clearing c' ∧ c'.l "l" = y))
    (kK : clearing (s.cpu k) → (clearing c' ∧ c'.l "l" = (s.cpu k).l "l") ∨
      (unWin c' ((s.cpu k).l "l") ∧ ∀ c : Fin n, c ≠ k → ¬ Holds (s.cpu c) ((s.cpu k).l "l")))
    (kW : ∀ b, unWin (s.cpu k) b → unWin c' b ∨ g' "inh" b ≠ 0 ∨ (∀ t, g' "on" t ≠ b) ∨
      ∃ c : Fin n, c ≠ k ∧ clearing (s.cpu c) ∧ (s.cpu c).l "l" = b)
    (kcpu : UcOK g' (Clr { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) c') :
    Un { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  -- a releaser clearing stays one, for a CPU holding the lock's chain
  have ck : ∀ y, Clr s y → Clr { g := g', cpu := upd s.cpu k c', ctx := s.ctx } y ∨
      ((s.cpu k).l "l" = y ∧ unWin c' y ∧ ∀ c : Fin n, c ≠ k → ¬ Holds (s.cpu c) y) := by
    intro y ⟨r, r1, r2⟩
    by_cases e : r = k
    · rw [e] at r1 r2
      rcases kK r1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inl ⟨k, by show clearing (upd s.cpu k c' k); rw [upd_same]; exact a1,
          by show (upd s.cpu k c' k).l "l" = y; rw [upd_same, a2]; exact r2⟩
      · rw [r2] at a1 a2; exact Or.inr ⟨r2, a1, a2⟩
    · exact Or.inl ⟨r, by show clearing (upd s.cpu k c' r); rw [upd_ne _ _ _ _ e]; exact r1,
        by show (upd s.cpu k c' r).l "l" = y; rw [upd_ne _ _ _ _ e]; exact r2⟩
  have ckh : ∀ (c : Fin n) y, c ≠ k → Holds (s.cpu c) y → Clr s y →
      Clr { g := g', cpu := upd s.cpu k c', ctx := s.ctx } y := by
    intro c y hck hh a
    rcases ck y a with b | ⟨_, _, b⟩
    · exact b
    · exact absurd hh (b c hck)
  have win : ∀ y, unWin c' y → ∃ c : Fin n, unWin (upd s.cpu k c' c) y :=
    fun y a => ⟨k, by rw [upd_same]; exact a⟩
  refine ⟨htp, fun c => ?_, fun b t hb ht => ?_⟩
  · show UcOK g' (Clr { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) (upd s.cpu k c' c)
    by_cases e : c = k
    · rw [e, upd_same]; exact kcpu
    · rw [upd_ne _ _ _ _ e]
      have old := h.cpu c
      have inhk : ∀ y, Holds (s.cpu c) y → g' "inh" y = s.g "inh" y := fun y hh => by
        rcases hinh y with a | ⟨a, _⟩
        · exact a
        · exact absurd (hI.chains.one c k y hh a) e
      refine ⟨fun a => ?_, old.o62, fun a => ckh c _ e (clrx_holds a) (old.clrx a), fun a => ?_,
        fun a => ?_, old.wkPos, old.bq4, old.wPos, fun a t ht => ?_⟩
      · rcases old.busy a with b | b
        · rcases howner _ b with d | ⟨d1, d2⟩
          · exact Or.inl d
          · exact Or.inr ⟨k, by show clearing (upd s.cpu k c' k); rw [upd_same]; exact d1,
              by show (upd s.cpu k c' k).l "l" = _; rw [upd_same]; exact d2⟩
        · exact Or.inr (ckh c _ e (busy_holds a) b)
      · have hh := hop1_holds hC hL c a
        rcases old.hop1 a with b | b
        · exact Or.inl (by rw [inhk _ hh]; exact b)
        · exact Or.inr (ckh c _ e hh b)
      · have hh := hop2_holds a
        rcases old.hop2 a with b | b
        · exact Or.inl (by rw [inhk _ hh]; exact b)
        · exact Or.inr (ckh c _ e hh b)
      · have hl := ((hI.cpu c).relL (by omega)).2
        rcases hon t with b | b | ⟨_, b⟩
        · rw [b] at ht; exact old.noEnr a t ht
        · rw [b] at ht; exact hl ht.symm
        · rw [ht] at b
          exact e (hI.chains.one c k _ (holds_rel ⟨by omega, by omega⟩) b)
  · replace ht : g' "on" t = b := ht
    show g' "inh" b ≠ 0 ∨ Clr { g := g', cpu := upd s.cpu k c', ctx := s.ctx } b ∨
      ∃ c : Fin n, unWin (upd s.cpu k c' c) b
    rcases hon t with e | e | ⟨e, _⟩
    · rw [e] at ht
      rcases h.lends b t hb ht with a | a | ⟨c, a⟩
      · rcases hinh b with d | ⟨_, d | d⟩
        · exact Or.inl (by rw [d]; exact a)
        · exact Or.inl d
        · exact Or.inr (Or.inr (win b d))
      · rcases ck b a with d | ⟨_, d, _⟩
        · exact Or.inr (Or.inl d)
        · exact Or.inr (Or.inr (win b d))
      · by_cases ec : c = k
        · rw [ec] at a
          rcases kW b a with d | d | d | ⟨c2, d1, d2, d3⟩
          · exact Or.inr (Or.inr (win b d))
          · exact Or.inl d
          · exact absurd (by rw [e]; exact ht) (d t)
          · exact Or.inr (Or.inl ⟨c2, by show clearing (upd s.cpu k c' c2)
                                         rw [upd_ne _ _ _ _ d1]; exact d2,
              by show (upd s.cpu k c' c2).l "l" = b; rw [upd_ne _ _ _ _ d1]; exact d3⟩)
        · exact Or.inr (Or.inr ⟨c, by rw [upd_ne _ _ _ _ ec]; exact a⟩)
    · rw [e] at ht; exact absurd ht.symm hb
    · rw [ht] at e; exact Or.inr (Or.inr (win b e))

/-! ## The table -/

abbrev uB (p : Nat) : Prop := 33 ≤ p ∧ p ≤ 164
abbrev uW1 (p : Nat) : Prop := 33 ≤ p ∧ p ≤ 58
abbrev uW2 (p : Nat) : Prop := 59 ≤ p ∧ p ≤ 122
abbrev uW3 (p : Nat) : Prop := (192 ≤ p ∧ p ≤ 235) ∨ (239 ≤ p ∧ p ≤ 242)
abbrev uK (p : Nat) : Prop := 184 ≤ p ∧ p ≤ 191
abbrev uC1 (p : Nat) : Prop := 61 ≤ p ∧ p ≤ 62
abbrev uC2 (p : Nat) : Prop := 63 ≤ p ∧ p ≤ 64
abbrev uC3 (p : Nat) : Prop := 65 ≤ p ∧ p ≤ 67
abbrev uC5 (p : Nat) : Prop := 165 ≤ p ∧ p ≤ 167
abbrev uH1 (p : Nat) : Prop := 163 ≤ p ∧ p ≤ 164
abbrev uH2 (p : Nat) : Prop := 59 ≤ p ∧ p ≤ 62
abbrev uWk (p : Nat) : Prop := (217 ≤ p ∧ p ≤ 218) ∨ (220 ≤ p ∧ p ≤ 253)
abbrev uBq (p : Nat) : Prop := (204 ≤ p ∧ p ≤ 210) ∨ (212 ≤ p ∧ p ≤ 216)
abbrev uWp (p : Nat) : Prop := 205 ≤ p ∧ p ≤ 215

/-- The instruction at `p` keeps its CPU's clauses, by its text: it
enters no clause's range and assigns no local a clause it stays in
reads. -/
def uOKc (p : Nat) (ins : Instr) : Bool :=
  (ins.nextPcs p).all fun q =>
    decide (q ≠ 26 ∧ q ≠ 62 ∧ q ≠ 70 ∧ q ≠ 219) &&
    decide (uB q → uB p ∧ ins.def? ≠ some "l") &&
    decide (uC1 q → uC1 p ∧ ins.def? ≠ some "o" ∧ ins.def? ≠ some "x" ∧ ins.def? ≠ some "l") &&
    decide (uC2 q → uC2 p ∧ ins.def? ≠ some "o" ∧ ins.def? ≠ some "x") &&
    decide (uC3 q → uC3 p ∧ ins.def? ≠ some "x") &&
    decide (uC5 q → uC5 p ∧ ins.def? ≠ some "o" ∧ ins.def? ≠ some "x" ∧ ins.def? ≠ some "l") &&
    decide (uH1 q → uH1 p ∧ ins.def? ≠ some "l2") &&
    decide (uH2 q → uH2 p ∧ ins.def? ≠ some "x" ∧ ins.def? ≠ some "l") &&
    decide (uWk q → uWk p ∧ ins.def? ≠ some "wk") &&
    decide (uBq q → uBq p ∧ ins.def? ≠ some "wk" ∧ ins.def? ≠ some "bq") &&
    decide (uWp q → uWp p ∧ ins.def? ≠ some "w")

/-- The instruction at `p` writes none of the four words the
invariant reads and leaves its CPU clearing if it was, and in the
window it was in. -/
def uOKw (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && ins.keepsW "inh" && ins.keepsW "owner" && ins.keepsW "tpri" &&
  (ins.nextPcs p).all fun q =>
    decide (uK p → uK q ∧ ins.def? ≠ some "l") &&
    decide (uW1 p → uW1 q ∧ ins.def? ≠ some "l") &&
    decide (uW2 p → uW2 q ∧ ((p ≤ 67 ∨ 72 ≤ p) → (q ≤ 67 ∨ 72 ≤ q)) ∧ ins.def? ≠ some "x" ∧
      ins.def? ≠ some "l") &&
    decide (uW3 p → uW3 q ∧ ins.def? ≠ some "l")

/-- An instruction that passes `uOKc` keeps its CPU's clauses, in
the same memory and with the same releasers clearing. -/
theorem uc_of_ok {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (h : uOKc c.pc ins = true)
    (g0 : Store) (clr : Nat → Prop) (old : UcOK g0 clr c) : UcOK g0 clr (execInstr g c v ins).2 := by
  simp only [uOKc, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, hB⟩, hC1⟩, hC2⟩, hC3⟩, hC5⟩, hH1⟩, hH2⟩, hWk⟩, hBq⟩, hWp⟩ :=
    h _ (Wait.exec_pc_mem g c v ins)
  have hl : ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
    fun y hy => Wait.exec_keeps g c v hy
  refine ⟨fun a => ?_, fun a => absurd a hN.2.1, fun a => ?_, fun a => ?_, fun a => ?_,
    fun a => ?_, fun a => ?_, fun a => ?_, fun a => absurd a.1 hN.2.2.2⟩
  · rcases a with a | a
    · exact absurd a.1 hN.1
    · obtain ⟨x1, x2⟩ := hB a
      rw [hl _ x2]; exact old.busy (Or.inr x1)
  · rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | a1 | ⟨a1, _⟩ | ⟨a1, a2, a3⟩
    · obtain ⟨x1, x2, x3, x4⟩ := hC1 a1
      rw [hl _ x2] at a2
      rw [hl _ x3, hl _ x4] at a3
      rw [hl _ x3]; exact old.clrx (Or.inl ⟨x1, a2, a3⟩)
    · obtain ⟨x1, x2, x3⟩ := hC2 a1
      rw [hl _ x2] at a2
      rw [hl _ x3]; exact old.clrx (Or.inr (Or.inl ⟨x1, a2⟩))
    · obtain ⟨x1, x2⟩ := hC3 a1
      rw [hl _ x2]; exact old.clrx (Or.inr (Or.inr (Or.inl x1)))
    · exact absurd a1 hN.2.2.1
    · obtain ⟨x1, x2, x3, x4⟩ := hC5 a1
      rw [hl _ x3, hl _ x4] at a2
      rw [hl _ x2] at a3
      rw [hl _ x3]; exact old.clrx (Or.inr (Or.inr (Or.inr (Or.inr ⟨x1, a2, a3⟩))))
  · obtain ⟨x1, x2⟩ := hH1 a
    rw [hl _ x2]; exact old.hop1 x1
  · obtain ⟨x1, x2, x3⟩ := hH2 a.1
    have a2 := a.2
    rw [hl _ x2, hl _ x3] at a2
    rw [hl _ x2]; exact old.hop2 ⟨x1, a2⟩
  · obtain ⟨x1, x2⟩ := hWk a
    rw [hl _ x2]; exact old.wkPos x1
  · obtain ⟨x1, x2, x3⟩ := hBq a
    rw [hl _ x2, hl _ x3]; exact old.bq4 x1
  · obtain ⟨x1, x2⟩ := hWp a
    rw [hl _ x2]; exact old.wPos x1

/-- An instruction that passes `uOKw` leaves its CPU clearing if it
was, and in the window it was in. -/
theorem uw_of_ok {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (h : uOKw c.pc ins = true) :
    (clearing c → clearing (execInstr g c v ins).2 ∧ (execInstr g c v ins).2.l "l" = c.l "l") ∧
    ∀ b, unWin c b → unWin (execInstr g c v ins).2 b := by
  simp only [uOKw, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hK, hW1⟩, hW2⟩, hW3⟩ := h.2 _ (Wait.exec_pc_mem g c v ins)
  have hl : ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
    fun y hy => Wait.exec_keeps g c v hy
  refine ⟨fun a => ?_, fun b a => ?_⟩
  · obtain ⟨x1, x2⟩ := hK a
    exact ⟨x1, hl _ x2⟩
  · rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a3⟩
    · obtain ⟨x1, x2⟩ := hW1 ⟨a1, a2⟩
      exact Or.inl ⟨x1.1, x1.2, by rw [hl _ x2]; exact a3⟩
    · obtain ⟨x1, x2, x3, x4⟩ := hW2 ⟨a1, a2⟩
      refine Or.inr (Or.inl ⟨x1.1, x1.2, by rw [hl _ x3]; exact a3, ?_⟩)
      rw [hl _ x3, hl _ x4]
      rcases a4 with d | d
      · exact Or.inl d
      · exact Or.inr (x2 d)
    · obtain ⟨x1, x2⟩ := hW3 a1
      exact Or.inr (Or.inr ⟨x1, by rw [hl _ x2]; exact a3⟩)

/-! ## The two tables -/

/-- The pcs that fail `uOKc`: a clause's range entered, or a local it
reads assigned. -/
def ucX : List Nat :=
  [25, 26, 32, 58, 59, 60, 61, 62, 64, 65, 69, 70, 140, 154, 161, 162, 164, 203, 204, 211, 214, 216,
   218, 219]

/-- The pcs that fail `uOKw`: a write of one of the four words, or a
window left. -/
def uwX : List Nat :=
  [11, 25, 33, 41, 57, 58, 59, 65, 67, 70, 93, 103, 109, 117, 119, 122, 162, 174, 183, 188, 199, 217,
   219, 232, 235, 239, 242]

set_option maxRecDepth 100000 in
theorem uc_tbl : allPcs prog0 259 (fun p => ucX.contains p) uOKc = true := by
  rw [prog0_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem uw_tbl : allPcs prog0 259 (fun p => uwX.contains p) uOKw = true := by
  rw [prog0_eq]; decide +kernel

/-- A releaser clearing stays one across a step of a CPU that stays
clearing if it was. -/
theorem Clr.keep {y : Nat} (a : Clr s y) (k : Fin n) (c' : Cpu) (g' : Store)
    (hk : clearing (s.cpu k) → clearing c' ∧ c'.l "l" = (s.cpu k).l "l") :
    Clr { g := g', cpu := upd s.cpu k c', ctx := s.ctx } y := by
  obtain ⟨r, r1, r2⟩ := a
  by_cases e : r = k
  · rw [e] at r1 r2
    obtain ⟨a1, a2⟩ := hk r1
    exact ⟨k, by show clearing (upd s.cpu k c' k); rw [upd_same]; exact a1,
      by show (upd s.cpu k c' k).l "l" = y; rw [upd_same, a2]; exact r2⟩
  · exact ⟨r, by show clearing (upd s.cpu k c' r); rw [upd_ne _ _ _ _ e]; exact r1,
      by show (upd s.cpu k c' r).l "l" = y; rw [upd_ne _ _ _ _ e]; exact r2⟩

theorem Clr.keep' {y y' : Nat} (a : Clr s y) (k : Fin n) (c' : Cpu) (g' : Store)
    (hk : ¬ clearing (s.cpu k)) (e : y' = y) :
    Clr { g := g', cpu := upd s.cpu k c', ctx := s.ctx } y' := by
  rw [e]; exact a.keep k c' g' (fun x => absurd x hk)

/-- A turnstile that lends, or a releaser clearing, across a step
that writes no inheritor. -/
theorem lends_carry {y y' : Nat} (a : s.g "inh" y ≠ 0 ∨ Clr s y) (k : Fin n) (c' : Cpu) (g' : Store)
    (hk : ¬ clearing (s.cpu k)) (e : y' = y) (hi : g' "inh" = s.g "inh") :
    g' "inh" y' ≠ 0 ∨ Clr { g := g', cpu := upd s.cpu k c', ctx := s.ctx } y' := by
  rw [e, hi]; exact a.imp id (fun b => b.keep k c' g' (fun x => absurd x hk))

/-- A CPU's clauses in another memory and with other releasers
clearing: each clause in force reads what it read. -/
theorem UcOK.mono {g : Store} {clr : Nat → Prop} {c : Cpu} (a : UcOK g clr c) (g' : Store)
    (clr' : Nat → Prop) (hclr : ∀ y, clr y → clr' y)
    (hown : ((c.pc = 26 ∧ c.l "old" ≠ 0) ∨ uB c.pc) → g "owner" (c.l "l") ≠ 0 →
      g' "owner" (c.l "l") ≠ 0 ∨ clr' (c.l "l"))
    (hi1 : uH1 c.pc → g' "inh" (c.l "l2") = g "inh" (c.l "l2"))
    (hi2 : uH2 c.pc → g' "inh" (c.l "x") = g "inh" (c.l "x"))
    (hon : c.pc = 219 → g' "on" = g "on") : UcOK g' clr' c := by
  refine ⟨fun x => ?_, a.o62, fun x => hclr _ (a.clrx x), fun x => ?_, fun x => ?_, a.wkPos, a.bq4,
    a.wPos, fun x => ?_⟩
  · rcases a.busy x with b | b
    · exact hown x b
    · exact Or.inr (hclr _ b)
  · rw [hi1 x]; exact (a.hop1 x).imp id (hclr _)
  · rw [hi2 x.1]; exact (a.hop2 x).imp id (hclr _)
  · rw [hon x.1]; exact a.noEnr x

variable {k : Fin n} {v : Nat}

/-- The CPU's own clauses after a step outside `ucX`, in the memory
and with the releasers of before. -/
theorem Un.ctable (h : Un s) (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 259)
    (hx : ucX.contains (s.cpu k).pc = false) :
    UcOK s.g (Clr s) ((step prog0 s k v).cpu k) := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get uc_tbl hlt hx
  obtain ⟨ins', hi', hk'⟩ := allPcs_get (ex := fun p => p == 259) (f := fun _ ins => ins.plain)
    (show allPcs prog0 259 (fun p => p == 259) (fun _ ins => ins.plain) = true by
      rw [prog0_eq]; decide +kernel) hlt (by simp; omega)
  rw [hi] at hi'; cases hi'
  rw [step_cpu hi hk']
  exact uc_of_ok hk _ _ (h.cpu k)

/-- **A step outside `uwX`**: the four words and the windows are as
they were; the caller shows the CPU's own clauses. -/
theorem Un.wtable (h : Un s) (hI : Inv s) (hC : Cov s) (hL : Lvl s) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 259) (hx : uwX.contains (s.cpu k).pc = false)
    (kcpu : UcOK (step prog0 s k v).g (Clr (step prog0 s k v)) ((step prog0 s k v).cpu k)) :
    Un (step prog0 s k v) := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get uw_tbl hlt hx
  obtain ⟨kw1, kw2⟩ := uw_of_ok (g := s.g) (v := v) hk
  simp only [uOKw, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨hpl, w1⟩, w2⟩, w3⟩, w4⟩, -⟩ := hk
  have e1 := exec_keepsW w1 s.g (s.cpu k) v
  have e2 := exec_keepsW w2 s.g (s.cpu k) v
  have e3 := exec_keepsW w3 s.g (s.cpu k) v
  have e4 := exec_keepsW w4 s.g (s.cpu k) v
  rw [step_plain hi hpl] at kcpu ⊢
  simp only [upd_same] at kcpu
  exact h.frame hI hC hL k _ _ (fun t => by rw [e4]; exact h.tpB t) (fun t => Or.inl (by rw [e1]))
    (fun y => Or.inl (by rw [e2])) (fun y a => Or.inl (by rw [e3]; exact a)) (fun a => Or.inl (kw1 a))
    (fun b a => Or.inl (kw2 b a)) kcpu

/-- A step outside both lists keeps the invariant. -/
theorem Un.table (h : Un s) (hI : Inv s) (hC : Cov s) (hL : Lvl s) (k : Fin n) (v : Nat)
    (hlt : (s.cpu k).pc < 259) (hx : uwX.contains (s.cpu k).pc = false)
    (hy : ucX.contains (s.cpu k).pc = false) : Un (step prog0 s k v) := by
  refine h.wtable hI hC hL k v hlt hx ?_
  have hc := h.ctable k v hlt hy
  obtain ⟨ins, hi, hk⟩ := allPcs_get uw_tbl hlt hx
  obtain ⟨kw1, -⟩ := uw_of_ok (g := s.g) (v := v) hk
  simp only [uOKw, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨hpl, w1⟩, w2⟩, w3⟩, w4⟩, -⟩ := hk
  have e1 := exec_keepsW w1 s.g (s.cpu k) v
  have e2 := exec_keepsW w2 s.g (s.cpu k) v
  have e3 := exec_keepsW w3 s.g (s.cpu k) v
  rw [step_plain hi hpl] at hc ⊢
  simp only [upd_same] at hc ⊢
  exact hc.mono _ _ (fun y a => a.keep k _ _ kw1) (fun _ a => Or.inl (by rw [e3]; exact a))
    (fun _ => by rw [e2]) (fun _ => by rw [e2]) (fun _ => e1)

/-! ## The cases: helpers -/

/-- A scan that returns NPRIO found nobody enrolled. -/
theorem none_enrolled (hI : Inv s) (h : Un s) {l p : Nat} (hl : l ≠ 0)
    (hs : Scanned (s.g "on") (s.g "tpri") l p 5) (hp : 4 ≤ p) : ∀ t, s.g "on" t ≠ l := by
  intro t ht
  have h1 : ¬ (t = 0 ∨ n < t) := fun e => hl (by rw [← ht]; exact hI.onDead t e)
  have := hI.small
  have := hs t (by omega) (by unfold NTHREADS at *; omega) ht
  have := h.tpB t
  omega

set_option hygiene false in
macro "u_tp" : tactic => `(tactic| (
  intro t; first | exact h.tpB t | (simpa [Store.set_def] using h.tpB t)))
macro "u_on" : tactic => `(tactic| (intro t; exact Or.inl (by first | rfl | simp [Store.set_def])))
macro "u_inh" : tactic => `(tactic| (intro y; exact Or.inl (by first | rfl | simp [Store.set_def])))
macro "u_own" : tactic => `(tactic| (
  intro y a; exact Or.inl (by first | exact a | simpa [Store.set_def] using a)))
set_option hygiene false in
macro "u_k" : tactic => `(tactic| (intro a; exact absurd a hnk))
set_option hygiene false in
/-- The CPU is in no window. -/
macro "u_w0" : tactic => `(tactic| (intro b a; exfalso; unfold unWin at a; omega))
set_option hygiene false in
/-- The CPU stays in the window it is in. -/
macro "u_w1" : tactic => `(tactic| (
  intro b a; refine Or.inl ?_; unfold unWin at a ⊢; simp [upd_apply] at a ⊢; omega))
/-- The hypotheses of `UcOK.mono` that the new pc or the step makes
trivial: the clause is out of force, or the word is as it was. -/
macro "u_mo" : tactic => `(tactic| (
  intro a
  first
  | (exfalso; simp [uB] at a; done)
  | (intro b; exact Or.inl (by first | exact b | simpa [Store.set_def, upd_apply] using b))))
macro "u_mi" : tactic => `(tactic| (
  intro a
  first | (exfalso; simp [uH1, uH2] at a; done) | rfl | (simp [Store.set_def]; done)))
macro "u_mn" : tactic => `(tactic| (
  intro a
  first | (exfalso; simp at a; done) | rfl | (funext y; simp [Store.set_def]; done)))
/-- The clauses of the CPU's new pc that are out of force. -/
macro "u_split" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (simp; done) | skip))

/-- `busy`, carried by a blocker that still holds its chain. -/
theorem busy_carry (old : UcOK s.g (Clr s) (s.cpu k))
    (hb : ((s.cpu k).pc = 26 ∧ (s.cpu k).l "old" ≠ 0) ∨ (33 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 164))
    (c' : Cpu) (g' : Store) (hl : c'.l "l" = (s.cpu k).l "l") (ho : g' "owner" = s.g "owner") :
    g' "owner" (c'.l "l") ≠ 0 ∨ Clr { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (c'.l "l") := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  rw [hl, ho]
  exact (old.busy hb).imp id (fun a => a.keep k c' g' (fun x => absurd x hnk))

/-! ## The cases -/

set_option maxRecDepth 100000 in
theorem un_at_11 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 11) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [h0, ↓reduceIte] <;> intro hc <;>
    simp only [upd_same] at hc
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (fun y a => Or.inl ?_) (by u_k) (by u_w0)
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
    have : y ≠ (s.cpu k).l "l" := fun e => a (by rw [e]; exact h0)
    simpa [Store.set_def, this] using a
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w0)
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))

set_option maxRecDepth 100000 in
theorem un_at_33 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 33) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hself := hik.self (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (fun t => ?_) (by u_inh) (by u_own) (by u_k) (by u_w1)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  by_cases e : t = (s.cpu k).l "self"
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · unfold unWin; simp [Store.set_def, e]
    · simp only [Store.set_def, e, and_self, ↓reduceIte]; exact holds_l ⟨by omega, by omega⟩
  · exact Or.inl (by simp [Store.set_def, e])

set_option maxRecDepth 100000 in
theorem un_at_41 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 41) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hts := hck.tsL (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (fun y => ?_) (by u_own) (by u_k) (by u_w1)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  by_cases e : y = (s.cpu k).l "l"
  · refine Or.inr ⟨by rw [e]; exact holds_l ⟨by omega, by omega⟩, Or.inr ?_⟩
    unfold unWin; simp [e]
  · exact Or.inl (by simp [Store.set_def, hts, e])

set_option maxRecDepth 100000 in
theorem un_at_57 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hN : Cnt s)
    (h : Un s) (hp : (s.cpu k).pc = 57) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hple := hck.pLe (by omega)
  have hrb := (hN.cpu k).rB (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (fun t => ?_) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  by_cases e : t = (s.cpu k).l "self"
  · simp [Store.set_def, e]; omega
  · simpa [Store.set_def, e] using h.tpB t

set_option maxRecDepth 100000 in
theorem un_at_67 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 67) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hcl := old.clrx (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (fun b a => ?_)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  obtain ⟨r, r1, r2⟩ := hcl
  have hb : (s.cpu k).l "x" = b := by unfold unWin at a; omega
  exact Or.inr (Or.inr (Or.inr ⟨r, fun e => by rw [e] at r1; exact hnk r1, r1, by rw [r2]; exact hb⟩))

set_option maxRecDepth 100000 in
theorem un_at_93 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 93) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hts := hck.tsX (by omega)
  have hto := hck.tO (by omega)
  have hop := hck.oPos (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (fun y => ?_) (by u_own) (by u_k)
    (by u_w1)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  · by_cases e : y = (s.cpu k).l "x"
    · refine Or.inr ⟨by rw [e]; exact holds_x ⟨by omega, by omega⟩, Or.inl ?_⟩
      simp [Store.set_def, hts, e]; omega
    · exact Or.inl (by simp [Store.set_def, hts, e])

set_option maxRecDepth 100000 in
theorem un_at_122 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 122) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hts := hck.tsX (by omega)
  have hto := hck.tO (by omega)
  have hop := hck.oPos (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (fun y => ?_) (by u_own) (by u_k)
    (fun b a => Or.inr (Or.inl ?_))
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  · by_cases e : y = (s.cpu k).l "x"
    · refine Or.inr ⟨by rw [e]; exact holds_x ⟨by omega, by omega⟩, Or.inl ?_⟩
      simp [Store.set_def, hts, e]; omega
    · exact Or.inl (by simp [Store.set_def, hts, e])
  · have hb : (s.cpu k).l "x" = b := by unfold unWin at a; omega
    simp [Store.set_def, hts, ← hb]; omega

set_option maxRecDepth 100000 in
theorem un_at_103 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 103) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hop := hck.oPos (by omega)
  have hok := hck.ok (Or.inr hp)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  split <;> rename_i hb <;> intro hc <;> simp only [upd_same] at hc
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1)
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  · have hne : (s.cpu k).l "ok" ≠ 0 := by simpa using hb
    refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k)
      (fun b a => Or.inr (Or.inl ?_))
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
    have hb' : (s.cpu k).l "x" = b := by unfold unWin at a; omega
    rw [← hb', (hok hne).1]; exact hop

set_option maxRecDepth 100000 in
theorem un_at_109 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 109) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hts := hck.tsX (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (fun y => ?_) (by u_own) (by u_k) (by u_w1)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  by_cases e : y = (s.cpu k).l "x"
  · refine Or.inr ⟨by rw [e]; exact holds_x ⟨by omega, by omega⟩, Or.inr ?_⟩
    unfold unWin; simp [e]
  · exact Or.inl (by simp [Store.set_def, hts, e])

set_option maxRecDepth 100000 in
theorem un_at_119 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 119) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have h0 := hck.none (by omega)
  have hi0 := hck.iRd (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  split <;> rename_i hb <;> intro hc <;> simp only [upd_same] at hc
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1)
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  · exfalso
    have : (s.cpu k).l "i" ≠ 0 := by simpa using hb
    omega

set_option maxRecDepth 100000 in
theorem un_at_174 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 174) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hself := hik.self (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (fun t => ?_) (by u_inh) (by u_own) (by u_k) (by u_w0)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  by_cases e : t = (s.cpu k).l "self"
  · exact Or.inr (Or.inl (by simp [Store.set_def, e]))
  · exact Or.inl (by simp [Store.set_def, e])

set_option maxRecDepth 100000 in
theorem un_at_183 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 183) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (fun y a => ?_) (by u_k) (by u_w0)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  by_cases e : y = (s.cpu k).l "l"
  · exact Or.inr ⟨by unfold clearing; simp, by simp [e]⟩
  · exact Or.inl (by simpa [Store.set_def, e] using a)

set_option maxRecDepth 100000 in
theorem un_at_188 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hI' : Inv (step prog0 s k v))
    (h : Un s) (hp : (s.cpu k).pc = 188) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hpc : (s.cpu k).l "sv" = (s.cpu k).l "tk" →
      ((step prog0 s k v).cpu k).pc = 192 ∧ ((step prog0 s k v).cpu k).l "l" = (s.cpu k).l "l" := by
    intro e
    step_simp hp prog0_eq
    simp [e, upd_same]
  have key : (s.cpu k).l "sv" = (s.cpu k).l "tk" → ∀ c : Fin n, c ≠ k →
      ¬ Holds (s.cpu c) ((s.cpu k).l "l") := fun e c hck hh => by
    obtain ⟨a1, a2⟩ := hpc e
    refine hck (hI'.chains.one c k _ (by rw [step_cpu_other prog0 s k c v hck]; exact hh) ?_)
    rw [← a2]; exact holds_rel ⟨by omega, by omega⟩
  revert key
  step_simp hp prog0_eq
  split <;> rename_i hb <;> intro key
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own)
      (fun _ => Or.inl ⟨by unfold clearing; simp, rfl⟩) (by u_w0) (by u_split)
  · have e : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hb
    refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own)
      (fun _ => Or.inr ⟨by unfold unWin; simp, key e⟩) (by u_w0) (by u_split)

set_option maxRecDepth 100000 in
theorem un_at_199 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 199) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hts := hck.tsL (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (fun y => ?_) (by u_own) (by u_k) (by u_w1)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  by_cases e : y = (s.cpu k).l "l"
  · refine Or.inr ⟨by rw [e]; exact holds_rel ⟨by omega, by omega⟩, Or.inr ?_⟩
    unfold unWin; simp [e]
  · exact Or.inl (by simp [Store.set_def, hts, e])

set_option maxRecDepth 100000 in
theorem un_at_217 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 217) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (fun t => ?_) (by u_inh) (by u_own) (by u_k) (by u_w1)
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  by_cases e : t = (s.cpu k).l "wk"
  · exact Or.inr (Or.inl (by simp [Store.set_def, e]))
  · exact Or.inl (by simp [Store.set_def, e])

set_option maxRecDepth 100000 in
theorem un_at_232 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 232) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hsc := hlk.scannedR (by omega)
  have hl0 := (hik.relL (by omega)).2
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  split <;> rename_i hb <;> intro hc <;> simp only [upd_same] at hc
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1)
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  · have hp4 : ¬ (s.cpu k).l "p" < 4 := fun hlt => hb (decide_eq_true hlt)
    refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k)
      (fun b a => Or.inr (Or.inr (Or.inl ?_)))
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
    have hb' : (s.cpu k).l "l" = b := by unfold unWin at a; omega
    rw [← hb']; exact none_enrolled hI h hl0 hsc (by omega)

set_option maxRecDepth 100000 in
theorem un_at_235 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 235) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hi0 := hck.iR (Or.inl hp)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  split <;> rename_i hb <;> intro hc <;> simp only [upd_same] at hc
  · have hne : (s.cpu k).l "i" ≠ 0 := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb; exact hb.1
    refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k)
      (fun b a => Or.inr (Or.inl ?_))
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
    have hb' : (s.cpu k).l "l" = b := by unfold unWin at a; omega
    rw [← hb', ← hi0]; exact hne
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1)
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))

set_option maxRecDepth 100000 in
theorem un_at_239 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 239) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hi0 := hck.iR (Or.inr hp)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  split <;> rename_i hb <;> intro hc <;> simp only [upd_same] at hc
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1)
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  · have hne : (s.cpu k).l "i" ≠ 0 := by simpa using hb
    refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k)
      (fun b a => Or.inr (Or.inl ?_))
      (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
    have hb' : (s.cpu k).l "l" = b := by unfold unWin at a; omega
    rw [← hb', ← hi0]; exact hne

set_option maxRecDepth 100000 in
theorem un_at_242 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 242) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hts := hck.tsL (by omega)
  have htw := hck.tWk (by omega)
  have hwk := old.wkPos (by omega)
  have hc := h.ctable k v (by omega) (by rw [hp]; rfl)
  revert hc
  step_simp hp prog0_eq
  intro hc
  simp only [upd_same] at hc
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (fun y => ?_) (by u_own) (by u_k)
    (fun b a => Or.inr (Or.inl ?_))
    (hc.mono _ _ (fun y a => a.keep k _ _ (fun x => absurd x hnk)) (by u_mo) (by u_mi) (by u_mi) (by u_mn))
  · by_cases e : y = (s.cpu k).l "l"
    · refine Or.inr ⟨by rw [e]; exact holds_rel ⟨by omega, by omega⟩, Or.inl ?_⟩
      simp [Store.set_def, hts, e]; omega
    · exact Or.inl (by simp [Store.set_def, hts, e])
  · have hb' : (s.cpu k).l "l" = b := by unfold unWin at a; omega
    simp [Store.set_def, hts, ← hb']; omega

set_option maxRecDepth 100000 in
theorem un_at_26 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 26) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  split <;> rename_i hb
  · simp only [upd_same]; u_split
  · have hne : (s.cpu k).l "old" ≠ 0 := by simpa using hb
    simp only [upd_same]; u_split
    intro _
    exact busy_carry old (Or.inl ⟨hp, hne⟩) _ _ rfl rfl

set_option maxRecDepth 100000 in
theorem un_at_60 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 60) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  · intro _
    exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ (by simp [upd_apply]) rfl
  · intro a
    have a' : s.g "owner" ((s.cpu k).l "x") = 0 ∧ (s.cpu k).l "x" = (s.cpu k).l "l" := by
      simpa [upd_apply] using a
    have hcl : Clr s ((s.cpu k).l "x") := by
      rcases old.busy (Or.inr ⟨by omega, by omega⟩) with b | b
      · rw [← a'.2] at b; exact absurd a'.1 b
      · rw [a'.2]; exact b
    exact hcl.keep' k _ _ hnk (by simp [upd_apply])
  · intro a
    have a' : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa [upd_apply] using a
    exact lends_carry (old.hop2 ⟨⟨by omega, by omega⟩, a'⟩) k _ _ hnk (by simp [upd_apply]) rfl

set_option maxRecDepth 100000 in
theorem un_at_61 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 61) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  split <;> rename_i hb
  · have h0 : (s.cpu k).l "o" = 0 := by simpa using hb
    simp only [upd_same]; u_split
    · intro _
      exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl
    · intro _; exact h0
    · intro a
      have a' : (s.cpu k).l "x" = (s.cpu k).l "l" := by simpa [h0] using a
      exact (old.clrx (Or.inl ⟨⟨by omega, by omega⟩, h0, a'⟩)).keep k _ _ (fun x => absurd x hnk)
    · intro a
      have a' : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using a
      exact lends_carry (old.hop2 ⟨⟨by omega, by omega⟩, a'⟩) k _ _ hnk rfl rfl
  · have h0 : (s.cpu k).l "o" ≠ 0 := by simpa using hb
    simp only [upd_same]; u_split
    · intro _
      exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl
    · intro a; exfalso; simp [h0] at a

set_option maxRecDepth 100000 in
theorem un_at_62 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 62) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have h0 := old.o62 hp
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  · intro _
    exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ (by simp [upd_apply]) rfl
  · intro a
    have a' : s.g "inh" ((s.cpu k).l "x") = 0 := by simpa [upd_apply] using a
    have hcl : Clr s ((s.cpu k).l "x") := by
      by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
      · exact old.clrx (Or.inl ⟨⟨by omega, by omega⟩, h0, e⟩)
      · exact (old.hop2 ⟨⟨by omega, by omega⟩, e⟩).elim (fun b => absurd a' b) id
    exact hcl.keep' k _ _ hnk (by simp [upd_apply])

set_option maxRecDepth 100000 in
theorem un_at_64 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 64) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  split <;> rename_i hb
  · have h0 : (s.cpu k).l "o" = 0 := by simpa using hb
    simp only [upd_same]; u_split
    · intro _
      exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl
    · intro _
      exact (old.clrx (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, h0⟩))).keep k _ _ (fun x => absurd x hnk)
  · simp only [upd_same]; u_split
    intro _
    exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl

set_option maxRecDepth 100000 in
theorem un_at_69 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 69) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hne := hlk.xNe2 (by omega)
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  · intro _
    exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl
  · intro a; exfalso; simp [hne] at a

set_option maxRecDepth 100000 in
theorem un_at_140 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 140) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hop := hck.oPos (by omega)
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  intro a; exfalso; simp [hop] at a

set_option maxRecDepth 100000 in
theorem un_at_154 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 154) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hop := hck.oPos (by omega)
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  intro a; exfalso; simp [hop] at a

set_option maxRecDepth 100000 in
theorem un_at_161 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 161) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hop := hck.oPos (by omega)
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  intro a; exfalso; simp [hop] at a

set_option maxRecDepth 100000 in
theorem un_at_164 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 164) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hx2 := hlk.xL2 hp
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  · intro _
    exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl
  · intro _
    exact lends_carry (old.hop1 ⟨by omega, by omega⟩) k _ _ hnk hx2 rfl

set_option maxRecDepth 100000 in
theorem un_at_203 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 203) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split

set_option maxRecDepth 100000 in
theorem un_at_204 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 204) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hb4 := old.bq4 (Or.inl ⟨by omega, by omega⟩)
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  intro _ a; simpa [upd_apply] using hb4 (by simpa [upd_apply] using a)

set_option maxRecDepth 100000 in
theorem un_at_211 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 211) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hw := old.wPos (by omega)
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  · intro _ a; exfalso
    have : (s.cpu k).l "w" = 0 := by simpa [upd_apply] using a
    omega
  · intro _; simpa [upd_apply] using hw

set_option maxRecDepth 100000 in
theorem un_at_214 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 214) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hb4 := old.bq4 (Or.inr ⟨by omega, by omega⟩)
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  intro _ a; simpa [upd_apply] using hb4 (by simpa [upd_apply] using a)

set_option maxRecDepth 100000 in
theorem un_at_216 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 216) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hsc := hlk.popped (by omega)
  have hb4 := old.bq4 (Or.inr ⟨by omega, by omega⟩)
  have hl0 := (hik.relL (by omega)).2
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  split <;> rename_i hb
  · have hne : (s.cpu k).l "wk" ≠ 0 := by simpa using hb
    simp only [upd_same]; u_split
    intro _; exact hne
  · have h0 : (s.cpu k).l "wk" = 0 := by simpa using hb
    simp only [upd_same]; u_split
    intro _
    exact none_enrolled hI h hl0 hsc (by rw [hb4 h0]; omega)

set_option maxRecDepth 100000 in
theorem un_at_218 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 218) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hwk := old.wkPos (Or.inl ⟨by omega, by omega⟩)
  refine h.wtable hI hC hL k v (by omega) (by rw [hp]; rfl) ?_
  step_simp hp prog0_eq
  simp only [upd_same]; u_split
  intro a; exfalso; simp [hwk] at a

set_option maxRecDepth 100000 in
theorem un_at_25 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 25) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog0_eq
  by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [h0, ↓reduceIte]
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (fun y a => Or.inl ?_) (by u_k) (by u_w0)
      (by u_split)
    have : y ≠ (s.cpu k).l "l" := fun e => a (by rw [e]; exact h0)
    simpa [Store.set_def, this] using a
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w0) ?_
    u_split
    intro _
    exact Or.inl (by simpa [upd_apply] using h0)

set_option maxRecDepth 100000 in
theorem un_at_58 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 58) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog0_eq
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1) ?_
  u_split
  intro _
  exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ (by simp [upd_apply]) rfl

set_option maxRecDepth 100000 in
theorem un_at_59 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 59) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog0_eq
  split <;> rename_i hb
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1) ?_
    u_split
    · intro _
      exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl
    · intro a
      have a' : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using a
      exact lends_carry (old.hop2 ⟨⟨by omega, by omega⟩, a'⟩) k _ _ hnk rfl rfl
  · exfalso; simp at hb

set_option maxRecDepth 100000 in
theorem un_at_65 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 65) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hcl := old.clrx (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  step_simp hp prog0_eq
  split <;> rename_i hb
  · refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1) ?_
    u_split
    · intro _
      exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl
    · intro _; exact hcl.keep k _ _ (fun x => absurd x hnk)
  · have he : (s.cpu k).l "x" = (s.cpu k).l "l" := by simpa using hb
    refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (fun b a => Or.inl ?_) ?_
    · unfold unWin at a ⊢; simp at a ⊢; omega
    · u_split
      · intro _
        exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl
      · intro _; exact hcl.keep k _ _ (fun x => absurd x hnk)

set_option maxRecDepth 100000 in
theorem un_at_70 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 70) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog0_eq
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (fun b a => ?_) ?_
  · have hb : (s.cpu k).l "x" = b ∧ (s.cpu k).l "x" = (s.cpu k).l "l" := by unfold unWin at a; omega
    obtain ⟨r, r1, r2⟩ := old.clrx (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hb.2⟩))))
    exact Or.inr (Or.inr (Or.inr ⟨r, fun e => by rw [e] at r1; exact hnk r1, r1, by rw [r2]; exact hb.1⟩))
  · u_split
    intro a
    have a' : (s.cpu k).l "x" = (s.cpu k).l "l" := by
      simp at a; exact a.1
    exact (old.clrx (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, a'⟩))))).keep k _ _ (fun x => absurd x hnk)

set_option maxRecDepth 100000 in
theorem un_at_162 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hN : Cnt s)
    (h : Un s) (hp : (s.cpu k).pc = 162) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hple := hck.pLe (by omega)
  have hrb := (hN.cpu k).rB (by omega)
  have hoo := hlk.oOn (Or.inr (Or.inr hp))
  have hl2 := hik.l2Pos (by omega)
  have hh1 : s.g "inh" ((s.cpu k).l "l2") ≠ 0 ∨ Clr s ((s.cpu k).l "l2") := by
    rcases h.lends _ _ hl2 hoo with a | a | ⟨c2, a⟩
    · exact Or.inl a
    · exact Or.inr a
    · exfalso
      have e := hI.chains.one c2 k _ (unWin_holds a) (holds_l2 (Or.inr (Or.inr (Or.inl hp))))
      rw [e] at a; unfold unWin at a; omega
  step_simp hp prog0_eq
  refine h.frame hI hC hL k _ _ (fun t => ?_) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w0) ?_
  · by_cases e : t = (s.cpu k).l "o"
    · simp [Store.set_def, e]; omega
    · simpa [Store.set_def, e] using h.tpB t
  · u_split
    · intro _
      exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ (by simp [upd_apply]) (by funext y; simp [Store.set_def])
    · intro _
      exact lends_carry hh1 k _ _ hnk (by simp [upd_apply]) (by funext y; simp [Store.set_def])

set_option maxRecDepth 100000 in
theorem un_at_219 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hp : (s.cpu k).pc = 219) : Un (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  have hid := hI.ids k
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog0_eq
  split <;> rename_i hb
  · have hne : (s.cpu k).l "wk" ≠ 0 := by simpa using hb
    refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w1) ?_
    u_split
    intro _; exact hne
  · have h0 : (s.cpu k).l "wk" = 0 := by simpa using hb
    have hno := old.noEnr ⟨hp, h0⟩
    refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k)
      (fun b a => Or.inr (Or.inr (Or.inl ?_))) (by u_split)
    have hb' : (s.cpu k).l "l" = b := by unfold unWin at a; omega
    rw [← hb']; exact hno

theorem un_at_117 (hC : Cov s) (hp : (s.cpu k).pc = 117) : False :=
  (hC.cpu k).never (Or.inl ⟨by omega, by omega⟩)

theorem un_at_32 (hI : Inv s) (hp : (s.cpu k).pc = 32) : False := by
  have := (hI.cpu k).dead; omega

/-! ## `leave`, the initial state, and every step -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem un_step_0_59 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hN : Cnt s)
    (h : Un s) (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 59) :
    Un (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 59 with hp
  · omega
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 0
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 1
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 2
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 3
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 4
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 5
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 6
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 7
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 8
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 9
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 10
  · exact un_at_11 hI hC hL h hp   -- 11
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 12
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 13
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 14
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 15
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 16
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 17
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 18
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 19
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 20
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 21
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 22
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 23
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 24
  · exact un_at_25 hI hC hL h hp   -- 25
  · exact un_at_26 hI hC hL h hp   -- 26
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 27
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 28
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 29
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 30
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 31
  · exact (un_at_32 hI hp).elim   -- 32
  · exact un_at_33 hI hC hL h hp   -- 33
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 34
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 35
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 36
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 37
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 38
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 39
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 40
  · exact un_at_41 hI hC hL h hp   -- 41
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 42
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 43
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 44
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 45
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 46
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 47
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 48
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 49
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 50
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 51
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 52
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 53
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 54
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 55
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 56
  · exact un_at_57 hI hC hL hN h hp   -- 57
  · exact un_at_58 hI hC hL h hp   -- 58
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem un_step_59_99 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hlo : 59 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) :
    Un (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 59 .. 99 with hp
  · omega
  · exact un_at_59 hI hC hL h hp   -- 59
  · exact un_at_60 hI hC hL h hp   -- 60
  · exact un_at_61 hI hC hL h hp   -- 61
  · exact un_at_62 hI hC hL h hp   -- 62
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 63
  · exact un_at_64 hI hC hL h hp   -- 64
  · exact un_at_65 hI hC hL h hp   -- 65
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 66
  · exact un_at_67 hI hC hL h hp   -- 67
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 68
  · exact un_at_69 hI hC hL h hp   -- 69
  · exact un_at_70 hI hC hL h hp   -- 70
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 71
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 72
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 73
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 74
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 75
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 76
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 77
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 78
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 79
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 80
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 81
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 82
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 83
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 84
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 85
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 86
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 87
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 88
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 89
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 90
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 91
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 92
  · exact un_at_93 hI hC hL h hp   -- 93
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 94
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 95
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 96
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 97
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 98
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem un_step_99_140 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hlo : 99 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 140) :
    Un (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 99 .. 140 with hp
  · omega
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 99
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 100
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 101
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 102
  · exact un_at_103 hI hC hL h hp   -- 103
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 104
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 105
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 106
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 107
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 108
  · exact un_at_109 hI hC hL h hp   -- 109
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 110
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 111
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 112
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 113
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 114
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 115
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 116
  · exact (un_at_117 hC hp).elim   -- 117
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 118
  · exact un_at_119 hI hC hL h hp   -- 119
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 120
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 121
  · exact un_at_122 hI hC hL h hp   -- 122
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 123
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 124
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 125
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 126
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 127
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 128
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 129
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 130
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 131
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 132
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 133
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 134
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 135
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 136
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 137
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 138
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem un_step_140_200 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hN : Cnt s) (hI' : Inv (step prog0 s k v))
    (h : Un s) (hlo : 140 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 200) :
    Un (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 200 with hp
  · omega
  · exact un_at_140 hI hC hL h hp   -- 140
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 141
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 142
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 143
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 144
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 145
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 146
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 147
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 148
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 149
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 150
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 151
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 152
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 153
  · exact un_at_154 hI hC hL h hp   -- 154
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 155
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 156
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 157
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 158
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 159
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 160
  · exact un_at_161 hI hC hL h hp   -- 161
  · exact un_at_162 hI hC hL hN h hp   -- 162
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 163
  · exact un_at_164 hI hC hL h hp   -- 164
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 165
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 166
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 167
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 168
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 169
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 170
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 171
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 172
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 173
  · exact un_at_174 hI hC hL h hp   -- 174
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 175
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 176
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 177
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 178
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 179
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 180
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 181
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 182
  · exact un_at_183 hI hC hL h hp   -- 183
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 184
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 185
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 186
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 187
  · exact un_at_188 hI hC hL hI' h hp   -- 188
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 189
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 190
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 191
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 192
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 193
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 194
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 195
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 196
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 197
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 198
  · exact un_at_199 hI hC hL h hp   -- 199
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem un_step_200_259 (hI : Inv s) (hC : Cov s) (hL : Lvl s)
    (h : Un s) (hlo : 200 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 259) :
    Un (step prog0 s k v) := by
  pc_cases (s.cpu k).pc : 200 .. 259 with hp
  · omega
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 200
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 201
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 202
  · exact un_at_203 hI hC hL h hp   -- 203
  · exact un_at_204 hI hC hL h hp   -- 204
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 205
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 206
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 207
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 208
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 209
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 210
  · exact un_at_211 hI hC hL h hp   -- 211
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 212
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 213
  · exact un_at_214 hI hC hL h hp   -- 214
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 215
  · exact un_at_216 hI hC hL h hp   -- 216
  · exact un_at_217 hI hC hL h hp   -- 217
  · exact un_at_218 hI hC hL h hp   -- 218
  · exact un_at_219 hI hC hL h hp   -- 219
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 220
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 221
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 222
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 223
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 224
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 225
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 226
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 227
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 228
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 229
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 230
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 231
  · exact un_at_232 hI hC hL h hp   -- 232
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 233
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 234
  · exact un_at_235 hI hC hL h hp   -- 235
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 236
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 237
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 238
  · exact un_at_239 hI hC hL h hp   -- 239
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 240
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 241
  · exact un_at_242 hI hC hL h hp   -- 242
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 243
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 244
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 245
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 246
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 247
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 248
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 249
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 250
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 251
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 252
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 253
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 254
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 255
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 256
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 257
  · exact h.table hI hC hL k v (by omega) (by rw [hp]; rfl) (by rw [hp]; rfl)   -- 258
  · omega

/-- **The invariant across a step of `prog0`**, given the first of
the state after (for the one step that enters a chain's section
from a clearing, 188). -/
theorem un_step (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hN : Cnt s) (hI' : Inv (step prog0 s k v))
    (h : Un s) : Un (step prog0 s k v) := by
  have hmax := (hI.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 59
  · exact un_step_0_59 hI hC hL hN h (by omega) h1
  by_cases h2 : (s.cpu k).pc < 99
  · exact un_step_59_99 hI hC hL h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 140
  · exact un_step_99_140 hI hC hL h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 200
  · exact un_step_140_200 hI hC hL hN hI' h (by omega) h4
  · exact un_step_200_259 hI hC hL h (by omega) (by omega)

/-- The walk's end at the count's comparison: the walker is in no
window and keeps `busy`. -/
theorem un_leave (hI : Inv s) (hC : Cov s) (hL : Lvl s) (h : Un s) (k : Fin n)
    (hp : (s.cpu k).pc = 151) : Un (leave s k) := by
  have old := h.cpu k
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  show Un { g := s.g, cpu := upd s.cpu k { s.cpu k with pc := 152 }, ctx := s.ctx }
  refine h.frame hI hC hL k _ _ (by u_tp) (by u_on) (by u_inh) (by u_own) (by u_k) (by u_w0) ?_
  u_split
  intro _
  exact busy_carry old (Or.inr ⟨by omega, by omega⟩) _ _ rfl rfl

theorem un_init : Un (init n) :=
  ⟨fun t => by simp [init], fun c => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [init],
    fun b t hb ht => by simp [init] at ht; omega⟩

end Concurrency.LendWalk2.Base

namespace Concurrency.LendWalk2
open Model

variable {n : Nat} {s : Sys n}

/-! ## Of the walk with the count -/

/-- **The sixth invariant**, of every state the walk reaches, seen:
kept by `prog0`'s steps and by `leave`. -/
theorem un_reach (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Base.Un (seen s) :=
  (seen_reach (P := fun t => Four t ∧ Base.Un t) ⟨four_init hn, Base.un_init⟩
    (fun _ k v hP => ⟨hP.1.step k v,
      Base.un_step hP.1.inv hP.1.cov hP.1.lvl hP.1.cnt (hP.1.step k v).inv hP.2⟩)
    (fun _ k hP hp => ⟨hP.1.leave k hp, Base.un_leave hP.1.inv hP.1.cov hP.1.lvl hP.2 k hp⟩) h).2

/-- **(3) A lock with a thread enrolled on it lends, or is being
worked on.** Its turnstile lends; or a releaser of it stands between
its clear of the owner word and the lock's chain lock; or a CPU
holding its chain is in a window (`Base.unWin`). -/
theorem lends_or_busy (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat) (hb : b ≠ 0)
    (t : Nat) (ht : s.g "on" t = b) :
    s.g "inh" b ≠ 0 ∨ Base.Clr (seen s) b ∨ ∃ c : Fin n, Base.unWin (seenC (s.cpu c)) b := by
  have := (un_reach hn h).lends b t hb (by rw [seen_on]; exact ht)
  rw [seen_inh] at this; exact this

/-- **With no chain lock held on `b` and no releaser of `b`
clearing**, a thread enrolled on `b` means b's turnstile lends. -/
theorem quiet_lends (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (s.cpu c)) b)
    (hc : ∀ c : Fin n, ¬ (Base.clearing (seenC (s.cpu c)) ∧ (s.cpu c).l "l" = b))
    (t : Nat) (ht : s.g "on" t = b) : s.g "inh" b ≠ 0 := by
  rcases lends_or_busy hn h b hb t ht with a | ⟨c, c1, c2⟩ | ⟨c, a⟩
  · exact a
  · exact absurd ⟨c1, by rw [seen_cpu, seenC_lv] at c2; exact c2⟩ (hc c)
  · exact absurd (Base.unWin_holds a) (hq c)

/-- **The cover with no chain lock held, whole** (PLAN.md, B1's row):
with no chain lock held on `b` and no releaser of `b` clearing, if a
thread is asleep on `b` then b's turnstile lends, and the thread it
lends to has an effective priority (lend.lean's `best`, from any
base) at least as good as that sleeper's level. -/
theorem cover_whole (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (s.cpu c)) b)
    (hc : ∀ c : Fin n, ¬ (Base.clearing (seenC (s.cpu c)) ∧ (s.cpu c).l "l" = b))
    (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ seenPc (s.cpu k).pc) (hhi : seenPc (s.cpu k).pc ≤ 174) (base : Nat) :
    s.g "inh" b ≠ 0 ∧
    Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tpri" (k.val + 1) := by
  have hl := quiet_lends hn h b hb hq hc _ hon
  exact ⟨hl, quiet_covers hn h b hb hq hl k hon hlo hhi base⟩

/-! ## Under x86-TSO

The walk has no plain store, so a state x86-TSO reaches is a state SC
reaches (`ReachT_storeFree`). -/

theorem un_reach_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    Base.Un (seen T.toSC) :=
  un_reach hn (ReachT_storeFree prog_storeFree h).1

theorem lends_or_busy_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (b : Nat)
    (hb : b ≠ 0) (t : Nat) (ht : T.toSC.g "on" t = b) :
    T.toSC.g "inh" b ≠ 0 ∨ Base.Clr (seen T.toSC) b ∨
    ∃ c : Fin n, Base.unWin (seenC (T.toSC.cpu c)) b :=
  lends_or_busy hn (ReachT_storeFree prog_storeFree h).1 b hb t ht

theorem quiet_lends_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (b : Nat)
    (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (T.toSC.cpu c)) b)
    (hc : ∀ c : Fin n, ¬ (Base.clearing (seenC (T.toSC.cpu c)) ∧ (T.toSC.cpu c).l "l" = b))
    (t : Nat) (ht : T.toSC.g "on" t = b) : T.toSC.g "inh" b ≠ 0 :=
  quiet_lends hn (ReachT_storeFree prog_storeFree h).1 b hb hq hc t ht

theorem cover_whole_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (b : Nat)
    (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Base.Holds (seenC (T.toSC.cpu c)) b)
    (hc : ∀ c : Fin n, ¬ (Base.clearing (seenC (T.toSC.cpu c)) ∧ (T.toSC.cpu c).l "l" = b))
    (k : Fin n) (hon : T.toSC.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ seenPc (T.toSC.cpu k).pc) (hhi : seenPc (T.toSC.cpu k).pc ≤ 174) (base : Nat) :
    T.toSC.g "inh" b ≠ 0 ∧
    Concurrency.Lend.best T.toSC.g (T.toSC.g "inh" b) base ≤ T.toSC.g "tpri" (k.val + 1) :=
  cover_whole hn (ReachT_storeFree prog_storeFree h).1 b hb hq hc k hon hlo hhi base

/-- info: 'Concurrency.LendWalk2.un_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms un_reach
/-- info: 'Concurrency.LendWalk2.lends_or_busy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_or_busy
/-- info: 'Concurrency.LendWalk2.quiet_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quiet_lends
/-- info: 'Concurrency.LendWalk2.cover_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_whole
/-- info: 'Concurrency.LendWalk2.cover_whole_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_whole_tso

end Concurrency.LendWalk2
