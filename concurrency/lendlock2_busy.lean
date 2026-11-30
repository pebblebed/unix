-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_none
import concurrency.lendlock2_cover

/-!
# concurrency/lendlock2_busy.lean

A lock with sleepers lends, of concurrency/lendlock2.lean's listing
(PLAN.md, "G8f"): lend_walk2_lends.lean's `Un` carried to this
listing, a layer on the cover's (concurrency/lendlock2_cover.lean),
the candidates' and the flag's. Of every state the listing reaches
on at most MAX_CPUS CPUs (`n ≤ MAX_CPUS`), under SC.

  `lends_or_busy`  Of every lock `b` with a thread enrolled on it:
                   b's record lends; or a releaser of `b` stands
                   between its clear of the owner word and b's chain
                   lock, bound for the chain (`Clr`); or a CPU
                   holding b's chain is in a window (`unWin`): a
                   blocker of `b` not yet at its walk (46 to 90), a
                   walk standing at `b` that has not lent (92 to
                   156), a releaser of `b` that has not lent to the
                   thread it popped (274 to 343 and 346 to 350).
  `quiet_lends`    So with no chain lock held on `b` and no releaser
                   of `b` clearing, a thread enrolled on `b` means
                   b's record lends.

What is not the family's, and why.

(1) `clearing`. The family's release always takes the chain lock,
and its releaser is clearing from its clear of the owner word to its
serve. Here the release returns by its fast path when the flag reads
0 (258 to 259), with no wake and no lend. So a releaser is clearing
at 257, at 258 only with the flag read as set, and from 266 to 273;
and that a releaser some clause rests on does read the flag as set
is the flag's: the blocker that rests on it set the flag under the
chain it holds (lendlock2_inv.lean's `flagOuter`), a lock a walk has
hopped to is flagged (lendlock2_flag.lean's `hopFlag`; `hop1` here
carries the flag from the walk's read of where its thread sleeps),
and a lock with a thread enrolled is flagged (`waiters_flagged`).
`Un.frame`'s `kK` has the flag read as clear as a third way out of
clearing, on which nothing rests.

(2) A release that pops nobody, or the last sleeper, or whose second
scan finds no level, lends to nobody and leaves no window behind.
The family reads that nobody is then enrolled from its pop's scan of
the threads. Here the pop reads the queue: it is
concurrency/lendlock2_none.lean's `none_at`, from the view of the
queue and the scan's loop invariant (`relDone` is the clause that
keeps it to the release of the chain).

(3) The family's `hop1` is of the walk's last two instructions at a
hop; here it is from the walk's second read of where its thread
sleeps (194), which is where the listing learns that the thread is
enrolled on the hop's lock, and it holds the hop's chain throughout.

The step is the family's shape: `Un.frame`, two tables of the text
(`uOKc`, the CPU's clauses; `uOKw`, the four words and the windows)
and a case each for the rest.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock2
open Model

variable {n : Nat} {s : Sys n}

/-! ## The invariant -/

/-- Cleared the owner word of `l`, bound for the chain and not yet
served: the read of the flag, the flag read as set, the acquire. -/
def clearing (c : Cpu) : Prop :=
  c.pc = 257 ∨ (c.pc = 258 ∧ c.l "w" ≠ 0) ∨ (261 ≤ c.pc ∧ c.pc ≤ 273)

/-- A releaser of `b` is between its clear of the owner word and b's
chain lock. -/
def Clr (s : Sys n) (b : Nat) : Prop := ∃ c : Fin n, clearing (s.cpu c) ∧ (s.cpu c).l "l" = b

/-- CPU `c`, holding b's chain, has not finished what leaves b's
record lending: a blocker of `b` not yet at its walk, a walk standing
at `b` that has not lent, a releaser of `b` that has not lent to the
thread it popped. -/
def unWin (c : Cpu) (b : Nat) : Prop :=
  (46 ≤ c.pc ∧ c.pc ≤ 91 ∧ c.l "l" = b) ∨
  (92 ≤ c.pc ∧ c.pc ≤ 156 ∧ c.l "x" = b ∧ (c.l "x" = c.l "l" ∨ c.pc ≤ 99 ∨ 104 ≤ c.pc)) ∨
  (((274 ≤ c.pc ∧ c.pc ≤ 343) ∨ (346 ≤ c.pc ∧ c.pc ≤ 350)) ∧ c.l "l" = b)

/-- The per-CPU clauses (the header). `clr b` is `Clr s b`. -/
structure UcOK (g : Store) (clr : Nat → Prop) (c : Cpu) : Prop where
  /-- A blocker past its second compare-and-swap, its chain held: its
  lock has an owner (itself, if it won), or a releaser of it is
  clearing. -/
  busy : (c.pc = 41 ∨ (46 ≤ c.pc ∧ c.pc ≤ 236)) → g "owner" (c.l "l") ≠ 0 ∨ clr (c.l "l")
  /-- The walk reads the record only of a lock it found free. -/
  o95 : c.pc = 95 → c.l "o" = 0
  /-- A walk that found neither owner nor thread lent to: a releaser
  of the lock it stands at is clearing. -/
  clrxA : (94 ≤ c.pc ∧ c.pc ≤ 95) → c.l "o" = 0 → c.l "x" = c.l "l" → clr (c.l "x")
  clrxB : (96 ≤ c.pc ∧ c.pc ≤ 97) → c.l "o" = 0 → clr (c.l "x")
  clrxC : (98 ≤ c.pc ∧ c.pc ≤ 99) → clr (c.l "x")
  clrxD : c.pc = 102 → c.l "x" = c.l "l" → clr (c.l "x")
  clrxE : (232 ≤ c.pc ∧ c.pc ≤ 236) → c.l "x" = c.l "l" → c.l "o" = 0 → clr (c.l "x")
  /-- The chain let go at 99 was a hop's. -/
  dropped : (100 ≤ c.pc ∧ c.pc ≤ 101) → c.l "x" ≠ c.l "l"
  /-- A walk that holds the next lock's chain and has read its thread
  as asleep there (at the same epoch): that lock's record lends or a
  releaser of it is clearing, and its flag is set. -/
  hop1A : (194 ≤ c.pc ∧ c.pc ≤ 195) → c.l "ml" = c.l "l2" →
    (if c.pc = 194 then g "ep" (c.l "o") = c.l "e0" else c.l "e1" = c.l "e0") →
    (g "inh" (c.l "l2") ≠ 0 ∨ clr (c.l "l2")) ∧ g "waiters" (c.l "l2") = 1
  hop1B : ((200 ≤ c.pc ∧ c.pc ≤ 203) ∨ (206 ≤ c.pc ∧ c.pc ≤ 230)) → (g "inh" (c.l "l2") ≠ 0 ∨
    clr (c.l "l2")) ∧ g "waiters" (c.l "l2") = 1
  /-- and arrived there. -/
  hop2 : (c.pc = 231 ∨ (92 ≤ c.pc ∧ c.pc ≤ 95)) → c.l "x" ≠ c.l "l" → g "inh" (c.l "x") ≠ 0 ∨
    clr (c.l "x")
  /-- A release refused by the record, or done lending: it lends. -/
  relLent : ((344 ≤ c.pc ∧ c.pc ≤ 345) ∨ (351 ≤ c.pc ∧ c.pc ≤ 360)) → g "inh" (c.l "l") ≠ 0
  /-- A release past its wake: the record lends, or no thread is
  enrolled on the lock. -/
  relDone : (361 ≤ c.pc ∧ c.pc ≤ 369) → g "inh" (c.l "l") ≠ 0 ∨ ∀ τ, g "on" τ ≠ c.l "l"

/-- **The invariant.** -/
structure Un (s : Sys n) : Prop where
  cpu : ∀ c, UcOK s.g (Clr s) (s.cpu c)
  lends : ∀ b t, b ≠ 0 → s.g "on" t = b →
    s.g "inh" b ≠ 0 ∨ Clr s b ∨ ∃ c : Fin n, unWin (s.cpu c) b

/-! ## Who holds what -/

theorem unWin_holds (hI : Inv s) (hK : Claim s) {c : Fin n} {b : Nat} (h : unWin (s.cpu c) b) :
    Holds (s.cpu c) (s.g "cls" b + 1) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h3⟩
  · rw [← h3]; exact outHolds hI (by unfold outerP; omega)
  · by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
    · rw [← h3, e]; exact outHolds hI (by unfold outerP; omega)
    · have h5 : (s.cpu c).pc ≤ 99 ∨ 104 ≤ (s.cpu c).pc := h4.resolve_left e
      have hch : (s.cpu c).l "ch" ≠ 0 := fun hz => e ((hK.cpu c).xOwn (by omega) hz)
      rw [← h3]
      exact hopHolds hK (by unfold hopOldP; omega) hch
  · rw [← h3]; exact relHolds hI (by unfold relP; omega)

theorem out_holds (hI : Inv s) {c : Fin n}
    (h : (s.cpu c).pc = 41 ∨ (46 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236)) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) :=
  outHolds hI (by unfold outerP; omega)

/-- The lock a `clrx` clause speaks of is one whose chain its CPU
holds, and whose flag is set. -/
theorem clrx_holds (hI : Inv s) (hK : Claim s) {c : Fin n}
    (h : ((94 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 95) ∧ (s.cpu c).l "x" = (s.cpu c).l "l") ∨
      (96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 99) ∨
      ((s.cpu c).pc = 102 ∧ (s.cpu c).l "x" = (s.cpu c).l "l") ∨
      ((232 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236) ∧ (s.cpu c).l "x" = (s.cpu c).l "l")) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
  by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
  · rw [e]; exact outHolds hI (by unfold outerP; omega)
  · have hch : (s.cpu c).l "ch" ≠ 0 := fun hz => e ((hK.cpu c).xOwn (by omega) hz)
    exact hopHolds hK (by unfold hopOldP; omega) hch

theorem clrx_flag (hI : Inv s) (hK : Claim s) (hF : FInv s) {c : Fin n}
    (h : ((94 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 95) ∧ (s.cpu c).l "x" = (s.cpu c).l "l") ∨
      (96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 99) ∨
      ((s.cpu c).pc = 102 ∧ (s.cpu c).l "x" = (s.cpu c).l "l") ∨
      ((232 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236) ∧ (s.cpu c).l "x" = (s.cpu c).l "l")) :
    s.g "waiters" ((s.cpu c).l "x") = 1 := by
  by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
  · rw [e]; exact (hI.cpu c).flagOuter (Or.inr (by omega))
  · have hch : (s.cpu c).l "ch" ≠ 0 := fun hz => e ((hK.cpu c).xOwn (by omega) hz)
    exact (hF.cpu c).hopFlag (by unfold hopOldP; omega) hch

theorem hop1A_holds (hK : Claim s) {c : Fin n}
    (h : 194 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 195)
    (hm : (s.cpu c).l "ml" = (s.cpu c).l "l2")
    (he : if (s.cpu c).pc = 194 then s.g "ep" ((s.cpu c).l "o") = (s.cpu c).l "e0"
          else (s.cpu c).l "e1" = (s.cpu c).l "e0") :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l2") + 1) ∧ s.g "gets" ((s.cpu c).l "l2") % 2 = 0 := by
  by_cases hp : (s.cpu c).pc = 194
  · simp only [hp, ↓reduceIte] at he
    have hml := (hK.cpu c).mlK hp hm he
    exact ⟨Or.inr (Or.inl ⟨by unfold hopNewP; omega, hml.2.1.symm⟩), hml.2.2⟩
  · have hp5 : (s.cpu c).pc = 195 := by omega
    simp only [hp, ↓reduceIte] at he
    have he1 := (hK.cpu c).e1K hp5 hm he
    exact ⟨Or.inr (Or.inl ⟨by unfold hopNewP; omega, he1.2.1.symm⟩), he1.2.2⟩

theorem hop1B_holds (hK : Claim s) {c : Fin n}
    (h : (200 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 203) ∨ (206 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 230)) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l2") + 1) ∧ s.g "gets" ((s.cpu c).l "l2") % 2 = 0 := by
  have hpass := (hK.cpu c).passK h
  exact ⟨Or.inr (Or.inl ⟨by unfold hopNewP; omega, hpass.2.1.symm⟩), hpass.2.2⟩

theorem hop2_holds (hI : Inv s) (hK : Claim s) {c : Fin n}
    (h : (s.cpu c).pc = 231 ∨ (92 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 95))
    (e : (s.cpu c).l "x" ≠ (s.cpu c).l "l") :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
  have hch : (s.cpu c).l "ch" ≠ 0 := by
    rcases h with h1 | h2
    · exact (hI.cpu c).chPos (by omega)
    · exact fun hz => e ((hK.cpu c).xOwn (by omega) hz)
  exact hopHolds hK (by unfold hopOldP; omega) hch

theorem rel_holds (hI : Inv s) {c : Fin n} (h : 274 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 369) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) := relHolds hI h

/-! ## The frame -/

/-- **The invariant across a step.** -/
theorem Un.frame (h : Un s) (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s)
    (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hep : ∀ u, s.g "ep" u ≤ g' "ep" u)
    (hon : ∀ t, g' "on" t = s.g "on" t ∨ g' "on" t = 0 ∨
      (unWin c' (g' "on" t) ∧ Holds (s.cpu k) (s.g "cls" (g' "on" t) + 1)))
    (hinh : ∀ y, g' "inh" y = s.g "inh" y ∨
      (Holds (s.cpu k) (s.g "cls" y + 1) ∧ (g' "inh" y ≠ 0 ∨ unWin c' y)))
    (howner : ∀ y, s.g "owner" y ≠ 0 → g' "owner" y ≠ 0 ∨ (clearing c' ∧ c'.l "l" = y))
    (hfl : ∀ y, g' "waiters" y = s.g "waiters" y ∨ g' "waiters" y = 1 ∨
      Holds (s.cpu k) (s.g "cls" y + 1) ∨ s.g "gets" y % 2 = 1)
    (kK : clearing (s.cpu k) → (clearing c' ∧ c'.l "l" = (s.cpu k).l "l") ∨
      (unWin c' ((s.cpu k).l "l") ∧ ∀ c : Fin n, c ≠ k →
        ¬ Holds (s.cpu c) (s.g "cls" ((s.cpu k).l "l") + 1)) ∨
      s.g "waiters" ((s.cpu k).l "l") ≠ 1)
    (kW : ∀ b, unWin (s.cpu k) b → unWin c' b ∨ g' "inh" b ≠ 0 ∨ (∀ t, g' "on" t ≠ b) ∨
      ∃ c : Fin n, c ≠ k ∧ clearing (s.cpu c) ∧ (s.cpu c).l "l" = b)
    (kcpu : UcOK g' (Clr { g := g', cpu := upd s.cpu k c', ctx := ctx }) c') :
    Un { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  have ck : ∀ y, Clr s y → Clr { g := g', cpu := upd s.cpu k c', ctx := ctx } y ∨
      ((s.cpu k).l "l" = y ∧ unWin c' y ∧ ∀ c : Fin n, c ≠ k →
        ¬ Holds (s.cpu c) (s.g "cls" y + 1)) ∨
      s.g "waiters" y ≠ 1 := by
    intro y ⟨r, r1, r2⟩
    by_cases e : r = k
    · rw [e] at r1 r2
      rcases kK r1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | a1
      · exact Or.inl ⟨k, by show clearing (upd s.cpu k c' k); rw [upd_same]; exact a1,
          by show (upd s.cpu k c' k).l "l" = y; rw [upd_same, a2]; exact r2⟩
      · rw [r2] at a1 a2; exact Or.inr (Or.inl ⟨r2, a1, a2⟩)
      · rw [r2] at a1; exact Or.inr (Or.inr a1)
    · exact Or.inl ⟨r, by show clearing (upd s.cpu k c' r); rw [upd_ne _ _ _ _ e]; exact r1,
        by show (upd s.cpu k c' r).l "l" = y; rw [upd_ne _ _ _ _ e]; exact r2⟩
  have ckh : ∀ (c : Fin n) y, c ≠ k → Holds (s.cpu c) (s.g "cls" y + 1) → s.g "waiters" y = 1 →
      Clr s y → Clr { g := g', cpu := upd s.cpu k c', ctx := ctx } y := by
    intro c y hck hh hw a
    rcases ck y a with b | ⟨_, _, b⟩ | b
    · exact b
    · exact absurd hh (b c hck)
    · exact absurd hw b
  have win : ∀ y, unWin c' y → ∃ c : Fin n, unWin (upd s.cpu k c' c) y :=
    fun y a => ⟨k, by rw [upd_same]; exact a⟩
  refine ⟨fun c => ?_, fun b t hb ht => ?_⟩
  · show UcOK g' (Clr { g := g', cpu := upd s.cpu k c', ctx := ctx }) (upd s.cpu k c' c)
    by_cases e : c = k
    · rw [e, upd_same]; exact kcpu
    · rw [upd_ne _ _ _ _ e]
      have old := h.cpu c
      have hIc := hI.cpu c
      have hFc := hF.cpu c
      have inhk : ∀ y, Holds (s.cpu c) (s.g "cls" y + 1) → g' "inh" y = s.g "inh" y := fun y hh => by
        rcases hinh y with a | ⟨a, _⟩
        · exact a
        · exact absurd (hI.chains.one c k _ hh a) e
      have busy : ∀ (hr : (s.cpu c).pc = 41 ∨ (46 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236)),
          s.g "owner" ((s.cpu c).l "l") ≠ 0 ∨ Clr s ((s.cpu c).l "l") →
          g' "owner" ((s.cpu c).l "l") ≠ 0 ∨
            Clr { g := g', cpu := upd s.cpu k c', ctx := ctx } ((s.cpu c).l "l") := by
        intro hr a
        rcases a with b | b
        · rcases howner _ b with d | ⟨d1, d2⟩
          · exact Or.inl d
          · exact Or.inr ⟨k, by show clearing (upd s.cpu k c' k); rw [upd_same]; exact d1,
              by show (upd s.cpu k c' k).l "l" = _; rw [upd_same]; exact d2⟩
        · exact Or.inr (ckh c _ e (out_holds hI hr) (hIc.flagOuter (by omega)) b)
      have cx : ∀ (hr : (((94 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 95) ∧
            (s.cpu c).l "x" = (s.cpu c).l "l") ∨ (96 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 99) ∨
          ((s.cpu c).pc = 102 ∧ (s.cpu c).l "x" = (s.cpu c).l "l") ∨
          ((232 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236) ∧ (s.cpu c).l "x" = (s.cpu c).l "l"))),
          Clr s ((s.cpu c).l "x") →
          Clr { g := g', cpu := upd s.cpu k c', ctx := ctx } ((s.cpu c).l "x") :=
        fun hr a => ckh c _ e (clrx_holds hI hK hr) (clrx_flag hI hK hF hr) a
      have h1 : ∀ (hh : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l2") + 1))
            (hal : s.g "gets" ((s.cpu c).l "l2") % 2 = 0),
          (s.g "inh" ((s.cpu c).l "l2") ≠ 0 ∨ Clr s ((s.cpu c).l "l2")) ∧
            s.g "waiters" ((s.cpu c).l "l2") = 1 →
          (g' "inh" ((s.cpu c).l "l2") ≠ 0 ∨
              Clr { g := g', cpu := upd s.cpu k c', ctx := ctx } ((s.cpu c).l "l2")) ∧
            g' "waiters" ((s.cpu c).l "l2") = 1 := by
        intro hh hal ⟨a, w⟩
        refine ⟨?_, ?_⟩
        · rcases a with b | b
          · exact Or.inl (by rw [inhk _ hh]; exact b)
          · exact Or.inr (ckh c _ e hh w b)
        · rcases hfl ((s.cpu c).l "l2") with d | d | d | d
          · rw [d]; exact w
          · exact d
          · exact absurd (hI.chains.one c k _ hh d) e
          · omega
      refine ⟨fun a => busy a (old.busy a),
        old.o95, fun a ho hx => cx (Or.inl ⟨a, hx⟩) (old.clrxA a ho hx),
        fun a ho => cx (Or.inr (Or.inl (by omega))) (old.clrxB a ho),
        fun a => cx (Or.inr (Or.inl (by omega))) (old.clrxC a),
        fun a hx => cx (Or.inr (Or.inr (Or.inl ⟨a, hx⟩))) (old.clrxD a hx),
        fun a hx ho => cx (Or.inr (Or.inr (Or.inr ⟨a, hx⟩))) (old.clrxE a hx ho), old.dropped,
        fun a hm he => ?_, fun a => ?_,
        fun a hx => ?_, fun a => ?_, fun a => ?_⟩
      · have he0 : if (s.cpu c).pc = 194 then s.g "ep" ((s.cpu c).l "o") = (s.cpu c).l "e0"
            else (s.cpu c).l "e1" = (s.cpu c).l "e0" := by
          split <;> rename_i hp4
          · simp only [hp4, ↓reduceIte] at he
            have hle1 := hIc.e0le (by omega)
            have hle2 := hep ((s.cpu c).l "o")
            omega
          · simp only [hp4, ↓reduceIte] at he; exact he
        obtain ⟨hh, hal⟩ := hop1A_holds hK a hm he0
        exact h1 hh hal (old.hop1A a hm he0)
      · obtain ⟨hh, hal⟩ := hop1B_holds hK a
        exact h1 hh hal (old.hop1B a)
      · have hh := hop2_holds hI hK a hx
        have hch : (s.cpu c).l "ch" ≠ 0 := by
          rcases a with h1 | h2
          · exact (hI.cpu c).chPos (by omega)
          · exact fun hz => hx ((hK.cpu c).xOwn (by omega) hz)
        rcases old.hop2 a hx with b | b
        · exact Or.inl (by rw [inhk _ hh]; exact b)
        · exact Or.inr (ckh c _ e hh (hFc.hopFlag (by unfold hopOldP; omega) hch) b)
      · rw [inhk _ (rel_holds hI (c := c) (by omega))]; exact old.relLent a
      · have hh := rel_holds hI (c := c) (by omega)
        rcases old.relDone a with b | b
        · exact Or.inl (by rw [inhk _ hh]; exact b)
        · refine Or.inr (fun t ht => ?_)
          have hl := (hIc.relL (by omega)).2
          rcases hon t with d | d | ⟨_, d⟩
          · rw [d] at ht; exact b t ht
          · rw [d] at ht; exact hl ht.symm
          · rw [ht] at d; exact e (hI.chains.one c k _ hh d)
  · replace ht : g' "on" t = b := ht
    show g' "inh" b ≠ 0 ∨ Clr { g := g', cpu := upd s.cpu k c', ctx := ctx } b ∨
      ∃ c : Fin n, unWin (upd s.cpu k c' c) b
    rcases hon t with e | e | ⟨e, _⟩
    · rw [e] at ht
      rcases h.lends b t hb ht with a | a | ⟨c, a⟩
      · rcases hinh b with d | ⟨_, d | d⟩
        · exact Or.inl (by rw [d]; exact a)
        · exact Or.inl d
        · exact Or.inr (Or.inr (win b d))
      · rcases ck b a with d | ⟨_, d, _⟩ | d
        · exact Or.inr (Or.inl d)
        · exact Or.inr (Or.inr (win b d))
        · exact absurd (hWF t b ht hb) d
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

def ubusy (p : Nat) : Bool := p == 41 || rg 46 236 p
def uo95 (p : Nat) : Bool := p == 95
def uclrxA (p : Nat) : Bool := rg 94 95 p
def uclrxB (p : Nat) : Bool := rg 96 97 p
def uclrxC (p : Nat) : Bool := rg 98 99 p
def uclrxD (p : Nat) : Bool := p == 102
def uclrxE (p : Nat) : Bool := rg 232 236 p
def udropped (p : Nat) : Bool := rg 100 101 p
def uhop1A (p : Nat) : Bool := rg 194 195 p
def uhop1B (p : Nat) : Bool := rg 200 203 p || rg 206 230 p
def uhop2 (p : Nat) : Bool := p == 231 || rg 92 95 p
def urelLent (p : Nat) : Bool := rg 344 345 p || rg 351 360 p
def urelDone (p : Nat) : Bool := rg 361 369 p

/-- The instruction at `p` keeps its CPU's clauses, by its text: it
enters no clause's range and assigns no local a clause it stays in
reads. -/
def uOKc (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (ins.nextPcs p).all fun q =>
    stayOK ubusy ["l"] p q ins.def? &&
    stayOK uo95 ["o"] p q ins.def? &&
    stayOK uclrxA ["o", "x", "l"] p q ins.def? &&
    stayOK uclrxB ["o", "x"] p q ins.def? &&
    stayOK uclrxC ["x"] p q ins.def? &&
    stayOK uclrxD ["x", "l"] p q ins.def? &&
    stayOK uclrxE ["x", "l", "o"] p q ins.def? &&
    stayOK udropped ["x", "l"] p q ins.def? &&
    stayOK uhop1A ["ml", "l2", "o", "e0", "e1"] p q ins.def? &&
    stayOK uhop1B ["l2"] p q ins.def? &&
    stayOK uhop2 ["x", "l"] p q ins.def? &&
    stayOK urelLent ["l"] p q ins.def? &&
    stayOK urelDone ["l"] p q ins.def?

abbrev uK (p : Nat) : Prop := 261 ≤ p ∧ p ≤ 273
abbrev uW1 (p : Nat) : Prop := 46 ≤ p ∧ p ≤ 91
abbrev uW2 (p : Nat) : Prop := 92 ≤ p ∧ p ≤ 156
abbrev uW3 (p : Nat) : Prop := (274 ≤ p ∧ p ≤ 343) ∨ (346 ≤ p ∧ p ≤ 350)

/-- The instruction at `p` writes none of the four words the
invariant reads and leaves its CPU clearing if it was, and in the
window it was in. -/
def uOKw (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && ins.keepsW "inh" && ins.keepsW "owner" &&
  ins.keepsW "waiters" && p != 257 && p != 258 &&
  (ins.nextPcs p).all fun q =>
    decide (uK p → uK q ∧ ins.def? ≠ some "l") &&
    decide (uW1 p → uW1 q ∧ ins.def? ≠ some "l") &&
    decide (uW2 p → uW2 q ∧ ((p ≤ 99 ∨ 104 ≤ p) → (q ≤ 99 ∨ 104 ≤ q)) ∧ ins.def? ≠ some "x" ∧
      ins.def? ≠ some "l") &&
    decide (uW3 p → uW3 q ∧ ins.def? ≠ some "l")

/-- An instruction that passes `uOKc` keeps its CPU's clauses, in
the same memory and with the same releasers clearing. -/
theorem UcOK.keep {g : Store} {clr : Nat → Prop} {c c' : Cpu} {d : Option String}
    (h : UcOK g clr c)
    (hid : c'.id = c.id) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK ubusy ["l"] c.pc c'.pc d &&
      stayOK uo95 ["o"] c.pc c'.pc d &&
      stayOK uclrxA ["o", "x", "l"] c.pc c'.pc d &&
      stayOK uclrxB ["o", "x"] c.pc c'.pc d &&
      stayOK uclrxC ["x"] c.pc c'.pc d &&
      stayOK uclrxD ["x", "l"] c.pc c'.pc d &&
      stayOK uclrxE ["x", "l", "o"] c.pc c'.pc d &&
      stayOK udropped ["x", "l"] c.pc c'.pc d &&
      stayOK uhop1A ["ml", "l2", "o", "e0", "e1"] c.pc c'.pc d &&
      stayOK uhop1B ["l2"] c.pc c'.pc d &&
      stayOK uhop2 ["x", "l"] c.pc c'.pc d &&
      stayOK urelLent ["l"] c.pc c'.pc d &&
      stayOK urelDone ["l"] c.pc c'.pc d) = true) (h194 : c'.pc ≠ 194 ∧ c'.pc ≠ 195) : UcOK g clr c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k14⟩, k15⟩, k16⟩, k17⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq e0 e1 => ?_, fun hq e0 => ?_, fun hq => ?_,
    fun hq e0 => ?_, fun hq e0 e1 => ?_, fun hq => ?_, fun hq _ _ => by omega, fun hq => ?_,
    fun hq e0 => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := ubusy) k1
      (by simp only [ubusy, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [ubusy, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "l" (by simp))]
    exact h.busy (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := uo95) k2
      (by simp only [uo95, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [uo95, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp))]
    exact h.o95 (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := uclrxA) k3
      (by simp only [uclrxA, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [uclrxA, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))] at e0
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))] at e1
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.clrxA (by omega) e0 e1
  · obtain ⟨a1, a2⟩ := stay_sound (R := uclrxB) k4
      (by simp only [uclrxB, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [uclrxB, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "x" (by simp))] at e0
    simp only [hl _ (a2 "o" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.clrxB (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := uclrxC) k5
      (by simp only [uclrxC, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [uclrxC, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp))]
    exact h.clrxC (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := uclrxD) k6
      (by simp only [uclrxD, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [uclrxD, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.clrxD (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := uclrxE) k7
      (by simp only [uclrxE, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [uclrxE, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp))] at e1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp))]
    exact h.clrxE (by omega) e0 e1
  · obtain ⟨a1, a2⟩ := stay_sound (R := udropped) k8
      (by simp only [udropped, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [udropped, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.dropped (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := uhop1B) k14
      (by simp only [uhop1B, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [uhop1B, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "l2" (by simp))]
    exact h.hop1B (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := uhop2) k15
      (by simp only [uhop2, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [uhop2, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.hop2 (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := urelLent) k16
      (by simp only [urelLent, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [urelLent, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "l" (by simp))]
    exact h.relLent (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := urelDone) k17
      (by simp only [urelDone, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [urelDone, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "l" (by simp))]
    exact h.relDone (by omega)

/-- An instruction that passes `uOKw` leaves its CPU clearing if it
was, and in the window it was in. -/
theorem uw_of_ok {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (h : uOKw c.pc ins = true) :
    (clearing c → clearing (execInstr g c v ins).2 ∧ (execInstr g c v ins).2.l "l" = c.l "l") ∧
    ∀ b, unWin c b → unWin (execInstr g c v ins).2 b := by
  simp only [uOKw, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨-, h6⟩, h7⟩, hq⟩ := h
  obtain ⟨⟨⟨hK, hW1⟩, hW2⟩, hW3⟩ := hq _ (Wait.exec_pc_mem g c v ins)
  have hl : ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
    fun y hy => Wait.exec_keeps g c v hy
  refine ⟨fun a => ?_, fun b a => ?_⟩
  · have a' : 261 ≤ c.pc ∧ c.pc ≤ 273 := by unfold clearing at a; omega
    obtain ⟨x1, x2⟩ := hK a'
    exact ⟨Or.inr (Or.inr x1), hl _ x2⟩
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
  [40, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 174, 184, 193, 194, 195, 198, 199, 205, 230,
   288, 312, 341, 343, 347, 350, 360]

/-- The pcs that fail `uOKw`: a write of one of the four words, or a
window left. -/
def uwX : List Nat :=
  [18, 39, 40, 47, 56, 91, 92, 98, 99, 102, 127, 137, 143, 151, 153, 156, 256, 257, 258, 270, 282,
   288, 305, 312, 341, 343, 347, 350, 367, 405, 406]

set_option maxRecDepth 100000 in
theorem uc_tbl : allPcs progL.1 412 (fun p => ucX.contains p) uOKc = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem uw_tbl : allPcs progL.1 412 (fun p => uwX.contains p) uOKw = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem uc_no194 : ∀ p, p < 412 → ucX.contains p = false →
    (match progL.1[p]? with
    | some ins => (ins.nextPcs p).all (fun q => q != 194 && q != 195)
    | none => true) = true := by
  decide +kernel

/-- A releaser clearing stays one across a step of a CPU that stays
clearing if it was. -/
theorem Clr.keep {y : Nat} (a : Clr s y) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hk : clearing (s.cpu k) → clearing c' ∧ c'.l "l" = (s.cpu k).l "l") :
    Clr { g := g', cpu := upd s.cpu k c', ctx := ctx } y := by
  obtain ⟨r, r1, r2⟩ := a
  by_cases e : r = k
  · rw [e] at r1 r2
    obtain ⟨a1, a2⟩ := hk r1
    exact ⟨k, by show clearing (upd s.cpu k c' k); rw [upd_same]; exact a1,
      by show (upd s.cpu k c' k).l "l" = y; rw [upd_same, a2]; exact r2⟩
  · exact ⟨r, by show clearing (upd s.cpu k c' r); rw [upd_ne _ _ _ _ e]; exact r1,
      by show (upd s.cpu k c' r).l "l" = y; rw [upd_ne _ _ _ _ e]; exact r2⟩

/-- A CPU's clauses in another memory and with other releasers
clearing: each clause in force reads what it read. -/
theorem UcOK.mono {g : Store} {clr : Nat → Prop} {c : Cpu} (a : UcOK g clr c) (g' : Store)
    (clr' : Nat → Prop) (hclr : ∀ y, clr y → clr' y)
    (hep : c.pc = 194 → g' "ep" (c.l "o") = c.l "e0" → g "ep" (c.l "o") = c.l "e0")
    (hown : (c.pc = 41 ∨ (46 ≤ c.pc ∧ c.pc ≤ 236)) → g "owner" (c.l "l") ≠ 0 →
      g' "owner" (c.l "l") ≠ 0 ∨ clr' (c.l "l"))
    (hi1 : ((194 ≤ c.pc ∧ c.pc ≤ 195) ∨ (200 ≤ c.pc ∧ c.pc ≤ 203) ∨ (206 ≤ c.pc ∧ c.pc ≤ 230)) →
      g' "inh" (c.l "l2") = g "inh" (c.l "l2") ∧ g' "waiters" (c.l "l2") = g "waiters" (c.l "l2"))
    (hi2 : (c.pc = 231 ∨ (92 ≤ c.pc ∧ c.pc ≤ 95)) → g' "inh" (c.l "x") = g "inh" (c.l "x"))
    (hi3 : (344 ≤ c.pc ∧ c.pc ≤ 369) → g' "inh" (c.l "l") = g "inh" (c.l "l"))
    (hon : (361 ≤ c.pc ∧ c.pc ≤ 369) → g' "on" = g "on") : UcOK g' clr' c := by
  have h1 : ∀ (hr : (194 ≤ c.pc ∧ c.pc ≤ 195) ∨ (200 ≤ c.pc ∧ c.pc ≤ 203) ∨
        (206 ≤ c.pc ∧ c.pc ≤ 230)),
      (g "inh" (c.l "l2") ≠ 0 ∨ clr (c.l "l2")) ∧ g "waiters" (c.l "l2") = 1 →
      (g' "inh" (c.l "l2") ≠ 0 ∨ clr' (c.l "l2")) ∧ g' "waiters" (c.l "l2") = 1 := by
    intro hr ⟨x, w⟩
    obtain ⟨e1, e2⟩ := hi1 hr
    rw [e1, e2]; exact ⟨x.imp id (hclr _), w⟩
  refine ⟨fun x => ?_, a.o95, fun x ho hx => hclr _ (a.clrxA x ho hx),
    fun x ho => hclr _ (a.clrxB x ho), fun x => hclr _ (a.clrxC x),
    fun x hx => hclr _ (a.clrxD x hx), fun x hx ho => hclr _ (a.clrxE x hx ho), a.dropped,
    fun x hm he => h1 (Or.inl x) (a.hop1A x hm (by
      split <;> rename_i hp4
      · simp only [hp4, ↓reduceIte] at he; exact hep hp4 he
      · simp only [hp4, ↓reduceIte] at he; exact he)),
    fun x => h1 (Or.inr x) (a.hop1B x),
    fun x hx => ?_, fun x => ?_, fun x => ?_⟩
  · rcases a.busy x with b | b
    · exact hown x b
    · exact Or.inr (hclr _ b)
  · rw [hi2 x]; exact (a.hop2 x hx).imp id (hclr _)
  · rw [hi3 (by omega)]; exact a.relLent x
  · rw [hi3 (by omega), hon x]; exact a.relDone x

variable {k : Fin n} {v : Nat}

/-- Every step of `lendlock2.prog` keeps `ep` non-decreasing (`count_kept`). -/
theorem ep_mono_step (s : Sys n) (k : Fin n) (v : Nat) (u : Nat) :
    s.g "ep" u ≤ (step prog s k v).g "ep" u :=
  count_kept (s := s) (k := k) (v := v) u

/-- The CPU's own clauses after a step outside `ucX`, in the memory
and with the releasers of before. -/
theorem Un.ctable (h : Un s) (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 412)
    (hx : ucX.contains (s.cpu k).pc = false) :
    UcOK s.g (Clr s) ((step prog s k v).cpu k) := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get uc_tbl hlt hx
  have h194 := uc_no194 (s.cpu k).pc hlt hx
  rw [hi] at h194
  rw [← progL.2] at hi
  simp only [uOKc, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨hpl, hq⟩ := hk
  rw [step_cpu hi hpl]
  have hmem := Wait.exec_pc_mem s.g (s.cpu k) v ins
  have h194' := List.all_eq_true.1 h194 _ hmem
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h194'
  exact (h.cpu k).keep (Wait.exec_id s.g (s.cpu k) v ins) (exec_frame _ _ _ _)
    (by simpa only [Bool.and_eq_true] using hq _ hmem) h194'

/-- **A step outside `uwX`**: the four words and the windows are as
they were; the caller shows the CPU's own clauses. -/
theorem Un.wtable (h : Un s) (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s)
    (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 412) (hx : uwX.contains (s.cpu k).pc = false)
    (kcpu : UcOK (step prog s k v).g (Clr (step prog s k v)) ((step prog s k v).cpu k)) :
    Un (step prog s k v) := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get uw_tbl hlt hx
  rw [← progL.2] at hi
  obtain ⟨kw1, kw2⟩ := uw_of_ok (g := s.g) (v := v) hk
  simp only [uOKw, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hpl, w1⟩, w2⟩, w3⟩, w4⟩, -⟩, -⟩, -⟩ := hk
  have e1 := exec_keepsW w1 s.g (s.cpu k) v
  have e2 := exec_keepsW w2 s.g (s.cpu k) v
  have e3 := exec_keepsW w3 s.g (s.cpu k) v
  have e4 := exec_keepsW w4 s.g (s.cpu k) v
  have hep : ∀ u, s.g "ep" u ≤ (step prog s k v).g "ep" u := ep_mono_step s k v
  rw [step_plain hi hpl] at kcpu hep ⊢
  simp only [upd_same] at kcpu
  exact h.frame hI hK hF hWF k hep (fun t => Or.inl (by rw [e1])) (fun y => Or.inl (by rw [e2]))
    (fun y a => Or.inl (by rw [e3]; exact a)) (fun y => Or.inl (by rw [e4]))
    (fun a => Or.inl (kw1 a)) (fun b a => Or.inl (kw2 b a)) kcpu

/-- A step outside both lists keeps the invariant. -/
theorem Un.table (h : Un s) (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s)
    (k : Fin n) (v : Nat) (hlt : (s.cpu k).pc < 412) (hx : uwX.contains (s.cpu k).pc = false)
    (hy : ucX.contains (s.cpu k).pc = false) : Un (step prog s k v) := by
  refine h.wtable hI hK hF hWF k v hlt hx ?_
  have hc := h.ctable k v hlt hy
  obtain ⟨ins, hi, hk⟩ := allPcs_get uw_tbl hlt hx
  have h194 := uc_no194 (s.cpu k).pc hlt hy
  rw [hi] at h194
  rw [← progL.2] at hi
  obtain ⟨kw1, -⟩ := uw_of_ok (g := s.g) (v := v) hk
  simp only [uOKw, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hpl, w1⟩, w2⟩, w3⟩, w4⟩, -⟩, -⟩, -⟩ := hk
  have e1 := exec_keepsW w1 s.g (s.cpu k) v
  have e2 := exec_keepsW w2 s.g (s.cpu k) v
  have e3 := exec_keepsW w3 s.g (s.cpu k) v
  have e4 := exec_keepsW w4 s.g (s.cpu k) v
  have hmem := Wait.exec_pc_mem s.g (s.cpu k) v ins
  have h194' := List.all_eq_true.1 h194 _ hmem
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h194'
  rw [step_plain hi hpl] at hc ⊢
  simp only [upd_same] at hc ⊢
  exact hc.mono _ _ (fun y a => a.keep k kw1) (fun hp4 => absurd hp4 h194'.1)
    (fun _ a => Or.inl (by rw [e3]; exact a))
    (fun _ => by rw [e2, e4]; exact ⟨rfl, rfl⟩) (fun _ => by rw [e2]) (fun _ => by rw [e2])
    (fun _ => e1)

/-! ## The cases -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The stepping CPU's clauses at its new pc, each goal once: out of
force, or carried from the old pc's; what is left, in the order of
the fields, is what the step brings into force. -/
macro "uk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).busy (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).o95 (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0 e1
        have hf := (h.cpu k).clrxA (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
          (by first | (simp [upd_apply] at e1; done) | simpa [upd_apply] using e1)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (h.cpu k).clrxB (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).clrxC (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (h.cpu k).clrxD (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0 e1
        have hf := (h.cpu k).clrxE (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
          (by first | (simp [upd_apply] at e1; done) | simpa [upd_apply] using e1)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).dropped (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).hop1B (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (h.cpu k).hop2 (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).relLent (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).relDone (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left))

macro "y_ep" : tactic => `(tactic| (intro u; first | exact Nat.le_refl _ | (simp [Store.set_def]; omega)))
macro "y_on" : tactic => `(tactic| (intro t; exact Or.inl (by first | rfl | simp [Store.set_def])))
macro "y_inh" : tactic => `(tactic| (intro y; exact Or.inl (by first | rfl | simp [Store.set_def])))
macro "y_own" : tactic => `(tactic| (
  intro y a; exact Or.inl (by first | exact a | simpa [Store.set_def] using a)))
macro "y_fl" : tactic => `(tactic| (intro y; exact Or.inl (by first | rfl | simp [Store.set_def])))
set_option hygiene false in
macro "y_k" : tactic => `(tactic| (intro a; exact absurd a hnk))
/-- The CPU is in no window. -/
macro "y_w0" : tactic => `(tactic| (intro b a; exfalso; unfold unWin at a; omega))
/-- The CPU stays in the window it is in. -/
macro "y_w1" : tactic => `(tactic| (
  intro b a; refine Or.inl ?_; unfold unWin at a ⊢; simp [upd_apply] at a ⊢; omega))
/-- The hypotheses of `UcOK.mono` that the new pc or the step makes
trivial: the clause is out of force, or the word is as it was. -/
macro "y_mep" : tactic => `(tactic| (
  intro a
  first | (exfalso; dsimp only at a; omega) | (intro b; exact b)))
macro "y_mo" : tactic => `(tactic| (
  intro a
  first
  | (exfalso; dsimp only at a; omega)
  | (intro b; exact Or.inl (by first | exact b | simpa [Store.set_def, upd_apply] using b))))
macro "y_m1" : tactic => `(tactic| (
  intro a
  first | (exfalso; dsimp only at a; omega) | exact ⟨rfl, rfl⟩
        | (constructor <;> simp [Store.set_def]; done)))
macro "y_mi" : tactic => `(tactic| (
  intro a
  first | (exfalso; dsimp only at a; omega) | rfl | (simp [Store.set_def]; done)))
macro "y_mn" : tactic => `(tactic| (
  intro a
  first | (exfalso; dsimp only at a; omega) | rfl | (funext y; simp [Store.set_def]; done)))

set_option hygiene false in
/-- The stepping CPU's clauses, carried by the table and read in the
new memory, for a CPU that was not clearing. -/
macro "y_kc" : tactic => `(tactic|
  exact hc.mono _ _ (fun y a => a.keep k (fun x => absurd x hnk)) (by y_mep) (by y_mo) (by y_m1)
    (by y_mi) (by y_mi) (by y_mn))

set_option hygiene false in
/-- The stepping CPU's clauses for a CPU that was not clearing: each
carried from its old pc's in the old memory, then read in the new
(`UcOK.mono`). What is left is what the step brings into force, of
the old memory. -/
macro "y_ku " hp:ident : tactic => `(tactic| (
  refine UcOK.mono (g := s.g) (clr := Clr s) ?_ _ _ (fun y a => a.keep k (fun x => absurd x hnk))
    (by y_mep) (by y_mo) (by y_m1) (by y_mi) (by y_mi) (by y_mn)
  uk $hp))

/-- No clause is in force at the stepping CPU's new pc. -/
macro "y_out" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hq; exfalso; dsimp only at hq; omega)))

/-- The clauses out of force at the stepping CPU's new pc; the rest
are left, in the new memory. -/
macro "y_split" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (intro hq; exfalso; dsimp only at hq; omega) | skip))

set_option hygiene false in
/-- A step that writes none of the four words by a CPU that is not
clearing and stays in its window, or is in none. -/
macro "y_loc " hp:ident : tactic => `(tactic| (
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
    (by first | y_w0 | y_w1) ?_
  y_ku $hp))

/-- The lock's compare-and-swap: an owner word that names a thread
is not written. -/
theorem un_18 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 18) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog_eq
  by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [h0, ↓reduceIte]
  · refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (fun y a => Or.inl ?_) (by y_fl)
      (by y_k) (by y_w0) ?_
    · have : y ≠ (s.cpu k).l "l" := fun e => a (by rw [e]; exact h0)
      simpa [Store.set_def, this] using a
    · y_ku hp
  · y_loc hp

/-- The second compare-and-swap, under the chain: won or lost, the
lock has an owner. -/
theorem un_40 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 40) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hself := (hI.cpu k).selfId (by omega)
  step_simp hp prog_eq
  by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [h0, ↓reduceIte]
  · refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (fun y a => Or.inl ?_) (by y_fl)
      (by y_k) (by y_w0) ?_
    · have : y ≠ (s.cpu k).l "l" := fun e => a (by rw [e]; exact h0)
      simpa [Store.set_def, this] using a
    · y_split
      intro _; left; simp [Store.set_def, upd_apply, hself]
  · refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
      (by y_w0) ?_
    y_split
    intro _; left; simpa [upd_apply] using h0

/-- The flag set. -/
theorem un_39 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 39) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (fun y => ?_) (by y_k)
    (by y_w0) ?_
  · by_cases e : y = (s.cpu k).l "l"
    · exact Or.inr (Or.inl (by simp [Store.set_def, e]))
    · exact Or.inl (by simp [Store.set_def, e])
  · y_ku hp

/-- The enrolment: the thread is in its block's window. -/
theorem un_47 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 47) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (fun t => ?_) (by y_inh) (by y_own) (by y_fl) (by y_k)
    (by y_w1) ?_
  · by_cases e : t = (s.cpu k).l "self"
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · unfold unWin; simp [Store.set_def, e, upd_apply]
      · simp only [Store.set_def, e, and_self, ↓reduceIte]
        exact out_holds hI (Or.inr (by omega))
    · exact Or.inl (by simp [Store.set_def, e])
  · y_ku hp

/-- lend_return's give-back: the record lends to nobody, its CPU
still in its window. -/
theorem un_56 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 282) : Un (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
    have hts : (s.cpu k).l "ts" = (s.cpu k).l "l" := by
      first | exact (hF.cpu k).tsBlk (by omega) | exact (hF.cpu k).tsRel (by omega)
    have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) := by
      first | exact out_holds hI (Or.inr (by omega)) | exact rel_holds hI (by omega)
    step_simp hp prog_eq
    refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (fun y => ?_) (by y_own) (by y_fl) (by y_k)
      (by y_w1) ?_
    · by_cases e : y = (s.cpu k).l "ts"
      · refine Or.inr ⟨by rw [e, hts]; exact hh, Or.inr ?_⟩
        unfold unWin; simp [e, hts, upd_apply]
      · exact Or.inl (by simp [Store.set_def, e])
    · y_ku hp

theorem un_90 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 90) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog_eq
  y_loc hp

theorem un_91 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 91) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hxl : (s.cpu k).l "x" = (s.cpu k).l "l" := (hK.cpu k).xInit hp
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
    (fun b a => Or.inl (by unfold unWin at a ⊢; simp [upd_apply, hxl] at a ⊢; omega)) ?_
  y_ku hp
  intro _ hne; exact absurd (by simpa [upd_apply] using hxl) hne

theorem un_92 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 92) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog_eq
  simp only [↓reduceIte]
  y_loc hp

/-- The walk reads its own lock free: a releaser of it is clearing. -/
theorem un_93 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 93) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hb := (h.cpu k).busy (Or.inr (by omega))
  step_simp hp prog_eq
  y_loc hp
  intro _ ho hx
  have ho' : s.g "owner" ((s.cpu k).l "x") = 0 := by simpa [upd_apply] using ho
  have hx' : (s.cpu k).l "x" = (s.cpu k).l "l" := by simpa [upd_apply] using hx
  rcases hb with b | b
  · rw [← hx'] at b; exact absurd ho' b
  · simpa [upd_apply, hx'] using b

theorem un_94 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 94) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · y_loc hp
    intro _; simpa using hcnd
  · y_loc hp
    intro _ ho; exact absurd ho (by simpa using hcnd)

/-- The walk reads the record of a free lock as lending to nobody: a
releaser of the lock is clearing, at its own lock by `busy`, at a
hop by what it carried there. -/
theorem un_95 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 95) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have ha := (h.cpu k).clrxA (by omega) ((h.cpu k).o95 hp)
  have h2 := (h.cpu k).hop2 (Or.inr (by omega))
  step_simp hp prog_eq
  y_loc hp
  intro _ ho
  have ho' : s.g "inh" ((s.cpu k).l "x") = 0 := by simpa [upd_apply] using ho
  have key : Clr s ((s.cpu k).l "x") := by
    by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
    · exact ha e
    · rcases h2 e with b | b
      · exact absurd ho' b
      · exact b
  simpa [upd_apply] using key

theorem un_97 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 97) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hb := (h.cpu k).clrxB (by omega)
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · y_loc hp
    intro _; exact hb (by simpa using hcnd)
  · y_loc hp

theorem un_98 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 98) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hcx := (h.cpu k).clrxC (by omega)
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · y_loc hp
  · have hch0 : (s.cpu k).l "ch" = 0 := by simpa using hcnd
    have hxl : (s.cpu k).l "x" = (s.cpu k).l "l" := (hK.cpu k).xOwn (by omega) hch0
    y_loc hp
    intro _ _; exact hcx

/-- The walk lets go of a hop's chain at a lock it found free and
lending to nobody: a releaser of that lock is clearing. -/
theorem un_99 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 99) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hcx := (h.cpu k).clrxC (by omega)
  have hch : (s.cpu k).l "ch" ≠ 0 := (hI.cpu k).chNz (Or.inl hp)
  have hst := (hK.cpu k).standK (by unfold hopOldP; omega) hch
  have hoc := (hI.cpu k).ocK (Or.inl (by omega))
  have hab := (hI.cpu k).chAbove (by omega) hch
  have hne : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := fun e => by rw [e] at hst; omega
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
    (fun b a => ?_) ?_
  · have hb : (s.cpu k).l "x" = b := by unfold unWin at a; omega
    obtain ⟨r, r1, r2⟩ := hcx
    exact Or.inr (Or.inr (Or.inr ⟨r, fun e => hnk (e ▸ r1), r1, by rw [r2, hb]⟩))
  · y_ku hp
    intro _; simpa [upd_apply] using hne

theorem un_101 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 101) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hd := (h.cpu k).dropped (by omega)
  step_simp hp prog_eq
  y_loc hp
  intro _ hx; exact absurd hx hd

/-- The walk ends at its own lock, found free and lending to nobody:
the releaser clearing is what the lock's sleepers have. -/
theorem un_102 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 102) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hd := (h.cpu k).clrxD hp
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
    (fun b a => ?_) ?_
  · have hb : (s.cpu k).l "x" = b ∧ (s.cpu k).l "x" = (s.cpu k).l "l" := by
      unfold unWin at a; omega
    obtain ⟨r, r1, r2⟩ := hd hb.2
    exact Or.inr (Or.inr (Or.inr ⟨r, fun e => hnk (e ▸ r1), r1, by rw [r2, hb.1]⟩))
  · y_ku hp
    intro _ hx _; exact hd hx

/-- lend_inherit lends, in the walk: to the thread the walk read. -/
theorem un_127 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (hWF : WaitersFlagged s) (h : Un s) (hp : (s.cpu k).pc = 127 ∨ (s.cpu k).pc = 156) :
    Un (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
    have hts := (hF.cpu k).tsX (by omega)
    have hto := (hC.cpu k).tO (by omega)
    have ho := (hV.cpu k).oPos (by omega)
    have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "x") + 1) :=
      pin_holds hI hK (by unfold pinP; omega)
    have ht0 : (s.cpu k).l "t" ≠ 0 := by rw [hto]; exact ho
    step_simp hp prog_eq
    refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (fun y => ?_) (by y_own) (by y_fl) (by y_k)
      (fun b a => ?_) ?_
    · by_cases e : y = (s.cpu k).l "ts"
      · refine Or.inr ⟨by rw [e, hts]; exact hh, Or.inl ?_⟩
        simpa [Store.set_def, e] using ht0
      · exact Or.inl (by simp [Store.set_def, e])
    · have hb : (s.cpu k).l "x" = b := by unfold unWin at a; omega
      refine Or.inr (Or.inl ?_)
      simpa [Store.set_def, ← hb, hts] using ht0
    · y_ku hp

/-- The walk's test of its first lend_inherit: not refused, the
record lends. -/
theorem un_137 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (hWF : WaitersFlagged s) (h : Un s) (hp : (s.cpu k).pc = 137) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hok := (hV.cpu k).ok (Or.inr hp)
  have ho := (hV.cpu k).oPos (by omega)
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · y_loc hp
  · refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
      (fun b a => ?_) ?_
    · have hb : (s.cpu k).l "x" = b := by unfold unWin at a; omega
      refine Or.inr (Or.inl ?_)
      show s.g "inh" b ≠ 0
      rw [← hb, (hok (by simpa using hcnd)).1]; exact ho
    · y_ku hp

/-- The waive: the record lends to nobody, its CPU in its window. -/
theorem un_143 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (hWF : WaitersFlagged s) (h : Un s) (hp : (s.cpu k).pc = 143) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "x") + 1) :=
    pin_holds hI hK (by unfold pinP; omega)
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (fun y => ?_) (by y_own) (by y_fl) (by y_k)
    (by y_w1) ?_
  · by_cases e : y = (s.cpu k).l "ts"
    · refine Or.inr ⟨by rw [e, hts]; exact hh, Or.inr ?_⟩
      unfold unWin; simp [e, hts, upd_apply]
    · exact Or.inl (by simp [Store.set_def, e])
  · y_ku hp

theorem un_153 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (hWF : WaitersFlagged s) (h : Un s) (hp : (s.cpu k).pc = 153) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hi := (hV.cpu k).iRd (by omega)
  have hn0 := (hV.cpu k).none (by omega)
  have hi0 : (s.cpu k).l "i" = 0 := by rw [hi]; exact hn0
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · y_loc hp
  · exfalso; simp [hi0] at hcnd

/-- The walk ends past its lend: nothing of `clrx` is claimed. -/
theorem un_end (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 174 ∨ (s.cpu k).pc = 184 ∨ (s.cpu k).pc = 198 ∨ (s.cpu k).pc = 205) :
    Un (step prog s k v) := by
  rcases hp with hp | hp | hp | hp
  all_goals
    have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
    have ho := (hV.cpu k).oPos (by omega)
    step_simp hp prog_eq
    y_loc hp
    intro _ _ h0; exact absurd h0 ho

/-- The walk's second read of where its thread sleeps, under the
next lock's chain: asleep there at the same epoch, the thread is
enrolled on that lock, whose record lends or whose releaser is
clearing, and whose flag is set. -/
theorem un_193 (hI : Inv s) (hK : Claim s) (hK' : Claim (step prog s k v)) (hF : FInv s)
    (hWF : WaitersFlagged s) (h : Un s) (hp : (s.cpu k).pc = 193) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hl2 := (hI.cpu k).l2Pos (by omega)
  have hmlK : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" →
      s.g "ep" ((s.cpu k).l "o") = (s.cpu k).l "e0" →
      (s.cpu k).l "ch" = s.g "cls" ((s.cpu k).l "l2") + 1 := by
    intro hm he
    have hpost := (hK'.cpu k).mlK
    revert hpost; step_simp hp prog_eq; intro hpost
    simp only [upd_same, upd_apply] at hpost
    exact (hpost trivial hm he).2.1
  have key : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" →
      s.g "ep" ((s.cpu k).l "o") = (s.cpu k).l "e0" →
      (s.g "inh" ((s.cpu k).l "l2") ≠ 0 ∨ Clr s ((s.cpu k).l "l2")) ∧
        s.g "waiters" ((s.cpu k).l "l2") = 1 := by
    intro hm he
    have hH : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l2") + 1) :=
      Or.inr (Or.inl ⟨by unfold hopNewP; omega, (hmlK hm he).symm⟩)
    refine ⟨?_, hWF _ _ hm hl2⟩
    rcases h.lends _ _ hl2 hm with a | a | ⟨c, a⟩
    · exact Or.inl a
    · exact Or.inr a
    · exfalso
      have e := hI.chains.one c k _ (unWin_holds hI hK a) hH
      rw [e] at a
      unfold unWin at a; omega
  step_simp hp prog_eq
  y_loc hp
  intro _ hm he
  simp only [↓reduceIte, upd_apply] at hm he ⊢
  exact key hm he

/-- `194: load e1 ep[o]`: carries `hop1A` from `194` to `195`. -/
theorem un_194 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 194) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have h1 := (h.cpu k).hop1A (by omega)
  step_simp hp prog_eq
  y_loc hp
  intro _ hm he
  simp only [show (194 + 1 = 194) = False by decide, ↓reduceIte, upd_apply] at hm he ⊢
  exact h1 hm (by simpa [hp] using he)

theorem un_195 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 195) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have h1 := (h.cpu k).hop1A (by omega)
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · y_loc hp
  · y_loc hp
    intro _
    have he1 : (s.cpu k).l "e1" = (s.cpu k).l "e0" :=
      Classical.byContradiction fun hne => hcnd (by simp [hne])
    have hml : (s.cpu k).l "ml" = (s.cpu k).l "l2" :=
      Classical.byContradiction fun hne => hcnd (by simp [hne])
    exact h1 hml (by simpa [hp] using he1)

theorem un_230 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 230) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have h1 := ((h.cpu k).hop1B (by omega)).1
  step_simp hp prog_eq
  y_loc hp
  intro _ _; simpa [upd_apply] using h1

/-- The release's clear of the owner word: its CPU is clearing. -/
theorem un_256 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 256) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (fun y a => ?_) (by y_fl) (by y_k)
    (by y_w0) ?_
  · by_cases e : y = (s.cpu k).l "l"
    · exact Or.inr ⟨Or.inl rfl, by simp [upd_apply, e]⟩
    · exact Or.inl (by simpa [Store.set_def, e] using a)
  · y_ku hp

/-- The release's read of the flag. Set: its CPU stays clearing,
bound for the chain. Clear: the fast path, on which nothing rests. -/
theorem un_257 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 257) : Un (step prog s k v) := by
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (fun _ => ?_)
    (by y_w0) (by y_out)
  by_cases hw : s.g "waiters" ((s.cpu k).l "l") = 1
  · exact Or.inl ⟨Or.inr (Or.inl ⟨rfl, by simp [upd_apply, hw]⟩), by simp [upd_apply]⟩
  · exact Or.inr (Or.inr hw)

theorem un_258 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 258) : Un (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (fun a => ?_)
      (by y_w0) (by y_out)
    exfalso
    have hw0 : (s.cpu k).l "w" = 0 := by simpa using hcnd
    unfold clearing at a; omega
  · refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl)
      (fun _ => Or.inl ⟨Or.inr (Or.inr ⟨by simp, by simp⟩), rfl⟩) (by y_w0) (by y_out)

/-- The release is served its lock's chain: no other CPU holds it,
and its CPU is in the release's window. -/
theorem un_270 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s)
    (hI' : Inv (step prog s k v)) (h : Un s) (hp : (s.cpu k).pc = 270) : Un (step prog s k v) := by
  have hpc : (s.cpu k).l "sv" = (s.cpu k).l "tk" →
      ((step prog s k v).cpu k).pc = 274 ∧ ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" ∧
      (step prog s k v).g "cls" ((s.cpu k).l "l") = s.g "cls" ((s.cpu k).l "l") := by
    intro e
    step_simp hp prog_eq
    simp [e, upd_same]
  have key : (s.cpu k).l "sv" = (s.cpu k).l "tk" → ∀ c : Fin n, c ≠ k →
      ¬ Holds (s.cpu c) (s.g "cls" ((s.cpu k).l "l") + 1) := fun e c hck hh => by
    obtain ⟨a1, a2, a3⟩ := hpc e
    refine hck (hI'.chains.one c k _ (by rw [step_cpu_ne s k c v hck]; exact hh) ?_)
    rw [← a3, ← a2]; exact relHolds hI' (by unfold relP; omega)
  revert key
  step_simp hp prog_eq
  split <;> rename_i hb <;> intro key
  · refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl)
      (fun _ => Or.inl ⟨Or.inr (Or.inr ⟨by simp, by simp⟩), rfl⟩) (by y_w0) (by y_out)
  · have e : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hb
    refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl)
      (fun _ => Or.inr (Or.inl ⟨by unfold unWin; simp, key e⟩)) (by y_w0) (by y_out)

/-- A release that leaves with nobody enrolled on its lock. -/
theorem un_gone (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 288 ∨ (s.cpu k).pc = 312)
    (hno : ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l") : Un (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
    step_simp hp prog_eq
    refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
      (fun b a => ?_) ?_
    · have hb : (s.cpu k).l "l" = b := by unfold unWin at a; omega
      exact Or.inr (Or.inr (Or.inl (fun t => by rw [← hb]; exact hno t)))
    · y_ku hp
      intro _; exact Or.inr hno

/-- The wake's clear of the popped thread's `on` word. -/
theorem un_305 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 305) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (fun t => ?_) (by y_inh) (by y_own) (by y_fl) (by y_k)
    (by y_w1) ?_
  · by_cases e : t = (s.cpu k).l "t"
    · exact Or.inr (Or.inl (by simp [Store.set_def, e]))
    · exact Or.inl (by simp [Store.set_def, e])
  · y_ku hp

/-- The release's test of its second scan: a level found, it goes on
to lend; none, and nobody is enrolled (lendlock2_none.lean). -/
theorem un_341 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 341)
    (hsf : (s.cpu k).l "p" < 4 ∨ ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l") : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · y_loc hp
  · have hno : ∀ τ, s.g "on" τ ≠ (s.cpu k).l "l" := by
      rcases hsf with a | a
      · exact absurd (decide_eq_true a) hcnd
      · exact a
    refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
      (fun b a => ?_) ?_
    · have hb : (s.cpu k).l "l" = b := by unfold unWin at a; omega
      exact Or.inr (Or.inr (Or.inl (fun t => by rw [← hb]; exact hno t)))
    · y_ku hp
      intro _; exact Or.inr hno

/-- The release's lend_inherit is refused: the record lends, to
another thread. -/
theorem un_343 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (hWF : WaitersFlagged s) (h : Un s) (hp : (s.cpu k).pc = 343) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hi := (hV.cpu k).iRd (by omega)
  have hts := (hF.cpu k).tsRel (by omega)
  rw [hts] at hi
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · have hi0 : s.g "inh" ((s.cpu k).l "l") ≠ 0 := by
      rw [← hi]; intro e0; simp [e0] at hcnd
    refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
      (fun b a => ?_) ?_
    · have hb : (s.cpu k).l "l" = b := by unfold unWin at a; omega
      exact Or.inr (Or.inl (by rw [← hb]; exact hi0))
    · y_ku hp
  · y_loc hp

/-- It lends to the popped thread already. -/
theorem un_347 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (hWF : WaitersFlagged s) (h : Un s) (hp : (s.cpu k).pc = 347) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hi := (hV.cpu k).iRd (by omega)
  have hts := (hF.cpu k).tsRel (by omega)
  rw [hts] at hi
  step_simp hp prog_eq
  split <;> rename_i hcnd
  · y_loc hp
  · have hi0 : s.g "inh" ((s.cpu k).l "l") ≠ 0 := by
      rw [← hi]; simpa using hcnd
    refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (by y_fl) (by y_k)
      (fun b a => ?_) ?_
    · have hb : (s.cpu k).l "l" = b := by unfold unWin at a; omega
      exact Or.inr (Or.inl (by rw [← hb]; exact hi0))
    · y_ku hp

/-- The release lends to the thread it popped. -/
theorem un_350 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hPop : Popped s) (hWF : WaitersFlagged s)
    (h : Un s) (hp : (s.cpu k).pc = 350) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hts := (hF.cpu k).tsRel (by omega)
  have hh := rel_holds hI (c := k) (by omega)
  have ht0 : (s.cpu k).l "t" ≠ 0 := by
    obtain ⟨j, ej, -⟩ := hPop k (show 299 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 361 by omega)
    have : pT (s.cpu k) = (s.cpu k).l "t" := by simp [pT, hp]
    rw [this] at ej; omega
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (fun y => ?_) (by y_own) (by y_fl) (by y_k)
    (fun b a => ?_) ?_
  · by_cases e : y = (s.cpu k).l "ts"
    · refine Or.inr ⟨by rw [e, hts]; exact hh, Or.inl ?_⟩
      simpa [Store.set_def, e] using ht0
    · exact Or.inl (by simp [Store.set_def, e])
  · have hb : (s.cpu k).l "l" = b := by unfold unWin at a; omega
    refine Or.inr (Or.inl ?_)
    simpa [Store.set_def, ← hb, hts] using ht0
  · y_split
    intro _
    simpa [Store.set_def, upd_apply, hts] using ht0

theorem un_360 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 360) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hl := (h.cpu k).relLent (by omega)
  step_simp hp prog_eq
  y_loc hp
  intro _; exact Or.inl hl

/-- The release's clear of the flag, under the lock's chain. -/
theorem un_367 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s) (h : Un s)
    (hp : (s.cpu k).pc = 367) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hh := rel_holds hI (c := k) (by omega)
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (fun y => ?_) (by y_k)
    (by y_w0) ?_
  · by_cases e : y = (s.cpu k).l "l"
    · exact Or.inr (Or.inr (Or.inl (by rw [e]; exact hh)))
    · exact Or.inl (by simp [Store.set_def, e])
  · y_ku hp

/-- Retire clears `inh[rl]` on a dead lock whose `inh` is already `0`. -/
theorem un_405 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hWF : WaitersFlagged s)
    (h : Un s) (hp : (s.cpu k).pc = 405) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hdead : s.g "gets" ((s.cpu k).l "rl") % 2 = 1 := ((hI.cpu k).retB (by omega)).1
  have hinh0 : s.g "inh" ((s.cpu k).l "rl") = 0 :=
    Classical.byContradiction fun hne => by
      rcases hC.lends _ hne with e | ⟨j, -, hl, hwin⟩
      · exact hne (e.symm.trans (hI.life.dead _ hdead).2.1)
      · have hal : s.g "gets" ((s.cpu j).l "l") % 2 = 0 := by
          rcases hwin with hr | ht
          · unfold relWin at hr; exact inUse_alive hI (by unfold inUse; omega)
          · unfold tranWin at ht
            rcases ht with ⟨h1, h2, -⟩ | h | h | h | h
            · exact inUse_alive hI (by unfold inUse; omega)
            · exact inUse_alive hI (by unfold inUse; omega)
            · by_cases h19 : (s.cpu j).pc = 19 ∧ (s.cpu j).l "old" = 0
              · exact owned_alive hI (by rw [(hI.cpu j).wonB (Or.inl h19.1) h19.2]; omega)
              · exact inUse_alive hI (by unfold inUse; omega)
            · by_cases h41 : (s.cpu j).pc = 41 ∧ (s.cpu j).l "old" = 0
              · exact owned_alive hI (by rw [(hI.cpu j).wonB (Or.inr h41.1) h41.2]; omega)
              · exact inUse_alive hI (by unfold inUse; omega)
            · exact inUse_alive hI (by unfold inUse; omega)
        rw [hl] at hal; omega
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (fun y => Or.inl (by
      simp only [Store.set_def]
      split
      · rename_i ey; rw [ey.2, hinh0]
      · rfl)) (by y_own) (by y_fl) (by y_k) (by y_w0) (by y_out)

/-- Retire clears `waiters[rl]` on a dead lock. -/
theorem un_406 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hWF : WaitersFlagged s)
    (h : Un s) (hp : (s.cpu k).pc = 406) : Un (step prog s k v) := by
  have hnk : ¬ clearing (s.cpu k) := by unfold clearing; omega
  have hdead : s.g "gets" ((s.cpu k).l "rl") % 2 = 1 := ((hI.cpu k).retB (by omega)).1
  step_simp hp prog_eq
  refine h.frame hI hK hF hWF k (by y_ep) (by y_on) (by y_inh) (by y_own) (fun y => ?_) (by y_k)
    (by y_w0) (by y_out)
  by_cases e : y = (s.cpu k).l "rl"
  · exact Or.inr (Or.inr (Or.inr (by rw [e]; exact hdead)))
  · exact Or.inl (by simp [Store.set_def, e])

/-! ## Every step, every reachable state -/

/-- The pcs argued by name: `uwX` and `ucX` together. -/
def uX : List Nat :=
  [18, 39, 40, 47, 56, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 127, 137, 143, 151, 153, 156,
   174, 184, 193, 194, 195, 198, 199, 205, 230, 256, 257, 258, 270, 282, 288, 305, 312, 341, 343,
   347, 350, 360, 367, 405, 406]

theorem ux_out : ∀ p, p < 412 → uX.contains p = false →
    uwX.contains p = false ∧ ucX.contains p = false := by
  decide +kernel

theorem un_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (h : Un s) (k : Fin n) (v : Nat) : Un (step prog s k v) := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h
  have hN : (s.cpu k).pc < 412 := by omega
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  have hK' := claim_reach hn (Reach.next k v hr)
  have hF := finv_reach hn hr
  have hC := cinv_reach hn hr
  have hV := cov_reach hn hr
  have hWF := waiters_flagged hn hr
  have hPop := popped hn hr
  have hI' : Inv (step prog s k v) := inv_reach (Reach.next k v hr)
  cases hx : uX.contains (s.cpu k).pc with
  | false =>
    obtain ⟨h1, h2⟩ := ux_out _ hN hx
    exact h.table hI hK hF hWF k v hN h1 h2
  | true =>
    simp only [uX, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have a56 := un_56 (k := k) (v := v) hI hK hF hWF h
    have a127 := un_127 (k := k) (v := v) hI hK hF hC hV hWF h
    have aend := un_end (k := k) (v := v) hI hK hF hC hV hWF h
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact un_18 hI hK hF hWF h hp
    · exact un_39 hI hK hF hWF h hp
    · exact un_40 hI hK hF hWF h hp
    · exact un_47 hI hK hF hWF h hp
    · exact a56 (Or.inl hp)
    · exact un_90 hI hK hF hWF h hp
    · exact un_91 hI hK hF hWF h hp
    · exact un_92 hI hK hF hWF h hp
    · exact un_93 hI hK hF hWF h hp
    · exact un_94 hI hK hF hWF h hp
    · exact un_95 hI hK hF hWF h hp
    · exact un_97 hI hK hF hWF h hp
    · exact un_98 hI hK hF hWF h hp
    · exact un_99 hI hK hF hWF h hp
    · exact un_101 hI hK hF hWF h hp
    · exact un_102 hI hK hF hWF h hp
    · exact a127 (Or.inl hp)
    · exact un_137 hI hK hF hC hV hWF h hp
    · exact un_143 hI hK hF hC hV hWF h hp
    · exact absurd (Or.inl (by omega)) (hV.cpu k).never
    · exact un_153 hI hK hF hC hV hWF h hp
    · exact a127 (Or.inr hp)
    · exact aend (Or.inl hp)
    · exact aend (Or.inr (Or.inl hp))
    · exact un_193 hI hK hK' hF hWF h hp
    · exact un_194 hI hK hF hWF h hp
    · exact un_195 hI hK hF hWF h hp
    · exact aend (Or.inr (Or.inr (Or.inl hp)))
    · exact ((hI.cpu k).dead (Or.inr (Or.inr hp))).elim
    · exact aend (Or.inr (Or.inr (Or.inr hp)))
    · exact un_230 hI hK hF hWF h hp
    · exact un_256 hI hK hF hWF h hp
    · exact un_257 hI hK hF hWF h hp
    · exact un_258 hI hK hF hWF h hp
    · exact un_270 hI hK hF hWF hI' h hp
    · exact a56 (Or.inr hp)
    · exact un_gone hI hK hF hWF h (Or.inl hp)
        (none_at hn hr k (Or.inr (Or.inl hp)) ((hF.cpu k).ltsZ (Or.inl ⟨by omega, by omega⟩)))
    · exact un_305 hI hK hF hWF h hp
    · exact un_gone hI hK hF hWF h (Or.inr hp)
        (none_at hn hr k (Or.inr (Or.inr ⟨by omega, by omega⟩))
          (lts_gone hn hr k ⟨by omega, by omega⟩))
    · exact un_341 hI hK hF hWF h hp (scan_finds hn hr k hp)
    · exact un_343 hI hK hF hC hV hWF h hp
    · exact un_347 hI hK hF hC hV hWF h hp
    · exact un_350 hI hK hF hPop hWF h hp
    · exact un_360 hI hK hF hWF h hp
    · exact un_367 hI hK hF hWF h hp
    · exact un_405 hI hK hF hC hWF h hp
    · exact un_406 hI hK hF hWF h hp

theorem un_init : Un (init n) where
  cpu := fun c => by constructor <;> intro hq <;> simp [init] at hq
  lends := fun b t hb ht => absurd (by simpa [init] using ht.symm) hb

/-- **The invariant, of every reachable state.** -/
theorem un_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    Un s := by
  induction h with
  | refl => exact un_init
  | next i v hr ih => exact un_step hn hr ih i v

/-! ## The theorems -/

/-- **A lock with a thread enrolled on it lends, or is being worked
on.** Its record lends; or a releaser of it stands between its clear
of the owner word and the lock's chain lock, bound for the chain; or
a CPU holding its chain is in a window (`unWin`). -/
theorem lends_or_busy (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (t : Nat) (ht : s.g "on" t = b) :
    s.g "inh" b ≠ 0 ∨ Clr s b ∨ ∃ c : Fin n, unWin (s.cpu c) b :=
  (un_reach hn h).lends b t hb ht

/-- **With no chain lock held on `b`'s chain and no releaser of `b`
clearing**, a thread enrolled on `b` means `b`'s record lends. -/
theorem quiet_lends (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) (s.g "cls" b + 1))
    (hc : ∀ c : Fin n, ¬ (clearing (s.cpu c) ∧ (s.cpu c).l "l" = b))
    (t : Nat) (ht : s.g "on" t = b) : s.g "inh" b ≠ 0 := by
  rcases lends_or_busy hn h b hb t ht with a | ⟨c, a⟩ | ⟨c, a⟩
  · exact a
  · exact absurd a (hc c)
  · exact absurd (unWin_holds (inv_reach h) (claim_reach hn h) a) (hq c)

/-- A walk that has read its thread as asleep on the next lock and
holds that lock's chain: the lock's record lends, or a releaser of
it is clearing (the family's `hop1`, from the read on). -/
theorem hop_arrives (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : (200 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 203) ∨ (206 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 230)) :
    s.g "inh" ((s.cpu c).l "l2") ≠ 0 ∨ Clr s ((s.cpu c).l "l2") :=
  (((un_reach hn h).cpu c).hop1B hp).1

/-- info: 'Concurrency.LendLock2.un_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms un_reach

/-- info: 'Concurrency.LendLock2.lends_or_busy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_or_busy

/-- info: 'Concurrency.LendLock2.quiet_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quiet_lends

end Concurrency.LendLock2
