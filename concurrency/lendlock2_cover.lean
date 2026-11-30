-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_cand

/-!
# concurrency/lendlock2_cover.lean

What a walk and a release leave lent, of concurrency/lendlock2.lean's
listing (PLAN.md, "G8f"): the rest of lend_walk2_cover.lean's `CovOK`
at this listing's pcs, a layer on the first invariant
(concurrency/lendlock2_step.lean), the flag's (lendlock2_flag.lean:
which lock a record's index is) and the candidates'
(lendlock2_cand.lean: whose thread `t` is). Of every state the listing
reaches on at most MAX_CPUS CPUs (`n ≤ MAX_CPUS`), under SC.

  `hop_lends`        done with lend_inherit at the lock it stands
                     at, and while it holds that lock's chain, the
                     lock's record lends to the thread the walk read
                     there (the owner, or at a free lock the thread
                     lent to), at a level at least as good as the
                     level the walk carries
  `second_inherit_accepts`
                     one refusal to a hop at most
  `own_lent`         the caller's own lock stays lent, at its own
                     level or better, to its sleep
  `release_lends`    a release that lent to the thread it popped
                     leaves the record lending to it, at the level
                     it found or better

The invariant (`Cov`) is per CPU (`CovOK`): what a CPU knows of the
two words of the record it is at, by pc, in lend_return (51 to 57,
277 to 283), lend_inherit (119 to 136, 148 to 165, 342 to 359) and
lend_waive (138 to 146). A record's words are written by a holder of
its lock's chain, and each clause that reads them is a holder's
(`CovOK.frame`).

What is not the family's. Its `CovOK` reads the record of the lock
the walk stands at (`x`) in the walk and of the CPU's lock (`l`) in
the release, a copy of each clause for each. Here the clauses inside
the three functions read the record through its index `ts`, once,
and lendlock2_flag.lean says which lock that is; the clauses a caller
reads (`good`, `ok`, `own`) are of `x` and `l` as there. Its `good`
and `own` are each one clause with a test of the locals in the
range; here the range is the pc alone and the test an antecedent
(`goodHop`; `ownA`, `ownB`, `ownC`), so that the carry is a check of
the text, and `hop_lends` and `own_lent` state them as the family
does. The pcs this listing's compilation leaves unreached (the
else-jumps 54, 123, 141, 280, 346) are in the ranges they would
enter. The fast path of the release and the spin write no record and
are in no clause.

The method is lendlock2_flag.lean's: the carry a Bool of an
instruction (`cvOK`, `tblV`), the rest a case each.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock2
open Model

variable {n : Nat} {s : Sys n}

/-- The per-CPU clauses (lend_walk2_cover.lean's `CovOK`, the names
its). `ts` is the record's index: the CPU's lock in lend_return and
in the release, the lock the walk stands at in the walk
(lendlock2_flag.lean's `tsBlk`, `tsRel`, `tsX`). -/
structure CovOK (inh tep : Nat → Nat) (c : Cpu) : Prop where
  /-- The record as lend_return, lend_inherit and lend_waive read it. -/
  iRd : (c.pc = 52 ∨ (54 ≤ c.pc ∧ c.pc ≤ 56) ∨ c.pc = 120 ∨ (123 ≤ c.pc ∧ c.pc ≤ 124) ∨ c.pc = 139 ∨
    (141 ≤ c.pc ∧ c.pc ≤ 143) ∨ c.pc = 149 ∨ c.pc = 153 ∨ c.pc = 278 ∨ (280 ≤ c.pc ∧ c.pc ≤ 282) ∨
    c.pc = 343 ∨ (346 ≤ c.pc ∧ c.pc ≤ 347)) → c.l "i" = inh (c.l "ts")
  /-- lend_inherit is not refused: nobody is lent to, or its thread. -/
  iOk : ((123 ≤ c.pc ∧ c.pc ≤ 124) ∨ c.pc = 153 ∨ (346 ≤ c.pc ∧ c.pc ≤ 347)) → c.l "i" = 0 ∨
    c.l "i" = c.l "t"
  /-- lend_return gives back: the record lends to its thread. -/
  iMine : ((54 ≤ c.pc ∧ c.pc ≤ 56) ∨ (280 ≤ c.pc ∧ c.pc ≤ 282)) → c.l "i" = c.l "t"
  /-- lend_waive found a thread lent to. -/
  iPos : (141 ≤ c.pc ∧ c.pc ≤ 144) → c.l "i" ≠ 0
  /-- The record lends to nobody: read so by lend_inherit, or waived. -/
  none : ((125 ≤ c.pc ∧ c.pc ≤ 127) ∨ c.pc = 140 ∨ (144 ≤ c.pc ∧ c.pc ≤ 149) ∨ (153 ≤ c.pc ∧
    c.pc ≤ 156) ∨ (348 ≤ c.pc ∧ c.pc ≤ 350)) → inh (c.l "ts") = 0
  /-- After the waive the second lend_inherit is not refused and does
  not raise: it lends afresh. -/
  never : ¬ ((150 ≤ c.pc ∧ c.pc ≤ 152) ∨ (158 ≤ c.pc ∧ c.pc ≤ 163))
  /-- The level is written before the thread, and before the old
  level is given back. -/
  tepEq : (c.pc = 127 ∨ c.pc = 133 ∨ c.pc = 156 ∨ c.pc = 350 ∨ c.pc = 356) →
    tep (c.l "ts") = c.l "p"
  /-- The record lends to lend_inherit's thread already. -/
  mine : ((129 ≤ c.pc ∧ c.pc ≤ 133) ∨ (352 ≤ c.pc ∧ c.pc ≤ 356)) → inh (c.l "ts") = c.l "t"
  /-- The level the record lends, as read. -/
  eRd : (c.pc = 56 ∨ (130 ≤ c.pc ∧ c.pc ≤ 132) ∨ c.pc = 143 ∨ c.pc = 282 ∨ (353 ≤ c.pc ∧
    c.pc ≤ 355)) → c.l "e" = tep (c.l "ts")
  /-- The walk found a thread to lend to; or none, and leaves. -/
  oPos : (104 ≤ c.pc ∧ c.pc ≤ 231) → c.l "o" ≠ 0
  oNone : (98 ≤ c.pc ∧ c.pc ≤ 102) → c.l "o" = 0
  /-- The level the walk carries is at least as good as the
  blocker's own. -/
  pLe : (72 ≤ c.pc ∧ c.pc ≤ 236) → c.l "p" ≤ c.l "r"
  /-- A hop is to another lock. -/
  moved : c.pc = 231 → c.l "x" ≠ c.l "l"
  /-- Done with lend_inherit at the lock the walk stands at: the
  record lends to the thread the walk read, at the walk's level or
  better. To the drop of a hop's chain (`goodHop`). -/
  good : (c.pc = 128 ∨ (134 ≤ c.pc ∧ c.pc ≤ 136) ∨ c.pc = 157 ∨ (164 ≤ c.pc ∧ c.pc ≤ 168)) →
    inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  goodHop : (169 ≤ c.pc ∧ c.pc ≤ 170) → c.l "x" ≠ c.l "l" → inh (c.l "x") = c.l "o" ∧
    tep (c.l "x") ≤ c.l "p"
  /-- The first lend_inherit, if it was not refused. -/
  ok : (c.pc = 122 ∨ c.pc = 137) → c.l "ok" ≠ 0 → inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  /-- The release has lent to the thread it popped. -/
  goodR : (c.pc = 351 ∨ (357 ≤ c.pc ∧ c.pc ≤ 359)) → inh (c.l "ts") = c.l "t" ∧
    tep (c.l "ts") ≤ c.l "p"
  /-- The caller's own lock stays lent, at its own level or better,
  to its sleep; but for a walk that found its lock free and lent to
  nobody. -/
  ownA : (169 ≤ c.pc ∧ c.pc ≤ 231) → inh (c.l "l") ≠ 0 ∧ tep (c.l "l") ≤ c.l "r"
  ownB : (91 ≤ c.pc ∧ c.pc ≤ 168) → c.l "x" ≠ c.l "l" → inh (c.l "l") ≠ 0 ∧ tep (c.l "l") ≤ c.l "r"
  ownC : (232 ≤ c.pc ∧ c.pc ≤ 236) → (c.l "x" ≠ c.l "l" ∨ c.l "o" ≠ 0) → inh (c.l "l") ≠ 0 ∧
    tep (c.l "l") ≤ c.l "r"

/-- **The cover's invariant.** -/
structure Cov (s : Sys n) : Prop where
  cpu : ∀ c, CovOK (s.g "inh") (s.g "tepri") (s.cpu c)

/-! ## Across a step -/

/-- Inside lend_return, lend_inherit and lend_waive the CPU holds the
chain of the lock whose record `ts` is. -/
theorem ts_holds (hI : Inv s) (hK : Claim s) (hF : FInv s) {c : Fin n}
    (h : (52 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 56) ∨ (119 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 156) ∨
      (278 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 282) ∨ (342 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 359)) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "ts") + 1) := by
  rcases h with h | h | h | h
  · rw [(hF.cpu c).tsBlk (by omega)]
    exact outHolds hI (show outerP (s.cpu c).pc by unfold outerP; omega)
  · rw [(hF.cpu c).tsX (by omega)]
    exact pin_holds hI hK (show pinP (s.cpu c).pc by unfold pinP; omega)
  · rw [(hF.cpu c).tsRel (by omega)]
    exact relHolds hI (show relP (s.cpu c).pc by unfold relP; omega)
  · rw [(hF.cpu c).tsRel (by omega)]
    exact relHolds hI (show relP (s.cpu c).pc by unfold relP; omega)

/-- A CPU's clauses across a write to the record of a lock whose
chain it does not hold. -/
theorem CovOK.frame {inh tep inh' tep' : Nat → Nat} (hI : Inv s) (hK : Claim s) (hF : FInv s)
    {c : Fin n} (h : CovOK inh tep (s.cpu c))
    (hf : ∀ y, Holds (s.cpu c) (s.g "cls" y + 1) → inh' y = inh y ∧ tep' y = tep y) :
    CovOK inh' tep' (s.cpu c) := by
  have hts : ((52 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 56) ∨
      (119 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 156) ∨ (278 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 282) ∨
      (342 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 359)) →
      inh' ((s.cpu c).l "ts") = inh ((s.cpu c).l "ts") ∧
      tep' ((s.cpu c).l "ts") = tep ((s.cpu c).l "ts") :=
    fun a => hf _ (ts_holds hI hK hF a)
  have hx : ((94 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 97) ∨
      (104 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 168)) →
      inh' ((s.cpu c).l "x") = inh ((s.cpu c).l "x") ∧
      tep' ((s.cpu c).l "x") = tep ((s.cpu c).l "x") :=
    fun a => hf _ (pin_holds hI hK a)
  have hl : (46 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236) →
      inh' ((s.cpu c).l "l") = inh ((s.cpu c).l "l") ∧
      tep' ((s.cpu c).l "l") = tep ((s.cpu c).l "l") :=
    fun a => hf _ (outHolds hI (show outerP (s.cpu c).pc by unfold outerP; omega))
  exact {
  iRd := fun hq => by
    have e := hts (by omega)
    simp only [e.1, e.2]; exact h.iRd hq
  iOk := h.iOk
  iMine := h.iMine
  iPos := h.iPos
  none := fun hq => by
    have e := hts (by omega)
    simp only [e.1, e.2]; exact h.none hq
  never := h.never
  tepEq := fun hq => by
    have e := hts (by omega)
    simp only [e.1, e.2]; exact h.tepEq hq
  mine := fun hq => by
    have e := hts (by omega)
    simp only [e.1, e.2]; exact h.mine hq
  eRd := fun hq => by
    have e := hts (by omega)
    simp only [e.1, e.2]; exact h.eRd hq
  oPos := h.oPos
  oNone := h.oNone
  pLe := h.pLe
  moved := h.moved
  good := fun hq => by
    have e := hx (by omega)
    simp only [e.1, e.2]; exact h.good hq
  goodHop := fun hq e0 => by
    have hch : (s.cpu c).l "ch" ≠ 0 := fun hz => e0 ((hK.cpu c).xOwn (by omega) hz)
    have e := hf _ (hopHolds hK (show hopOldP (s.cpu c).pc by unfold hopOldP; omega) hch)
    simp only [e.1, e.2]; exact h.goodHop hq e0
  ok := fun hq e0 => by
    have e := hx (by omega)
    simp only [e.1, e.2]; exact h.ok hq e0
  goodR := fun hq => by
    have e := hts (by omega)
    simp only [e.1, e.2]; exact h.goodR hq
  ownA := fun hq => by
    have e := hl (by omega)
    simp only [e.1, e.2]; exact h.ownA hq
  ownB := fun hq e0 => by
    have e := hl (by omega)
    simp only [e.1, e.2]; exact h.ownB hq e0
  ownC := fun hq e0 => by
    have e := hl (by omega)
    simp only [e.1, e.2]; exact h.ownC hq e0
  }

/-- The invariant after a step of CPU `k`, from its parts. -/
theorem Cov.mk' (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hk : CovOK (g' "inh") (g' "tepri") c')
    (ho : ∀ c, c ≠ k → CovOK (g' "inh") (g' "tepri") (s.cpu c)) :
    Cov { g := g', cpu := upd s.cpu k c', ctx := ctx } where
  cpu c := by
    show CovOK (g' "inh") (g' "tepri") (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ e]; exact ho c e

/-- The same of a step that writes no record. -/
theorem Cov.loc (hV : Cov s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "inh" = s.g "inh") (h2 : g' "tepri" = s.g "tepri")
    (hk : CovOK (s.g "inh") (s.g "tepri") c') :
    Cov { g := g', cpu := upd s.cpu k c', ctx := ctx } :=
  Cov.mk' k (by rw [h1, h2]; exact hk) (fun c _ => by rw [h1, h2]; exact hV.cpu c)

/-! ## The table -/

def viRd (p : Nat) : Bool := p == 52 || rg 54 56 p || p == 120 || rg 123 124 p || p == 139 ||
  rg 141 143 p || p == 149 || p == 153 || p == 278 || rg 280 282 p || p == 343 || rg 346 347 p
def viOk (p : Nat) : Bool := rg 123 124 p || p == 153 || rg 346 347 p
def viMine (p : Nat) : Bool := rg 54 56 p || rg 280 282 p
def viPos (p : Nat) : Bool := rg 141 144 p
def vnone (p : Nat) : Bool := rg 125 127 p || p == 140 || rg 144 149 p || rg 153 156 p ||
  rg 348 350 p
def vnever (p : Nat) : Bool := rg 150 152 p || rg 158 163 p
def vtepEq (p : Nat) : Bool := p == 127 || p == 133 || p == 156 || p == 350 || p == 356
def vmine (p : Nat) : Bool := rg 129 133 p || rg 352 356 p
def veRd (p : Nat) : Bool := p == 56 || rg 130 132 p || p == 143 || p == 282 || rg 353 355 p
def voPos (p : Nat) : Bool := rg 104 231 p
def voNone (p : Nat) : Bool := rg 98 102 p
def vpLe (p : Nat) : Bool := rg 72 236 p
def vmoved (p : Nat) : Bool := p == 231
def vgood (p : Nat) : Bool := p == 128 || rg 134 136 p || p == 157 || rg 164 168 p
def vgoodHop (p : Nat) : Bool := rg 169 170 p
def vok (p : Nat) : Bool := p == 122 || p == 137
def vgoodR (p : Nat) : Bool := p == 351 || rg 357 359 p
def vownA (p : Nat) : Bool := rg 169 231 p
def vownB (p : Nat) : Bool := rg 91 168 p
def vownC (p : Nat) : Bool := rg 232 236 p

/-- The instruction writes neither word of a record, brings its CPU
into no clause's range, and assigns no local a clause it stays in
reads. -/
def cvOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "inh" && ins.keepsW "tepri" &&
  (ins.nextPcs p).all fun q =>
    stayOK viRd ["i", "ts"] p q ins.def? &&
    stayOK viOk ["i", "t"] p q ins.def? &&
    stayOK viMine ["i", "t"] p q ins.def? &&
    stayOK viPos ["i"] p q ins.def? &&
    stayOK vnone ["ts"] p q ins.def? &&
    !vnever q &&
    stayOK vtepEq ["ts", "p"] p q ins.def? &&
    stayOK vmine ["ts", "t"] p q ins.def? &&
    stayOK veRd ["e", "ts"] p q ins.def? &&
    stayOK voPos ["o"] p q ins.def? &&
    stayOK voNone ["o"] p q ins.def? &&
    stayOK vpLe ["p", "r"] p q ins.def? &&
    stayOK vmoved ["x", "l"] p q ins.def? &&
    stayOK vgood ["x", "o", "p"] p q ins.def? &&
    stayOK vgoodHop ["x", "l", "o", "p"] p q ins.def? &&
    stayOK vok ["ok", "x", "o", "p"] p q ins.def? &&
    stayOK vgoodR ["ts", "t", "p"] p q ins.def? &&
    stayOK vownA ["l", "r"] p q ins.def? &&
    stayOK vownB ["x", "l", "r"] p q ins.def? &&
    stayOK vownC ["x", "l", "o", "r"] p q ins.def?

def vPcs : List Nat :=
  [51, 52, 55, 56, 71, 90, 92, 97, 102, 103, 112, 119, 120, 121, 124, 126, 127, 129, 130, 132, 133, 136,
   137, 138, 139, 142, 143, 148, 149, 150, 151, 152, 153, 155, 156, 158, 159, 160, 161, 162, 163,
   168, 174, 184, 198, 205, 230, 231, 277, 278, 281, 282, 342, 343, 347, 349, 350, 352, 353, 355,
   356, 405]


set_option maxRecDepth 100000 in
theorem tblV : allPcs progL.1 412 (fun p => vPcs.contains p) cvOK = true := by
  decide +kernel

/-- A CPU's clauses across its own step that passes the check. -/
theorem CovOK.keep {inh tep : Nat → Nat} {c c' : Cpu} {d : Option String}
    (h : CovOK inh tep c)
    (hid : c'.id = c.id) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : (stayOK viRd ["i", "ts"] c.pc c'.pc d &&
      stayOK viOk ["i", "t"] c.pc c'.pc d &&
      stayOK viMine ["i", "t"] c.pc c'.pc d &&
      stayOK viPos ["i"] c.pc c'.pc d &&
      stayOK vnone ["ts"] c.pc c'.pc d &&
      !vnever c'.pc &&
      stayOK vtepEq ["ts", "p"] c.pc c'.pc d &&
      stayOK vmine ["ts", "t"] c.pc c'.pc d &&
      stayOK veRd ["e", "ts"] c.pc c'.pc d &&
      stayOK voPos ["o"] c.pc c'.pc d &&
      stayOK voNone ["o"] c.pc c'.pc d &&
      stayOK vpLe ["p", "r"] c.pc c'.pc d &&
      stayOK vmoved ["x", "l"] c.pc c'.pc d &&
      stayOK vgood ["x", "o", "p"] c.pc c'.pc d &&
      stayOK vgoodHop ["x", "l", "o", "p"] c.pc c'.pc d &&
      stayOK vok ["ok", "x", "o", "p"] c.pc c'.pc d &&
      stayOK vgoodR ["ts", "t", "p"] c.pc c'.pc d &&
      stayOK vownA ["l", "r"] c.pc c'.pc d &&
      stayOK vownB ["x", "l", "r"] c.pc c'.pc d &&
      stayOK vownC ["x", "l", "o", "r"] c.pc c'.pc d) = true) : CovOK inh tep c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k14⟩, k15⟩, k16⟩, k17⟩,
    k18⟩, k19⟩, k20⟩, k21⟩, k22⟩, k23⟩, k24⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq e0 => ?_, fun hq e0 => ?_, fun hq => ?_, fun hq => ?_,
    fun hq e0 => ?_, fun hq e0 => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := viRd) k1
      (by simp only [viRd, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [viRd, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "i" (by simp)), hl _ (a2 "ts" (by simp))]
    exact h.iRd (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := viOk) k2
      (by simp only [viOk, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [viOk, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "i" (by simp)), hl _ (a2 "t" (by simp))]
    exact h.iOk (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := viMine) k3
      (by simp only [viMine, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [viMine, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "i" (by simp)), hl _ (a2 "t" (by simp))]
    exact h.iMine (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := viPos) k4
      (by simp only [viPos, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [viPos, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "i" (by simp))]
    exact h.iPos (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vnone) k5
      (by simp only [vnone, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vnone, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "ts" (by simp))]
    exact h.none (by omega)
  · have hn : vnever c'.pc = false := by simpa using k6
    have : vnever c'.pc = true := by simp only [vnever, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega
    rw [hn] at this; exact absurd this (by simp)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vtepEq) k7
      (by simp only [vtepEq, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vtepEq, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "ts" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.tepEq (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vmine) k8
      (by simp only [vmine, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vmine, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "ts" (by simp)), hl _ (a2 "t" (by simp))]
    exact h.mine (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := veRd) k9
      (by simp only [veRd, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [veRd, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "e" (by simp)), hl _ (a2 "ts" (by simp))]
    exact h.eRd (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := voPos) k14
      (by simp only [voPos, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [voPos, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp))]
    exact h.oPos (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := voNone) k15
      (by simp only [voNone, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [voNone, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp))]
    exact h.oNone (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vpLe) k16
      (by simp only [vpLe, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vpLe, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "p" (by simp)), hl _ (a2 "r" (by simp))]
    exact h.pLe (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vmoved) k17
      (by simp only [vmoved, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vmoved, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.moved (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vgood) k18
      (by simp only [vgood, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vgood, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.good (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vgoodHop) k19
      (by simp only [vgoodHop, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vgoodHop, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.goodHop (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := vok) k20
      (by simp only [vok, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vok, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "ok" (by simp)), hl _ (a2 "x" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))] at e0
    simp only [hl _ (a2 "ok" (by simp)), hl _ (a2 "x" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.ok (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := vgoodR) k21
      (by simp only [vgoodR, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vgoodR, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "ts" (by simp)), hl _ (a2 "t" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.goodR (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vownA) k22
      (by simp only [vownA, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vownA, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "l" (by simp)), hl _ (a2 "r" (by simp))]
    exact h.ownA (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vownB) k23
      (by simp only [vownB, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vownB, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "r" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "r" (by simp))]
    exact h.ownB (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := vownC) k24
      (by simp only [vownC, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vownC, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "r" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "r" (by simp))]
    exact h.ownC (by omega) e0

theorem neutral_v {k : Fin n} {v : Nat} {ins : Instr} (hV : Cov s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : cvOK (s.cpu k).pc ins = true) :
    Cov (step prog s k v) := by
  simp only [cvOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨hpl, k1⟩, k2⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  have hq' := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  exact hV.loc k (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _)
    ((hV.cpu k).keep (Wait.exec_id s.g (s.cpu k) v ins) (exec_frame _ _ _ _)
      (by simpa only [Bool.and_eq_true] using hq'))

/-! ## The cases by name -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The stepping CPU's clauses at its new pc, each goal once: out of
force, or carried from the old pc's; what is left, in the order of
the fields, is what the step brings into force. -/
macro "vk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).iRd (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).iOk (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).iMine (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).iPos (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).none (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first | (focus (intro hq; dsimp only at hq; omega)) | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).tepEq (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).mine (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).eRd (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).oPos (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).oNone (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).pLe (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).moved (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).good (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (hV.cpu k).goodHop (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (hV.cpu k).ok (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).goodR (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).ownA (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (hV.cpu k).ownB (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (hV.cpu k).ownC (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left))

set_option hygiene false in
/-- A step that writes no record: the goals are the CPU's clauses the
step brings into force. -/
macro "vloc " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine hV.loc k (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def])) ?_
  vk $hp))

set_option hygiene false in
/-- One arm of a branch. -/
macro "varm " hp:ident : tactic => `(tactic| (
  refine hV.loc k rfl rfl ?_
  vk $hp))

set_option hygiene false in
/-- A write of a record's word by a CPU that holds its lock's chain
(`hh`): another CPU's clauses are of locks whose chains it holds. -/
macro "vwr " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine Cov.mk' k ?_ (fun c hck => (hV.cpu c).frame hI hK hF (fun y hy => ?_))
  rotate_left
  · have e := lock_ne_of_chain hI hck hy hh
    simp [Store.set_def, e]
  vk $hp))

set_option hygiene false in
/-- The walker's own lock's record across its write of the record of
a lock hopped to (`hts`: the index is the lock stood at). -/
macro "vown" : tactic => `(tactic| (
  intro _ hne
  have hne' : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa [upd_apply] using hne
  have hf := (hV.cpu k).ownB (by omega) hne'
  have e : (s.cpu k).l "l" ≠ (s.cpu k).l "ts" := by rw [hts]; exact Ne.symm hne'
  simpa [Store.set_def, upd_apply, e] using hf))

/-- A load of the record. -/
theorem cv_ld (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 119 ∨ (s.cpu k).pc = 138 ∨ (s.cpu k).pc = 148 ∨
      (s.cpu k).pc = 277 ∨ (s.cpu k).pc = 342) : Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp | hp
  all_goals
    vloc hp
    intro _; simp [upd_apply]

/-- A load of the level the record lends. -/
theorem cv_lde (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 129 ∨ (s.cpu k).pc = 142 ∨ (s.cpu k).pc = 281 ∨
      (s.cpu k).pc = 352) : Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    vloc hp
    intro _; simp [upd_apply]

/-- lend_return's test: the record lends to its thread, or there is
nothing to give back. -/
theorem cv_rt (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 52 ∨ (s.cpu k).pc = 278) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    step_simp hp prog_eq
    split <;> rename_i hc
    · varm hp
    · varm hp
      intro _; simpa using hc

/-- A write of the record's thread to none: lend_return's and the
waive's. -/
theorem cv_clr (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 282) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hh := ts_holds hI hK hF (c := k) (by omega)
    vwr hp

theorem cv_143 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 143) : Cov (step prog s k v) := by
  have hh := ts_holds hI hK hF (c := k) (by omega)
  have hts := (hF.cpu k).tsX (by omega)
  vwr hp
  · intro _; simp [Store.set_def]
  · vown

theorem cv_71 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 71) : Cov (step prog s k v) := by
  vloc hp
  intro _; simp [upd_apply]

theorem cv_90 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 90) : Cov (step prog s k v) := by
  vloc hp
  intro _ hne; exact absurd (by simp [upd_apply]) hne

/-- The walk's loop: its test is `tt`, and the exit the listing
names is never taken. -/
theorem cv_92 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 92) : Cov (step prog s k v) := by
  step_simp hp prog_eq
  simp only [↓reduceIte]
  varm hp

/-- The walk's test of the thread it read. -/
theorem cv_97 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 97) : Cov (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
    intro _; simpa using hc
  · varm hp
    intro _; simpa using hc

/-- The walk leaves a lock it found free and lending to nobody. At
its own lock nothing is claimed; past a hop its own lock is lent. -/
theorem cv_102 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 102) : Cov (step prog s k v) := by
  have ho := (hV.cpu k).oNone (by omega)
  have hb := (hV.cpu k).ownB (by omega)
  vloc hp
  intro _ h
  rcases h with h | h
  · exact hb h
  · exact absurd ho h

theorem cv_103 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 103) : Cov (step prog s k v) :=
  ((hI.cpu k).dead (Or.inl hp)).elim

/-- turnstile_best found a better level. -/
theorem cv_112 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 112) : Cov (step prog s k v) := by
  have hq := (hI.cpu k).qP (by omega)
  have hle := (hV.cpu k).pLe (by omega)
  vloc hp
  intro _; simp [upd_apply]; omega

/-- lend_inherit's first test: refused, or not. -/
theorem cv_ref (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 120 ∨ (s.cpu k).pc = 343) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    step_simp hp prog_eq
    split <;> rename_i hc
    · varm hp
    · varm hp
      intro _
      by_cases h0 : (s.cpu k).l "i" = 0
      · exact Or.inl h0
      · right; simpa [h0] using hc

theorem cv_121 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 121) : Cov (step prog s k v) := by
  vloc hp
  intro _ hne; exact absurd (by simp [upd_apply]) hne

/-- lend_inherit's second test: the record lends to nobody, or to
its thread already. -/
theorem cv_fst (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 124 ∨ (s.cpu k).pc = 347) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hi := (hV.cpu k).iRd (by omega)
    have hok := (hV.cpu k).iOk (by omega)
    step_simp hp prog_eq
    split <;> rename_i hc
    · varm hp
      intro _; rw [← hi]; simpa using hc
    · varm hp
      intro _
      rcases hok with h | h
      · exact absurd h (by simpa using hc)
      · rw [← hi]; exact h

/-- lend_inherit writes the level: before the thread (126, 155, 349)
or over the old level of a record that lends to its thread already
(132, 355). -/
theorem cv_lvl (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 126 ∨ (s.cpu k).pc = 132 ∨ (s.cpu k).pc = 155) :
    Cov (step prog s k v) := by
  rcases hp with hp | hp | hp
  all_goals
    have hh := ts_holds hI hK hF (c := k) (by omega)
    have hts := (hF.cpu k).tsX (by omega)
    vwr hp
    · intro _; simp [Store.set_def]
    · vown

theorem cv_lvlR (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 349 ∨ (s.cpu k).pc = 355) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hh := ts_holds hI hK hF (c := k) (by omega)
    vwr hp
    intro _; simp [Store.set_def]

/-- lend_inherit writes the thread, in the walk: the record lends to
the thread the walk read, at the walk's level. -/
theorem cv_inh (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 127 ∨ (s.cpu k).pc = 156) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hh := ts_holds hI hK hF (c := k) (by omega)
    have hts := (hF.cpu k).tsX (by omega)
    have hto := (hC.cpu k).tO (by omega)
    have htp := (hV.cpu k).tepEq (by omega)
    have htp' : s.g "tepri" ((s.cpu k).l "x") = (s.cpu k).l "p" := by rw [← hts]; exact htp
    vwr hp
    · intro _
      exact ⟨by simp [Store.set_def, upd_apply, hts, hto], by simp [Store.set_def, upd_apply, htp']⟩
    · vown

/-- The same in the release, to the thread it popped. -/
theorem cv_350 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 350) : Cov (step prog s k v) := by
  have hh := ts_holds hI hK hF (c := k) (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  vwr hp
  intro _
  exact ⟨by simp [Store.set_def], by simp [Store.set_def, htp]⟩

/-- lend_inherit's test of the level, in the walk: raise, or leave
the record at its better level. -/
theorem cv_130 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 130) : Cov (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hm := (hV.cpu k).mine (by omega)
  have he := (hV.cpu k).eRd (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · varm hp
    intro _
    have hle : (s.cpu k).l "e" ≤ (s.cpu k).l "p" := Nat.le_of_not_lt (fun hlt => hc (decide_eq_true hlt))
    dsimp only
    rw [← hts, hm, ← he]
    exact ⟨hto, hle⟩

theorem cv_353 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 353) : Cov (step prog s k v) := by
  have hm := (hV.cpu k).mine (by omega)
  have he := (hV.cpu k).eRd (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · varm hp
    intro _
    have hle : (s.cpu k).l "e" ≤ (s.cpu k).l "p" := Nat.le_of_not_lt (fun hlt => hc (decide_eq_true hlt))
    dsimp only
    rw [hm, ← he]
    exact ⟨rfl, hle⟩

/-- The old level given back: the record lends to the thread at the
walk's level. -/
theorem cv_133 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 133) : Cov (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hm := (hV.cpu k).mine (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  have hx := hts.symm
  vloc hp
  intro _
  refine ⟨?_, ?_⟩ <;> simp [upd_apply, hx, hm, htp, hto]

theorem cv_356 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 356) : Cov (step prog s k v) := by
  have hm := (hV.cpu k).mine (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  vloc hp
  intro _
  refine ⟨?_, ?_⟩ <;> simp [upd_apply, hm, htp]

theorem cv_136 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 136) : Cov (step prog s k v) := by
  have hg := (hV.cpu k).good (by omega)
  vloc hp
  intro _ _; exact hg

/-- The walk's test of the first lend_inherit. -/
theorem cv_137 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 137) : Cov (step prog s k v) := by
  have hok := (hV.cpu k).ok (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · varm hp
    intro _; exact hok (by simpa using hc)

/-- lend_waive's test. -/
theorem cv_139 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 139) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
    intro _; rw [← hi]; simpa using hc
  · varm hp
    intro _; simpa using hc

/-- After the waive the record lends to nobody: the second
lend_inherit is not refused (149) and lends afresh (153). -/
theorem cv_149 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 149) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  have hn := (hV.cpu k).none (by omega)
  have hi0 : (s.cpu k).l "i" = 0 := by rw [hi]; exact hn
  step_simp hp prog_eq
  split <;> rename_i hc
  · exfalso; simp [hi0] at hc
  · varm hp
    intro _; exact Or.inl hi0

theorem cv_153 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 153) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  have hn := (hV.cpu k).none (by omega)
  have hi0 : (s.cpu k).l "i" = 0 := by rw [hi]; exact hn
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · exfalso; simp [hi0] at hc

/-- The walk has lent at the lock it stands at and reads where the
thread sleeps: its own lock is lent, at once if it stands there. -/
theorem cv_168 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 168) : Cov (step prog s k v) := by
  have hg := (hV.cpu k).good (by omega)
  have hle := (hV.cpu k).pLe (by omega)
  have ho := (hV.cpu k).oPos (by omega)
  have hb := (hV.cpu k).ownB (by omega)
  vloc hp
  · intro _ _; simpa [upd_apply] using hg
  · intro _
    have hg2 := hg.2
    by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
    · have h1 : s.g "inh" ((s.cpu k).l "l") ≠ 0 := by rw [← e, hg.1]; exact ho
      have h2 : s.g "tepri" ((s.cpu k).l "l") ≤ (s.cpu k).l "r" := by rw [← e]; omega
      simpa [upd_apply] using And.intro h1 h2
    · simpa [upd_apply] using hb e

/-- The walk ends past its first lend_inherit. -/
theorem cv_end (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 174 ∨ (s.cpu k).pc = 184 ∨ (s.cpu k).pc = 198 ∨ (s.cpu k).pc = 205) :
    Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp
  all_goals
    have ha := (hV.cpu k).ownA (by omega)
    vloc hp
    intro _ _; exact ha

theorem cv_230 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 230) : Cov (step prog s k v) := by
  have hpass := (hK.cpu k).passK (Or.inr (by omega))
  have hoc := (hI.cpu k).ocK (Or.inl (by omega))
  have hch0 : (s.cpu k).l "ch" ≠ 0 := by omega
  have hab := (hI.cpu k).chAbove (by omega) hch0
  have hne : (s.cpu k).l "l2" ≠ (s.cpu k).l "l" := fun e => by
    rw [e] at hpass; omega
  vloc hp
  intro _; simpa [upd_apply] using hne

theorem cv_231 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 231) : Cov (step prog s k v) := by
  have ha := (hV.cpu k).ownA (by omega)
  vloc hp
  intro _ _; exact ha

/-- Retire clears `inh[rl]` on a dead lock whose `inh` is already 0. -/
theorem cv_405 (hI : Inv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 405) : Cov (step prog s k v) := by
  have hdead : s.g "gets" ((s.cpu k).l "rl") % 2 = 1 :=
    ((hI.cpu k).retB (by omega)).1
  have hinh0 : s.g "inh" ((s.cpu k).l "rl") = 0 :=
    Classical.byContradiction fun hne => by
      rcases hC.lends _ hne with e | ⟨j, -, hl, hwin⟩
      · exact hne (e.symm.trans (hI.life.dead _ hdead).2.1)
      · have hal : s.g "gets" ((s.cpu j).l "l") % 2 = 0 := by
          rcases hwin with hr | ht
          · unfold relWin at hr
            exact inUse_alive hI (by unfold inUse; omega)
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
  refine hV.loc k (funext fun y => by
    simp only [Store.set_def]
    split
    · rename_i ey; rw [ey.2, hinh0]
    · rfl) rfl ?_
  vk hp

/-! ## Every step, every reachable state -/

theorem cov_step (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n)
    (v : Nat) : Cov (step prog s k v) := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hV
  have hN : (s.cpu k).pc < 412 := by omega
  by_cases hnv : (150 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 152) ∨ (158 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 163)
  · exact absurd hnv (hV.cpu k).never
  cases hx : vPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblV hN hx
    rw [← progL.2] at hi
    exact neutral_v hV hi ho
  | true =>
    simp only [vPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have h51 := cv_ld hI hF hC hV k v
    have h55 := cv_lde hI hF hC hV k v
    have h52 := cv_rt hI hF hC hV k v
    have h56 := cv_clr hI hK hF hC hV k v
    have h120 := cv_ref hI hF hC hV k v
    have h124 := cv_fst hI hF hC hV k v
    have h126 := cv_lvl hI hK hF hC hV k v
    have h349 := cv_lvlR hI hK hF hC hV k v
    have h127 := cv_inh hI hK hF hC hV k v
    have h174 := cv_end hI hF hC hV k v
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp
    · exact h51 (by omega)
    · exact h52 (by omega)
    · exact h55 (by omega)
    · exact h56 (by omega)
    · exact cv_71 hI hF hC hV k v hp
    · exact cv_90 hI hF hC hV k v hp
    · exact cv_92 hI hF hC hV k v hp
    · exact cv_97 hI hF hC hV k v hp
    · exact cv_102 hI hF hC hV k v hp
    · exact cv_103 hI hF hC hV k v hp
    · exact cv_112 hI hF hC hV k v hp
    · exact h51 (by omega)
    · exact h120 (by omega)
    · exact cv_121 hI hF hC hV k v hp
    · exact h124 (by omega)
    · exact h126 (by omega)
    · exact h127 (by omega)
    · exact h55 (by omega)
    · exact cv_130 hI hF hC hV k v hp
    · exact h126 (by omega)
    · exact cv_133 hI hF hC hV k v hp
    · exact cv_136 hI hF hC hV k v hp
    · exact cv_137 hI hF hC hV k v hp
    · exact h51 (by omega)
    · exact cv_139 hI hF hC hV k v hp
    · exact h55 (by omega)
    · exact cv_143 hI hK hF hC hV k v hp
    · exact h51 (by omega)
    · exact cv_149 hI hF hC hV k v hp
    · exact absurd (Or.inl (by omega)) hnv
    · exact absurd (Or.inl (by omega)) hnv
    · exact absurd (Or.inl (by omega)) hnv
    · exact cv_153 hI hF hC hV k v hp
    · exact h126 (by omega)
    · exact h127 (by omega)
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact cv_168 hI hF hC hV k v hp
    · exact h174 (by omega)
    · exact h174 (by omega)
    · exact h174 (by omega)
    · exact h174 (by omega)
    · exact cv_230 hI hK hF hC hV k v hp
    · exact cv_231 hI hF hC hV k v hp
    · exact h51 (by omega)
    · exact h52 (by omega)
    · exact h55 (by omega)
    · exact h56 (by omega)
    · exact h51 (by omega)
    · exact h120 (by omega)
    · exact h124 (by omega)
    · exact h349 (by omega)
    · exact cv_350 hI hK hF hC hV k v hp
    · exact h55 (by omega)
    · exact cv_353 hI hF hC hV k v hp
    · exact h349 (by omega)
    · exact cv_356 hI hF hC hV k v hp
    · exact cv_405 hI hC hV k v hp

theorem cov_init : Cov (init n) where
  cpu := fun c => by
    constructor <;> simp [init]

/-- **The cover's invariant, of every reachable state.** -/
theorem cov_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    Cov s := by
  induction h with
  | refl => exact cov_init
  | next i v hr ih =>
    exact cov_step (inv_reach hr) (claim_reach hn hr) (finv_reach hn hr) (cinv_reach hn hr) ih i v

/-! ## The theorems -/

/-- **What a hop leaves.** When the walk has done with lend_inherit
at the lock `x` it stands at, and for as long as it holds that lock's
chain (to 168; to 170 at a lock that is not its own), the lock's
record lends to the thread `o` the walk read (the owner, or at a free
lock the thread lent to), at a level at least as good as the level
`p` the walk carries. -/
theorem hop_lends (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : (164 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 168) ∨
      (169 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 170 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l")) :
    s.g "inh" ((s.cpu c).l "x") = (s.cpu c).l "o" ∧ (s.cpu c).l "o" ≠ 0 ∧
      s.g "tepri" ((s.cpu c).l "x") ≤ (s.cpu c).l "p" := by
  have hc := (cov_reach hn h).cpu c
  have ho := hc.oPos (by omega)
  rcases hp with hp | ⟨h1, h2, h3⟩
  · have a := hc.good (by omega)
    exact ⟨a.1, ho, a.2⟩
  · have a := hc.goodHop ⟨h1, h2⟩ h3
    exact ⟨a.1, ho, a.2⟩

/-- **One refusal to a hop.** After lend_waive the record lends to
nobody, so the second lend_inherit is not refused (150 to 152) and
does not find a level to raise (158 to 163). -/
theorem second_inherit_accepts (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (c : Fin n) :
    ¬ ((150 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 152) ∨ (158 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 163)) :=
  ((cov_reach hn h).cpu c).never

/-- **The caller's lock stays lent.** From the first hop's
lend_inherit to the release of its chain lock before it sleeps, the
caller's own lock's record lends to some thread at a level at least
as good as the caller's own (`r`, what the scan of its counts
answered); but for a walk that found its lock free and lent to
nobody. -/
theorem own_lent (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : (169 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 231) ∨
      (92 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 168 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l") ∨
      (232 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236 ∧
        ((s.cpu c).l "x" ≠ (s.cpu c).l "l" ∨ (s.cpu c).l "o" ≠ 0))) :
    s.g "inh" ((s.cpu c).l "l") ≠ 0 ∧ s.g "tepri" ((s.cpu c).l "l") ≤ (s.cpu c).l "r" := by
  have hc := (cov_reach hn h).cpu c
  rcases hp with hp | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hc.ownA hp
  · exact hc.ownB ⟨by omega, h2⟩ h3
  · exact hc.ownC ⟨h1, h2⟩ h3

/-- **What a release leaves.** A release that has lent to the thread
it popped (it was not refused: the record lent to nobody, or to that
thread): the lock's record lends to the thread, at the best level
the release found among the sleepers that remain, or better. -/
theorem release_lends (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n) (hp : (s.cpu c).pc = 351 ∨ (357 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 359)) :
    s.g "inh" ((s.cpu c).l "l") = (s.cpu c).l "t" ∧
      s.g "tepri" ((s.cpu c).l "l") ≤ (s.cpu c).l "p" := by
  have a := ((cov_reach hn h).cpu c).goodR hp
  rw [((finv_reach hn h).cpu c).tsRel (by omega)] at a
  exact a

/-- info: 'Concurrency.LendLock2.cov_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cov_reach

/-- info: 'Concurrency.LendLock2.hop_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_lends

/-- info: 'Concurrency.LendLock2.own_lent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_lent

end Concurrency.LendLock2
