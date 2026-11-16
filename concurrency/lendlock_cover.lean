-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_cand

/-!
# concurrency/lendlock_cover.lean

What a walk and a release leave lent, of concurrency/lendlock.lean's
listing (PLAN.md, "G8f"): the rest of lend_walk2_cover.lean's `CovOK`
at this listing's pcs, a layer on the first invariant
(concurrency/lendlock_step.lean), the flag's (lendlock_flag.lean:
which lock a record's index is) and the candidates'
(lendlock_cand.lean: whose thread `t` is). Of every state the listing
reaches on at most four CPUs (`n + n ≤ 8`), under SC.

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
two words of the record it is at, by pc, in lend_return (42 to 48,
251 to 257), lend_inherit (110 to 127, 139 to 156, 316 to 333) and
lend_waive (129 to 137). A record's words are written by a holder of
its lock's chain, and each clause that reads them is a holder's
(`CovOK.frame`).

What is not the family's. Its `CovOK` reads the record of the lock
the walk stands at (`x`) in the walk and of the CPU's lock (`l`) in
the release, a copy of each clause for each. Here the clauses inside
the three functions read the record through its index `ts`, once,
and lendlock_flag.lean says which lock that is; the clauses a caller
reads (`good`, `ok`, `own`) are of `x` and `l` as there. Its `good`
and `own` are each one clause with a test of the locals in the
range; here the range is the pc alone and the test an antecedent
(`goodHop`; `ownA`, `ownB`, `ownC`), so that the carry is a check of
the text, and `hop_lends` and `own_lent` state them as the family
does. The pcs this listing's compilation leaves unreached (the
else-jumps 45, 114, 132, 254, 320) are in the ranges they would
enter. The fast path of the release and the spin write no record and
are in no clause.

The method is lendlock_flag.lean's: the carry a Bool of an
instruction (`cvOK`, `tblV`), the rest a case each.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-- The per-CPU clauses (lend_walk2_cover.lean's `CovOK`, the names
its). `ts` is the record's index: the CPU's lock in lend_return and
in the release, the lock the walk stands at in the walk
(lendlock_flag.lean's `tsBlk`, `tsRel`, `tsX`). -/
structure CovOK (inh tep : Nat → Nat) (c : Cpu) : Prop where
  /-- The record as lend_return, lend_inherit and lend_waive read it. -/
  iRd : (c.pc = 43 ∨ (45 ≤ c.pc ∧ c.pc ≤ 47) ∨ c.pc = 111 ∨ (114 ≤ c.pc ∧ c.pc ≤ 115) ∨ c.pc = 130 ∨
    (132 ≤ c.pc ∧ c.pc ≤ 134) ∨ c.pc = 140 ∨ c.pc = 144 ∨ c.pc = 252 ∨ (254 ≤ c.pc ∧ c.pc ≤ 256) ∨
    c.pc = 317 ∨ (320 ≤ c.pc ∧ c.pc ≤ 321)) → c.l "i" = inh (c.l "ts")
  /-- lend_inherit is not refused: nobody is lent to, or its thread. -/
  iOk : ((114 ≤ c.pc ∧ c.pc ≤ 115) ∨ c.pc = 144 ∨ (320 ≤ c.pc ∧ c.pc ≤ 321)) → c.l "i" = 0 ∨
    c.l "i" = c.l "t"
  /-- lend_return gives back: the record lends to its thread. -/
  iMine : ((45 ≤ c.pc ∧ c.pc ≤ 47) ∨ (254 ≤ c.pc ∧ c.pc ≤ 256)) → c.l "i" = c.l "t"
  /-- lend_waive found a thread lent to. -/
  iPos : (132 ≤ c.pc ∧ c.pc ≤ 135) → c.l "i" ≠ 0
  /-- The record lends to nobody: read so by lend_inherit, or waived. -/
  none : ((116 ≤ c.pc ∧ c.pc ≤ 118) ∨ c.pc = 131 ∨ (135 ≤ c.pc ∧ c.pc ≤ 140) ∨ (144 ≤ c.pc ∧
    c.pc ≤ 147) ∨ (322 ≤ c.pc ∧ c.pc ≤ 324)) → inh (c.l "ts") = 0
  /-- After the waive the second lend_inherit is not refused and does
  not raise: it lends afresh. -/
  never : ¬ ((141 ≤ c.pc ∧ c.pc ≤ 143) ∨ (149 ≤ c.pc ∧ c.pc ≤ 154))
  /-- The level is written before the thread, and before the old
  level is given back. -/
  tepEq : (c.pc = 118 ∨ c.pc = 124 ∨ c.pc = 147 ∨ c.pc = 324 ∨ c.pc = 330) →
    tep (c.l "ts") = c.l "p"
  /-- The record lends to lend_inherit's thread already. -/
  mine : ((120 ≤ c.pc ∧ c.pc ≤ 124) ∨ (326 ≤ c.pc ∧ c.pc ≤ 330)) → inh (c.l "ts") = c.l "t"
  /-- The level the record lends, as read. -/
  eRd : (c.pc = 47 ∨ (121 ≤ c.pc ∧ c.pc ≤ 123) ∨ c.pc = 134 ∨ c.pc = 256 ∨ (327 ≤ c.pc ∧
    c.pc ≤ 329)) → c.l "e" = tep (c.l "ts")
  /-- The walk found a thread to lend to; or none, and leaves. -/
  oPos : (95 ≤ c.pc ∧ c.pc ≤ 214) → c.l "o" ≠ 0
  oNone : (88 ≤ c.pc ∧ c.pc ≤ 93) → c.l "o" = 0
  /-- The level the walk carries is at least as good as the
  blocker's own. -/
  pLe : (63 ≤ c.pc ∧ c.pc ≤ 218) → c.l "p" ≤ c.l "r"
  /-- A hop is to another lock. -/
  moved : c.pc = 214 → c.l "x" ≠ c.l "l"
  /-- Done with lend_inherit at the lock the walk stands at: the
  record lends to the thread the walk read, at the walk's level or
  better. To the drop of a hop's chain (`goodHop`). -/
  good : (c.pc = 119 ∨ (125 ≤ c.pc ∧ c.pc ≤ 127) ∨ c.pc = 148 ∨ (155 ≤ c.pc ∧ c.pc ≤ 159)) →
    inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  goodHop : (160 ≤ c.pc ∧ c.pc ≤ 162) → c.l "x" ≠ c.l "l" → inh (c.l "x") = c.l "o" ∧
    tep (c.l "x") ≤ c.l "p"
  /-- The first lend_inherit, if it was not refused. -/
  ok : (c.pc = 113 ∨ c.pc = 128) → c.l "ok" ≠ 0 → inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  /-- The release has lent to the thread it popped. -/
  goodR : (c.pc = 325 ∨ (331 ≤ c.pc ∧ c.pc ≤ 333)) → inh (c.l "ts") = c.l "t" ∧
    tep (c.l "ts") ≤ c.l "p"
  /-- The caller's own lock stays lent, at its own level or better,
  to its sleep; but for a walk that found its lock free and lent to
  nobody. -/
  ownA : (160 ≤ c.pc ∧ c.pc ≤ 214) → inh (c.l "l") ≠ 0 ∧ tep (c.l "l") ≤ c.l "r"
  ownB : (82 ≤ c.pc ∧ c.pc ≤ 159) → c.l "x" ≠ c.l "l" → inh (c.l "l") ≠ 0 ∧ tep (c.l "l") ≤ c.l "r"
  ownC : (215 ≤ c.pc ∧ c.pc ≤ 218) → (c.l "x" ≠ c.l "l" ∨ c.l "o" ≠ 0) → inh (c.l "l") ≠ 0 ∧
    tep (c.l "l") ≤ c.l "r"

/-- **The cover's invariant.** -/
structure Cov (s : Sys n) : Prop where
  cpu : ∀ c, CovOK (s.g "inh") (s.g "tepri") (s.cpu c)

/-! ## Across a step -/

/-- Inside lend_return, lend_inherit and lend_waive the CPU holds the
chain of the lock whose record `ts` is. -/
theorem ts_holds {g : Store} {c : Cpu} (hF : FlagCpu g c)
    (h : (43 ≤ c.pc ∧ c.pc ≤ 47) ∨ (110 ≤ c.pc ∧ c.pc ≤ 147) ∨ (252 ≤ c.pc ∧ c.pc ≤ 256) ∨
      (316 ≤ c.pc ∧ c.pc ≤ 333)) : Holds c (c.l "ts") := by
  rcases h with h | h | h | h
  · rw [hF.tsBlk (by omega)]
    exact outHolds (show (30 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218) by omega)
  · rw [hF.tsX (by omega)]
    exact pin_holds (show (84 ≤ c.pc ∧ c.pc ≤ 87) ∨ (95 ≤ c.pc ∧ c.pc ≤ 159) by omega)
  · rw [hF.tsRel (by omega)]
    exact relHolds (show 248 ≤ c.pc ∧ c.pc ≤ 343 by omega)
  · rw [hF.tsRel (by omega)]
    exact relHolds (show 248 ≤ c.pc ∧ c.pc ≤ 343 by omega)

/-- A CPU's clauses across a write to the record of a lock whose
chain it does not hold. -/
theorem CovOK.frame {inh tep inh' tep' : Nat → Nat} {g : Store} {c : Cpu} (h : CovOK inh tep c)
    (hF : FlagCpu g c)
    (hf : ∀ y, Holds c y → inh' y = inh y ∧ tep' y = tep y) : CovOK inh' tep' c := by
  have hts : ((43 ≤ c.pc ∧ c.pc ≤ 47) ∨ (110 ≤ c.pc ∧ c.pc ≤ 147) ∨ (252 ≤ c.pc ∧ c.pc ≤ 256) ∨
      (316 ≤ c.pc ∧ c.pc ≤ 333)) →
      inh' (c.l "ts") = inh (c.l "ts") ∧ tep' (c.l "ts") = tep (c.l "ts") :=
    fun a => hf _ (ts_holds hF a)
  have hx : ((84 ≤ c.pc ∧ c.pc ≤ 87) ∨ (95 ≤ c.pc ∧ c.pc ≤ 159)) →
      inh' (c.l "x") = inh (c.l "x") ∧ tep' (c.l "x") = tep (c.l "x") :=
    fun a => hf _ (pin_holds a)
  have hl : (37 ≤ c.pc ∧ c.pc ≤ 218) →
      inh' (c.l "l") = inh (c.l "l") ∧ tep' (c.l "l") = tep (c.l "l") :=
    fun a => hf _ (outHolds (show (30 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218) by omega))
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
    have e := hf _ (hopHolds (show hopOldP c.pc by unfold hopOldP; omega) e0)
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

def viRd (p : Nat) : Bool := p == 43 || rg 45 47 p || p == 111 || rg 114 115 p || p == 130 ||
  rg 132 134 p || p == 140 || p == 144 || p == 252 || rg 254 256 p || p == 317 || rg 320 321 p
def viOk (p : Nat) : Bool := rg 114 115 p || p == 144 || rg 320 321 p
def viMine (p : Nat) : Bool := rg 45 47 p || rg 254 256 p
def viPos (p : Nat) : Bool := rg 132 135 p
def vnone (p : Nat) : Bool := rg 116 118 p || p == 131 || rg 135 140 p || rg 144 147 p ||
  rg 322 324 p
def vnever (p : Nat) : Bool := rg 141 143 p || rg 149 154 p
def vtepEq (p : Nat) : Bool := p == 118 || p == 124 || p == 147 || p == 324 || p == 330
def vmine (p : Nat) : Bool := rg 120 124 p || rg 326 330 p
def veRd (p : Nat) : Bool := p == 47 || rg 121 123 p || p == 134 || p == 256 || rg 327 329 p
def voPos (p : Nat) : Bool := rg 95 214 p
def voNone (p : Nat) : Bool := rg 88 93 p
def vpLe (p : Nat) : Bool := rg 63 218 p
def vmoved (p : Nat) : Bool := p == 214
def vgood (p : Nat) : Bool := p == 119 || rg 125 127 p || p == 148 || rg 155 159 p
def vgoodHop (p : Nat) : Bool := rg 160 162 p
def vok (p : Nat) : Bool := p == 113 || p == 128
def vgoodR (p : Nat) : Bool := p == 325 || rg 331 333 p
def vownA (p : Nat) : Bool := rg 160 214 p
def vownB (p : Nat) : Bool := rg 82 159 p
def vownC (p : Nat) : Bool := rg 215 218 p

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
  [42, 43, 46, 47, 62, 81, 82, 87, 93, 94, 103, 110, 111, 112, 115, 117, 118, 120, 121, 123, 124, 127,
   128, 129, 130, 133, 134, 139, 140, 141, 142, 143, 144, 146, 147, 149, 150, 151, 152, 153, 154,
   159, 166, 181, 188, 213, 214, 251, 252, 255, 256, 316, 317, 321, 323, 324, 326, 327, 329, 330]


set_option maxRecDepth 100000 in
theorem tblV : allPcs progL.1 351 (fun p => vPcs.contains p) cvOK = true := by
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩,
    k14⟩, k15⟩, k16⟩, k17⟩, k18⟩, k19⟩, k20⟩ := hk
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
  · obtain ⟨a1, a2⟩ := stay_sound (R := voPos) k10
      (by simp only [voPos, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [voPos, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp))]
    exact h.oPos (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := voNone) k11
      (by simp only [voNone, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [voNone, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "o" (by simp))]
    exact h.oNone (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vpLe) k12
      (by simp only [vpLe, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vpLe, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "p" (by simp)), hl _ (a2 "r" (by simp))]
    exact h.pLe (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vmoved) k13
      (by simp only [vmoved, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vmoved, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.moved (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vgood) k14
      (by simp only [vgood, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vgood, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.good (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vgoodHop) k15
      (by simp only [vgoodHop, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vgoodHop, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.goodHop (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := vok) k16
      (by simp only [vok, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vok, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "ok" (by simp)), hl _ (a2 "x" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))] at e0
    simp only [hl _ (a2 "ok" (by simp)), hl _ (a2 "x" (by simp)), hl _ (a2 "o" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.ok (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := vgoodR) k17
      (by simp only [vgoodR, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vgoodR, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "ts" (by simp)), hl _ (a2 "t" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.goodR (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vownA) k18
      (by simp only [vownA, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vownA, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "l" (by simp)), hl _ (a2 "r" (by simp))]
    exact h.ownA (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vownB) k19
      (by simp only [vownB, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vownB, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "r" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "r" (by simp))]
    exact h.ownB (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := vownC) k20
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
  refine Cov.mk' k ?_ (fun c hck => (hV.cpu c).frame (hF.cpu c) (fun y hy => ?_))
  rotate_left
  · have e := holds_ne hI hck hy hh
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
    (hp : (s.cpu k).pc = 42 ∨ (s.cpu k).pc = 110 ∨ (s.cpu k).pc = 129 ∨ (s.cpu k).pc = 139 ∨
      (s.cpu k).pc = 251 ∨ (s.cpu k).pc = 316) : Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp | hp
  all_goals
    vloc hp
    intro _; simp [upd_apply]

/-- A load of the level the record lends. -/
theorem cv_lde (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 46 ∨ (s.cpu k).pc = 120 ∨ (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 255 ∨
      (s.cpu k).pc = 326) : Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    vloc hp
    intro _; simp [upd_apply]

/-- lend_return's test: the record lends to its thread, or there is
nothing to give back. -/
theorem cv_rt (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 252) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    step_simp hp prog_eq
    split <;> rename_i hc
    · varm hp
    · varm hp
      intro _; simpa using hc

/-- A write of the record's thread to none: lend_return's and the
waive's. -/
theorem cv_clr (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 256) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hh := ts_holds (hF.cpu k) (by omega)
    vwr hp

theorem cv_134 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 134) : Cov (step prog s k v) := by
  have hh := ts_holds (hF.cpu k) (by omega)
  have hts := (hF.cpu k).tsX (by omega)
  vwr hp
  · intro _; simp [Store.set_def]
  · vown

theorem cv_62 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 62) : Cov (step prog s k v) := by
  vloc hp
  intro _; simp [upd_apply]

theorem cv_81 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 81) : Cov (step prog s k v) := by
  vloc hp
  intro _ hne; exact absurd (by simp [upd_apply]) hne

/-- The walk's loop: its test is `tt`, and the exit the listing
names is never taken. -/
theorem cv_82 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 82) : Cov (step prog s k v) := by
  step_simp hp prog_eq
  simp only [↓reduceIte]
  varm hp

/-- The walk's test of the thread it read. -/
theorem cv_87 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 87) : Cov (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
    intro _; simpa using hc
  · varm hp
    intro _; simpa using hc

/-- The walk leaves a lock it found free and lending to nobody. At
its own lock nothing is claimed; past a hop its own lock is lent. -/
theorem cv_93 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 93) : Cov (step prog s k v) := by
  have ho := (hV.cpu k).oNone (by omega)
  have hb := (hV.cpu k).ownB (by omega)
  vloc hp
  intro _ h
  rcases h with h | h
  · exact hb h
  · exact absurd ho h

theorem cv_94 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 94) : Cov (step prog s k v) :=
  ((hI.cpu k).dead (Or.inl hp)).elim

/-- turnstile_best found a better level. -/
theorem cv_103 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 103) : Cov (step prog s k v) := by
  have hq := (hI.cpu k).qP (by omega)
  have hle := (hV.cpu k).pLe (by omega)
  vloc hp
  intro _; simp [upd_apply]; omega

/-- lend_inherit's first test: refused, or not. -/
theorem cv_ref (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 111 ∨ (s.cpu k).pc = 317) : Cov (step prog s k v) := by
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

theorem cv_112 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 112) : Cov (step prog s k v) := by
  vloc hp
  intro _ hne; exact absurd (by simp [upd_apply]) hne

/-- lend_inherit's second test: the record lends to nobody, or to
its thread already. -/
theorem cv_fst (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 115 ∨ (s.cpu k).pc = 321) : Cov (step prog s k v) := by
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

/-- lend_inherit writes the level: before the thread (117, 146, 323)
or over the old level of a record that lends to its thread already
(123, 329). -/
theorem cv_lvl (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 123 ∨ (s.cpu k).pc = 146) :
    Cov (step prog s k v) := by
  rcases hp with hp | hp | hp
  all_goals
    have hh := ts_holds (hF.cpu k) (by omega)
    have hts := (hF.cpu k).tsX (by omega)
    vwr hp
    · intro _; simp [Store.set_def]
    · vown

theorem cv_lvlR (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 323 ∨ (s.cpu k).pc = 329) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hh := ts_holds (hF.cpu k) (by omega)
    vwr hp
    intro _; simp [Store.set_def]

/-- lend_inherit writes the thread, in the walk: the record lends to
the thread the walk read, at the walk's level. -/
theorem cv_inh (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 118 ∨ (s.cpu k).pc = 147) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hh := ts_holds (hF.cpu k) (by omega)
    have hts := (hF.cpu k).tsX (by omega)
    have hto := (hC.cpu k).tO (by omega)
    have htp := (hV.cpu k).tepEq (by omega)
    have htp' : s.g "tepri" ((s.cpu k).l "x") = (s.cpu k).l "p" := by rw [← hts]; exact htp
    vwr hp
    · intro _
      exact ⟨by simp [Store.set_def, upd_apply, hts, hto], by simp [Store.set_def, upd_apply, htp']⟩
    · vown

/-- The same in the release, to the thread it popped. -/
theorem cv_324 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 324) : Cov (step prog s k v) := by
  have hh := ts_holds (hF.cpu k) (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  vwr hp
  intro _
  exact ⟨by simp [Store.set_def], by simp [Store.set_def, htp]⟩

/-- lend_inherit's test of the level, in the walk: raise, or leave
the record at its better level. -/
theorem cv_121 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 121) : Cov (step prog s k v) := by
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

theorem cv_327 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 327) : Cov (step prog s k v) := by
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
theorem cv_124 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 124) : Cov (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hm := (hV.cpu k).mine (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  have hx := hts.symm
  vloc hp
  intro _
  refine ⟨?_, ?_⟩ <;> simp [upd_apply, hx, hm, htp, hto]

theorem cv_330 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 330) : Cov (step prog s k v) := by
  have hm := (hV.cpu k).mine (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  vloc hp
  intro _
  refine ⟨?_, ?_⟩ <;> simp [upd_apply, hm, htp]

theorem cv_127 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 127) : Cov (step prog s k v) := by
  have hg := (hV.cpu k).good (by omega)
  vloc hp
  intro _ _; exact hg

/-- The walk's test of the first lend_inherit. -/
theorem cv_128 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 128) : Cov (step prog s k v) := by
  have hok := (hV.cpu k).ok (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · varm hp
    intro _; exact hok (by simpa using hc)

/-- lend_waive's test. -/
theorem cv_130 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 130) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
    intro _; rw [← hi]; simpa using hc
  · varm hp
    intro _; simpa using hc

/-- After the waive the record lends to nobody: the second
lend_inherit is not refused (140) and lends afresh (144). -/
theorem cv_140 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 140) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  have hn := (hV.cpu k).none (by omega)
  have hi0 : (s.cpu k).l "i" = 0 := by rw [hi]; exact hn
  step_simp hp prog_eq
  split <;> rename_i hc
  · exfalso; simp [hi0] at hc
  · varm hp
    intro _; exact Or.inl hi0

theorem cv_144 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 144) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  have hn := (hV.cpu k).none (by omega)
  have hi0 : (s.cpu k).l "i" = 0 := by rw [hi]; exact hn
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · exfalso; simp [hi0] at hc

/-- The walk has lent at the lock it stands at and reads where the
thread sleeps: its own lock is lent, at once if it stands there. -/
theorem cv_159 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 159) : Cov (step prog s k v) := by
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
    (hp : (s.cpu k).pc = 166 ∨ (s.cpu k).pc = 181 ∨ (s.cpu k).pc = 188) :
    Cov (step prog s k v) := by
  rcases hp with hp | hp | hp
  all_goals
    have ha := (hV.cpu k).ownA (by omega)
    vloc hp
    intro _ _; exact ha

theorem cv_213 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 213) : Cov (step prog s k v) := by
  have hne := (hI.cpu k).hopNe (Or.inr (Or.inr (by omega)))
  vloc hp
  intro _; simpa [upd_apply] using hne

theorem cv_214 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 214) : Cov (step prog s k v) := by
  have ha := (hV.cpu k).ownA (by omega)
  vloc hp
  intro _ _; exact ha

/-! ## Every step, every reachable state -/

theorem cov_step (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat) :
    Cov (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hV
  have hN : (s.cpu k).pc < 351 := by omega
  by_cases hnv : (141 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 143) ∨ (149 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 154)
  · exact absurd hnv (hV.cpu k).never
  cases hx : vPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblV hN hx
    rw [← progL.2] at hi
    exact neutral_v hV hi ho
  | true =>
    simp only [vPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have h42 := cv_ld hI hF hC hV k v
    have h46 := cv_lde hI hF hC hV k v
    have h43 := cv_rt hI hF hC hV k v
    have h47 := cv_clr hI hF hC hV k v
    have h111 := cv_ref hI hF hC hV k v
    have h115 := cv_fst hI hF hC hV k v
    have h117 := cv_lvl hI hF hC hV k v
    have h323 := cv_lvlR hI hF hC hV k v
    have h118 := cv_inh hI hF hC hV k v
    have h166 := cv_end hI hF hC hV k v
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp
    · exact h42 (by omega)
    · exact h43 (by omega)
    · exact h46 (by omega)
    · exact h47 (by omega)
    · exact cv_62 hI hF hC hV k v hp
    · exact cv_81 hI hF hC hV k v hp
    · exact cv_82 hI hF hC hV k v hp
    · exact cv_87 hI hF hC hV k v hp
    · exact cv_93 hI hF hC hV k v hp
    · exact cv_94 hI hF hC hV k v hp
    · exact cv_103 hI hF hC hV k v hp
    · exact h42 (by omega)
    · exact h111 (by omega)
    · exact cv_112 hI hF hC hV k v hp
    · exact h115 (by omega)
    · exact h117 (by omega)
    · exact h118 (by omega)
    · exact h46 (by omega)
    · exact cv_121 hI hF hC hV k v hp
    · exact h117 (by omega)
    · exact cv_124 hI hF hC hV k v hp
    · exact cv_127 hI hF hC hV k v hp
    · exact cv_128 hI hF hC hV k v hp
    · exact h42 (by omega)
    · exact cv_130 hI hF hC hV k v hp
    · exact h46 (by omega)
    · exact cv_134 hI hF hC hV k v hp
    · exact h42 (by omega)
    · exact cv_140 hI hF hC hV k v hp
    · exact absurd (Or.inl (by omega)) hnv
    · exact absurd (Or.inl (by omega)) hnv
    · exact absurd (Or.inl (by omega)) hnv
    · exact cv_144 hI hF hC hV k v hp
    · exact h117 (by omega)
    · exact h118 (by omega)
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact absurd (Or.inr (by omega)) hnv
    · exact cv_159 hI hF hC hV k v hp
    · exact h166 (by omega)
    · exact h166 (by omega)
    · exact h166 (by omega)
    · exact cv_213 hI hF hC hV k v hp
    · exact cv_214 hI hF hC hV k v hp
    · exact h42 (by omega)
    · exact h43 (by omega)
    · exact h46 (by omega)
    · exact h47 (by omega)
    · exact h42 (by omega)
    · exact h111 (by omega)
    · exact h115 (by omega)
    · exact h323 (by omega)
    · exact cv_324 hI hF hC hV k v hp
    · exact h46 (by omega)
    · exact cv_327 hI hF hC hV k v hp
    · exact h323 (by omega)
    · exact cv_330 hI hF hC hV k v hp

theorem cov_init : Cov (init n) where
  cpu := fun c => by
    constructor <;> simp [init]

/-- **The cover's invariant, of every reachable state.** -/
theorem cov_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    Cov s := by
  induction h with
  | refl => exact cov_init
  | next i v hr ih =>
    obtain ⟨hI, -, -⟩ := vinv_reach hn hr
    exact cov_step hI (finv_reach hn hr) (cinv_reach hn hr) ih i v

/-! ## The theorems -/

/-- **What a hop leaves.** When the walk has done with lend_inherit
at the lock `x` it stands at, and for as long as it holds that lock's
chain (to 159; to 162 at a lock that is not its own), the lock's
record lends to the thread `o` the walk read (the owner, or at a free
lock the thread lent to), at a level at least as good as the level
`p` the walk carries. -/
theorem hop_lends (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : (155 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 159) ∨
      (160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 162 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l")) :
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
nobody, so the second lend_inherit is not refused (141 to 143) and
does not find a level to raise (149 to 154). -/
theorem second_inherit_accepts (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) (c : Fin n) :
    ¬ ((141 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 143) ∨ (149 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 154)) :=
  ((cov_reach hn h).cpu c).never

/-- **The caller's lock stays lent.** From the first hop's
lend_inherit to the release of its chain lock before it sleeps, the
caller's own lock's record lends to some thread at a level at least
as good as the caller's own (`r`, what the scan of its counts
answered); but for a walk that found its lock free and lent to
nobody. -/
theorem own_lent (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : (160 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 214) ∨
      (82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 159 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l") ∨
      (215 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218 ∧
        ((s.cpu c).l "x" ≠ (s.cpu c).l "l" ∨ (s.cpu c).l "o" ≠ 0))) :
    s.g "inh" ((s.cpu c).l "l") ≠ 0 ∧ s.g "tepri" ((s.cpu c).l "l") ≤ (s.cpu c).l "r" := by
  have hc := (cov_reach hn h).cpu c
  rcases hp with hp | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hc.ownA hp
  · exact hc.ownB ⟨h1, h2⟩ h3
  · exact hc.ownC ⟨h1, h2⟩ h3

/-- **What a release leaves.** A release that has lent to the thread
it popped (it was not refused: the record lent to nobody, or to that
thread): the lock's record lends to the thread, at the best level
the release found among the sleepers that remain, or better. -/
theorem release_lends (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (c : Fin n) (hp : (s.cpu c).pc = 325 ∨ (331 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 333)) :
    s.g "inh" ((s.cpu c).l "l") = (s.cpu c).l "t" ∧
      s.g "tepri" ((s.cpu c).l "l") ≤ (s.cpu c).l "p" := by
  have a := ((cov_reach hn h).cpu c).goodR hp
  rw [((finv_reach hn h).cpu c).tsRel (by omega)] at a
  exact a

/-- info: 'Concurrency.LendLock.cov_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cov_reach

/-- info: 'Concurrency.LendLock.hop_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_lends

/-- info: 'Concurrency.LendLock.own_lent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_lent

end Concurrency.LendLock
