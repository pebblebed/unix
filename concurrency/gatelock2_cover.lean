-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_cand

/-!
# concurrency/gatelock2_cover.lean

What a walk and a release leave lent, of concurrency/gatelock2.lean's
listing, on at most `MAX_CPUS = 8` CPUs under SC (Linear PEB-1144).
This is concurrency/lendlock2_cover.lean at the gate-word listing's
pcs; the gate changes none of it (the record's two words are
written under the lock's chain, as there).

* `hop_lends`: done with lend_inherit at the lock it stands at, and
  while it holds that lock's chain, the lock's record lends to the
  thread the walk read there, at a level at least as good as the
  level the walk carries. The thread read there is the GATE's.
* `own_lent`: the caller's own lock stays lent, at its own level or
  better, to its sleep.
* `lcov_reach`: the invariant (`Cov`), of every reachable state.

Of this listing: the losing release's walk (318 to 459) runs
lend_inherit and lend_waive as the enroller's does, and every
clause of them is stated of both, the second walk's pcs the first's
moved by 219; `hop_lends` and `second_inherit_accepts` are of
either walk. NOT of the losing release: `pLe` and the three `own`
clauses, and so `own_lent`. They say the caller's own lock stays
lent to the caller's SLEEP at the caller's own level, and the
losing release does not sleep and carries no level of its own:
what it lends at its own lock it lends as at any lock it stands at
(`good`, from 392), at the best level it found on that lock's
queue. What IS of it, without the level: once its walk has lent at
its own lock, that lock's record lends to somebody while it walks
on and when it leaves (`ownA2`, `ownB2`, `ownC2`; `own_lent2`).
At its exit that is said only of a release that walked (`tw` not 0;
one that read no turnstile does not walk, `twZ`) and that did not
leave its own lock having found nobody to lend to. The busy layer
stands on it for a lock the losing release has hopped away from.

HOW THE SECOND WALK'S STATEMENTS WERE MADE. By the map of pcs, and
read against the listing: the 142 instructions at 318 to 459 are
those at 99 to 240, one for one, the only difference the jump
targets, each moved by 219 (compared instruction by instruction,
no mismatch). A clause at p + 219 is so the same clause at the same
instruction. What the map cannot know, what holds on entry and
what is of the caller, was read and not mapped.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n}

/-- The per-CPU clauses (lend_walk2_cover.lean's `CovOK`, the names
its). `ts` is the record's index: the CPU's lock in lend_return and
in the release, the lock the walk stands at in the walk
(gatelock2_flag.lean's `tsBlk`, `tsRel`, `tsX`). -/
structure CovOK (inh tep : Nat → Nat) (c : Cpu) : Prop where
  /-- The record as lend_return, lend_inherit and lend_waive read it. -/
  iRd : (c.pc = 61 ∨ (63 ≤ c.pc ∧ c.pc ≤ 65) ∨ c.pc = 129 ∨ (132 ≤ c.pc ∧ c.pc ≤ 133) ∨ c.pc = 148 ∨
    (150 ≤ c.pc ∧ c.pc ≤ 152) ∨ c.pc = 158 ∨ c.pc = 162 ∨ c.pc = 299 ∨ (301 ≤ c.pc ∧ c.pc ≤ 303) ∨
    c.pc = 522 ∨ (525 ≤ c.pc ∧ c.pc ≤ 526) ∨
    c.pc = 348 ∨ (351 ≤ c.pc ∧ c.pc ≤ 352) ∨ c.pc = 367 ∨ (369 ≤ c.pc ∧ c.pc ≤ 371) ∨ c.pc = 377 ∨ c.pc = 381) → c.l "i" = inh (c.l "ts")
  /-- lend_inherit is not refused: nobody is lent to, or its thread. -/
  iOk : ((132 ≤ c.pc ∧ c.pc ≤ 133) ∨ c.pc = 162 ∨ (525 ≤ c.pc ∧ c.pc ≤ 526) ∨
    (351 ≤ c.pc ∧ c.pc ≤ 352) ∨ c.pc = 381) → c.l "i" = 0 ∨
    c.l "i" = c.l "t"
  /-- lend_return gives back: the record lends to its thread. -/
  iMine : ((63 ≤ c.pc ∧ c.pc ≤ 65) ∨ (301 ≤ c.pc ∧ c.pc ≤ 303)) → c.l "i" = c.l "t"
  /-- lend_waive found a thread lent to. -/
  iPos : ((150 ≤ c.pc ∧ c.pc ≤ 153) ∨
    (369 ≤ c.pc ∧ c.pc ≤ 372)) → c.l "i" ≠ 0
  /-- The record lends to nobody: read so by lend_inherit, or waived. -/
  none : ((134 ≤ c.pc ∧ c.pc ≤ 136) ∨ c.pc = 149 ∨ (153 ≤ c.pc ∧ c.pc ≤ 158) ∨ (162 ≤ c.pc ∧
    c.pc ≤ 165) ∨ (527 ≤ c.pc ∧ c.pc ≤ 529) ∨
    (353 ≤ c.pc ∧ c.pc ≤ 355) ∨ c.pc = 368 ∨ (372 ≤ c.pc ∧ c.pc ≤ 377) ∨ (381 ≤ c.pc ∧ c.pc ≤ 384)) → inh (c.l "ts") = 0
  /-- After the waive the second lend_inherit is not refused and does
  not raise: it lends afresh. -/
  never : ¬ ((159 ≤ c.pc ∧ c.pc ≤ 161) ∨ (167 ≤ c.pc ∧ c.pc ≤ 172) ∨
    (378 ≤ c.pc ∧ c.pc ≤ 380) ∨ (386 ≤ c.pc ∧ c.pc ≤ 391))
  /-- The level is written before the thread, and before the old
  level is given back. -/
  tepEq : (c.pc = 136 ∨ c.pc = 142 ∨ c.pc = 165 ∨ c.pc = 529 ∨ c.pc = 535 ∨
    c.pc = 355 ∨ c.pc = 361 ∨ c.pc = 384) →
    tep (c.l "ts") = c.l "p"
  /-- The record lends to lend_inherit's thread already. -/
  mine : ((138 ≤ c.pc ∧ c.pc ≤ 142) ∨ (531 ≤ c.pc ∧ c.pc ≤ 535) ∨
    (357 ≤ c.pc ∧ c.pc ≤ 361)) → inh (c.l "ts") = c.l "t"
  /-- The level the record lends, as read. -/
  eRd : (c.pc = 65 ∨ (139 ≤ c.pc ∧ c.pc ≤ 141) ∨ c.pc = 152 ∨ c.pc = 303 ∨ (532 ≤ c.pc ∧
    c.pc ≤ 534) ∨
    (358 ≤ c.pc ∧ c.pc ≤ 360) ∨ c.pc = 371) → c.l "e" = tep (c.l "ts")
  /-- The walk found a thread to lend to; or none, and leaves. -/
  oPos : ((113 ≤ c.pc ∧ c.pc ≤ 240) ∨
    (332 ≤ c.pc ∧ c.pc ≤ 459)) → c.l "o" ≠ 0
  oNone : ((107 ≤ c.pc ∧ c.pc ≤ 111) ∨
    (326 ≤ c.pc ∧ c.pc ≤ 330)) → c.l "o" = 0
  /-- The level the walk carries is at least as good as the
  blocker's own. -/
  pLe : (81 ≤ c.pc ∧ c.pc ≤ 245) → c.l "p" ≤ c.l "r"
  /-- A hop is to another lock. -/
  moved : (c.pc = 240 ∨
    c.pc = 459) → c.l "x" ≠ c.l "l"
  /-- Done with lend_inherit at the lock the walk stands at: the
  record lends to the thread the walk read, at the walk's level or
  better. To the drop of a hop's chain (`goodHop`). -/
  good : (c.pc = 137 ∨ (143 ≤ c.pc ∧ c.pc ≤ 145) ∨ c.pc = 166 ∨ (173 ≤ c.pc ∧ c.pc ≤ 177) ∨
    c.pc = 356 ∨ (362 ≤ c.pc ∧ c.pc ≤ 364) ∨ c.pc = 385 ∨ (392 ≤ c.pc ∧ c.pc ≤ 396)) →
    inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  goodHop : ((178 ≤ c.pc ∧ c.pc ≤ 179) ∨
    (397 ≤ c.pc ∧ c.pc ≤ 398)) → c.l "x" ≠ c.l "l" → inh (c.l "x") = c.l "o" ∧
    tep (c.l "x") ≤ c.l "p"
  /-- The first lend_inherit, if it was not refused. -/
  ok : (c.pc = 131 ∨ c.pc = 146 ∨
    c.pc = 350 ∨ c.pc = 365) → c.l "ok" ≠ 0 → inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  /-- The release has lent to the thread it popped. -/
  goodR : (c.pc = 530 ∨ (536 ≤ c.pc ∧ c.pc ≤ 538)) → inh (c.l "ts") = c.l "t" ∧
    tep (c.l "ts") ≤ c.l "p"
  /-- The caller's own lock stays lent, at its own level or better,
  to its sleep; but for a walk that found its lock free and lent to
  nobody. -/
  ownA : (178 ≤ c.pc ∧ c.pc ≤ 240) → inh (c.l "l") ≠ 0 ∧ tep (c.l "l") ≤ c.l "r"
  ownB : (100 ≤ c.pc ∧ c.pc ≤ 177) → c.l "x" ≠ c.l "l" → inh (c.l "l") ≠ 0 ∧ tep (c.l "l") ≤ c.l "r"
  ownC : (241 ≤ c.pc ∧ c.pc ≤ 245) → (c.l "x" ≠ c.l "l" ∨ c.l "o" ≠ 0) → inh (c.l "l") ≠ 0 ∧
    tep (c.l "l") ≤ c.l "r"
  /-- The losing release that found no turnstile on its lock does
  not walk. -/
  twZ : c.pc = 316 → c.l "tw" = 0
  /-- The losing release's own lock stays lent to somebody once its
  walk has lent there: the three clauses above without the level,
  which is the caller's and the losing release has none. At its
  exit (460) of a release that walked (`tw` is not 0). -/
  ownA2 : (397 ≤ c.pc ∧ c.pc ≤ 459) → inh (c.l "l") ≠ 0
  ownB2 : (319 ≤ c.pc ∧ c.pc ≤ 396) → c.l "x" ≠ c.l "l" → inh (c.l "l") ≠ 0
  ownC2 : c.pc = 460 → c.l "tw" ≠ 0 → (c.l "x" ≠ c.l "l" ∨ c.l "o" ≠ 0) → inh (c.l "l") ≠ 0

/-- **The cover's invariant.** -/
structure Cov (s : Sys n) : Prop where
  cpu : ∀ c, CovOK (s.g "inh") (s.g "tepri") (s.cpu c)

/-! ## Across a step -/

/-- Inside lend_return, lend_inherit and lend_waive the CPU holds the
chain of the lock whose record `ts` is. -/
theorem ts_holds (hI : Inv s) (hK : Claim s) (hF : FInv s) {c : Fin n}
    (h : (61 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 65) ∨ (128 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 165) ∨
      (299 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 303) ∨ (521 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 538) ∨
      (347 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 384)) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "ts") + 1) := by
  rcases h with h | h | h | h | h
  rotate_left 4
  · rw [(hF.cpu c).tsX (by omega)]
    exact pin_holds hI hK (show pinP (s.cpu c).pc by unfold pinP; omega)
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
  have hts : ((61 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 65) ∨
      (128 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 165) ∨ (299 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 303) ∨
      (521 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 538) ∨ (347 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 384)) →
      inh' ((s.cpu c).l "ts") = inh ((s.cpu c).l "ts") ∧
      tep' ((s.cpu c).l "ts") = tep ((s.cpu c).l "ts") :=
    fun a => hf _ (ts_holds hI hK hF a)
  have hx : ((103 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 106) ∨
      (113 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 177) ∨ (322 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 325) ∨
      (332 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396)) →
      inh' ((s.cpu c).l "x") = inh ((s.cpu c).l "x") ∧
      tep' ((s.cpu c).l "x") = tep ((s.cpu c).l "x") :=
    fun a => hf _ (pin_holds hI hK a)
  have hl : (55 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 245) →
      inh' ((s.cpu c).l "l") = inh ((s.cpu c).l "l") ∧
      tep' ((s.cpu c).l "l") = tep ((s.cpu c).l "l") :=
    fun a => hf _ (outHolds hI (show outerP (s.cpu c).pc by unfold outerP; omega))
  have hl2 : (295 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 555) →
      inh' ((s.cpu c).l "l") = inh ((s.cpu c).l "l") ∧
      tep' ((s.cpu c).l "l") = tep ((s.cpu c).l "l") :=
    fun a => hf _ (relHolds hI (show relP (s.cpu c).pc by unfold relP; omega))
  exact {
  twZ := h.twZ
  ownA2 := fun hq => by
    have e := hl2 (by omega)
    simp only [e.1]; exact h.ownA2 hq
  ownB2 := fun hq e0 => by
    have e := hl2 (by omega)
    simp only [e.1]; exact h.ownB2 hq e0
  ownC2 := fun hq e0 e1 => by
    have e := hl2 (by omega)
    simp only [e.1]; exact h.ownC2 hq e0 e1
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

def viRd (p : Nat) : Bool := p == 61 || rg 63 65 p || p == 129 || rg 132 133 p || p == 148 ||
  rg 150 152 p || p == 158 || p == 162 || p == 299 || rg 301 303 p || p == 522 || rg 525 526 p ||
  p == 348 || rg 351 352 p || p == 367 || rg 369 371 p || p == 377 || p == 381
def viOk (p : Nat) : Bool := rg 132 133 p || p == 162 || rg 525 526 p ||
  rg 351 352 p || p == 381
def viMine (p : Nat) : Bool := rg 63 65 p || rg 301 303 p
def viPos (p : Nat) : Bool := rg 150 153 p ||
  rg 369 372 p
def vnone (p : Nat) : Bool := rg 134 136 p || p == 149 || rg 153 158 p || rg 162 165 p ||
  rg 527 529 p ||
  rg 353 355 p || p == 368 || rg 372 377 p || rg 381 384 p
def vnever (p : Nat) : Bool := rg 159 161 p || rg 167 172 p ||
  rg 378 380 p || rg 386 391 p
def vtepEq (p : Nat) : Bool := p == 136 || p == 142 || p == 165 || p == 529 || p == 535 ||
  p == 355 || p == 361 || p == 384
def vmine (p : Nat) : Bool := rg 138 142 p || rg 531 535 p ||
  rg 357 361 p
def veRd (p : Nat) : Bool := p == 65 || rg 139 141 p || p == 152 || p == 303 || rg 532 534 p ||
  rg 358 360 p || p == 371
def voPos (p : Nat) : Bool := rg 113 240 p ||
  rg 332 459 p
def voNone (p : Nat) : Bool := rg 107 111 p ||
  rg 326 330 p
def vpLe (p : Nat) : Bool := rg 81 245 p
def vmoved (p : Nat) : Bool := p == 240 ||
  p == 459
def vgood (p : Nat) : Bool := p == 137 || rg 143 145 p || p == 166 || rg 173 177 p ||
  p == 356 || rg 362 364 p || p == 385 || rg 392 396 p
def vgoodHop (p : Nat) : Bool := rg 178 179 p ||
  rg 397 398 p
def vok (p : Nat) : Bool := p == 131 || p == 146 ||
  p == 350 || p == 365
def vgoodR (p : Nat) : Bool := p == 530 || rg 536 538 p
def vownA (p : Nat) : Bool := rg 178 240 p
def vownB (p : Nat) : Bool := rg 100 177 p
def vownC (p : Nat) : Bool := rg 241 245 p
def vtwZ (p : Nat) : Bool := p == 316
def vownA2 (p : Nat) : Bool := rg 397 459 p
def vownB2 (p : Nat) : Bool := rg 319 396 p
def vownC2 (p : Nat) : Bool := p == 460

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
    stayOK vownC ["x", "l", "o", "r"] p q ins.def? &&
    stayOK vtwZ ["tw"] p q ins.def? &&
    stayOK vownA2 ["l"] p q ins.def? &&
    stayOK vownB2 ["x", "l"] p q ins.def? &&
    stayOK vownC2 ["tw", "x", "l", "o"] p q ins.def?

def vPcs : List Nat :=
  [60, 61, 64, 65, 80, 99, 101, 106, 111, 112, 121, 128, 129, 130, 133, 135, 136, 138, 139,
   141, 142, 145, 146, 147, 148, 151, 152, 157, 158, 159, 160, 161, 162, 164, 165, 167, 168,
   169, 170, 171, 172, 177, 183, 193, 207, 214, 239, 240, 298, 299, 302, 303, 315, 316, 318,
   320, 325, 330, 331, 340, 347, 348, 349, 352, 354, 355, 357, 358, 360, 361, 364, 365, 366,
   367, 370, 371, 376, 377, 378, 379, 380, 381, 383, 384, 386, 387, 388, 389, 390, 391, 396,
   402, 412, 426, 433, 458, 459, 521, 522, 526, 528, 529, 531, 532, 534, 535, 591]


set_option maxRecDepth 100000 in
theorem tblV : allPcs progL.1 598 (fun p => vPcs.contains p) cvOK = true := by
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
      stayOK vownC ["x", "l", "o", "r"] c.pc c'.pc d &&
      stayOK vtwZ ["tw"] c.pc c'.pc d &&
      stayOK vownA2 ["l"] c.pc c'.pc d &&
      stayOK vownB2 ["x", "l"] c.pc c'.pc d &&
      stayOK vownC2 ["tw", "x", "l", "o"] c.pc c'.pc d) = true) : CovOK inh tep c' := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k14⟩, k15⟩, k16⟩,
    k17⟩, k18⟩, k19⟩, k20⟩, k21⟩, k22⟩, k23⟩, k24⟩, k25⟩, k26⟩, k27⟩, k28⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq e0 => ?_, fun hq e0 => ?_, fun hq => ?_, fun hq => ?_,
    fun hq e0 => ?_, fun hq e0 => ?_, fun hq => ?_, fun hq => ?_, fun hq e0 => ?_,
    fun hq e0 e1 => ?_⟩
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
  · obtain ⟨a1, a2⟩ := stay_sound (R := vtwZ) k25
      (by simp only [vtwZ, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vtwZ, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "tw" (by simp))]
    exact h.twZ (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vownA2) k26
      (by simp only [vownA2, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vownA2, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "l" (by simp))]
    exact h.ownA2 (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := vownB2) k27
      (by simp only [vownB2, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vownB2, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.ownB2 (by omega) e0
  · obtain ⟨a1, a2⟩ := stay_sound (R := vownC2) k28
      (by simp only [vownC2, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    simp only [vownC2, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    simp only [hl _ (a2 "tw" (by simp))] at e0
    simp only [hl _ (a2 "x" (by simp)), hl _ (a2 "l" (by simp)), hl _ (a2 "o" (by simp))] at e1
    simp only [hl _ (a2 "l" (by simp))]
    exact h.ownC2 (by omega) e0 e1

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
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
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).twZ (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (hV.cpu k).ownA2 (by dsimp only at hq; omega)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0
        have hf := (hV.cpu k).ownB2 (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
        first | (simp [upd_apply, Store.set_def]; done) | (simpa [upd_apply, Store.set_def] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq e0 e1
        have hf := (hV.cpu k).ownC2 (by dsimp only at hq; omega)
          (by first | (simp [upd_apply] at e0; done) | simpa [upd_apply] using e0)
          (by first | (simp [upd_apply] at e1; done) | simpa [upd_apply] using e1)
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

set_option hygiene false in
/-- The same of the losing release's walk (`ownB2`). -/
macro "vown2" : tactic => `(tactic| (
  intro _ hne
  have hne' : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa [upd_apply] using hne
  have hf := (hV.cpu k).ownB2 (by omega) hne'
  have e : (s.cpu k).l "l" ≠ (s.cpu k).l "ts" := by rw [hts]; exact Ne.symm hne'
  simpa [Store.set_def, upd_apply, e] using hf))

/-- A load of the record. -/
theorem cv_ld (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 128 ∨ (s.cpu k).pc = 147 ∨ (s.cpu k).pc = 157 ∨
      (s.cpu k).pc = 298 ∨ (s.cpu k).pc = 521 ∨
      (s.cpu k).pc = 347 ∨ (s.cpu k).pc = 366 ∨ (s.cpu k).pc = 376) : Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    vloc hp
    intro _; simp [upd_apply]

/-- A load of the level the record lends. -/
theorem cv_lde (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 64 ∨ (s.cpu k).pc = 138 ∨ (s.cpu k).pc = 151 ∨ (s.cpu k).pc = 302 ∨
      (s.cpu k).pc = 531 ∨
      (s.cpu k).pc = 357 ∨ (s.cpu k).pc = 370) : Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp | hp | hp
  all_goals
    vloc hp
    intro _; simp [upd_apply]

/-- lend_return's test: the record lends to its thread, or there is
nothing to give back. -/
theorem cv_rt (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 61 ∨ (s.cpu k).pc = 299) : Cov (step prog s k v) := by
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
    (hp : (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 303) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hh := ts_holds hI hK hF (c := k) (by omega)
    vwr hp

theorem cv_152 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 152) : Cov (step prog s k v) := by
  have hh := ts_holds hI hK hF (c := k) (by omega)
  have hts := (hF.cpu k).tsX (by omega)
  vwr hp
  · intro _; simp [Store.set_def]
  · vown

theorem cv_371 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 371) : Cov (step prog s k v) := by
  have hh := ts_holds hI hK hF (c := k) (by omega)
  have hts := (hF.cpu k).tsX (by omega)
  vwr hp
  · intro _; simp [Store.set_def]
  · vown2

theorem cv_80 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 80) : Cov (step prog s k v) := by
  vloc hp
  intro _; simp [upd_apply]

theorem cv_99 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 99) : Cov (step prog s k v) := by
  vloc hp
  intro _ hne; exact absurd (by simp [upd_apply]) hne

theorem cv_318 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 318) : Cov (step prog s k v) := by
  vloc hp
  intro _ hne; exact absurd (by simp [upd_apply]) hne

/-- The walk's loop: its test is `tt`, and the exit the listing
names is never taken. -/
theorem cv_101 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 101) : Cov (step prog s k v) := by
  step_simp hp prog_eq
  simp only [↓reduceIte]
  varm hp

/-- The walk's loop: its test is `tt`, and the exit the listing
names is never taken. -/
theorem cv_320 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 320) : Cov (step prog s k v) := by
  step_simp hp prog_eq
  simp only [↓reduceIte]
  varm hp

/-- The walk's test of the thread it read. -/
theorem cv_106 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 106) : Cov (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
    intro _; simpa using hc
  · varm hp
    intro _; simpa using hc

/-- The walk's test of the thread it read. -/
theorem cv_325 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 325) : Cov (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
    intro _; simpa using hc
  · varm hp
    intro _; simpa using hc

/-- The walk leaves a lock it found free and lending to nobody. At
its own lock nothing is claimed; past a hop its own lock is lent. -/
theorem cv_111 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 111) : Cov (step prog s k v) := by
  have ho := (hV.cpu k).oNone (by omega)
  have hb := (hV.cpu k).ownB (by omega)
  vloc hp
  intro _ h
  rcases h with h | h
  · exact hb h
  · exact absurd ho h

/-- The walk leaves a lock it found free and lending to nobody. At
its own lock nothing is claimed; past a hop its own lock is lent. -/
theorem cv_330 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 330) : Cov (step prog s k v) := by
  have ho := (hV.cpu k).oNone (by omega)
  have hb := (hV.cpu k).ownB2 (by omega)
  vloc hp
  intro _ _ h
  rcases h with h | h
  · exact hb h
  · exact absurd ho h

theorem cv_112 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 112) : Cov (step prog s k v) :=
  ((hI.cpu k).dead (by omega)).elim

theorem cv_331 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 331) : Cov (step prog s k v) :=
  ((hI.cpu k).dead (by omega)).elim

/-- turnstile_best found a better level. -/
theorem cv_121 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 121) : Cov (step prog s k v) := by
  have hq := (hI.cpu k).qP (by omega)
  have hle := (hV.cpu k).pLe (by omega)
  vloc hp
  intro _; simp [upd_apply]; omega

/-- turnstile_best found a better level. -/
theorem cv_340 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 340) : Cov (step prog s k v) := by
  vloc hp

/-- lend_inherit's first test: refused, or not. -/
theorem cv_ref (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 129 ∨ (s.cpu k).pc = 522 ∨
      (s.cpu k).pc = 348) : Cov (step prog s k v) := by
  rcases hp with hp | hp | hp
  all_goals
    step_simp hp prog_eq
    split <;> rename_i hc
    · varm hp
    · varm hp
      intro _
      by_cases h0 : (s.cpu k).l "i" = 0
      · exact Or.inl h0
      · right; simpa [h0] using hc

theorem cv_130 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 130) : Cov (step prog s k v) := by
  vloc hp
  intro _ hne; exact absurd (by simp [upd_apply]) hne

theorem cv_349 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 349) : Cov (step prog s k v) := by
  vloc hp
  intro _ hne; exact absurd (by simp [upd_apply]) hne

/-- lend_inherit's second test: the record lends to nobody, or to
its thread already. -/
theorem cv_fst (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 526 ∨
      (s.cpu k).pc = 352) : Cov (step prog s k v) := by
  rcases hp with hp | hp | hp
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

/-- lend_inherit writes the level: before the thread (135, 164, 528)
or over the old level of a record that lends to its thread already
(141, 534). -/
theorem cv_lvl (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 135 ∨ (s.cpu k).pc = 141 ∨ (s.cpu k).pc = 164 ∨
      (s.cpu k).pc = 354 ∨ (s.cpu k).pc = 360 ∨ (s.cpu k).pc = 383) :
    Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp | hp
  all_goals
    have hh := ts_holds hI hK hF (c := k) (by omega)
    have hts := (hF.cpu k).tsX (by omega)
    vwr hp
    · intro _; simp [Store.set_def]
    all_goals first | vown | vown2

theorem cv_lvlR (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 528 ∨ (s.cpu k).pc = 534) : Cov (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hh := ts_holds hI hK hF (c := k) (by omega)
    vwr hp
    intro _; simp [Store.set_def]

/-- lend_inherit writes the thread, in the walk: the record lends to
the thread the walk read, at the walk's level. -/
theorem cv_inh (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 165 ∨
      (s.cpu k).pc = 355 ∨ (s.cpu k).pc = 384) : Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp
  all_goals
    have hh := ts_holds hI hK hF (c := k) (by omega)
    have hts := (hF.cpu k).tsX (by omega)
    have hto := (hC.cpu k).tO (by omega)
    have htp := (hV.cpu k).tepEq (by omega)
    have htp' : s.g "tepri" ((s.cpu k).l "x") = (s.cpu k).l "p" := by rw [← hts]; exact htp
    vwr hp
    · intro _
      exact ⟨by simp [Store.set_def, upd_apply, hts, hto], by simp [Store.set_def, upd_apply, htp']⟩
    all_goals first | vown | vown2

/-- The same in the release, to the thread it popped. -/
theorem cv_529 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 529) : Cov (step prog s k v) := by
  have hh := ts_holds hI hK hF (c := k) (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  vwr hp
  intro _
  exact ⟨by simp [Store.set_def], by simp [Store.set_def, htp]⟩

/-- lend_inherit's test of the level, in the walk: raise, or leave
the record at its better level. -/
theorem cv_139 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 139) : Cov (step prog s k v) := by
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

/-- lend_inherit's test of the level, in the walk: raise, or leave
the record at its better level. -/
theorem cv_358 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 358) : Cov (step prog s k v) := by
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

theorem cv_532 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 532) : Cov (step prog s k v) := by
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
theorem cv_142 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 142) : Cov (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hm := (hV.cpu k).mine (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  have hx := hts.symm
  vloc hp
  intro _
  refine ⟨?_, ?_⟩ <;> simp [upd_apply, hx, hm, htp, hto]

/-- The old level given back: the record lends to the thread at the
walk's level. -/
theorem cv_361 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 361) : Cov (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hm := (hV.cpu k).mine (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  have hx := hts.symm
  vloc hp
  intro _
  refine ⟨?_, ?_⟩ <;> simp [upd_apply, hx, hm, htp, hto]

theorem cv_535 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 535) : Cov (step prog s k v) := by
  have hm := (hV.cpu k).mine (by omega)
  have htp := (hV.cpu k).tepEq (by omega)
  vloc hp
  intro _
  refine ⟨?_, ?_⟩ <;> simp [upd_apply, hm, htp]

theorem cv_145 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 145) : Cov (step prog s k v) := by
  have hg := (hV.cpu k).good (by omega)
  vloc hp
  intro _ _; exact hg

theorem cv_364 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 364) : Cov (step prog s k v) := by
  have hg := (hV.cpu k).good (by omega)
  vloc hp
  intro _ _; exact hg

/-- The walk's test of the first lend_inherit. -/
theorem cv_146 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 146) : Cov (step prog s k v) := by
  have hok := (hV.cpu k).ok (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · varm hp
    intro _; exact hok (by simpa using hc)

/-- The walk's test of the first lend_inherit. -/
theorem cv_365 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 365) : Cov (step prog s k v) := by
  have hok := (hV.cpu k).ok (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · varm hp
    intro _; exact hok (by simpa using hc)

/-- lend_waive's test. -/
theorem cv_148 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 148) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
    intro _; rw [← hi]; simpa using hc
  · varm hp
    intro _; simpa using hc

/-- lend_waive's test. -/
theorem cv_367 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 367) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
    intro _; rw [← hi]; simpa using hc
  · varm hp
    intro _; simpa using hc

/-- After the waive the record lends to nobody: the second
lend_inherit is not refused (158) and lends afresh (162). -/
theorem cv_158 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 158) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  have hn := (hV.cpu k).none (by omega)
  have hi0 : (s.cpu k).l "i" = 0 := by rw [hi]; exact hn
  step_simp hp prog_eq
  split <;> rename_i hc
  · exfalso; simp [hi0] at hc
  · varm hp
    intro _; exact Or.inl hi0

/-- After the waive the record lends to nobody: the second
lend_inherit is not refused (377) and lends afresh (381). -/
theorem cv_377 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 377) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  have hn := (hV.cpu k).none (by omega)
  have hi0 : (s.cpu k).l "i" = 0 := by rw [hi]; exact hn
  step_simp hp prog_eq
  split <;> rename_i hc
  · exfalso; simp [hi0] at hc
  · varm hp
    intro _; exact Or.inl hi0

theorem cv_162 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 162) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  have hn := (hV.cpu k).none (by omega)
  have hi0 : (s.cpu k).l "i" = 0 := by rw [hi]; exact hn
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · exfalso; simp [hi0] at hc

theorem cv_381 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 381) : Cov (step prog s k v) := by
  have hi := (hV.cpu k).iRd (by omega)
  have hn := (hV.cpu k).none (by omega)
  have hi0 : (s.cpu k).l "i" = 0 := by rw [hi]; exact hn
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
  · exfalso; simp [hi0] at hc

/-- The walk has lent at the lock it stands at and reads where the
thread sleeps: its own lock is lent, at once if it stands there. -/
theorem cv_177 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 177) : Cov (step prog s k v) := by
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

/-- The walk has lent at the lock it stands at and reads where the
thread sleeps: its own lock is lent, at once if it stands there. -/
theorem cv_396 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 396) : Cov (step prog s k v) := by
  have hg := (hV.cpu k).good (by omega)
  have ho := (hV.cpu k).oPos (by omega)
  have hb := (hV.cpu k).ownB2 (by omega)
  vloc hp
  · intro _ _; simpa [upd_apply] using hg
  · intro _
    by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
    · have h1 : s.g "inh" ((s.cpu k).l "l") ≠ 0 := by rw [← e, hg.1]; exact ho
      simpa [upd_apply] using h1
    · simpa [upd_apply] using hb e

/-- The walk ends past its first lend_inherit. -/
theorem cv_end (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 183 ∨ (s.cpu k).pc = 193 ∨ (s.cpu k).pc = 207 ∨ (s.cpu k).pc = 214) :
    Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp
  all_goals
    have ha := (hV.cpu k).ownA (by omega)
    vloc hp
    intro _ _; exact ha

theorem cv_239 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 239) : Cov (step prog s k v) := by
  have hpass := (hK.cpu k).passK (by omega)
  have hoc := (hI.cpu k).ocK (by omega)
  have hch0 : (s.cpu k).l "ch" ≠ 0 := by omega
  have hab := (hI.cpu k).chAbove (by omega) hch0
  have hne : (s.cpu k).l "l2" ≠ (s.cpu k).l "l" := fun e => by
    rw [e] at hpass; omega
  vloc hp
  intro _; simpa [upd_apply] using hne

theorem cv_458 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 458) : Cov (step prog s k v) := by
  have hpass := (hK.cpu k).passK (by omega)
  have hoc := (hI.cpu k).ocK (by omega)
  have hch0 : (s.cpu k).l "ch" ≠ 0 := by omega
  have hab := (hI.cpu k).chAbove (by omega) hch0
  have hne : (s.cpu k).l "l2" ≠ (s.cpu k).l "l" := fun e => by
    rw [e] at hpass; omega
  vloc hp
  intro _; simpa [upd_apply] using hne

theorem cv_240 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 240) : Cov (step prog s k v) := by
  have ha := (hV.cpu k).ownA (by omega)
  vloc hp
  intro _ _; exact ha

theorem cv_459 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 459) : Cov (step prog s k v) := by
  have ha := (hV.cpu k).ownA2 (by omega)
  vloc hp
  intro _ _; exact ha

/-- Retire clears `inh[rl]` on a dead lock whose `inh` is already 0. -/
theorem cv_591 (hI : Inv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 591) : Cov (step prog s k v) := by
  have hdead : s.g "gets" ((s.cpu k).l "rl") % 2 = 1 :=
    ((hI.cpu k).retB (by omega)).1
  have hinh0 : s.g "inh" ((s.cpu k).l "rl") = 0 :=
    retire_clean_inh_of hI hC hdead
  step_simp hp prog_eq
  refine hV.loc k (funext fun y => by
    simp only [Store.set_def]
    split
    · rename_i ey; rw [ey.2, hinh0]
    · rfl) rfl ?_
  vk hp

/-! ## Every step, every reachable state -/

/-- The losing release's walk leaves by the same four doors; it has
no lock of its own lent to a sleep of its own. -/
theorem cv_end2 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 402 ∨ (s.cpu k).pc = 412 ∨ (s.cpu k).pc = 426 ∨ (s.cpu k).pc = 433) :
    Cov (step prog s k v) := by
  rcases hp with hp | hp | hp | hp
  all_goals
    have ha := (hV.cpu k).ownA2 (by omega)
    vloc hp
    intro _ _ _; exact ha

/-- The losing release's test of the turnstile word it read. -/
theorem cv_315 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 315) : Cov (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · varm hp
    intro _; simpa using hc
  · varm hp

/-- No turnstile: it leaves without a walk, and nothing is claimed
of what its walk left. -/
theorem cv_316 (hI : Inv s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 316) : Cov (step prog s k v) := by
  have hz := (hV.cpu k).twZ hp
  vloc hp
  intro _ htw; exact absurd hz htw

theorem lcov_step (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (k : Fin n)
    (v : Nat) : Cov (step prog s k v) := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hV
  have hN : (s.cpu k).pc < 598 := by omega
  by_cases hnv : (159 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 161) ∨
      (167 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 172) ∨ (378 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 380) ∨
      (386 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 391)
  · exact absurd hnv (hV.cpu k).never
  cases hx : vPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblV hN hx
    rw [← progL.2] at hi
    exact neutral_v hV hi ho
  | true =>
    simp only [vPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have h60 := cv_ld hI hF hC hV k v
    have h64 := cv_lde hI hF hC hV k v
    have h61 := cv_rt hI hF hC hV k v
    have h65 := cv_clr hI hK hF hC hV k v
    have h129 := cv_ref hI hF hC hV k v
    have h133 := cv_fst hI hF hC hV k v
    have h135 := cv_lvl hI hK hF hC hV k v
    have h528 := cv_lvlR hI hK hF hC hV k v
    have h136 := cv_inh hI hK hF hC hV k v
    have h183 := cv_end hI hF hC hV k v
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact h60 (by omega)
    · exact h61 (by omega)
    · exact h64 (by omega)
    · exact h65 (by omega)
    · exact cv_80 hI hF hC hV k v hp
    · exact cv_99 hI hF hC hV k v hp
    · exact cv_101 hI hF hC hV k v hp
    · exact cv_106 hI hF hC hV k v hp
    · exact cv_111 hI hF hC hV k v hp
    · exact cv_112 hI hF hC hV k v hp
    · exact cv_121 hI hF hC hV k v hp
    · exact h60 (by omega)
    · exact h129 (by omega)
    · exact cv_130 hI hF hC hV k v hp
    · exact h133 (by omega)
    · exact h135 (by omega)
    · exact h136 (by omega)
    · exact h64 (by omega)
    · exact cv_139 hI hF hC hV k v hp
    · exact h135 (by omega)
    · exact cv_142 hI hF hC hV k v hp
    · exact cv_145 hI hF hC hV k v hp
    · exact cv_146 hI hF hC hV k v hp
    · exact h60 (by omega)
    · exact cv_148 hI hF hC hV k v hp
    · exact h64 (by omega)
    · exact cv_152 hI hK hF hC hV k v hp
    · exact h60 (by omega)
    · exact cv_158 hI hF hC hV k v hp
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact cv_162 hI hF hC hV k v hp
    · exact h135 (by omega)
    · exact h136 (by omega)
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact cv_177 hI hF hC hV k v hp
    · exact h183 (by omega)
    · exact h183 (by omega)
    · exact h183 (by omega)
    · exact h183 (by omega)
    · exact cv_239 hI hK hF hC hV k v hp
    · exact cv_240 hI hF hC hV k v hp
    · exact h60 (by omega)
    · exact h61 (by omega)
    · exact h64 (by omega)
    · exact h65 (by omega)
    · exact cv_315 hI hF hC hV k v hp
    · exact cv_316 hI hF hC hV k v hp
    · exact cv_318 hI hF hC hV k v hp
    · exact cv_320 hI hF hC hV k v hp
    · exact cv_325 hI hF hC hV k v hp
    · exact cv_330 hI hF hC hV k v hp
    · exact cv_331 hI hF hC hV k v hp
    · exact cv_340 hI hF hC hV k v hp
    · exact h60 (by omega)
    · exact h129 (by omega)
    · exact cv_349 hI hF hC hV k v hp
    · exact h133 (by omega)
    · exact h135 (by omega)
    · exact h136 (by omega)
    · exact h64 (by omega)
    · exact cv_358 hI hF hC hV k v hp
    · exact h135 (by omega)
    · exact cv_361 hI hF hC hV k v hp
    · exact cv_364 hI hF hC hV k v hp
    · exact cv_365 hI hF hC hV k v hp
    · exact h60 (by omega)
    · exact cv_367 hI hF hC hV k v hp
    · exact h64 (by omega)
    · exact cv_371 hI hK hF hC hV k v hp
    · exact h60 (by omega)
    · exact cv_377 hI hF hC hV k v hp
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact cv_381 hI hF hC hV k v hp
    · exact h135 (by omega)
    · exact h136 (by omega)
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact absurd (by omega) hnv
    · exact cv_396 hI hF hC hV k v hp
    · exact cv_end2 hI hF hC hV k v (by omega)
    · exact cv_end2 hI hF hC hV k v (by omega)
    · exact cv_end2 hI hF hC hV k v (by omega)
    · exact cv_end2 hI hF hC hV k v (by omega)
    · exact cv_458 hI hK hF hC hV k v hp
    · exact cv_459 hI hF hC hV k v hp
    · exact h60 (by omega)
    · exact h129 (by omega)
    · exact h133 (by omega)
    · exact h528 (by omega)
    · exact cv_529 hI hK hF hC hV k v hp
    · exact h64 (by omega)
    · exact cv_532 hI hF hC hV k v hp
    · exact h528 (by omega)
    · exact cv_535 hI hF hC hV k v hp
    · exact cv_591 hI hC hV k v hp

theorem lcov_init : Cov (init n) where
  cpu := fun c => by
    constructor <;> simp [init]

/-- **The cover's invariant, of every reachable state.** -/
theorem lcov_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    Cov s := by
  induction h with
  | refl => exact lcov_init
  | next i v hr ih =>
    exact lcov_step (inv_reach hr) (claim_reach hn hr) (finv_reach hn hr) (cinv_reach hn hr) ih i v

/-! ## The theorems -/

/-- **What a hop leaves.** When the walk has done with lend_inherit
at the lock `x` it stands at, and for as long as it holds that lock's
chain (to 177; to 179 at a lock that is not its own), the lock's
record lends to the thread `o` the walk read (the owner, or at a free
lock the thread lent to), at a level at least as good as the level
`p` the walk carries. -/
theorem hop_lends (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : ((173 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 177) ∨ (392 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396)) ∨
      (((178 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 179) ∨ (397 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 398)) ∧
        (s.cpu c).l "x" ≠ (s.cpu c).l "l")) :
    s.g "inh" ((s.cpu c).l "x") = (s.cpu c).l "o" ∧ (s.cpu c).l "o" ≠ 0 ∧
      s.g "tepri" ((s.cpu c).l "x") ≤ (s.cpu c).l "p" := by
  have hc := (lcov_reach hn h).cpu c
  have ho := hc.oPos (by omega)
  rcases hp with hp | ⟨h1, h3⟩
  · have a := hc.good (by omega)
    exact ⟨a.1, ho, a.2⟩
  · have a := hc.goodHop h1 h3
    exact ⟨a.1, ho, a.2⟩

/-- **One refusal to a hop.** After lend_waive the record lends to
nobody, so the second lend_inherit is not refused (159 to 161) and
does not find a level to raise (167 to 172). -/
theorem second_inherit_accepts (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (c : Fin n) :
    ¬ ((159 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 161) ∨ (167 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 172) ∨
      (378 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 380) ∨ (386 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 391)) :=
  ((lcov_reach hn h).cpu c).never

/-- **The caller's lock stays lent.** From the first hop's
lend_inherit to the release of its chain lock before it sleeps, the
caller's own lock's record lends to some thread at a level at least
as good as the caller's own (`r`, what the scan of its counts
answered); but for a walk that found its lock free and lent to
nobody. -/
theorem own_lent (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : (178 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 240) ∨
      (101 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 177 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l") ∨
      (241 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 245 ∧
        ((s.cpu c).l "x" ≠ (s.cpu c).l "l" ∨ (s.cpu c).l "o" ≠ 0))) :
    s.g "inh" ((s.cpu c).l "l") ≠ 0 ∧ s.g "tepri" ((s.cpu c).l "l") ≤ (s.cpu c).l "r" := by
  have hc := (lcov_reach hn h).cpu c
  rcases hp with hp | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hc.ownA hp
  · exact hc.ownB ⟨by omega, h2⟩ h3
  · exact hc.ownC ⟨h1, h2⟩ h3

/-- **The losing release's lock stays lent.** Once its walk has
lent at its own lock (from 397), wherever it stands at a lock that
is not its own (319 to 396), and at its exit (460) if it walked and
did not leave its own lock empty-handed, the lock's record lends to
somebody. `own_lent` without the level. -/
theorem own_lent2 (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : (397 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 459) ∨
      (319 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l") ∨
      ((s.cpu c).pc = 460 ∧ (s.cpu c).l "tw" ≠ 0 ∧
        ((s.cpu c).l "x" ≠ (s.cpu c).l "l" ∨ (s.cpu c).l "o" ≠ 0))) :
    s.g "inh" ((s.cpu c).l "l") ≠ 0 := by
  have hc := (lcov_reach hn h).cpu c
  rcases hp with hp | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hc.ownA2 hp
  · exact hc.ownB2 ⟨h1, h2⟩ h3
  · exact hc.ownC2 h1 h2 h3

/-- **What a release leaves.** A release that has lent to the thread
it popped (it was not refused: the record lent to nobody, or to that
thread): the lock's record lends to the thread, at the best level
the release found among the sleepers that remain, or better. -/
theorem release_lends (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n) (hp : (s.cpu c).pc = 530 ∨ (536 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 538)) :
    s.g "inh" ((s.cpu c).l "l") = (s.cpu c).l "t" ∧
      s.g "tepri" ((s.cpu c).l "l") ≤ (s.cpu c).l "p" := by
  have a := ((lcov_reach hn h).cpu c).goodR hp
  rw [((finv_reach hn h).cpu c).tsRel (by omega)] at a
  exact a

/-- info: 'Concurrency.GateLock2.lcov_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lcov_reach

/-- info: 'Concurrency.GateLock2.hop_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_lends

/-- info: 'Concurrency.GateLock2.own_lent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_lent

/-- info: 'Concurrency.GateLock2.own_lent2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_lent2

end Concurrency.GateLock2
