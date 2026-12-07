-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_none
import concurrency.gatelock2_order
import concurrency.turnstile2_export

/-!
# concurrency/gatelock2_level.lean

The level a record lends at, of concurrency/gatelock2.lean's listing,
on at most `MAX_CPUS = 8` CPUs under SC (Linear PEB-1144). This is
concurrency/lendlock2_level.lean at the gate-word listing's pcs;
turnstile2's pcs are its own. The gate changes none of it; the
losing release's walk adds its own.

* `lvl_reach`: the invariant, of every reachable state.
* `level_covers`: a record that lends, lends at least every
  sleeper's level (its statement says where).
* `level_quiet`: with no chain lock held on the lock's chain, a
  record that lends, lends at least every sleeper's level.
* `pop_takes_best`: a release pops the best sleeper.
* `walk_scanned`, `walk_scanned2`, `release_scanned`: the level a
  walk of either kind, or a release, is about to lend is no worse
  than any thread's enrolled on the lock.

The losing release's walk (318 to 459, the enroller's 99 to 240 one
for one). It raises no level at its own lock: the release sleeps
nowhere. At a lock it hops to it does what the enroller's walk
does: it has raised the thread it follows (457), and until it has
lent at that thread's lock the lock's record may lend at a level
worse than that sleeper's. So the two windows are said of either
walk: `raisedWin` also of 458 to 459, `lendingWin` also of 320 to
371. `lendingWin`'s new part is said of the walk at its own lock
too, where no run has needed it (gatelock2_sim.py, `levtight`): it
keeps the walk's cases the enroller's, and `level_quiet`, which is
what the layers above read, is the same either way, both windows
being inside the lock's chain section (`win_holds`).

How the second walk's statements were made. Its clauses (`dead2`,
`tqW2` to `xL22`), the two windows' new parts, its cases and
`walk_scanned2` are the enroller's with 219 added to each pc. The
windows are in `level_covers`, which gatelock2_sim.py runs word for
word at every step with `level_quiet`, `pop_takes_best` and the
three scans (`level`, L:). Without the new parts of the windows
(`levlit`) `level_covers` fails on the schedule `losthop`, where a
losing release raises the gate's thread and hops; no random run
has found that failure. `poplit`, `scanlit`, `quietlit` fail too.

Two constants of the port were not pcs and were set by hand: the
view's offset on the pop (`phiA_pop`, 414), and `scanP`, the pcs of
the scans, which gains the losing walk's (332 to 344).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## The clause and its windows -/

/-- Every thread enrolled on lock `b` says level `p` or worse. -/
def Scanned (g : Store) (b p : Nat) : Prop := ∀ w, g "on" w = b → p ≤ g "tpri" w

/-- A blocker that has said its level and not started its walk, or a
walker that stands at `b`, its chain held, and has not finished
lending there. The last conjunct is that the chain is held: a walk
standing at a lock that is not its own has let it go at 108. -/
def lendingWin (c : Cpu) (b : Nat) : Prop :=
  (96 ≤ c.pc ∧ c.pc ≤ 100 ∧ c.l "l" = b) ∨
  (101 ≤ c.pc ∧ c.pc ≤ 152 ∧ c.l "x" = b ∧ (c.l "x" = c.l "l" ∨ c.pc ≤ 108 ∨ 113 ≤ c.pc)) ∨
  (320 ≤ c.pc ∧ c.pc ≤ 371 ∧ c.l "x" = b ∧ (c.l "x" = c.l "l" ∨ c.pc ≤ 327 ∨ 332 ≤ c.pc))

/-- A walker that has raised a sleeper of `b` and does not yet stand
at `b`. -/
def raisedWin (c : Cpu) (b : Nat) : Prop :=
  (239 ≤ c.pc ∧ c.pc ≤ 240 ∧ c.l "l2" = b) ∨ (458 ≤ c.pc ∧ c.pc ≤ 459 ∧ c.l "l2" = b)

def Win (c : Cpu) (b : Nat) : Prop := lendingWin c b ∨ raisedWin c b

/-- Enrolled and past the store of its level. -/
abbrev queuedP (p : Nat) : Prop := 96 ≤ p ∧ p ≤ 250

/-- The level clause: a record that lends, with no window open on
its lock, lends at least every sleeper's level. -/
def Lev (s : Sys n) : Prop :=
  ∀ b, b ≠ 0 → (∀ c, ¬ Win (s.cpu c) b) → s.g "inh" b ≠ 0 →
    ∀ k : Fin n, s.g "on" (k.val + 1) = b → queuedP (s.cpu k).pc →
      s.g "tepri" b ≤ s.g "tpri" (k.val + 1)

/-- What a CPU knows of the lock it scans or has scanned, by pc. -/
structure LevCpu (g : Store) (c : Cpu) : Prop where
  /-- Two else-jumps after a `ret` are never reached. -/
  dead : (c.pc = 123 ∨ c.pc = 517) → False
  /-- The walk's `turnstile_best`: the turnstile read, the levels
  below `q` empty, and its result to the lend. -/
  tqW : (114 ≤ c.pc ∧ c.pc ≤ 125) → c.l "tq" = g "lts" (c.l "x")
  scanQ : ((118 ≤ c.pc ∧ c.pc ≤ 121) ∨ c.pc = 125) → Scanned g (c.l "x") (c.l "q")
  scanQ1 : c.pc = 124 → Scanned g (c.l "x") (c.l "q" + 1)
  hZ : c.pc = 120 → c.l "h" = 0 → Scanned g (c.l "x") (c.l "q" + 1)
  scanned : (c.pc = 115 ∨ c.pc = 122 ∨ (126 ≤ c.pc ∧ c.pc ≤ 170)) →
    Scanned g (c.l "x") (c.l "p")
  /-- A free lock whose inheritor was read as nobody, and a record
  the waive has no need to clear, lend to nobody. -/
  inhNone : (((c.pc = 105 ∨ c.pc = 106) ∧ c.l "o" = 0) ∨ (107 ≤ c.pc ∧ c.pc ≤ 108) ∨
    (109 ≤ c.pc ∧ c.pc ≤ 111 ∧ c.l "x" = c.l "l") ∨ c.pc = 149) → g "inh" (c.l "x") = 0
  /-- lend_inherit in the walk: the level read, and the level left. -/
  eRd : c.pc = 139 → c.l "e" = g "tepri" (c.l "x")
  okZ : c.pc = 131 → c.l "ok" = 0
  okT : ((136 ≤ c.pc ∧ c.pc ≤ 137) ∨ (142 ≤ c.pc ∧ c.pc ≤ 145) ∨
    (c.pc = 146 ∧ c.l "ok" ≠ 0)) → g "tepri" (c.l "x") ≤ c.l "p"
  iW : c.pc = 148 → c.l "i" = g "inh" (c.l "x")
  tepP : c.pc = 165 → g "tepri" (c.l "x") ≤ c.l "p"
  /-- The walk has moved to the lock it raised a sleeper of, which
  is not its own. -/
  xL2 : c.pc = 240 → c.l "x" = c.l "l2" ∧ c.l "x" ≠ c.l "l"
  /-- The release's `turnstile_best`. -/
  tqR : (508 ≤ c.pc ∧ c.pc ≤ 519) → c.l "tq" = g "lts" (c.l "l")
  scanRq : ((512 ≤ c.pc ∧ c.pc ≤ 515) ∨ c.pc = 519) → Scanned g (c.l "l") (c.l "q")
  scanR1 : c.pc = 518 → Scanned g (c.l "l") (c.l "q" + 1)
  hZR : c.pc = 514 → c.l "h" = 0 → Scanned g (c.l "l") (c.l "q" + 1)
  scannedR : (c.pc = 509 ∨ c.pc = 516 ∨ (520 ≤ c.pc ∧ c.pc ≤ 534)) →
    Scanned g (c.l "l") (c.l "p")
  tepR : c.pc = 529 → g "tepri" (c.l "l") ≤ c.l "p"
  /-- The pop: the thread found is enrolled on the lock, at a level
  at least as good as every thread's enrolled on it. -/
  popB : (474 ≤ c.pc ∧ c.pc ≤ 484) →
    g "on" (c.l "t") = c.l "l" ∧ Scanned g (c.l "l") (g "tpri" (c.l "t"))
  /-- The same of the losing release's walk, 219 on. -/
  dead2 : c.pc = 342 → False
  tqW2 : (333 ≤ c.pc ∧ c.pc ≤ 344) → c.l "tq" = g "lts" (c.l "x")
  scanQ2 : ((337 ≤ c.pc ∧ c.pc ≤ 340) ∨ c.pc = 344) → Scanned g (c.l "x") (c.l "q")
  scanQ12 : c.pc = 343 → Scanned g (c.l "x") (c.l "q" + 1)
  hZ2 : c.pc = 339 → c.l "h" = 0 → Scanned g (c.l "x") (c.l "q" + 1)
  scanned2 : (c.pc = 334 ∨ c.pc = 341 ∨ (345 ≤ c.pc ∧ c.pc ≤ 389)) →
    Scanned g (c.l "x") (c.l "p")
  inhNone2 : (((c.pc = 324 ∨ c.pc = 325) ∧ c.l "o" = 0) ∨ (326 ≤ c.pc ∧ c.pc ≤ 327) ∨
    (328 ≤ c.pc ∧ c.pc ≤ 330 ∧ c.l "x" = c.l "l") ∨ c.pc = 368) → g "inh" (c.l "x") = 0
  eRd2 : c.pc = 358 → c.l "e" = g "tepri" (c.l "x")
  okZ2 : c.pc = 350 → c.l "ok" = 0
  okT2 : ((355 ≤ c.pc ∧ c.pc ≤ 356) ∨ (361 ≤ c.pc ∧ c.pc ≤ 364) ∨
    (c.pc = 365 ∧ c.l "ok" ≠ 0)) → g "tepri" (c.l "x") ≤ c.l "p"
  iW2 : c.pc = 367 → c.l "i" = g "inh" (c.l "x")
  tepP2 : c.pc = 384 → g "tepri" (c.l "x") ≤ c.l "p"
  xL22 : c.pc = 459 → c.l "x" = c.l "l2" ∧ c.l "x" ≠ c.l "l"

/-- **The levels' invariant.** -/
structure Lvl (s : Sys n) : Prop where
  cpu : ∀ c, LevCpu s.g (s.cpu c)
  lev : Lev s

/-! ## The frame -/

/-- What the clauses read of lock `y`, the same in `g'` as in `g`:
its record, the turnstile it names, the threads enrolled on it and
their levels. -/
structure Same (g g' : Store) (y : Nat) : Prop where
  inh : g' "inh" y = g "inh" y
  tep : g' "tepri" y = g "tepri" y
  lts : g' "lts" y = g "lts" y
  on : ∀ w, g' "on" w = y ↔ g "on" w = y
  tp : ∀ w, g "on" w = y → g' "tpri" w = g "tpri" w

theorem Same.of_eq {g g' : Store} (e1 : g' "on" = g "on") (e2 : g' "tpri" = g "tpri")
    (e3 : g' "inh" = g "inh") (e4 : g' "tepri" = g "tepri") (e5 : g' "lts" = g "lts")
    (y : Nat) : Same g g' y :=
  ⟨by rw [e3], by rw [e4], by rw [e5], fun w => by rw [e1], fun w _ => by rw [e2]⟩

theorem Scanned.frame {g g' : Store} {b p : Nat} (h : Scanned g b p) (hf : Same g g' b) :
    Scanned g' b p := fun w e => by
  have e' := (hf.on w).1 e
  rw [hf.tp w e']; exact h w e'

theorem Scanned.congr {g g' : Store} {b p : Nat} (h : Scanned g b p)
    (e1 : g' "on" = g "on") (e2 : g' "tpri" = g "tpri") : Scanned g' b p := fun w e => by
  rw [e2]; exact h w (by rw [← e1]; exact e)

theorem Scanned.mono {g : Store} {b p q : Nat} (h : Scanned g b q) (hpq : p ≤ q) :
    Scanned g b p := fun w e => Nat.le_trans hpq (h w e)

/-- A walk holds the chain of the lock it stands at. -/
theorem holds_x (hI : Inv s) (hK : Claim s) {c : Fin n}
    (h : (101 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 108) ∨ (113 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 179)) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
  by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
  · rw [e]; exact outHolds hI (by unfold outerP; omega)
  · have hch : (s.cpu c).l "ch" ≠ 0 := fun hz => e ((hK.cpu c).xOwn (by omega) hz)
    exact hopHolds hK (by unfold hopOldP; omega) hch

/-- The same of the losing release's walk. -/
theorem holds_x2 (hI : Inv s) (hK : Claim s) {c : Fin n}
    (h : (320 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 327) ∨ (332 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 398)) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
  by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
  · rw [e]; exact relHolds hI (by unfold relP; omega)
  · have hch : (s.cpu c).l "ch" ≠ 0 := fun hz => e ((hK.cpu c).xOwn (by omega) hz)
    exact hopHolds hK (by unfold hopOldP; omega) hch

theorem holds_rel (hI : Inv s) {c : Fin n} (h : 295 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 555) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) := relHolds hI h

/-- A CPU's clauses across a write by another: under a chain lock it
holds, what they read of the lock is as it was. -/
theorem LevCpu.frame (hI : Inv s) (hK : Claim s) {g' : Store} {c : Fin n} (h : LevCpu s.g (s.cpu c))
    (hf : ∀ y, y ≠ 0 → Holds (s.cpu c) (s.g "cls" y + 1) → Same s.g g' y) : LevCpu g' (s.cpu c) where
  dead := h.dead
  tqW hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x hI hK (by omega))).lts]; exact h.tqW hp
  scanQ hp := (h.scanQ hp).frame (hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x hI hK (by omega)))
  scanQ1 hp := (h.scanQ1 hp).frame (hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x hI hK (by omega)))
  hZ hp hh := (h.hZ hp hh).frame (hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x hI hK (by omega)))
  scanned hp := (h.scanned hp).frame (hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x hI hK (by omega)))
  inhNone hp := by
    have hx0 : (s.cpu c).l "x" ≠ 0 := by have := (hI.cpu c).xB (by omega); omega
    have hh : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
      rcases hp with ⟨a, -⟩ | a | ⟨a1, a2, a3⟩ | a
      · exact holds_x hI hK (by omega)
      · exact holds_x hI hK (by omega)
      · rw [a3]; exact outHolds hI (by unfold outerP; omega)
      · exact holds_x hI hK (by omega)
    rw [(hf _ hx0 hh).inh]; exact h.inhNone hp
  eRd hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x hI hK (by omega))).tep]; exact h.eRd hp
  okZ := h.okZ
  okT hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x hI hK (by omega))).tep]; exact h.okT hp
  iW hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x hI hK (by omega))).inh]; exact h.iW hp
  tepP hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x hI hK (by omega))).tep]; exact h.tepP hp
  xL2 := h.xL2
  tqR hp := by rw [(hf _ ((hI.cpu c).relL (by omega)).2 (holds_rel hI (by omega))).lts]; exact h.tqR hp
  scanRq hp := (h.scanRq hp).frame (hf _ ((hI.cpu c).relL (by omega)).2 (holds_rel hI (by omega)))
  scanR1 hp := (h.scanR1 hp).frame (hf _ ((hI.cpu c).relL (by omega)).2 (holds_rel hI (by omega)))
  hZR hp hh := (h.hZR hp hh).frame (hf _ ((hI.cpu c).relL (by omega)).2 (holds_rel hI (by omega)))
  scannedR hp := (h.scannedR hp).frame (hf _ ((hI.cpu c).relL (by omega)).2 (holds_rel hI (by omega)))
  tepR hp := by rw [(hf _ ((hI.cpu c).relL (by omega)).2 (holds_rel hI (by omega))).tep]; exact h.tepR hp
  popB hp := by
    have hs := hf _ ((hI.cpu c).relL (by omega)).2 (holds_rel hI (by omega))
    obtain ⟨a, b⟩ := h.popB hp
    refine ⟨(hs.on _).2 a, ?_⟩
    rw [hs.tp _ a]; exact b.frame hs
  dead2 := h.dead2
  tqW2 hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x2 hI hK (by omega))).lts]; exact h.tqW2 hp
  scanQ2 hp := (h.scanQ2 hp).frame (hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x2 hI hK (by omega)))
  scanQ12 hp := (h.scanQ12 hp).frame (hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x2 hI hK (by omega)))
  hZ2 hp hh := (h.hZ2 hp hh).frame (hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x2 hI hK (by omega)))
  scanned2 hp := (h.scanned2 hp).frame (hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x2 hI hK (by omega)))
  inhNone2 hp := by
    have hx0 : (s.cpu c).l "x" ≠ 0 := by have := (hI.cpu c).xB (by omega); omega
    have hh : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
      rcases hp with ⟨a, -⟩ | a | ⟨a1, a2, a3⟩ | a
      · exact holds_x2 hI hK (by omega)
      · exact holds_x2 hI hK (by omega)
      · rw [a3]; exact relHolds hI (by unfold relP; omega)
      · exact holds_x2 hI hK (by omega)
    rw [(hf _ hx0 hh).inh]; exact h.inhNone2 hp
  eRd2 hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x2 hI hK (by omega))).tep]; exact h.eRd2 hp
  okZ2 := h.okZ2
  okT2 hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x2 hI hK (by omega))).tep]; exact h.okT2 hp
  iW2 hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x2 hI hK (by omega))).inh]; exact h.iW2 hp
  tepP2 hp := by rw [(hf _ (by have := (hI.cpu c).xB (by omega); omega) (holds_x2 hI hK (by omega))).tep]; exact h.tepP2 hp
  xL22 := h.xL22

/-! ## Assembling a step -/

theorem Lvl.wr (hI : Inv s) (hK : Claim s) (h : Lvl s) (k : Fin n) {c' : Cpu} {g' : Store}
    {ctx : Nat → Ctxt}
    (hc : LevCpu g' c')
    (hfr : ∀ y, y ≠ 0 → ¬ Holds (s.cpu k) (s.g "cls" y + 1) → Same s.g g' y)
    (hlev : ∀ b, b ≠ 0 → ¬ Win c' b → g' "inh" b ≠ 0 →
      (g' "inh" b = s.g "inh" b ∧ g' "tepri" b = s.g "tepri" b ∧ ¬ Win (s.cpu k) b ∧
        ∀ w, g' "on" w = b → (w = k.val + 1 ∧ ¬ queuedP c'.pc) ∨
          (s.g "on" w = b ∧ g' "tpri" w = s.g "tpri" w ∧
            (w = k.val + 1 → queuedP (s.cpu k).pc))) ∨
      (∀ w, g' "on" w = b → g' "tepri" b ≤ g' "tpri" w)) :
    Lvl { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨fun c => ?_, fun b hb hnw hinh j hj hq => ?_⟩
  · show LevCpu g' (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hc
    · rw [upd_ne _ _ _ _ e]
      exact (h.cpu c).frame hI hK fun y hy0 hy =>
        hfr y hy0 (fun hk => e (hI.chains.one c k _ hy hk))
  · replace hnw : ∀ c, ¬ Win (upd s.cpu k c' c) b := hnw
    replace hinh : g' "inh" b ≠ 0 := hinh
    replace hj : g' "on" (j.val + 1) = b := hj
    replace hq : queuedP (upd s.cpu k c' j).pc := hq
    show g' "tepri" b ≤ g' "tpri" (j.val + 1)
    have hnk : ¬ Win c' b := by have := hnw k; rwa [upd_same] at this
    rcases hlev b hb hnk hinh with ⟨e1, e2, e3, e4⟩ | d
    · rcases e4 _ hj with ⟨f0, f1⟩ | ⟨f1, f2, f3⟩
      · have e : j = k := Fin.ext (by omega)
        rw [e, upd_same] at hq
        exact absurd hq f1
      rw [e2, f2]
      refine h.lev b hb (fun c hw => ?_) (by rw [← e1]; exact hinh) j f1 ?_
      · by_cases e : c = k
        · rw [e] at hw; exact e3 hw
        · have := hnw c; rw [upd_ne _ _ _ _ e] at this; exact this hw
      · by_cases e : j = k
        · rw [e]; exact f3 (by rw [e])
        · rw [upd_ne _ _ _ _ e] at hq; exact hq
    · exact d _ hj

/-- One thread's part of `Lvl.wr`'s unchanged case, from what the
step does to the stepping CPU's place. -/
theorem lev_w {k : Fin n} {c' : Cpu} {w b : Nat} {g g' : Store}
    (hs : queuedP c'.pc → queuedP (s.cpu k).pc) (e : g "on" w = b)
    (e2 : g' "tpri" w = g "tpri" w) :
    (w = k.val + 1 ∧ ¬ queuedP c'.pc) ∨
      (g "on" w = b ∧ g' "tpri" w = g "tpri" w ∧ (w = k.val + 1 → queuedP (s.cpu k).pc)) := by
  by_cases ew : w = k.val + 1
  · by_cases hr : queuedP c'.pc
    · exact Or.inr ⟨e, e2, fun _ => hs hr⟩
    · exact Or.inl ⟨ew, hr⟩
  · exact Or.inr ⟨e, e2, fun a => absurd a ew⟩

/-- A step that writes none of the five words and closes no window. -/
theorem Lvl.keep (hI : Inv s) (hK : Claim s) (h : Lvl s) (k : Fin n) {c' : Cpu} {g' : Store}
    {ctx : Nat → Ctxt}
    (e1 : g' "on" = s.g "on") (e2 : g' "tpri" = s.g "tpri") (e3 : g' "inh" = s.g "inh")
    (e4 : g' "tepri" = s.g "tepri") (e5 : g' "lts" = s.g "lts")
    (hc : LevCpu g' c') (hw : ∀ b, Win (s.cpu k) b → Win c' b)
    (hs : queuedP c'.pc → queuedP (s.cpu k).pc) :
    Lvl { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine Lvl.wr hI hK h k hc (fun y _ _ => Same.of_eq e1 e2 e3 e4 e5 y) (fun b _ hnw _ => Or.inl ?_)
  refine ⟨by rw [e3], by rw [e4], fun a => hnw (hw b a), fun w e => ?_⟩
  rw [e1] at e
  exact lev_w hs e (by rw [e2])

/-- The same of a step out of a window, or one that writes the
record of the lock `x`. -/
theorem Lvl.out (hI : Inv s) (hK : Claim s) (h : Lvl s) (k : Fin n) {c' : Cpu} {g' : Store}
    {ctx : Nat → Ctxt}
    (x : Nat) (hc : LevCpu g' c')
    (hfr : ∀ y, y ≠ x → Same s.g g' y) (hx : Holds (s.cpu k) (s.g "cls" x + 1))
    (e1 : g' "on" = s.g "on") (e2 : g' "tpri" = s.g "tpri")
    (hw : ∀ b, b ≠ x → Win (s.cpu k) b → Win c' b)
    (hs : queuedP c'.pc → queuedP (s.cpu k).pc)
    (hlx : ¬ Win c' x → g' "inh" x ≠ 0 →
      (g' "inh" x = s.g "inh" x ∧ g' "tepri" x = s.g "tepri" x ∧ ¬ Win (s.cpu k) x) ∨
      (∀ w, s.g "on" w = x → g' "tepri" x ≤ s.g "tpri" w)) :
    Lvl { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine Lvl.wr hI hK h k hc (fun y _ hy => hfr y (fun e => hy (e ▸ hx))) (fun b _ hnw hinh => ?_)
  by_cases eb : b = x
  · subst eb
    rcases hlx hnw hinh with ⟨a1, a2, a3⟩ | a
    · refine Or.inl ⟨a1, a2, a3, fun w e => ?_⟩
      rw [e1] at e
      exact lev_w hs e (by rw [e2])
    · exact Or.inr fun w e => by rw [e2]; exact a w (by rw [← e1]; exact e)
  · have hy := hfr b eb
    refine Or.inl ⟨hy.inh, hy.tep, fun a => hnw (hw b eb a), fun w e => ?_⟩
    rw [e1] at e
    exact lev_w hs e (by rw [e2])

/-! ## The table -/

theorem rg_false {a b p : Nat} : rg a b p = false ↔ ¬ (a ≤ p ∧ p ≤ b) := by simp [rg]

def rDead (p : Nat) : Bool := p == 123 || p == 517
def rScanQ (p : Nat) : Bool := rg 118 121 p || p == 125
def rScanned (p : Nat) : Bool := p == 115 || p == 122 || rg 126 170 p
def rOkT (p : Nat) : Bool := rg 136 137 p || rg 142 145 p
def rScanRq (p : Nat) : Bool := rg 512 515 p || p == 519
def rScannedR (p : Nat) : Bool := p == 509 || p == 516 || rg 520 534 p

def rScanQ2 (p : Nat) : Bool := rg 337 340 p || p == 344
def rScanned2 (p : Nat) : Bool := p == 334 || p == 341 || rg 345 389 p
def rOkT2 (p : Nat) : Bool := rg 355 356 p || rg 361 364 p

/-- The pcs of `inhNone`. -/
def inhB (p : Nat) : Bool := rg 105 111 p || p == 149

/-- A step into `inhNone`'s pcs is from the same part of them, and
assigns none of its locals; 149 is entered by a case. -/
def inhStay (p q : Nat) (d : Option String) : Bool :=
  !inhB q || (inhB p && d != some "o" && d != some "x" && d != some "l" &&
    (!rg 105 106 q || rg 105 106 p) && (!rg 107 108 q || rg 107 108 p) && (!rg 109 111 q || rg 109 111 p) &&
    q != 149)

/-- The pcs of `inhNone2`. -/
def inhB2 (p : Nat) : Bool := rg 324 330 p || p == 368

/-- A step into `inhNone2`'s pcs is from the same part of them, and
assigns none of its locals; 368 is entered by a case. -/
def inhStay2 (p q : Nat) (d : Option String) : Bool :=
  !inhB2 q || (inhB2 p && d != some "o" && d != some "x" && d != some "l" &&
    (!rg 324 325 q || rg 324 325 p) && (!rg 326 327 q || rg 326 327 p) && (!rg 328 330 q || rg 328 330 p) &&
    q != 368)

/-- A step leaves no window and assigns none of its locals. -/
def lWinStay (p q : Nat) (d : Option String) : Bool :=
  (!rg 96 100 p || (rg 96 100 q && d != some "l")) &&
  (!rg 101 152 p || (rg 101 152 q && d != some "x" && d != some "l" &&
    (rg 109 112 p || !rg 109 112 q))) &&
  (!rg 239 240 p || (rg 239 240 q && d != some "l2")) &&
  (!rg 320 371 p || (rg 320 371 q && d != some "x" && d != some "l" &&
    (rg 328 331 p || !rg 328 331 q))) &&
  (!rg 458 459 p || (rg 458 459 q && d != some "l2"))

/-- The stepping CPU's clauses, but `inhNone`, carried. -/
def lcOK (p q : Nat) (d : Option String) : Bool :=
  stayOK rDead [] p q d &&
  stayOK (rg 114 125) ["tq", "x"] p q d && stayOK rScanQ ["x", "q"] p q d &&
  stayOK (fun p => p == 124) ["x", "q"] p q d && stayOK (fun p => p == 120) ["h", "x", "q"] p q d &&
  stayOK rScanned ["x", "p"] p q d && stayOK (fun p => p == 139) ["e", "x"] p q d &&
  stayOK (fun p => p == 131) ["ok"] p q d && stayOK rOkT ["x", "p"] p q d && q != 146 &&
  stayOK (fun p => p == 148) ["i", "x"] p q d && stayOK (fun p => p == 165) ["x", "p"] p q d &&
  stayOK (fun p => p == 240) ["x", "l2", "l"] p q d &&
  stayOK (rg 508 519) ["tq", "l"] p q d && stayOK rScanRq ["l", "q"] p q d &&
  stayOK (fun p => p == 518) ["l", "q"] p q d && stayOK (fun p => p == 514) ["h", "l", "q"] p q d &&
  stayOK rScannedR ["l", "p"] p q d && stayOK (fun p => p == 529) ["l", "p"] p q d &&
  stayOK (rg 474 484) ["t", "l"] p q d

/-- The same of the losing release's walk. -/
def lcOK2 (p q : Nat) (d : Option String) : Bool :=
  stayOK (fun p => p == 342) [] p q d && stayOK (rg 333 344) ["tq", "x"] p q d &&
  stayOK rScanQ2 ["x", "q"] p q d && stayOK (fun p => p == 343) ["x", "q"] p q d &&
  stayOK (fun p => p == 339) ["h", "x", "q"] p q d && stayOK rScanned2 ["x", "p"] p q d &&
  stayOK (fun p => p == 358) ["e", "x"] p q d && stayOK (fun p => p == 350) ["ok"] p q d &&
  stayOK rOkT2 ["x", "p"] p q d && q != 365 && stayOK (fun p => p == 367) ["i", "x"] p q d &&
  stayOK (fun p => p == 384) ["x", "p"] p q d && stayOK (fun p => p == 459) ["x", "l2", "l"] p q d

/-- The instruction writes none of the five words, brings its CPU
into no clause's range and out of no window, and assigns no local a
clause or a window reads. -/
def lvOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && ins.keepsW "tpri" && ins.keepsW "inh" && ins.keepsW "tepri" &&
  ins.keepsW "lts" &&
  (ins.nextPcs p).all fun q =>
    lcOK p q ins.def? && inhStay p q ins.def? && lWinStay p q ins.def? &&
    stayOK (rg 96 250) [] p q ins.def? && lcOK2 p q ins.def? && inhStay2 p q ins.def?

def lPcs : List Nat :=
  [56, 65, 84, 95, 99, 100, 101, 103, 104, 106, 107, 108, 111, 113, 114, 117, 118, 119, 120, 121,
   123, 124, 130, 131, 135, 136, 138, 139, 141, 145, 146, 147, 148, 149, 152, 164, 165, 170, 238,
   239, 240, 303, 318, 319, 320, 322, 323, 325, 326, 327, 330, 332, 333, 336, 337, 338, 339, 340,
   342, 343, 349, 350, 354, 355, 357, 358, 360, 364, 365, 366, 367, 368, 371, 383, 384, 389, 457,
   458, 459, 470, 484, 488, 507, 508, 511, 512, 513, 514, 515, 517, 518, 528, 529, 534, 591]

set_option maxRecDepth 100000 in
theorem tblL : allPcs progL.1 598 (fun p => lPcs.contains p) lvOK = true := by
  decide +kernel

/-! ## The carry -/

theorem inh_sound {c c' : Cpu} {d : Option String} (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : inhStay c.pc c'.pc d = true)
    (hq : ((c'.pc = 105 ∨ c'.pc = 106) ∧ c'.l "o" = 0) ∨ (107 ≤ c'.pc ∧ c'.pc ≤ 108) ∨
      (109 ≤ c'.pc ∧ c'.pc ≤ 111 ∧ c'.l "x" = c'.l "l") ∨ c'.pc = 149) :
    (((c.pc = 105 ∨ c.pc = 106) ∧ c.l "o" = 0) ∨ (107 ≤ c.pc ∧ c.pc ≤ 108) ∨
      (109 ≤ c.pc ∧ c.pc ≤ 111 ∧ c.l "x" = c.l "l") ∨ c.pc = 149) ∧ c'.l "x" = c.l "x" := by
  simp only [inhStay, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true',
    rg_iff, rg_false, inhB, beq_iff_eq, beq_eq_false_iff_ne, Bool.or_eq_false_iff] at hk
  rcases hk with ⟨a, b⟩ | ⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
  · exfalso; omega
  · rw [hl _ a1, hl _ a2, hl _ a3] at hq
    exact ⟨by omega, hl _ a2⟩

theorem inh_sound2 {c c' : Cpu} {d : Option String} (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : inhStay2 c.pc c'.pc d = true)
    (hq : ((c'.pc = 324 ∨ c'.pc = 325) ∧ c'.l "o" = 0) ∨ (326 ≤ c'.pc ∧ c'.pc ≤ 327) ∨
      (328 ≤ c'.pc ∧ c'.pc ≤ 330 ∧ c'.l "x" = c'.l "l") ∨ c'.pc = 368) :
    (((c.pc = 324 ∨ c.pc = 325) ∧ c.l "o" = 0) ∨ (326 ≤ c.pc ∧ c.pc ≤ 327) ∨
      (328 ≤ c.pc ∧ c.pc ≤ 330 ∧ c.l "x" = c.l "l") ∨ c.pc = 368) ∧ c'.l "x" = c.l "x" := by
  simp only [inhStay2, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true',
    rg_iff, rg_false, inhB2, beq_iff_eq, beq_eq_false_iff_ne, Bool.or_eq_false_iff] at hk
  rcases hk with ⟨a, b⟩ | ⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
  · exfalso; omega
  · rw [hl _ a1, hl _ a2, hl _ a3] at hq
    exact ⟨by omega, hl _ a2⟩

/-- A CPU in a window is in it after a step that passes. -/
theorem lwin_sound {c c' : Cpu} {d : Option String} (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : lWinStay c.pc c'.pc d = true) {b : Nat} (hw : Win c b) : Win c' b := by
  simp only [lWinStay, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', rg_iff, rg_false,
    bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hk
  unfold Win lendingWin raisedWin at hw ⊢
  rcases hw with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases k1 with a | ⟨a, b'⟩
    · omega
    · exact Or.inl (Or.inl ⟨a.1, a.2, by rw [hl _ b']; exact h3⟩)
  · rcases k2 with a | ⟨⟨⟨a, b1⟩, b2⟩, b3⟩
    · omega
    · refine Or.inl (Or.inr (Or.inl ⟨a.1, a.2, by rw [hl _ b1]; exact h3, ?_⟩))
      rw [hl _ b1, hl _ b2]; omega
  · rcases k4 with a | ⟨⟨⟨a, b1⟩, b2⟩, b3⟩
    · omega
    · refine Or.inl (Or.inr (Or.inr ⟨a.1, a.2, by rw [hl _ b1]; exact h3, ?_⟩))
      rw [hl _ b1, hl _ b2]; omega
  · rcases k3 with a | ⟨a, b'⟩
    · omega
    · exact Or.inr (Or.inl ⟨a.1, a.2, by rw [hl _ b']; exact h3⟩)
  · rcases k5 with a | ⟨a, b'⟩
    · omega
    · exact Or.inr (Or.inr ⟨a.1, a.2, by rw [hl _ b']; exact h3⟩)

/-- A CPU's clauses across its own step that passes the check. -/
theorem LevCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : LevCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : lcOK c.pc c'.pc d = true) (hi : inhStay c.pc c'.pc d = true)
    (hk2 : lcOK2 c.pc c'.pc d = true) (hi2 : inhStay2 c.pc c'.pc d = true) : LevCpu g c' := by
  simp only [lcOK2, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨j0, j1⟩, j2⟩, j3⟩, j4⟩, j5⟩, j6⟩, j7⟩, j8⟩, j137⟩, j9⟩, j14⟩, j15⟩ := hk2
  simp only [lcOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k137⟩, k9⟩,
    k14⟩, k15⟩, k16⟩, k17⟩, k18⟩, k19⟩, k20⟩, k21⟩, k22⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hh => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hh => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hh => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_⟩
  · obtain ⟨a1, -⟩ := stay_sound (R := rDead) k0
      (by simp only [rDead, Bool.or_eq_true, beq_iff_eq]; exact hq)
    exact h.dead (by simpa only [rDead, Bool.or_eq_true, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 114 125) k1 (rg_iff.2 hq)
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.tqW (rg_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScanQ) k2
      (by simp only [rScanQ, Bool.or_eq_true, rg_iff, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanQ (by simpa only [rScanQ, Bool.or_eq_true, rg_iff, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 124) k3 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanQ1 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 120) k4 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "h" (by simp))] at hh
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.hZ (beq_iff_eq.1 a1) hh
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScanned) k5
      (by simp only [rScanned, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    simp only [rScanned, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    exact h.scanned (by omega)
  · obtain ⟨a, b⟩ := inh_sound hl hi hq
    rw [b]; exact h.inhNone a
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 139) k6 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "e" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.eRd (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 131) k7 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "ok" (by simp))]
    exact h.okZ (beq_iff_eq.1 a1)
  · have hq' : (136 ≤ c'.pc ∧ c'.pc ≤ 137) ∨ (142 ≤ c'.pc ∧ c'.pc ≤ 145) := by omega
    obtain ⟨a1, a2⟩ := stay_sound (R := rOkT) k8
      (by simp only [rOkT, Bool.or_eq_true, rg_iff]; exact hq')
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    have a1' : (136 ≤ c.pc ∧ c.pc ≤ 137) ∨ (142 ≤ c.pc ∧ c.pc ≤ 145) := by
      simpa only [rOkT, Bool.or_eq_true, rg_iff] using a1
    exact h.okT (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 148) k9 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "i" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.iW (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 165) k14 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.tepP (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 240) k15 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "l2" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.xL2 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 508 519) k16 (rg_iff.2 hq)
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.tqR (rg_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScanRq) k17
      (by simp only [rScanRq, Bool.or_eq_true, rg_iff, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanRq (by simpa only [rScanRq, Bool.or_eq_true, rg_iff, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 518) k18 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanR1 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 514) k19 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "h" (by simp))] at hh
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.hZR (beq_iff_eq.1 a1) hh
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScannedR) k20
      (by simp only [rScannedR, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "p" (by simp))]
    simp only [rScannedR, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    exact h.scannedR (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 529) k21 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.tepR (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 474 484) k22 (rg_iff.2 hq)
    rw [hl _ (a2 "t" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.popB (rg_iff.1 a1)
  · obtain ⟨a1, -⟩ := stay_sound (R := fun p => p == 342) j0 (beq_iff_eq.2 hq)
    exact h.dead2 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 333 344) j1 (rg_iff.2 hq)
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.tqW2 (rg_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScanQ2) j2
      (by simp only [rScanQ2, Bool.or_eq_true, rg_iff, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanQ2 (by simpa only [rScanQ2, Bool.or_eq_true, rg_iff, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 343) j3 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanQ12 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 339) j4 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "h" (by simp))] at hh
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.hZ2 (beq_iff_eq.1 a1) hh
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScanned2) j5
      (by simp only [rScanned2, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    simp only [rScanned2, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    exact h.scanned2 (by omega)
  · obtain ⟨a, b⟩ := inh_sound2 hl hi2 hq
    rw [b]; exact h.inhNone2 a
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 358) j6 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "e" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.eRd2 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 350) j7 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "ok" (by simp))]
    exact h.okZ2 (beq_iff_eq.1 a1)
  · have hq' : (355 ≤ c'.pc ∧ c'.pc ≤ 356) ∨ (361 ≤ c'.pc ∧ c'.pc ≤ 364) := by omega
    obtain ⟨a1, a2⟩ := stay_sound (R := rOkT2) j8
      (by simp only [rOkT2, Bool.or_eq_true, rg_iff]; exact hq')
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    have a1' : (355 ≤ c.pc ∧ c.pc ≤ 356) ∨ (361 ≤ c.pc ∧ c.pc ≤ 364) := by
      simpa only [rOkT2, Bool.or_eq_true, rg_iff] using a1
    exact h.okT2 (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 367) j9 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "i" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.iW2 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 384) j14 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.tepP2 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 459) j15 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "l2" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.xL22 (beq_iff_eq.1 a1)

theorem neutral_l {k : Fin n} {v : Nat} {ins : Instr} (hI : Inv s) (hK : Claim s) (h : Lvl s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : lvOK (s.cpu k).pc ins = true) :
    Lvl (step prog s k v) := by
  simp only [lvOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  obtain ⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have e1 := exec_keepsW k1 s.g (s.cpu k) v
  have e2 := exec_keepsW k2 s.g (s.cpu k) v
  have e3 := exec_keepsW k3 s.g (s.cpu k) v
  have e4 := exec_keepsW k4 s.g (s.cpu k) v
  have e5 := exec_keepsW k5 s.g (s.cpu k) v
  refine Lvl.keep hI hK h k e1 e2 e3 e4 e5 ?_ (fun b hw => lwin_sound hl q3 hw) (fun hq' => ?_)
  · exact ((h.cpu k).frame hI hK (fun y _ _ => Same.of_eq e1 e2 e3 e4 e5 y)).keep hl q1 q2 q5 q6
  · obtain ⟨a, -⟩ := stay_sound (R := rg 96 250) q4 (rg_iff.2 hq')
    exact rg_iff.1 a

/-! ## What is read across the view -/

/-- The pcs of the three scans and of the pop up to its unlink:
neither agent of a CPU there is at a pc of `turnstile2`'s program
where `on` or `tpri` lags the lists. -/
abbrev scanP (p : Nat) : Prop :=
  (113 ≤ p ∧ p ≤ 125) ∨ (461 ≤ p ∧ p ≤ 477) ∨ (506 ≤ p ∧ p ≤ 519) ∨ (332 ≤ p ∧ p ≤ 344)

theorem phiA_nolag : ∀ p, p < 598 → scanP p →
    ¬ ((18 ≤ phiA p ∧ phiA p ≤ 34) ∨ phiA p = 64 ∨ (66 ≤ phiA p ∧ phiA p ≤ 70) ∨
      (107 ≤ phiA p ∧ phiA p ≤ 121)) := by
  decide +kernel

theorem phiM_nolag : ∀ p, p < 598 → scanP p →
    ¬ ((18 ≤ phiM p ∧ phiM p ≤ 34) ∨ phiM p = 64 ∨ (66 ≤ phiM p ∧ phiM p ≤ 70) ∨
      (107 ≤ phiM p ∧ phiM p ≤ 121)) := by
  decide +kernel

theorem phiA_pop : ∀ p, p < 598 → 468 ≤ p → p ≤ 505 → phiA p = p - 414 := by
  decide +kernel

/-- With the holder of a lock's chain in a scan, no agent on the
lock is at a pc where `on` or `tpri` lags the lists. -/
theorem holder_no_lag (hI : Inv s) (hK : Claim s) (hR : Rel s s2)
    {k : Fin n} {b : Nat} (hk : Holds (s.cpu k) (s.g "cls" b + 1)) (hp : scanP (s.cpu k).pc) :
    ∀ i, (s2.cpu i).l "l" = b → ¬ Concurrency.Turnstile2.lagging (s2.cpu i) := by
  intro i e hlag
  have hcr := Concurrency.Turnstile2.inCrit_of_lagging hlag
  have hp' : (113 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 125) ∨ (461 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 477) ∨
      (506 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 519) ∨ (332 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 344) := hp
  unfold Concurrency.Turnstile2.lagging at hlag
  rcases agent_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj := (agent_holds hI hK hR hcr).1 j rfl
    rw [e] at hj
    have ejk := hI.chains.one j k _ hj hk
    subst ejk
    rw [(hR.cpu j).apc] at hlag
    exact phiA_nolag _ (by omega) hp hlag
  · have hj := (agent_holds hI hK hR hcr).2 j rfl
    rw [e] at hj
    have ejk := hI.chains.one j k _ hj hk
    subst ejk
    rw [(hR.cpu j).mpc] at hlag
    exact phiM_nolag _ (by omega) hp hlag

/-- **A thread that names a lock is on the list of the level it
says**, when the lock's chain is held by a CPU in a scan. -/
theorem named_head (hn : n ≤ MAX_CPUS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hI : Inv s) (hK : Claim s)
    (hR : Rel s s2) {k : Fin n} {b : Nat} (hb0 : b ≠ 0)
    (hk : Holds (s.cpu k) (s.g "cls" b + 1)) (hp : scanP (s.cpu k).pc) {τ : Nat}
    (hτ : s.g "on" τ = b) :
    s.g "lts" b ≠ 0 ∧ s.g "head" (s.g "lts" b * 4 + s.g "tpri" τ) ≠ 0 := by
  have hT := Concurrency.Turnstile2.inv_reach (agents_le hn) hr
  obtain ⟨W, hL, -⟩ := hT.lists
  have noLag := holder_no_lag hI hK hR hk hp
  have mw : ∀ w, wL w = true → ∀ i, s2.g w i = s.g w i := hR.mem.lw
  have hτ2 : s2.g "on" τ = b := by rw [mw "on" (by decide)]; exact hτ
  have noex : ∀ c, ¬ (Concurrency.Turnstile2.unlinked (s2.cpu c) τ ∨
      Concurrency.Turnstile2.enrolling (s2.cpu c) τ ∨
      Concurrency.Turnstile2.priStale (s2.cpu c) τ) := fun c hx => by
    obtain ⟨e, hlag⟩ := Concurrency.Turnstile2.excuse_on (agents_le hn) hr hτ2 hx
    exact noLag c e hlag
  obtain ⟨h1, -, h3⟩ := hL.onMem τ (by rw [hτ2]; exact hb0) (fun c hc => noex c (Or.inl hc))
    (fun c hc => noex c (Or.inr (Or.inl hc)))
  obtain ⟨-, hm⟩ := h3 (fun c hc => noex c (Or.inr (Or.inr hc)))
  rw [hτ2] at h1 hm
  have hh : s2.g "head" (s2.g "lts" b * Concurrency.Turnstile2.NPRIO + s2.g "tpri" τ) ≠ 0 :=
    fun e0 => by
      rw [(Concurrency.Turnstile2.chain_nil_iff (hL.chain _)).2 e0] at hm
      simp at hm
  rw [mw "lts" (by decide)] at h1
  rw [mw "head" (by decide), mw "lts" (by decide), mw "tpri" (by decide)] at hh
  exact ⟨h1, hh⟩

theorem none_enrolled (hn : n ≤ MAX_CPUS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hI : Inv s) (hK : Claim s)
    (hR : Rel s s2) {k : Fin n} {b : Nat} (hb0 : b ≠ 0)
    (hk : Holds (s.cpu k) (s.g "cls" b + 1)) (hp : scanP (s.cpu k).pc)
    (h0 : s.g "lts" b = 0) (p : Nat) : Scanned s.g b p :=
  fun _ e => absurd h0 (named_head hn hr hI hK hR hb0 hk hp e).1

theorem scan_next (hn : n ≤ MAX_CPUS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hI : Inv s) (hK : Claim s)
    (hR : Rel s s2) {k : Fin n} {b q : Nat} (hb0 : b ≠ 0)
    (hk : Holds (s.cpu k) (s.g "cls" b + 1)) (hp : scanP (s.cpu k).pc)
    (hs : Scanned s.g b q) (h0 : s.g "head" (s.g "lts" b * 4 + q) = 0) :
    Scanned s.g b (q + 1) := fun w e => by
  have h1 := hs w e
  have h2 := (named_head hn hr hI hK hR hb0 hk hp e).2
  by_cases eq : s.g "tpri" w = q
  · rw [eq] at h2; exact absurd h0 h2
  · omega

/-- **What the pop's scan finds**, from its exit with a head read to
the unlink (470, 474 to 477). -/
theorem pop_best_view (hn : n ≤ MAX_CPUS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hI : Inv s) (hK : Claim s)
    (hR : Rel s s2) (k : Fin n)
    (hp : ((s.cpu k).pc = 470 ∧ (s.cpu k).l "t" ≠ 0) ∨ (474 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 477)) :
    s.g "on" ((s.cpu k).l "t") = (s.cpu k).l "l" ∧
      Scanned s.g ((s.cpu k).l "l") (s.g "tpri" ((s.cpu k).l "t")) := by
  have hT := Concurrency.Turnstile2.inv_reach (agents_le hn) hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hN : (s.cpu k).pc < 598 := by omega
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := l_of hR k (by simp [lA, rg]; omega)
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by simp [tracked, trA, rg]; omega)
  have hpc : (s2.cpu (aI k)).pc = (s.cpu k).pc - 414 := by
    rw [hC.apc]; exact phiA_pop _ hN (by omega) (by omega)
  have hp2 : ((s2.cpu (aI k)).pc = 56 ∧ (s2.cpu (aI k)).l "t" ≠ 0) ∨
      (60 ≤ (s2.cpu (aI k)).pc ∧ (s2.cpu (aI k)).pc ≤ 63) := by
    rw [hpc, ht]; omega
  obtain ⟨hts, hq, hh⟩ := Concurrency.Turnstile2.wake_scan_best (agents_le hn) hr (aI k) hp2
  have hqt : (s2.cpu (aI k)).l "q" < Concurrency.Turnstile2.NPRIO ∧ (s2.cpu (aI k)).l "t" ≠ 0 := by
    rcases hp2 with ⟨a, b⟩ | a
    · exact ⟨((hC2 (aI k)).tHead (Or.inl a)).2, b⟩
    · exact ⟨((hC2 (aI k)).found a).2.1, ((hC2 (aI k)).found a).1⟩
  have hk := holds_rel hI (c := k) (by omega)
  have hl0 : (s.cpu k).l "l" ≠ 0 := ((hI.cpu k).relL (by omega)).2
  have noLag := holder_no_lag hI hK hR hk
    (show scanP (s.cpu k).pc by unfold scanP; omega)
  obtain ⟨hmin, hbest⟩ := Concurrency.Turnstile2.best_is_min (agents_le hn) hr hl0 noLag
  rw [hl] at hts hq
  rw [← hq] at hmin hbest
  obtain ⟨-, hbo, hbp⟩ := hbest hqt.1
  have ehead : s2.g "head" (s2.g "lts" ((s.cpu k).l "l") * Concurrency.Turnstile2.NPRIO +
      (s2.cpu (aI k)).l "q") = (s.cpu k).l "t" := by
    rw [← hts, ← ht]; exact hh
  rw [ehead] at hbo hbp
  have mw : ∀ w, wL w = true → ∀ i, s2.g w i = s.g w i := hR.mem.lw
  rw [mw "on" (by decide)] at hbo
  rw [mw "tpri" (by decide)] at hbp
  refine ⟨hbo, fun w e => ?_⟩
  rw [hbp, ← mw "tpri" (by decide)]
  exact hmin w (by rw [mw "on" (by decide)]; exact e)

/-! ## The cases by name -/

theorem Scanned.set {g : Store} {b p : Nat} {nm : String} {i v : Nat} (h : Scanned g b p)
    (h1 : nm ≠ "on") (h2 : nm ≠ "tpri") : Scanned (g.set nm i v) b p :=
  h.congr (by funext w; simp [Store.set_def, Ne.symm h1])
    (by funext w; simp [Store.set_def, Ne.symm h2])

theorem same_inh {g : Store} {x y v : Nat} (h : y ≠ x) : Same g (g.set "inh" x v) y :=
  ⟨by simp [Store.set_def, h], by simp [Store.set_def], by simp [Store.set_def],
    fun w => by simp [Store.set_def], fun w _ => by simp [Store.set_def]⟩

theorem same_tep {g : Store} {x y v : Nat} (h : y ≠ x) : Same g (g.set "tepri" x v) y :=
  ⟨by simp [Store.set_def], by simp [Store.set_def, h], by simp [Store.set_def],
    fun w => by simp [Store.set_def], fun w _ => by simp [Store.set_def]⟩

theorem same_lts {g : Store} {x y v : Nat} (h : y ≠ x) : Same g (g.set "lts" x v) y :=
  ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Store.set_def, h],
    fun w => by simp [Store.set_def], fun w _ => by simp [Store.set_def]⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The stepping CPU's clauses at its new pc, from `hk`, its clauses
at the old one: out of force, or carried; what is left is what the
step brings into force. -/
macro "lk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first
    | (intro hq; dsimp only at hq; omega)
    | (intro hq; simp [upd_apply, Store.set_def]; done)
    | (intro hq
       have hf := hk.tqW (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.scanQ (by dsimp only at hq; omega)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.scanQ1 (by dsimp only at hq; omega)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.scanned (by dsimp only at hq; omega)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.inhNone (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.eRd (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.okZ (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.okT (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.iW (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.tepP (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.xL2 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.tqW2 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.scanQ2 (by dsimp only at hq; omega)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.scanQ12 (by dsimp only at hq; omega)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.scanned2 (by dsimp only at hq; omega)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.inhNone2 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.eRd2 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.okZ2 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.okT2 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.iW2 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.tepP2 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.xL22 (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hh
       have hf := hk.hZ2 (by dsimp only at hq; omega) (by simpa [upd_apply] using hh)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.tqR (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.scanRq (by dsimp only at hq; omega)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.scanR1 (by dsimp only at hq; omega)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.scannedR (by dsimp only at hq; omega)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq
       have hf := hk.tepR (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq
       have hf := hk.popB (by dsimp only at hq; omega)
       first | (simp [upd_apply, Store.set_def]; done) | simpa [upd_apply, Store.set_def] using hf)
    | (intro hq hh
       have hf := hk.hZ (by dsimp only at hq; omega) (by simpa [upd_apply] using hh)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf))
    | (intro hq hh
       have hf := hk.hZR (by dsimp only at hq; omega) (by simpa [upd_apply] using hh)
       first | (simpa [upd_apply] using hf)
             | (refine Scanned.set ?_ (by decide) (by decide); simpa [upd_apply] using hf)))))

set_option hygiene false in
/-- A CPU past its store of `tpri` after the step was so before. -/
macro "qs" : tactic => `(tactic| (
  intro hq
  have hq' : 96 ≤ _ ∧ _ ≤ 250 := hq
  dsimp only at hq'
  show 96 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 250
  omega))

set_option hygiene false in
/-- A window of the stepping CPU is still open after the step. -/
macro "winc " hp:ident : tactic => `(tactic| (
  intro b hw
  simp [Win, lendingWin, raisedWin, $hp:ident, upd_apply] at hw ⊢ <;>
    first | exact hw | omega | (simp [hw]; done)))

set_option hygiene false in
/-- The stepping CPU has no window on a lock other than the one it
names (`hts`, `hb`). -/
macro "wino " hp:ident : tactic => `(tactic| (
  simp only [Win, lendingWin, raisedWin, $hp:ident] at hw; omega))

set_option hygiene false in
/-- A step that writes none of the five words and closes no window:
the goals left are the clauses it brings into force. -/
macro "lkeep " hp:ident : tactic => `(tactic| (
  refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (by winc $hp) (by qs)
  lk $hp))

section Cases

variable (hn : n ≤ MAX_CPUS)
  (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2) (hI : Inv s)
  (hK : Claim s) (hF : FInv s) (hC : CInv s) (hPop : Popped s) (hA : AsleepAbove s) (h : Lvl s)
  (k : Fin n) (v : Nat)
include hn hr hR hI hK hF hC hPop hA h

/-- The enrolment: the thread's own `on` word, clear before, under
its lock's chain. -/
theorem l_56 (hp : (s.cpu k).pc = 56) : Lvl (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  have hon0 : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun e => by
    have := (hA k e).1; omega
  have hh := outHolds hI (c := k) (by unfold outerP; omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
  · lk hp
  · have hyl : y ≠ (s.cpu k).l "l" := fun e => hny (e ▸ hh)
    refine ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Store.set_def],
      fun w => ?_, fun w _ => by simp [Store.set_def]⟩
    by_cases ew : w = (s.cpu k).l "self"
    · constructor
      · intro e
        have : (s.cpu k).l "l" = y := by simpa [Store.set_def, ew] using e
        exact absurd this.symm hyl
      · intro e
        rw [ew, hself, hidk, hon0] at e
        exact absurd e.symm hy0
    · simp [Store.set_def, ew]
  · refine ⟨by simp [Store.set_def], by simp [Store.set_def], ?_, fun w e => ?_⟩
    · simp [Win, lendingWin, raisedWin, hp]
    · by_cases ew : w = (s.cpu k).l "self"
      · exact Or.inl ⟨by rw [ew, hself, hidk], by dsimp only; omega⟩
      · exact Or.inr ⟨by simpa [Store.set_def, ew] using e, by simp [Store.set_def],
          fun a => absurd (by rw [a, hself, hidk]) ew⟩

/-- lend_return's clear of the record, in the block: of the CPU's
own lock, its chain held. -/
theorem l_65 (hp : (s.cpu k).pc = 65) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact outHolds hI (by unfold outerP; omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simp [Store.set_def]) hi)
  lk hp

theorem l_303 (hp : (s.cpu k).pc = 303) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by
    rw [hts]; exact holds_rel hI (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simp [Store.set_def]) hi)
  lk hp

/-- The lock is given a turnstile, and loses it: its own chain held. -/
theorem l_84 (hp : (s.cpu k).pc = 84) : Lvl (step prog s k v) := by
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) := outHolds hI (by unfold outerP; omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y _ hny => same_lts (fun e => hny (e ▸ hh)))
    (fun b _ hnw _ => Or.inl ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp],
      fun w e => lev_w (by qs) (by simpa [Store.set_def] using e) (by simp [Store.set_def])⟩)
  lk hp

theorem l_488 (hp : (s.cpu k).pc = 488) : Lvl (step prog s k v) := by
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) := holds_rel hI (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y _ hny => same_lts (fun e => hny (e ▸ hh)))
    (fun b _ hnw _ => Or.inl ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp],
      fun w e => lev_w (by qs) (by simpa [Store.set_def] using e) (by simp [Store.set_def])⟩)
  lk hp

/-- The blocker says its level: its window opens on its own lock. -/
theorem l_95 (hp : (s.cpu k).pc = 95) : Lvl (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  have hon : s.g "on" (k.val + 1) = 0 ∨ s.g "on" (k.val + 1) = (s.cpu k).l "l" := by
    by_cases e : s.g "on" (k.val + 1) = 0
    · exact Or.inl e
    · exact Or.inr (hA k e).2
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) := outHolds hI (by unfold outerP; omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
  · lk hp
  · have hyl : y ≠ (s.cpu k).l "l" := fun e => hny (e ▸ hh)
    refine ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Store.set_def],
      fun w => by simp [Store.set_def], fun w e => ?_⟩
    have ew : w ≠ (s.cpu k).l "self" := fun ew => by
      rw [ew, hself, hidk] at e
      rcases hon with a | a
      · exact hy0 (by rw [← e, a])
      · exact hyl (by rw [← e, a])
    simp [Store.set_def, ew]
  · have hbl : b ≠ (s.cpu k).l "l" := fun e => hnw (Or.inl (Or.inl
      ⟨by dsimp only; omega, by dsimp only; omega, by simp [upd_apply, e]⟩))
    refine ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp], fun w e => ?_⟩
    have e' : s.g "on" w = b := by simpa [Store.set_def] using e
    have ew : w ≠ (s.cpu k).l "self" := fun ew => by
      rw [ew, hself, hidk] at e'
      rcases hon with a | a
      · exact hb (by rw [← e', a])
      · exact hbl (by rw [← e', a])
    exact Or.inr ⟨e', by simp [Store.set_def, ew],
      fun a => absurd (by rw [a, hself, hidk]) ew⟩

theorem l_99 (hp : (s.cpu k).pc = 99) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_318 (hp : (s.cpu k).pc = 318) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_100 (hp : (s.cpu k).pc = 100) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hxl := (hK.cpu k).xInit (by omega)
  step_simp hp prog_eq
  refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
  · lk hp
  · simp only [Win, lendingWin, raisedWin, hp] at hw
    refine Or.inl (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, ?_, Or.inl (by simpa [upd_apply] using hxl)⟩))
    simp only [upd_apply, show ("x" = "ch") = False by decide, ↓reduceIte, hxl]; omega

theorem l_319 (hp : (s.cpu k).pc = 319) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hxl := (hK.cpu k).xInit (by omega)
  step_simp hp prog_eq
  refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
  · lk hp
  · simp only [Win, lendingWin, raisedWin, hp] at hw
    refine Or.inl (Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_, Or.inl (by simpa [upd_apply] using hxl)⟩))
    simp only [upd_apply, show ("x" = "ch") = False by decide, ↓reduceIte, hxl]; omega

/-- The loop's head: its test is `tt`. -/
theorem l_101 (hp : (s.cpu k).pc = 101) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  simp only [↓reduceIte]
  lkeep hp

theorem l_320 (hp : (s.cpu k).pc = 320) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  simp only [↓reduceIte]
  lkeep hp

theorem l_103 (hp : (s.cpu k).pc = 103) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · lkeep hp
    intro hq
    exfalso
    have ho : (s.cpu k).l "o" ≠ 0 := by simpa using hc
    dsimp only at hq; omega

theorem l_322 (hp : (s.cpu k).pc = 322) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · lkeep hp
    intro hq
    exfalso
    have ho : (s.cpu k).l "o" ≠ 0 := by simpa using hc
    dsimp only at hq; omega

/-- The walk reads the record of a free lock. -/
theorem l_104 (hp : (s.cpu k).pc = 104) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro hq
  simp [upd_apply] at hq
  simpa [upd_apply] using hq

theorem l_323 (hp : (s.cpu k).pc = 323) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro hq
  simp [upd_apply] at hq
  simpa [upd_apply] using hq

theorem l_106 (hp : (s.cpu k).pc = 106) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · have ho : (s.cpu k).l "o" = 0 := by simpa using hc
    lkeep hp
  · lkeep hp

theorem l_325 (hp : (s.cpu k).pc = 325) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · have ho : (s.cpu k).l "o" = 0 := by simpa using hc
    lkeep hp
  · lkeep hp

theorem l_107 (hp : (s.cpu k).pc = 107) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hch0 : (s.cpu k).l "ch" = 0 := by simpa using hc
    have hx : (s.cpu k).l "x" = (s.cpu k).l "l" := (hK.cpu k).xOwn (by omega) hch0
    refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
    · lk hp
    · simp only [Win, lendingWin, raisedWin, hp] at hw
      refine Or.inl (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, ?_, Or.inl hx⟩))
      show (s.cpu k).l "x" = b
      omega

theorem l_326 (hp : (s.cpu k).pc = 326) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hch0 : (s.cpu k).l "ch" = 0 := by simpa using hc
    have hx : (s.cpu k).l "x" = (s.cpu k).l "l" := (hK.cpu k).xOwn (by omega) hch0
    refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
    · lk hp
    · simp only [Win, lendingWin, raisedWin, hp] at hw
      refine Or.inl (Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_, Or.inl hx⟩))
      show (s.cpu k).l "x" = b
      omega

/-- The hop's chain dropped at a free lock that lends to nobody. -/
theorem l_108 (hp : (s.cpu k).pc = 108) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hch : (s.cpu k).l "ch" ≠ 0 := (hI.cpu k).chNz (by omega)
  have hst := (hK.cpu k).standK (by unfold hopOldP; omega) hch
  have hoc := (hI.cpu k).ocK (by omega)
  have hab := (hI.cpu k).chAbove (by omega) hch
  have hne : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := fun e => by rw [e] at hst; omega
  have h0 := hk.inhNone (by omega)
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "x") ?_
    (fun y _ => Same.of_eq (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
      (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
      (by funext w; simp [Store.set_def]) y)
    (holds_x hI hK (c := k) (by omega)) (by funext w; simp [Store.set_def])
    (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simpa [Store.set_def] using h0) hi)
  lk hp

theorem l_327 (hp : (s.cpu k).pc = 327) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hch : (s.cpu k).l "ch" ≠ 0 := (hI.cpu k).chNz (by omega)
  have hst := (hK.cpu k).standK (by unfold hopOldP; omega) hch
  have hoc := (hI.cpu k).ocK (by omega)
  have hab := (hI.cpu k).chAbove (by omega) hch
  have hne : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := fun e => by rw [e] at hst; omega
  have h0 := hk.inhNone2 (by omega)
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "x") ?_
    (fun y _ => Same.of_eq (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
      (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
      (by funext w; simp [Store.set_def]) y)
    (holds_x2 hI hK (c := k) (by omega)) (by funext w; simp [Store.set_def])
    (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simpa [Store.set_def] using h0) hi)
  lk hp

/-- The walk ends at a free lock that lends to nobody: its window
closes with nothing lent. -/
theorem l_111 (hp : (s.cpu k).pc = 111) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y _ _ => Same.of_eq rfl rfl rfl rfl rfl y)
    (fun b _ hnw hinh => Or.inl ?_)
  · lk hp
  · refine ⟨rfl, rfl, fun hw => ?_, fun w e => lev_w (by qs) e rfl⟩
    simp only [Win, lendingWin, raisedWin, hp] at hw
    have hx : (s.cpu k).l "x" = b ∧ (s.cpu k).l "x" = (s.cpu k).l "l" := by omega
    exact hinh (by
      rw [← hx.1]
      exact hk.inhNone (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hx.2⟩))))

theorem l_330 (hp : (s.cpu k).pc = 330) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y _ _ => Same.of_eq rfl rfl rfl rfl rfl y)
    (fun b _ hnw hinh => Or.inl ?_)
  · lk hp
  · refine ⟨rfl, rfl, fun hw => ?_, fun w e => lev_w (by qs) e rfl⟩
    simp only [Win, lendingWin, raisedWin, hp] at hw
    have hx : (s.cpu k).l "x" = b ∧ (s.cpu k).l "x" = (s.cpu k).l "l" := by omega
    exact hinh (by
      rw [← hx.1]
      exact hk.inhNone2 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hx.2⟩))))

theorem l_113 (hp : (s.cpu k).pc = 113) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_332 (hp : (s.cpu k).pc = 332) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

/-- No turnstile: no thread is enrolled on the lock. -/
theorem l_114 (hp : (s.cpu k).pc = 114) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqW (by omega)
  have hnone := none_enrolled hn hr hI hK hR (k := k) (by have := (hI.cpu k).xB (by omega); omega) (holds_x hI hK (c := k) (by omega))
    (show scanP (s.cpu k).pc by unfold scanP; omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "tq" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hnone (by rw [← htq]; exact h0) _
  · lkeep hp

theorem l_333 (hp : (s.cpu k).pc = 333) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqW2 (by omega)
  have hnone := none_enrolled hn hr hI hK hR (k := k) (by have := (hI.cpu k).xB (by omega); omega) (holds_x2 hI hK (c := k) (by omega))
    (show scanP (s.cpu k).pc by unfold scanP; omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "tq" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hnone (by rw [← htq]; exact h0) _
  · lkeep hp

theorem l_117 (hp : (s.cpu k).pc = 117) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _ w _
  simp [upd_apply]

theorem l_336 (hp : (s.cpu k).pc = 336) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _ w _
  simp [upd_apply]

theorem l_118 (hp : (s.cpu k).pc = 118) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hpq : (s.cpu k).l "p" ≤ (s.cpu k).l "q" := by
      have : ¬ (s.cpu k).l "q" < (s.cpu k).l "p" := fun hlt => hc (decide_eq_true hlt)
      omega
    lkeep hp
    intro _
    exact hs.mono hpq

theorem l_337 (hp : (s.cpu k).pc = 337) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ2 (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hpq : (s.cpu k).l "p" ≤ (s.cpu k).l "q" := by
      have : ¬ (s.cpu k).l "q" < (s.cpu k).l "p" := fun hlt => hc (decide_eq_true hlt)
      omega
    lkeep hp
    intro _
    exact hs.mono hpq

/-- A level's head read as none: no thread enrolled on the lock says
that level. -/
theorem l_119 (hp : (s.cpu k).pc = 119) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqW (by omega)
  have hs := hk.scanQ (by omega)
  have hnext := scan_next hn hr hI hK hR (k := k) (by have := (hI.cpu k).xB (by omega); omega) (holds_x hI hK (c := k) (by omega))
    (show scanP (s.cpu k).pc by unfold scanP; omega) hs
  step_simp hp prog_eq
  lkeep hp
  intro _ hh
  have h0 : s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0 := by
    simpa [upd_apply] using hh
  simpa [upd_apply] using hnext (by rw [← htq]; exact h0)

theorem l_338 (hp : (s.cpu k).pc = 338) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqW2 (by omega)
  have hs := hk.scanQ2 (by omega)
  have hnext := scan_next hn hr hI hK hR (k := k) (by have := (hI.cpu k).xB (by omega); omega) (holds_x2 hI hK (c := k) (by omega))
    (show scanP (s.cpu k).pc by unfold scanP; omega) hs
  step_simp hp prog_eq
  lkeep hp
  intro _ hh
  have h0 : s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0 := by
    simpa [upd_apply] using hh
  simpa [upd_apply] using hnext (by rw [← htq]; exact h0)

theorem l_120 (hp : (s.cpu k).pc = 120) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have h0 : (s.cpu k).l "h" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hk.hZ hp h0

theorem l_339 (hp : (s.cpu k).pc = 339) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have h0 : (s.cpu k).l "h" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hk.hZ2 hp h0

theorem l_121 (hp : (s.cpu k).pc = 121) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ (by omega)
  step_simp hp prog_eq
  lkeep hp

theorem l_340 (hp : (s.cpu k).pc = 340) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ2 (by omega)
  step_simp hp prog_eq
  lkeep hp

theorem l_123 (hp : (s.cpu k).pc = 123) : Lvl (step prog s k v) :=
  ((h.cpu k).dead (Or.inl hp)).elim

theorem l_342 (hp : (s.cpu k).pc = 342) : Lvl (step prog s k v) :=
  ((h.cpu k).dead2 hp).elim

theorem l_517 (hp : (s.cpu k).pc = 517) : Lvl (step prog s k v) :=
  ((h.cpu k).dead (Or.inr hp)).elim

theorem l_124 (hp : (s.cpu k).pc = 124) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ1 hp
  step_simp hp prog_eq
  lkeep hp

theorem l_343 (hp : (s.cpu k).pc = 343) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ12 hp
  step_simp hp prog_eq
  lkeep hp

theorem l_130 (hp : (s.cpu k).pc = 130) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_349 (hp : (s.cpu k).pc = 349) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_131 (hp : (s.cpu k).pc = 131) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have h0 := hk.okZ hp
  step_simp hp prog_eq
  lkeep hp

theorem l_350 (hp : (s.cpu k).pc = 350) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have h0 := hk.okZ2 hp
  step_simp hp prog_eq
  lkeep hp

set_option hygiene false in
/-- lend_inherit's writes of the record inside the walk's window
(135, 136, 141): of the lock the walk stands at, its window open. -/
macro "lwin " hp:ident " with " sm:term : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x hI hK (by omega)
  have hk := h.cpu k
  step_simp $hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => $sm hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun hnw _ => absurd (by simp [Win, lendingWin, upd_apply, hts]) hnw)
  lk $hp))

set_option hygiene false in
/-- lend_inherit's writes of the record inside the walk's window
(354, 355, 360): of the lock the walk stands at, its window open. -/
macro "lwin2 " hp:ident " with " sm:term : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x2 hI hK (by omega)
  have hk := h.cpu k
  step_simp $hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => $sm hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun hnw _ => absurd (by simp [Win, lendingWin, upd_apply, hts]) hnw)
  lk $hp))

theorem l_135 (hp : (s.cpu k).pc = 135) : Lvl (step prog s k v) := by
  lwin hp with same_tep
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_354 (hp : (s.cpu k).pc = 354) : Lvl (step prog s k v) := by
  lwin2 hp with same_tep
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_136 (hp : (s.cpu k).pc = 136) : Lvl (step prog s k v) := by
  lwin hp with same_inh

theorem l_355 (hp : (s.cpu k).pc = 355) : Lvl (step prog s k v) := by
  lwin2 hp with same_inh

theorem l_141 (hp : (s.cpu k).pc = 141) : Lvl (step prog s k v) := by
  lwin hp with same_tep
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_360 (hp : (s.cpu k).pc = 360) : Lvl (step prog s k v) := by
  lwin2 hp with same_tep
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_138 (hp : (s.cpu k).pc = 138) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _; simp [upd_apply, hts]

theorem l_357 (hp : (s.cpu k).pc = 357) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _; simp [upd_apply, hts]

theorem l_139 (hp : (s.cpu k).pc = 139) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have he := hk.eRd hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hpe : ¬ (s.cpu k).l "p" < (s.cpu k).l "e" := fun hlt => hc (decide_eq_true hlt)
    lkeep hp
    intro _
    show s.g "tepri" ((s.cpu k).l "x") ≤ (s.cpu k).l "p"
    omega

theorem l_358 (hp : (s.cpu k).pc = 358) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have he := hk.eRd2 hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hpe : ¬ (s.cpu k).l "p" < (s.cpu k).l "e" := fun hlt => hc (decide_eq_true hlt)
    lkeep hp
    intro _
    show s.g "tepri" ((s.cpu k).l "x") ≤ (s.cpu k).l "p"
    omega

theorem l_145 (hp : (s.cpu k).pc = 145) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hT := hk.okT (by omega)
  step_simp hp prog_eq
  lkeep hp

theorem l_364 (hp : (s.cpu k).pc = 364) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hT := hk.okT2 (by omega)
  step_simp hp prog_eq
  lkeep hp

/-- The lend accepted: the walk's window closes at a scanned level. -/
theorem l_146 (hp : (s.cpu k).pc = 146) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hsc := hk.scanned (Or.inr (by omega))
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hok : (s.cpu k).l "ok" ≠ 0 := by simpa using hc
    have hT := hk.okT (Or.inr (Or.inr ⟨hp, hok⟩))
    refine Lvl.out hI hK h k ((s.cpu k).l "x") ?_ (fun y _ => Same.of_eq rfl rfl rfl rfl rfl y)
      (holds_x hI hK (c := k) (by omega)) rfl rfl (fun b hb hw => by wino hp) (by qs)
      (fun _ _ => Or.inr fun w e => Nat.le_trans hT (hsc w e))
    lk hp

theorem l_365 (hp : (s.cpu k).pc = 365) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hsc := hk.scanned2 (Or.inr (by omega))
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hok : (s.cpu k).l "ok" ≠ 0 := by simpa using hc
    have hT := hk.okT2 (Or.inr (Or.inr ⟨hp, hok⟩))
    refine Lvl.out hI hK h k ((s.cpu k).l "x") ?_ (fun y _ => Same.of_eq rfl rfl rfl rfl rfl y)
      (holds_x2 hI hK (c := k) (by omega)) rfl rfl (fun b hb hw => by wino hp) (by qs)
      (fun _ _ => Or.inr fun w e => Nat.le_trans hT (hsc w e))
    lk hp

theorem l_147 (hp : (s.cpu k).pc = 147) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _; simp [upd_apply, hts]

theorem l_366 (hp : (s.cpu k).pc = 366) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _; simp [upd_apply, hts]

theorem l_148 (hp : (s.cpu k).pc = 148) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hi := hk.iW hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "i" = 0 := by simpa using hc
    lkeep hp
    intro _
    show s.g "inh" ((s.cpu k).l "x") = 0
    omega
  · lkeep hp

theorem l_367 (hp : (s.cpu k).pc = 367) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hi := hk.iW2 hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "i" = 0 := by simpa using hc
    lkeep hp
    intro _
    show s.g "inh" ((s.cpu k).l "x") = 0
    omega
  · lkeep hp

/-- Nothing to waive: the window closes with nothing lent. -/
theorem l_149 (hp : (s.cpu k).pc = 149) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have h0 := hk.inhNone (Or.inr (Or.inr (Or.inr hp)))
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "x") ?_ (fun y _ => Same.of_eq rfl rfl rfl rfl rfl y)
    (holds_x hI hK (c := k) (by omega)) rfl rfl (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd h0 hi)
  lk hp

theorem l_368 (hp : (s.cpu k).pc = 368) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have h0 := hk.inhNone2 (Or.inr (Or.inr (Or.inr hp)))
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "x") ?_ (fun y _ => Same.of_eq rfl rfl rfl rfl rfl y)
    (holds_x2 hI hK (c := k) (by omega)) rfl rfl (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd h0 hi)
  lk hp

/-- The waive: the window closes with nothing lent. -/
theorem l_152 (hp : (s.cpu k).pc = 152) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x hI hK (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simp [Store.set_def]) hi)
  lk hp

theorem l_371 (hp : (s.cpu k).pc = 371) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x2 hI hK (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simp [Store.set_def]) hi)
  lk hp

set_option hygiene false in
/-- A level written to the record outside a window (164, 170 in the
walk): a scanned level. -/
macro "ltep " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x hI hK (by omega)
  have hk := h.cpu k
  have hsc := hk.scanned (Or.inr (by omega))
  step_simp $hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_tep hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      simpa [Store.set_def] using hsc w e)
  lk $hp))

set_option hygiene false in
/-- A level written to the record outside a window (383, 389 in the
walk): a scanned level. -/
macro "ltep2 " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x2 hI hK (by omega)
  have hk := h.cpu k
  have hsc := hk.scanned2 (Or.inr (by omega))
  step_simp $hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_tep hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      simpa [Store.set_def] using hsc w e)
  lk $hp))

theorem l_164 (hp : (s.cpu k).pc = 164) : Lvl (step prog s k v) := by
  ltep hp
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_383 (hp : (s.cpu k).pc = 383) : Lvl (step prog s k v) := by
  ltep2 hp
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_170 (hp : (s.cpu k).pc = 170) : Lvl (step prog s k v) := by
  ltep hp

theorem l_389 (hp : (s.cpu k).pc = 389) : Lvl (step prog s k v) := by
  ltep2 hp

/-- The record given an inheritor outside a window: at the level
just written, a scanned one. -/
theorem l_165 (hp : (s.cpu k).pc = 165) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x hI hK (by omega)
  have hk := h.cpu k
  have hsc := hk.scanned (Or.inr (by omega))
  have hT := hk.tepP hp
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      have := Nat.le_trans hT (hsc w e)
      simpa [Store.set_def] using this)
  lk hp

theorem l_384 (hp : (s.cpu k).pc = 384) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x2 hI hK (by omega)
  have hk := h.cpu k
  have hsc := hk.scanned2 (Or.inr (by omega))
  have hT := hk.tepP2 hp
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      have := Nat.le_trans hT (hsc w e)
      simpa [Store.set_def] using this)
  lk hp

/-- The move's store of the level: of a thread enrolled on the hop's
lock, whose chain is held; the raised window opens. -/
theorem l_238 (hp : (s.cpu k).pc = 238) : Lvl (step prog s k v) := by
  have hpass := (hK.cpu k).passK (by omega)
  have hon : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" := hpass.1
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l2") + 1) :=
    Or.inr (Or.inl ⟨by unfold hopNewP; omega, hpass.2.1.symm⟩)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
  · lk hp
  · have hyl : y ≠ (s.cpu k).l "l2" := fun e => hny (e ▸ hh)
    refine ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Store.set_def],
      fun w => by simp [Store.set_def], fun w e => ?_⟩
    have ew : w ≠ (s.cpu k).l "o" := fun ew => hyl (by rw [← e, ew, hon])
    simp [Store.set_def, ew]
  · have hbl : b ≠ (s.cpu k).l "l2" := fun e => hnw (Or.inr
      (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by simp [upd_apply, e]⟩))
    refine ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp], fun w e => ?_⟩
    have e' : s.g "on" w = b := by simpa [Store.set_def] using e
    have ew : w ≠ (s.cpu k).l "o" := fun ew => hbl (by rw [← e', ew, hon])
    exact lev_w (by qs) e' (by simp [Store.set_def, ew])

theorem l_457 (hp : (s.cpu k).pc = 457) : Lvl (step prog s k v) := by
  have hpass := (hK.cpu k).passK (by omega)
  have hon : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" := hpass.1
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l2") + 1) :=
    Or.inr (Or.inl ⟨by unfold hopNewP; omega, hpass.2.1.symm⟩)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
  · lk hp
  · have hyl : y ≠ (s.cpu k).l "l2" := fun e => hny (e ▸ hh)
    refine ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Store.set_def],
      fun w => by simp [Store.set_def], fun w e => ?_⟩
    have ew : w ≠ (s.cpu k).l "o" := fun ew => hyl (by rw [← e, ew, hon])
    simp [Store.set_def, ew]
  · have hbl : b ≠ (s.cpu k).l "l2" := fun e => hnw (Or.inr
      (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by simp [upd_apply, e]⟩))
    refine ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp], fun w e => ?_⟩
    have e' : s.g "on" w = b := by simpa [Store.set_def] using e
    have ew : w ≠ (s.cpu k).l "o" := fun ew => hbl (by rw [← e', ew, hon])
    exact lev_w (by qs) e' (by simp [Store.set_def, ew])

theorem l_239 (hp : (s.cpu k).pc = 239) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hpass := (hK.cpu k).passK (by omega)
  have hoc := (hI.cpu k).ocK (by omega)
  have hch0 : (s.cpu k).l "ch" ≠ 0 := by omega
  have hab := (hI.cpu k).chAbove (by omega) hch0
  have hne : (s.cpu k).l "l2" ≠ (s.cpu k).l "l" := fun e => by rw [e] at hpass; omega
  step_simp hp prog_eq
  lkeep hp
  intro _
  simpa [upd_apply] using hne

theorem l_458 (hp : (s.cpu k).pc = 458) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hpass := (hK.cpu k).passK (by omega)
  have hoc := (hI.cpu k).ocK (by omega)
  have hch0 : (s.cpu k).l "ch" ≠ 0 := by omega
  have hab := (hI.cpu k).chAbove (by omega) hch0
  have hne : (s.cpu k).l "l2" ≠ (s.cpu k).l "l" := fun e => by rw [e] at hpass; omega
  step_simp hp prog_eq
  lkeep hp
  intro _
  simpa [upd_apply] using hne

/-- The walk comes to stand at the lock it raised a sleeper of: the
raised window becomes the lending one. -/
theorem l_240 (hp : (s.cpu k).pc = 240) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  obtain ⟨hx, -⟩ := hk.xL2 hp
  step_simp hp prog_eq
  refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
  · lk hp
  · simp only [Win, lendingWin, raisedWin, hp] at hw
    refine Or.inl (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, ?_,
      Or.inr (Or.inl (by dsimp only; omega))⟩))
    show (s.cpu k).l "x" = b
    omega

theorem l_459 (hp : (s.cpu k).pc = 459) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  obtain ⟨hx, -⟩ := hk.xL22 hp
  step_simp hp prog_eq
  refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
  · lk hp
  · simp only [Win, lendingWin, raisedWin, hp] at hw
    refine Or.inl (Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_,
      Or.inr (Or.inl (by dsimp only; omega))⟩))
    show (s.cpu k).l "x" = b
    omega

/-- The pop's scan ends with a head: the best sleeper. -/
theorem l_470 (hp : (s.cpu k).pc = 470) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hbest := fun ht => pop_best_view hn hr hI hK hR k (Or.inl ⟨hp, ht⟩)
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have ht : (s.cpu k).l "t" ≠ 0 := by simpa using hc
    lkeep hp
    intro _
    exact hbest ht

/-- The pop's clear of the popped thread's `on` word: a thread that
was enrolled on the popper's lock. -/
theorem l_484 (hp : (s.cpu k).pc = 484) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  obtain ⟨hon, -⟩ := hk.popB (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) := holds_rel hI (by omega)
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
  · lk hp
  · have hyl : y ≠ (s.cpu k).l "l" := fun e => hny (e ▸ hh)
    refine ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Store.set_def],
      fun w => ?_, fun w _ => by simp [Store.set_def]⟩
    by_cases ew : w = (s.cpu k).l "t"
    · constructor
      · intro e
        have : 0 = y := by simpa [Store.set_def, ew] using e
        exact absurd this.symm hy0
      · intro e
        rw [ew, hon] at e
        exact absurd e.symm hyl
    · simp [Store.set_def, ew]
  · refine ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp], fun w e => ?_⟩
    have ew : w ≠ (s.cpu k).l "t" := fun ew => by
      have : 0 = b := by simpa [Store.set_def, ew] using e
      exact hb this.symm
    exact lev_w (by qs) (by simpa [Store.set_def, ew] using e) (by simp [Store.set_def])

theorem l_507 (hp : (s.cpu k).pc = 507) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_508 (hp : (s.cpu k).pc = 508) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqR (by omega)
  have hnone := none_enrolled hn hr hI hK hR (k := k) ((hI.cpu k).relL (by omega)).2 (holds_rel hI (c := k) (by omega))
    (show scanP (s.cpu k).pc by unfold scanP; omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "tq" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hnone (by rw [← htq]; exact h0) _
  · lkeep hp

theorem l_511 (hp : (s.cpu k).pc = 511) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _ w _
  simp [upd_apply]

theorem l_512 (hp : (s.cpu k).pc = 512) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanRq (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hpq : (s.cpu k).l "p" ≤ (s.cpu k).l "q" := by
      have : ¬ (s.cpu k).l "q" < (s.cpu k).l "p" := fun hlt => hc (decide_eq_true hlt)
      omega
    lkeep hp
    intro _
    exact hs.mono hpq

theorem l_513 (hp : (s.cpu k).pc = 513) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqR (by omega)
  have hs := hk.scanRq (by omega)
  have hnext := scan_next hn hr hI hK hR (k := k) ((hI.cpu k).relL (by omega)).2 (holds_rel hI (c := k) (by omega))
    (show scanP (s.cpu k).pc by unfold scanP; omega) hs
  step_simp hp prog_eq
  lkeep hp
  intro _ hh
  have h0 : s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0 := by
    simpa [upd_apply] using hh
  simpa [upd_apply] using hnext (by rw [← htq]; exact h0)

theorem l_514 (hp : (s.cpu k).pc = 514) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have h0 : (s.cpu k).l "h" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hk.hZR hp h0

theorem l_515 (hp : (s.cpu k).pc = 515) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanRq (by omega)
  step_simp hp prog_eq
  lkeep hp

theorem l_518 (hp : (s.cpu k).pc = 518) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanR1 hp
  step_simp hp prog_eq
  lkeep hp

set_option hygiene false in
/-- A level written to the record by the release (528, 534): a
scanned level. -/
macro "ltepR " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_rel hI (by omega)
  have hk := h.cpu k
  have hsc := hk.scannedR (Or.inr (by omega))
  step_simp $hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_tep hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      simpa [Store.set_def] using hsc w e)
  lk $hp))

theorem l_528 (hp : (s.cpu k).pc = 528) : Lvl (step prog s k v) := by
  ltepR hp
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_534 (hp : (s.cpu k).pc = 534) : Lvl (step prog s k v) := by
  ltepR hp

/-- The release lends to the thread it popped: at the level just
written, the best remaining. -/
theorem l_529 (hp : (s.cpu k).pc = 529) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_rel hI (by omega)
  have hk := h.cpu k
  have hsc := hk.scannedR (Or.inr (by omega))
  have hT := hk.tepR hp
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      have := Nat.le_trans hT (hsc w e)
      simpa [Store.set_def] using this)
  lk hp

/-- Retire clears `inh[rl]` on a dead lock whose `inh` is already `0`. -/
theorem l_591 (hp : (s.cpu k).pc = 591) : Lvl (step prog s k v) := by
  have hdead : s.g "gets" ((s.cpu k).l "rl") % 2 = 1 := ((hI.cpu k).retB (by omega)).1
  have hinh0 : s.g "inh" ((s.cpu k).l "rl") = 0 :=
    retire_clean_inh_of hI hC hdead
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.keep hI hK h k (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (funext fun y => by
      simp only [Store.set_def]
      split
      · rename_i ey; rw [ey.2, hinh0]
      · rfl) (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def]) ?_
    (by winc hp) (by qs)
  lk hp

end Cases

/-! ## Every step, every reachable state -/

theorem lvl_step (hn : n ≤ MAX_CPUS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2) (hI : Inv s)
    (hK : Claim s) (hF : FInv s) (hC : CInv s) (hPop : Popped s) (hA : AsleepAbove s) (h : Lvl s)
    (k : Fin n) (v : Nat) : Lvl (step prog s k v) := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h
  have hN : (s.cpu k).pc < 598 := by omega
  cases hx : lPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblL hN hx
    rw [← progL.2] at hi
    exact neutral_l hI hK h hi ho
  | true =>
    simp only [lPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp
    · exact l_56 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_65 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_84 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_95 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_99 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_100 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_101 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_103 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_104 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_106 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_107 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_108 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_111 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_113 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_114 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_117 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_118 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_119 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_120 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_121 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_123 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_124 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_130 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_131 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_135 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_136 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_138 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_139 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_141 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_145 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_146 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_147 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_148 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_149 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_152 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_164 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_165 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_170 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_238 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_239 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_240 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_303 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_318 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_319 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_320 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_322 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_323 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_325 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_326 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_327 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_330 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_332 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_333 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_336 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_337 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_338 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_339 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_340 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_342 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_343 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_349 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_350 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_354 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_355 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_357 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_358 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_360 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_364 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_365 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_366 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_367 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_368 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_371 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_383 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_384 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_389 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_457 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_458 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_459 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_470 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_484 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_488 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_507 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_508 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_511 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_512 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_513 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_514 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_515 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_517 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_518 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_528 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_529 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_534 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_591 hn hr hR hI hK hF hC hPop hA h k v hp

theorem lvl_init : Lvl (init n) where
  cpu := fun c => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro hq <;> simp [init] at hq
  lev := fun b _ _ hinh => absurd rfl hinh

/-- **The levels' invariant, of every reachable state.** -/
theorem lvl_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    Lvl s := by
  induction h with
  | refl => exact lvl_init
  | next i v hr ih =>
    obtain ⟨s2, hR, -, hr2⟩ := view_inv hn hr
    exact lvl_step hn hr2 hR (inv_reach hr) (claim_reach hn hr) (finv_reach hn hr)
      (cinv_reach hn hr) (popped hn hr) (asleep_above hn hr) ih i v

/-! ## The theorems -/

/-- **A record lends at least every sleeper's level.** -/
theorem level_covers (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0)
    (hw : ∀ c : Fin n, ¬ lendingWin (s.cpu c) b ∧ ¬ raisedWin (s.cpu c) b)
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hq : 96 ≤ (s.cpu k).pc) : s.g "tepri" b ≤ s.g "tpri" (k.val + 1) := by
  have hpc := (asleep_above hn h k (by rw [hon]; exact hb)).1
  exact (lvl_reach hn h).lev b hb (fun c hc => hc.elim (hw c).1 (hw c).2) hl k hon ⟨hq, hpc.2⟩

/-- Both windows are inside `b`'s chain section (`cls[b] + 1`). -/
theorem win_holds (hI : Inv s) (hK : Claim s) (hL : Lvl s) (c : Fin n) (b : Nat)
    (hw : Win (s.cpu c) b) : Holds (s.cpu c) (s.g "cls" b + 1) := by
  rcases hw with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [← h3]; exact outHolds hI (by unfold outerP; omega)
  · rw [← h3]
    by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
    · rw [e]; exact outHolds hI (by unfold outerP; omega)
    · exact holds_x hI hK (by omega)
  · rw [← h3]
    by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
    · rw [e]; exact relHolds hI (by unfold relP; omega)
    · exact holds_x2 hI hK (by omega)
  · rw [← h3]
    by_cases e : (s.cpu c).pc = 239
    · have hpass := (hK.cpu c).passK (by omega)
      exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, hpass.2.1.symm⟩)
    · have e4 : (s.cpu c).pc = 240 := by omega
      obtain ⟨hx, -⟩ := (hL.cpu c).xL2 e4
      have hch : (s.cpu c).l "ch" ≠ 0 := (hI.cpu c).chPos (by omega)
      rw [← hx]
      exact hopHolds hK (by unfold hopOldP; omega) hch
  · rw [← h3]
    by_cases e : (s.cpu c).pc = 458
    · have hpass := (hK.cpu c).passK (by omega)
      exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, hpass.2.1.symm⟩)
    · have e4 : (s.cpu c).pc = 459 := by omega
      obtain ⟨hx, -⟩ := (hL.cpu c).xL22 e4
      have hch : (s.cpu c).l "ch" ≠ 0 := (hI.cpu c).chPos (by omega)
      rw [← hx]
      exact hopHolds hK (by unfold hopOldP; omega) hch

/-- **With no chain lock held on `b`'s chain**, a record of `b` that lends,
lends at least every sleeper's level. -/
theorem level_quiet (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) (s.g "cls" b + 1))
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 96 ≤ (s.cpu k).pc) : s.g "tepri" b ≤ s.g "tpri" (k.val + 1) := by
  have hI := inv_reach h
  have hK := claim_reach hn h
  have hL := lvl_reach hn h
  exact level_covers hn h b hb (fun c =>
    ⟨fun hw => hq c (win_holds hI hK hL c b (Or.inl hw)),
     fun hw => hq c (win_holds hI hK hL c b (Or.inr hw))⟩) hl k hon hlo

/-- **A release pops the best sleeper.** -/
theorem pop_takes_best (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (c : Fin n)
    (hp : ((s.cpu c).pc = 470 ∧ (s.cpu c).l "t" ≠ 0) ∨
      (474 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 484)) :
    s.g "on" ((s.cpu c).l "t") = (s.cpu c).l "l" ∧
    ∀ w, s.g "on" w = (s.cpu c).l "l" → s.g "tpri" ((s.cpu c).l "t") ≤ s.g "tpri" w := by
  rcases hp with hp | hp
  · obtain ⟨s2, hR, -, hr2⟩ := view_inv hn h
    exact pop_best_view hn hr2 (inv_reach h) (claim_reach hn h) hR c (Or.inl hp)
  · exact ((lvl_reach hn h).cpu c).popB hp

/-- **The level a walk is about to lend is scanned**. -/
theorem walk_scanned (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (c : Fin n) (hp : 126 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 170) :
    ∀ w, s.g "on" w = (s.cpu c).l "x" → (s.cpu c).l "p" ≤ s.g "tpri" w :=
  ((lvl_reach hn h).cpu c).scanned (Or.inr (Or.inr hp))

/-- The same of the losing release's walk. -/
theorem walk_scanned2 (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (c : Fin n) (hp : 345 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 389) :
    ∀ w, s.g "on" w = (s.cpu c).l "x" → (s.cpu c).l "p" ≤ s.g "tpri" w :=
  ((lvl_reach hn h).cpu c).scanned2 (Or.inr (Or.inr hp))

/-- The same of the release, of the threads that remain after its pop (520 to 534). -/
theorem release_scanned (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (c : Fin n) (hp : 520 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 534) :
    ∀ w, s.g "on" w = (s.cpu c).l "l" → (s.cpu c).l "p" ≤ s.g "tpri" w :=
  ((lvl_reach hn h).cpu c).scannedR (Or.inr (Or.inr hp))

/-- info: 'Concurrency.GateLock2.lvl_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lvl_reach

/-- info: 'Concurrency.GateLock2.level_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_covers

/-- info: 'Concurrency.GateLock2.level_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_quiet

/-- info: 'Concurrency.GateLock2.pop_takes_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_takes_best

end Concurrency.GateLock2
