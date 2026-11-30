-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_none
import concurrency.lendlock2_order
import concurrency.turnstile2_export

/-!
# concurrency/lendlock2_level.lean

The level a lock's record lends, against the levels of its sleepers,
of concurrency/lendlock2.lean's listing (PLAN.md, "G8e"):
lend_walk2_level.lean's `Lvl`, `level_covers`, `level_quiet` and
`pop_takes_best` at this listing's pcs. A layer on the first
invariant (concurrency/lendlock2_step.lean), the view (concurrency/
lendlock2_view_step.lean), the flag's (concurrency/lendlock2_flag.lean)
and the sleeper's side (concurrency/lendlock2_sleep.lean). Of every
state the listing reaches on at most MAX_CPUS CPUs (`n ≤ MAX_CPUS`),
under SC.

A level is better when its number is lower. `Scanned g b p`: every
thread whose `on` word names lock `b` says level `p` or worse.

* `level_covers` (`Lev`): a record that lends, lends at least every
  sleeper's level, `tepri[b] ≤ tpri[w]` for `w` enrolled on `b` and
  past its store of `tpri` (87 to 241), except while a CPU is in one
  of two windows for `b`, both inside `b`'s chain section
  (`win_holds`): `lendingWin`, a blocker from its store of `tpri` to
  the walk's start (87 to 90, `l = b`) or a walker that stands at
  `b` and has not finished lending there (92 to 143, `x = b`, the
  chain held); `raisedWin`, a walker that has raised a sleeper of
  `b` and not yet come to stand at `b` (230 to 231, `l2 = b`).
* `level_quiet`: with no chain held on `b`, the same of every
  sleeper.
* `pop_takes_best`: the thread a release pops, from the end of the
  pop's scan to its clear of the thread's `on` word (291 with a head
  read, 295 to 305), is enrolled on the lock and says a level at
  least as good as every thread enrolled on it.

What is not the family's. lend_walk2.lean's `turnstile_best` and its
pop are scans of the threads, and their loop invariants are
`Scanned` below the thread reached. Here they are turnstile2.lean's
scans of the level heads. The pop's scan is a step of that program,
and `pop_takes_best` is read across the view (`pop_best_view`:
turnstile2_export.lean's `wake_scan_best` and `best_is_min`). The
walk's and the release's `turnstile_best` (104 to 116, 328 to 340) is
no step of that program, so its loop invariant is here: `Scanned` at
the level reached (`scanQ`, `scanRq`), which is turnstile2_inv.lean's
`emptyBelow` of the heads said of the words the clause reads. A head
read as none moves it one level on (`hZ`, `hZR`) because a thread
that names the lock is on the list of the level it says
(`named_head`: turnstile2_inv.lean's `onMem` of the state seen, with
no excuse standing: the reader holds the lock's chain and neither of
its agents is at a pc where `on` or `tpri` lags the lists,
`holder_no_lag`). And a lock that names no turnstile has no thread
enrolled (the same lemma), which is the scan's early return.

The frame is the family's (`LevCpu.frame`, by `Chains.one`): under a
lock's chain the record, the turnstile named, the threads enrolled
and their levels are as the holder left them (`Same`). Who writes
them: `on` by its own thread under its lock's chain (47) and by a
pop under the popped thread's lock's chain (305, `popB`); `tpri` by
its own thread enrolled (86) and by a move under the chain of the
lock the thread sleeps on (229, `move_on`: turnstile2_inv.lean's
`onT`); the record and `lts` under their lock's chain.

A window closes with the record lending to nobody (`inhNone`: the
walk found the lock free and no inheritor, or the waive found none,
or made it so) or at a scanned level (137 with the lend accepted,
`okT`). Outside a window a record is given an inheritor or raised
only at a scanned level (155, 156, 161 in the walk, `tepP`; 349,
350, 355 in the release, `tepR`).

Under x86-TSO the same of the drained view (`lvl_tso`,
`level_covers_tso`, `level_quiet_tso`, `pop_takes_best_tso`), by
concurrency/lendlock2_tso.lean's `sc_to_tso`.

The method is lendlock2_flag.lean's: the carry a Bool of an
instruction (`lvOK`, `tblL`), the rest a case each.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Concurrency.LendLock2
open Model

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## The clause and its windows -/

/-- Every thread enrolled on lock `b` says level `p` or worse. -/
def Scanned (g : Store) (b p : Nat) : Prop := ∀ w, g "on" w = b → p ≤ g "tpri" w

/-- A blocker that has said its level and not started its walk, or a
walker that stands at `b`, its chain held, and has not finished
lending there. The last conjunct is that the chain is held: a walk
standing at a lock that is not its own has let it go at 99. -/
def lendingWin (c : Cpu) (b : Nat) : Prop :=
  (87 ≤ c.pc ∧ c.pc ≤ 91 ∧ c.l "l" = b) ∨
  (92 ≤ c.pc ∧ c.pc ≤ 143 ∧ c.l "x" = b ∧ (c.l "x" = c.l "l" ∨ c.pc ≤ 99 ∨ 104 ≤ c.pc))

/-- A walker that has raised a sleeper of `b` and does not yet stand
at `b`. -/
def raisedWin (c : Cpu) (b : Nat) : Prop := 230 ≤ c.pc ∧ c.pc ≤ 231 ∧ c.l "l2" = b

def Win (c : Cpu) (b : Nat) : Prop := lendingWin c b ∨ raisedWin c b

/-- Enrolled and past the store of its level. -/
abbrev queuedP (p : Nat) : Prop := 87 ≤ p ∧ p ≤ 241

/-- The level clause: a record that lends, with no window open on
its lock, lends at least every sleeper's level. -/
def Lev (s : Sys n) : Prop :=
  ∀ b, b ≠ 0 → (∀ c, ¬ Win (s.cpu c) b) → s.g "inh" b ≠ 0 →
    ∀ k : Fin n, s.g "on" (k.val + 1) = b → queuedP (s.cpu k).pc →
      s.g "tepri" b ≤ s.g "tpri" (k.val + 1)

/-- What a CPU knows of the lock it scans or has scanned, by pc. -/
structure LevCpu (g : Store) (c : Cpu) : Prop where
  /-- Two else-jumps after a `ret` are never reached. -/
  dead : (c.pc = 114 ∨ c.pc = 338) → False
  /-- The walk's `turnstile_best`: the turnstile read, the levels
  below `q` empty, and its result to the lend. -/
  tqW : (105 ≤ c.pc ∧ c.pc ≤ 116) → c.l "tq" = g "lts" (c.l "x")
  scanQ : ((109 ≤ c.pc ∧ c.pc ≤ 112) ∨ c.pc = 116) → Scanned g (c.l "x") (c.l "q")
  scanQ1 : c.pc = 115 → Scanned g (c.l "x") (c.l "q" + 1)
  hZ : c.pc = 111 → c.l "h" = 0 → Scanned g (c.l "x") (c.l "q" + 1)
  scanned : (c.pc = 106 ∨ c.pc = 113 ∨ (117 ≤ c.pc ∧ c.pc ≤ 161)) →
    Scanned g (c.l "x") (c.l "p")
  /-- A free lock whose inheritor was read as nobody, and a record
  the waive has no need to clear, lend to nobody. -/
  inhNone : (((c.pc = 96 ∨ c.pc = 97) ∧ c.l "o" = 0) ∨ (98 ≤ c.pc ∧ c.pc ≤ 99) ∨
    (100 ≤ c.pc ∧ c.pc ≤ 102 ∧ c.l "x" = c.l "l") ∨ c.pc = 140) → g "inh" (c.l "x") = 0
  /-- lend_inherit in the walk: the level read, and the level left. -/
  eRd : c.pc = 130 → c.l "e" = g "tepri" (c.l "x")
  okZ : c.pc = 122 → c.l "ok" = 0
  okT : ((127 ≤ c.pc ∧ c.pc ≤ 128) ∨ (133 ≤ c.pc ∧ c.pc ≤ 136) ∨
    (c.pc = 137 ∧ c.l "ok" ≠ 0)) → g "tepri" (c.l "x") ≤ c.l "p"
  iW : c.pc = 139 → c.l "i" = g "inh" (c.l "x")
  tepP : c.pc = 156 → g "tepri" (c.l "x") ≤ c.l "p"
  /-- The walk has moved to the lock it raised a sleeper of, which
  is not its own. -/
  xL2 : c.pc = 231 → c.l "x" = c.l "l2" ∧ c.l "x" ≠ c.l "l"
  /-- The release's `turnstile_best`. -/
  tqR : (329 ≤ c.pc ∧ c.pc ≤ 340) → c.l "tq" = g "lts" (c.l "l")
  scanRq : ((333 ≤ c.pc ∧ c.pc ≤ 336) ∨ c.pc = 340) → Scanned g (c.l "l") (c.l "q")
  scanR1 : c.pc = 339 → Scanned g (c.l "l") (c.l "q" + 1)
  hZR : c.pc = 335 → c.l "h" = 0 → Scanned g (c.l "l") (c.l "q" + 1)
  scannedR : (c.pc = 330 ∨ c.pc = 337 ∨ (341 ≤ c.pc ∧ c.pc ≤ 355)) →
    Scanned g (c.l "l") (c.l "p")
  tepR : c.pc = 350 → g "tepri" (c.l "l") ≤ c.l "p"
  /-- The pop: the thread found is enrolled on the lock, at a level
  at least as good as every thread's enrolled on it. -/
  popB : (295 ≤ c.pc ∧ c.pc ≤ 305) →
    g "on" (c.l "t") = c.l "l" ∧ Scanned g (c.l "l") (g "tpri" (c.l "t"))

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
    (h : (92 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 99) ∨ (104 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 170)) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
  by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
  · rw [e]; exact outHolds hI (by unfold outerP; omega)
  · have hch : (s.cpu c).l "ch" ≠ 0 := fun hz => e ((hK.cpu c).xOwn (by omega) hz)
    exact hopHolds hK (by unfold hopOldP; omega) hch

theorem holds_rel (hI : Inv s) {c : Fin n} (h : 274 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 369) :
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

def rDead (p : Nat) : Bool := p == 114 || p == 338
def rScanQ (p : Nat) : Bool := rg 109 112 p || p == 116
def rScanned (p : Nat) : Bool := p == 106 || p == 113 || rg 117 161 p
def rOkT (p : Nat) : Bool := rg 127 128 p || rg 133 136 p
def rScanRq (p : Nat) : Bool := rg 333 336 p || p == 340
def rScannedR (p : Nat) : Bool := p == 330 || p == 337 || rg 341 355 p

/-- The pcs of `inhNone`. -/
def inhB (p : Nat) : Bool := rg 96 102 p || p == 140

/-- A step into `inhNone`'s pcs is from the same part of them, and
assigns none of its locals; 140 is entered by a case. -/
def inhStay (p q : Nat) (d : Option String) : Bool :=
  !inhB q || (inhB p && d != some "o" && d != some "x" && d != some "l" &&
    (!rg 96 97 q || rg 96 97 p) && (!rg 98 99 q || rg 98 99 p) && (!rg 100 102 q || rg 100 102 p) &&
    q != 140)

/-- A step leaves no window and assigns none of its locals. -/
def lWinStay (p q : Nat) (d : Option String) : Bool :=
  (!rg 87 91 p || (rg 87 91 q && d != some "l")) &&
  (!rg 92 143 p || (rg 92 143 q && d != some "x" && d != some "l" &&
    (rg 100 103 p || !rg 100 103 q))) &&
  (!rg 230 231 p || (rg 230 231 q && d != some "l2"))

/-- The stepping CPU's clauses, but `inhNone`, carried. -/
def lcOK (p q : Nat) (d : Option String) : Bool :=
  stayOK rDead [] p q d &&
  stayOK (rg 105 116) ["tq", "x"] p q d && stayOK rScanQ ["x", "q"] p q d &&
  stayOK (fun p => p == 115) ["x", "q"] p q d && stayOK (fun p => p == 111) ["h", "x", "q"] p q d &&
  stayOK rScanned ["x", "p"] p q d && stayOK (fun p => p == 130) ["e", "x"] p q d &&
  stayOK (fun p => p == 122) ["ok"] p q d && stayOK rOkT ["x", "p"] p q d && q != 137 &&
  stayOK (fun p => p == 139) ["i", "x"] p q d && stayOK (fun p => p == 156) ["x", "p"] p q d &&
  stayOK (fun p => p == 231) ["x", "l2", "l"] p q d &&
  stayOK (rg 329 340) ["tq", "l"] p q d && stayOK rScanRq ["l", "q"] p q d &&
  stayOK (fun p => p == 339) ["l", "q"] p q d && stayOK (fun p => p == 335) ["h", "l", "q"] p q d &&
  stayOK rScannedR ["l", "p"] p q d && stayOK (fun p => p == 350) ["l", "p"] p q d &&
  stayOK (rg 295 305) ["t", "l"] p q d

/-- The instruction writes none of the five words, brings its CPU
into no clause's range and out of no window, and assigns no local a
clause or a window reads. -/
def lvOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && ins.keepsW "tpri" && ins.keepsW "inh" && ins.keepsW "tepri" &&
  ins.keepsW "lts" &&
  (ins.nextPcs p).all fun q =>
    lcOK p q ins.def? && inhStay p q ins.def? && lWinStay p q ins.def? &&
    stayOK (rg 87 241) [] p q ins.def?

def lPcs : List Nat :=
  [47, 56, 75, 86, 90, 91, 92, 94, 95, 97, 98, 99, 102, 104, 105, 108, 109, 110, 111, 112, 114, 115,
   121, 122, 126, 127, 129, 130, 132, 136, 137, 138, 139, 140, 143, 155, 156, 161, 229, 230, 231,
   282, 291, 305, 309, 328, 329, 332, 333, 334, 335, 336, 338, 339, 349, 350, 355, 405]

set_option maxRecDepth 100000 in
theorem tblL : allPcs progL.1 412 (fun p => lPcs.contains p) lvOK = true := by
  decide +kernel

/-! ## The carry -/

theorem inh_sound {c c' : Cpu} {d : Option String} (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : inhStay c.pc c'.pc d = true)
    (hq : ((c'.pc = 96 ∨ c'.pc = 97) ∧ c'.l "o" = 0) ∨ (98 ≤ c'.pc ∧ c'.pc ≤ 99) ∨
      (100 ≤ c'.pc ∧ c'.pc ≤ 102 ∧ c'.l "x" = c'.l "l") ∨ c'.pc = 140) :
    (((c.pc = 96 ∨ c.pc = 97) ∧ c.l "o" = 0) ∨ (98 ≤ c.pc ∧ c.pc ≤ 99) ∨
      (100 ≤ c.pc ∧ c.pc ≤ 102 ∧ c.l "x" = c.l "l") ∨ c.pc = 140) ∧ c'.l "x" = c.l "x" := by
  simp only [inhStay, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true',
    rg_iff, rg_false, inhB, beq_iff_eq, beq_eq_false_iff_ne, Bool.or_eq_false_iff] at hk
  rcases hk with ⟨a, b⟩ | ⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩
  · exfalso; omega
  · rw [hl _ a1, hl _ a2, hl _ a3] at hq
    exact ⟨by omega, hl _ a2⟩

/-- A CPU in a window is in it after a step that passes. -/
theorem lwin_sound {c c' : Cpu} {d : Option String} (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : lWinStay c.pc c'.pc d = true) {b : Nat} (hw : Win c b) : Win c' b := by
  simp only [lWinStay, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', rg_iff, rg_false,
    bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨k1, k2⟩, k3⟩ := hk
  unfold Win lendingWin raisedWin at hw ⊢
  rcases hw with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3⟩
  · rcases k1 with a | ⟨a, b'⟩
    · omega
    · exact Or.inl (Or.inl ⟨a.1, a.2, by rw [hl _ b']; exact h3⟩)
  · rcases k2 with a | ⟨⟨⟨a, b1⟩, b2⟩, b3⟩
    · omega
    · refine Or.inl (Or.inr ⟨a.1, a.2, by rw [hl _ b1]; exact h3, ?_⟩)
      rw [hl _ b1, hl _ b2]; omega
  · rcases k3 with a | ⟨a, b'⟩
    · omega
    · exact Or.inr ⟨a.1, a.2, by rw [hl _ b']; exact h3⟩

/-- A CPU's clauses across its own step that passes the check. -/
theorem LevCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : LevCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : lcOK c.pc c'.pc d = true) (hi : inhStay c.pc c'.pc d = true) : LevCpu g c' := by
  simp only [lcOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k137⟩, k9⟩,
    k14⟩, k15⟩, k16⟩, k17⟩, k18⟩, k19⟩, k20⟩, k21⟩, k22⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hh => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hh => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, -⟩ := stay_sound (R := rDead) k0
      (by simp only [rDead, Bool.or_eq_true, beq_iff_eq]; exact hq)
    exact h.dead (by simpa only [rDead, Bool.or_eq_true, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 105 116) k1 (rg_iff.2 hq)
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.tqW (rg_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScanQ) k2
      (by simp only [rScanQ, Bool.or_eq_true, rg_iff, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanQ (by simpa only [rScanQ, Bool.or_eq_true, rg_iff, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 115) k3 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanQ1 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 111) k4 (beq_iff_eq.2 hq)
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
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 130) k6 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "e" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.eRd (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 122) k7 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "ok" (by simp))]
    exact h.okZ (beq_iff_eq.1 a1)
  · have hq' : (127 ≤ c'.pc ∧ c'.pc ≤ 128) ∨ (133 ≤ c'.pc ∧ c'.pc ≤ 136) := by omega
    obtain ⟨a1, a2⟩ := stay_sound (R := rOkT) k8
      (by simp only [rOkT, Bool.or_eq_true, rg_iff]; exact hq')
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    have a1' : (127 ≤ c.pc ∧ c.pc ≤ 128) ∨ (133 ≤ c.pc ∧ c.pc ≤ 136) := by
      simpa only [rOkT, Bool.or_eq_true, rg_iff] using a1
    exact h.okT (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 139) k9 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "i" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.iW (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 156) k14 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.tepP (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 231) k15 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "l2" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.xL2 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 329 340) k16 (rg_iff.2 hq)
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.tqR (rg_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScanRq) k17
      (by simp only [rScanRq, Bool.or_eq_true, rg_iff, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanRq (by simpa only [rScanRq, Bool.or_eq_true, rg_iff, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 339) k18 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanR1 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 335) k19 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "h" (by simp))] at hh
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.hZR (beq_iff_eq.1 a1) hh
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScannedR) k20
      (by simp only [rScannedR, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "p" (by simp))]
    simp only [rScannedR, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    exact h.scannedR (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 350) k21 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.tepR (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 295 305) k22 (rg_iff.2 hq)
    rw [hl _ (a2 "t" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.popB (rg_iff.1 a1)

theorem neutral_l {k : Fin n} {v : Nat} {ins : Instr} (hI : Inv s) (hK : Claim s) (h : Lvl s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : lvOK (s.cpu k).pc ins = true) :
    Lvl (step prog s k v) := by
  simp only [lvOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have e1 := exec_keepsW k1 s.g (s.cpu k) v
  have e2 := exec_keepsW k2 s.g (s.cpu k) v
  have e3 := exec_keepsW k3 s.g (s.cpu k) v
  have e4 := exec_keepsW k4 s.g (s.cpu k) v
  have e5 := exec_keepsW k5 s.g (s.cpu k) v
  refine Lvl.keep hI hK h k e1 e2 e3 e4 e5 ?_ (fun b hw => lwin_sound hl q3 hw) (fun hq' => ?_)
  · exact ((h.cpu k).frame hI hK (fun y _ _ => Same.of_eq e1 e2 e3 e4 e5 y)).keep hl q1 q2
  · obtain ⟨a, -⟩ := stay_sound (R := rg 87 241) q4 (rg_iff.2 hq')
    exact rg_iff.1 a

/-! ## What is read across the view -/

/-- The pcs of the three scans and of the pop up to its unlink:
neither agent of a CPU there is at a pc of `turnstile2`'s program
where `on` or `tpri` lags the lists. -/
abbrev scanP (p : Nat) : Prop :=
  (104 ≤ p ∧ p ≤ 116) ∨ (285 ≤ p ∧ p ≤ 298) ∨ (327 ≤ p ∧ p ≤ 340)

theorem phiA_nolag : ∀ p, p < 412 → scanP p →
    ¬ ((18 ≤ phiA p ∧ phiA p ≤ 34) ∨ phiA p = 64 ∨ (66 ≤ phiA p ∧ phiA p ≤ 70) ∨
      (107 ≤ phiA p ∧ phiA p ≤ 121)) := by
  decide +kernel

theorem phiM_nolag : ∀ p, p < 412 → scanP p →
    ¬ ((18 ≤ phiM p ∧ phiM p ≤ 34) ∨ phiM p = 64 ∨ (66 ≤ phiM p ∧ phiM p ≤ 70) ∨
      (107 ≤ phiM p ∧ phiM p ≤ 121)) := by
  decide +kernel

theorem phiA_pop : ∀ p, p < 412 → 289 ≤ p → p ≤ 326 → phiA p = p - 235 := by
  decide +kernel

/-- With the holder of a lock's chain in a scan, no agent on the
lock is at a pc where `on` or `tpri` lags the lists. -/
theorem holder_no_lag (hI : Inv s) (hK : Claim s) (hR : Rel s s2)
    {k : Fin n} {b : Nat} (hk : Holds (s.cpu k) (s.g "cls" b + 1)) (hp : scanP (s.cpu k).pc) :
    ∀ i, (s2.cpu i).l "l" = b → ¬ Concurrency.Turnstile2.lagging (s2.cpu i) := by
  intro i e hlag
  have hcr := Concurrency.Turnstile2.inCrit_of_lagging hlag
  have hp' : (104 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 116) ∨ (285 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) ∨
      (327 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 340) := hp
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
the unlink (291, 295 to 298). -/
theorem pop_best_view (hn : n ≤ MAX_CPUS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hI : Inv s) (hK : Claim s)
    (hR : Rel s s2) (k : Fin n)
    (hp : ((s.cpu k).pc = 291 ∧ (s.cpu k).l "t" ≠ 0) ∨ (295 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298)) :
    s.g "on" ((s.cpu k).l "t") = (s.cpu k).l "l" ∧
      Scanned s.g ((s.cpu k).l "l") (s.g "tpri" ((s.cpu k).l "t")) := by
  have hT := Concurrency.Turnstile2.inv_reach (agents_le hn) hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hN : (s.cpu k).pc < 412 := by omega
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := l_of hR k (by simp [lA, rg]; omega)
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by simp [tracked, trA, rg]; omega)
  have hpc : (s2.cpu (aI k)).pc = (s.cpu k).pc - 235 := by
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
    (show (104 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 116) ∨ (285 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) ∨
      (327 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 340) by omega)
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  have hq' : 87 ≤ _ ∧ _ ≤ 241 := hq
  dsimp only at hq'
  show 87 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 241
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
theorem l_47 (hp : (s.cpu k).pc = 47) : Lvl (step prog s k v) := by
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
theorem l_56 (hp : (s.cpu k).pc = 56) : Lvl (step prog s k v) := by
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

theorem l_282 (hp : (s.cpu k).pc = 282) : Lvl (step prog s k v) := by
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
theorem l_75 (hp : (s.cpu k).pc = 75) : Lvl (step prog s k v) := by
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) := outHolds hI (by unfold outerP; omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y _ hny => same_lts (fun e => hny (e ▸ hh)))
    (fun b _ hnw _ => Or.inl ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp],
      fun w e => lev_w (by qs) (by simpa [Store.set_def] using e) (by simp [Store.set_def])⟩)
  lk hp

theorem l_309 (hp : (s.cpu k).pc = 309) : Lvl (step prog s k v) := by
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "l") + 1) := holds_rel hI (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI hK h k ?_ (fun y _ hny => same_lts (fun e => hny (e ▸ hh)))
    (fun b _ hnw _ => Or.inl ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp],
      fun w e => lev_w (by qs) (by simpa [Store.set_def] using e) (by simp [Store.set_def])⟩)
  lk hp

/-- The blocker says its level: its window opens on its own lock. -/
theorem l_86 (hp : (s.cpu k).pc = 86) : Lvl (step prog s k v) := by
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

theorem l_90 (hp : (s.cpu k).pc = 90) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_91 (hp : (s.cpu k).pc = 91) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hxl := (hK.cpu k).xInit hp
  step_simp hp prog_eq
  refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
  · lk hp
  · simp only [Win, lendingWin, raisedWin, hp] at hw
    refine Or.inl (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_, Or.inl (by simpa [upd_apply] using hxl)⟩)
    simp only [upd_apply, show ("x" = "ch") = False by decide, ↓reduceIte, hxl]; omega

/-- The loop's head: its test is `tt`. -/
theorem l_92 (hp : (s.cpu k).pc = 92) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  simp only [↓reduceIte]
  lkeep hp

theorem l_94 (hp : (s.cpu k).pc = 94) : Lvl (step prog s k v) := by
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
theorem l_95 (hp : (s.cpu k).pc = 95) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro hq
  simp [upd_apply] at hq
  simpa [upd_apply] using hq

theorem l_97 (hp : (s.cpu k).pc = 97) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · have ho : (s.cpu k).l "o" = 0 := by simpa using hc
    lkeep hp
  · lkeep hp

theorem l_98 (hp : (s.cpu k).pc = 98) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hch0 : (s.cpu k).l "ch" = 0 := by simpa using hc
    have hx : (s.cpu k).l "x" = (s.cpu k).l "l" := (hK.cpu k).xOwn (by omega) hch0
    refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
    · lk hp
    · simp only [Win, lendingWin, raisedWin, hp] at hw
      refine Or.inl (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_, Or.inl hx⟩)
      show (s.cpu k).l "x" = b
      omega

/-- The hop's chain dropped at a free lock that lends to nobody. -/
theorem l_99 (hp : (s.cpu k).pc = 99) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hch : (s.cpu k).l "ch" ≠ 0 := (hI.cpu k).chNz (Or.inl hp)
  have hst := (hK.cpu k).standK (by unfold hopOldP; omega) hch
  have hoc := (hI.cpu k).ocK (Or.inl (by omega))
  have hab := (hI.cpu k).chAbove (by omega) hch
  have hne : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := fun e => by rw [e] at hst; omega
  have h0 := hk.inhNone (Or.inr (Or.inl (by omega)))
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

/-- The walk ends at a free lock that lends to nobody: its window
closes with nothing lent. -/
theorem l_102 (hp : (s.cpu k).pc = 102) : Lvl (step prog s k v) := by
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

theorem l_104 (hp : (s.cpu k).pc = 104) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

/-- No turnstile: no thread is enrolled on the lock. -/
theorem l_105 (hp : (s.cpu k).pc = 105) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqW (by omega)
  have hnone := none_enrolled hn hr hI hK hR (k := k) (by have := (hI.cpu k).xB (by omega); omega) (holds_x hI hK (c := k) (by omega))
    (show (104 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 116) ∨ (285 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) ∨
      (327 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 340) by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "tq" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hnone (by rw [← htq]; exact h0) _
  · lkeep hp

theorem l_108 (hp : (s.cpu k).pc = 108) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _ w _
  simp [upd_apply]

theorem l_109 (hp : (s.cpu k).pc = 109) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ (Or.inl (by omega))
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
theorem l_110 (hp : (s.cpu k).pc = 110) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqW (by omega)
  have hs := hk.scanQ (Or.inl (by omega))
  have hnext := scan_next hn hr hI hK hR (k := k) (by have := (hI.cpu k).xB (by omega); omega) (holds_x hI hK (c := k) (by omega))
    (show (104 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 116) ∨ (285 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) ∨
      (327 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 340) by omega) hs
  step_simp hp prog_eq
  lkeep hp
  intro _ hh
  have h0 : s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0 := by
    simpa [upd_apply] using hh
  simpa [upd_apply] using hnext (by rw [← htq]; exact h0)

theorem l_111 (hp : (s.cpu k).pc = 111) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have h0 : (s.cpu k).l "h" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hk.hZ hp h0

theorem l_112 (hp : (s.cpu k).pc = 112) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ (Or.inl (by omega))
  step_simp hp prog_eq
  lkeep hp

theorem l_114 (hp : (s.cpu k).pc = 114) : Lvl (step prog s k v) :=
  ((h.cpu k).dead (Or.inl hp)).elim

theorem l_338 (hp : (s.cpu k).pc = 338) : Lvl (step prog s k v) :=
  ((h.cpu k).dead (Or.inr hp)).elim

theorem l_115 (hp : (s.cpu k).pc = 115) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ1 hp
  step_simp hp prog_eq
  lkeep hp

theorem l_121 (hp : (s.cpu k).pc = 121) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_122 (hp : (s.cpu k).pc = 122) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have h0 := hk.okZ hp
  step_simp hp prog_eq
  lkeep hp

set_option hygiene false in
/-- lend_inherit's writes of the record inside the walk's window
(126, 127, 132): of the lock the walk stands at, its window open. -/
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

theorem l_126 (hp : (s.cpu k).pc = 126) : Lvl (step prog s k v) := by
  lwin hp with same_tep
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_127 (hp : (s.cpu k).pc = 127) : Lvl (step prog s k v) := by
  lwin hp with same_inh

theorem l_132 (hp : (s.cpu k).pc = 132) : Lvl (step prog s k v) := by
  lwin hp with same_tep
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_129 (hp : (s.cpu k).pc = 129) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _; simp [upd_apply, hts]

theorem l_130 (hp : (s.cpu k).pc = 130) : Lvl (step prog s k v) := by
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

theorem l_136 (hp : (s.cpu k).pc = 136) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hT := hk.okT (Or.inr (Or.inl (by omega)))
  step_simp hp prog_eq
  lkeep hp

/-- The lend accepted: the walk's window closes at a scanned level. -/
theorem l_137 (hp : (s.cpu k).pc = 137) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hsc := hk.scanned (Or.inr (Or.inr (by omega)))
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hok : (s.cpu k).l "ok" ≠ 0 := by simpa using hc
    have hT := hk.okT (Or.inr (Or.inr ⟨hp, hok⟩))
    refine Lvl.out hI hK h k ((s.cpu k).l "x") ?_ (fun y _ => Same.of_eq rfl rfl rfl rfl rfl y)
      (holds_x hI hK (c := k) (by omega)) rfl rfl (fun b hb hw => by wino hp) (by qs)
      (fun _ _ => Or.inr fun w e => Nat.le_trans hT (hsc w e))
    lk hp

theorem l_138 (hp : (s.cpu k).pc = 138) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _; simp [upd_apply, hts]

theorem l_139 (hp : (s.cpu k).pc = 139) : Lvl (step prog s k v) := by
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

/-- Nothing to waive: the window closes with nothing lent. -/
theorem l_140 (hp : (s.cpu k).pc = 140) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have h0 := hk.inhNone (Or.inr (Or.inr (Or.inr hp)))
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "x") ?_ (fun y _ => Same.of_eq rfl rfl rfl rfl rfl y)
    (holds_x hI hK (c := k) (by omega)) rfl rfl (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd h0 hi)
  lk hp

/-- The waive: the window closes with nothing lent. -/
theorem l_143 (hp : (s.cpu k).pc = 143) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x hI hK (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simp [Store.set_def]) hi)
  lk hp

set_option hygiene false in
/-- A level written to the record outside a window (155, 161 in the
walk): a scanned level. -/
macro "ltep " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x hI hK (by omega)
  have hk := h.cpu k
  have hsc := hk.scanned (Or.inr (Or.inr (by omega)))
  step_simp $hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_tep hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      simpa [Store.set_def] using hsc w e)
  lk $hp))

theorem l_155 (hp : (s.cpu k).pc = 155) : Lvl (step prog s k v) := by
  ltep hp
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_161 (hp : (s.cpu k).pc = 161) : Lvl (step prog s k v) := by
  ltep hp

/-- The record given an inheritor outside a window: at the level
just written, a scanned one. -/
theorem l_156 (hp : (s.cpu k).pc = 156) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_x hI hK (by omega)
  have hk := h.cpu k
  have hsc := hk.scanned (Or.inr (Or.inr (by omega)))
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

/-- The move's store of the level: of a thread enrolled on the hop's
lock, whose chain is held; the raised window opens. -/
theorem l_229 (hp : (s.cpu k).pc = 229) : Lvl (step prog s k v) := by
  have hpass := (hK.cpu k).passK (Or.inr (by omega))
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
      ⟨by dsimp only; omega, by dsimp only; omega, by simp [upd_apply, e]⟩)
    refine ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp], fun w e => ?_⟩
    have e' : s.g "on" w = b := by simpa [Store.set_def] using e
    have ew : w ≠ (s.cpu k).l "o" := fun ew => hbl (by rw [← e', ew, hon])
    exact lev_w (by qs) e' (by simp [Store.set_def, ew])

theorem l_230 (hp : (s.cpu k).pc = 230) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hpass := (hK.cpu k).passK (Or.inr (by omega))
  have hoc := (hI.cpu k).ocK (Or.inl (by omega))
  have hch0 : (s.cpu k).l "ch" ≠ 0 := by omega
  have hab := (hI.cpu k).chAbove (by omega) hch0
  have hne : (s.cpu k).l "l2" ≠ (s.cpu k).l "l" := fun e => by rw [e] at hpass; omega
  step_simp hp prog_eq
  lkeep hp
  intro _
  simpa [upd_apply] using hne

/-- The walk comes to stand at the lock it raised a sleeper of: the
raised window becomes the lending one. -/
theorem l_231 (hp : (s.cpu k).pc = 231) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  obtain ⟨hx, -⟩ := hk.xL2 hp
  step_simp hp prog_eq
  refine Lvl.keep hI hK h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
  · lk hp
  · simp only [Win, lendingWin, raisedWin, hp] at hw
    refine Or.inl (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_,
      Or.inr (Or.inl (by dsimp only; omega))⟩)
    show (s.cpu k).l "x" = b
    omega

/-- The pop's scan ends with a head: the best sleeper. -/
theorem l_291 (hp : (s.cpu k).pc = 291) : Lvl (step prog s k v) := by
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
theorem l_305 (hp : (s.cpu k).pc = 305) : Lvl (step prog s k v) := by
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

theorem l_328 (hp : (s.cpu k).pc = 328) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_329 (hp : (s.cpu k).pc = 329) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqR (by omega)
  have hnone := none_enrolled hn hr hI hK hR (k := k) ((hI.cpu k).relL (by omega)).2 (holds_rel hI (c := k) (by omega))
    (show (104 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 116) ∨ (285 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) ∨
      (327 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 340) by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "tq" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hnone (by rw [← htq]; exact h0) _
  · lkeep hp

theorem l_332 (hp : (s.cpu k).pc = 332) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _ w _
  simp [upd_apply]

theorem l_333 (hp : (s.cpu k).pc = 333) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanRq (Or.inl (by omega))
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hpq : (s.cpu k).l "p" ≤ (s.cpu k).l "q" := by
      have : ¬ (s.cpu k).l "q" < (s.cpu k).l "p" := fun hlt => hc (decide_eq_true hlt)
      omega
    lkeep hp
    intro _
    exact hs.mono hpq

theorem l_334 (hp : (s.cpu k).pc = 334) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqR (by omega)
  have hs := hk.scanRq (Or.inl (by omega))
  have hnext := scan_next hn hr hI hK hR (k := k) ((hI.cpu k).relL (by omega)).2 (holds_rel hI (c := k) (by omega))
    (show (104 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 116) ∨ (285 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) ∨
      (327 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 340) by omega) hs
  step_simp hp prog_eq
  lkeep hp
  intro _ hh
  have h0 : s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0 := by
    simpa [upd_apply] using hh
  simpa [upd_apply] using hnext (by rw [← htq]; exact h0)

theorem l_335 (hp : (s.cpu k).pc = 335) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have h0 : (s.cpu k).l "h" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hk.hZR hp h0

theorem l_336 (hp : (s.cpu k).pc = 336) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanRq (Or.inl (by omega))
  step_simp hp prog_eq
  lkeep hp

theorem l_339 (hp : (s.cpu k).pc = 339) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanR1 hp
  step_simp hp prog_eq
  lkeep hp

set_option hygiene false in
/-- A level written to the record by the release (349, 355): a
scanned level. -/
macro "ltepR " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_rel hI (by omega)
  have hk := h.cpu k
  have hsc := hk.scannedR (Or.inr (Or.inr (by omega)))
  step_simp $hp prog_eq
  refine Lvl.out hI hK h k ((s.cpu k).l "ts") ?_ (fun y hy => same_tep hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      simpa [Store.set_def] using hsc w e)
  lk $hp))

theorem l_349 (hp : (s.cpu k).pc = 349) : Lvl (step prog s k v) := by
  ltepR hp
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_355 (hp : (s.cpu k).pc = 355) : Lvl (step prog s k v) := by
  ltepR hp

/-- The release lends to the thread it popped: at the level just
written, the best remaining. -/
theorem l_350 (hp : (s.cpu k).pc = 350) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) (s.g "cls" ((s.cpu k).l "ts") + 1) := by rw [hts]; exact holds_rel hI (by omega)
  have hk := h.cpu k
  have hsc := hk.scannedR (Or.inr (Or.inr (by omega)))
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
theorem l_405 (hp : (s.cpu k).pc = 405) : Lvl (step prog s k v) := by
  have hdead : s.g "gets" ((s.cpu k).l "rl") % 2 = 1 := ((hI.cpu k).retB (by omega)).1
  have hinh0 : s.g "inh" ((s.cpu k).l "rl") = 0 :=
    Classical.byContradiction fun hne => by
      rcases hC.lends _ hne with e | ⟨j, -, hl, hwin⟩
      · exact hne (e.symm.trans (hI.life.dead _ hdead).2.1)
      · have hal : s.g "gets" ((s.cpu j).l "l") % 2 = 0 := by
          rcases hwin with hr' | ht
          · unfold relWin at hr'; exact inUse_alive hI (by unfold inUse; omega)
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
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h
  have hN : (s.cpu k).pc < 412 := by omega
  cases hx : lPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblL hN hx
    rw [← progL.2] at hi
    exact neutral_l hI hK h hi ho
  | true =>
    simp only [lPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp
    · exact l_47 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_56 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_75 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_86 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_90 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_91 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_92 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_94 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_95 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_97 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_98 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_99 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_102 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_104 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_105 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_108 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_109 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_110 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_111 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_112 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_114 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_115 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_121 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_122 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_126 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_127 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_129 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_130 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_132 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_136 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_137 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_138 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_139 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_140 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_143 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_155 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_156 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_161 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_229 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_230 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_231 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_282 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_291 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_305 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_309 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_328 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_329 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_332 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_333 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_334 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_335 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_336 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_338 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_339 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_349 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_350 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_355 hn hr hR hI hK hF hC hPop hA h k v hp
    · exact l_405 hn hr hR hI hK hF hC hPop hA h k v hp

theorem lvl_init : Lvl (init n) where
  cpu := fun c => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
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
    (hq : 87 ≤ (s.cpu k).pc) : s.g "tepri" b ≤ s.g "tpri" (k.val + 1) := by
  have hpc := (asleep_above hn h k (by rw [hon]; exact hb)).1
  exact (lvl_reach hn h).lev b hb (fun c hc => hc.elim (hw c).1 (hw c).2) hl k hon ⟨hq, hpc.2⟩

/-- Both windows are inside `b`'s chain section (`cls[b] + 1`). -/
theorem win_holds (hI : Inv s) (hK : Claim s) (hL : Lvl s) (c : Fin n) (b : Nat)
    (hw : Win (s.cpu c) b) : Holds (s.cpu c) (s.g "cls" b + 1) := by
  rcases hw with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3⟩
  · rw [← h3]; exact outHolds hI (by unfold outerP; omega)
  · rw [← h3]
    by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
    · rw [e]; exact outHolds hI (by unfold outerP; omega)
    · have hch : (s.cpu c).l "ch" ≠ 0 := fun hz => e ((hK.cpu c).xOwn (by omega) hz)
      exact hopHolds hK (by unfold hopOldP; omega) hch
  · rw [← h3]
    by_cases e : (s.cpu c).pc = 230
    · have hpass := (hK.cpu c).passK (Or.inr (by omega))
      exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, hpass.2.1.symm⟩)
    · have e4 : (s.cpu c).pc = 231 := by omega
      obtain ⟨hx, -⟩ := (hL.cpu c).xL2 e4
      have hch : (s.cpu c).l "ch" ≠ 0 := (hI.cpu c).chPos (by omega)
      rw [← hx]
      exact hopHolds hK (by unfold hopOldP; omega) hch

/-- **With no chain lock held on `b`'s chain**, a record of `b` that lends,
lends at least every sleeper's level. -/
theorem level_quiet (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) (s.g "cls" b + 1))
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 87 ≤ (s.cpu k).pc) : s.g "tepri" b ≤ s.g "tpri" (k.val + 1) := by
  have hI := inv_reach h
  have hK := claim_reach hn h
  have hL := lvl_reach hn h
  exact level_covers hn h b hb (fun c =>
    ⟨fun hw => hq c (win_holds hI hK hL c b (Or.inl hw)),
     fun hw => hq c (win_holds hI hK hL c b (Or.inr hw))⟩) hl k hon hlo

/-- **A release pops the best sleeper.** -/
theorem pop_takes_best (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (c : Fin n)
    (hp : ((s.cpu c).pc = 291 ∧ (s.cpu c).l "t" ≠ 0) ∨
      (295 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 305)) :
    s.g "on" ((s.cpu c).l "t") = (s.cpu c).l "l" ∧
    ∀ w, s.g "on" w = (s.cpu c).l "l" → s.g "tpri" ((s.cpu c).l "t") ≤ s.g "tpri" w := by
  rcases hp with hp | hp
  · obtain ⟨s2, hR, -, hr2⟩ := view_inv hn h
    exact pop_best_view hn hr2 (inv_reach h) (claim_reach hn h) hR c (Or.inl hp)
  · exact ((lvl_reach hn h).cpu c).popB hp

/-- **The level a walk is about to lend is scanned**. -/
theorem walk_scanned (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (c : Fin n) (hp : 117 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 161) :
    ∀ w, s.g "on" w = (s.cpu c).l "x" → (s.cpu c).l "p" ≤ s.g "tpri" w :=
  ((lvl_reach hn h).cpu c).scanned (Or.inr (Or.inr hp))

/-- The same of the release, of the threads that remain after its pop (341 to 355). -/
theorem release_scanned (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (c : Fin n) (hp : 341 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 355) :
    ∀ w, s.g "on" w = (s.cpu c).l "l" → (s.cpu c).l "p" ≤ s.g "tpri" w :=
  ((lvl_reach hn h).cpu c).scannedR (Or.inr (Or.inr hp))

/-- info: 'Concurrency.LendLock2.lvl_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lvl_reach

/-- info: 'Concurrency.LendLock2.level_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_covers

/-- info: 'Concurrency.LendLock2.level_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_quiet

/-- info: 'Concurrency.LendLock2.pop_takes_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_takes_best

end Concurrency.LendLock2
