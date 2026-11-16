-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_order
import concurrency.lendlock_quiet
import concurrency.turnstile2_export
import concurrency.lendlock_tso

/-!
# concurrency/lendlock_level.lean

The level a lock's record lends, against the levels of its sleepers,
of concurrency/lendlock.lean's listing (PLAN.md, "G8e"):
lend_walk2_level.lean's `Lvl`, `level_covers`, `level_quiet` and
`pop_takes_best` at this listing's pcs. A layer on the first
invariant (concurrency/lendlock_step.lean), the view (concurrency/
lendlock_view_step.lean), the flag's (concurrency/lendlock_flag.lean)
and the sleeper's side (concurrency/lendlock_sleep.lean). Of every
state the listing reaches on at most four CPUs (`n + n ≤ 8`), under
SC.

A level is better when its number is lower. `Scanned g b p`: every
thread whose `on` word names lock `b` says level `p` or worse.

* `level_covers` (`Lev`): a record that lends, lends at least every
  sleeper's level, `tepri[b] ≤ tpri[w]` for `w` enrolled on `b` and
  past its store of `tpri` (78 to 223), except while a CPU is in one
  of two windows for `b`, both inside `b`'s chain section
  (`win_holds`): `lendingWin`, a blocker from its store of `tpri` to
  the walk's start (78 to 81, `l = b`) or a walker that stands at
  `b` and has not finished lending there (82 to 134, `x = b`, the
  chain held); `raisedWin`, a walker that has raised a sleeper of
  `b` and not yet come to stand at `b` (213 to 214, `l2 = b`).
* `level_quiet`: with no chain held on `b`, the same of every
  sleeper.
* `pop_takes_best`: the thread a release pops, from the end of the
  pop's scan to its clear of the thread's `on` word (265 with a head
  read, 269 to 279), is enrolled on the lock and says a level at
  least as good as every thread enrolled on it.

What is not the family's. lend_walk2.lean's `turnstile_best` and its
pop are scans of the threads, and their loop invariants are
`Scanned` below the thread reached. Here they are turnstile2.lean's
scans of the level heads. The pop's scan is a step of that program,
and `pop_takes_best` is read across the view (`pop_best_view`:
turnstile2_export.lean's `wake_scan_best` and `best_is_min`). The
walk's and the release's `turnstile_best` (95 to 107, 302 to 314) is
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
them: `on` by its own thread under its lock's chain (38) and by a
pop under the popped thread's lock's chain (279, `popB`); `tpri` by
its own thread enrolled (77) and by a move under the chain of the
lock the thread sleeps on (212, `move_on`: turnstile2_inv.lean's
`onT`); the record and `lts` under their lock's chain.

A window closes with the record lending to nobody (`inhNone`: the
walk found the lock free and no inheritor, or the waive found none,
or made it so) or at a scanned level (128 with the lend accepted,
`okT`). Outside a window a record is given an inheritor or raised
only at a scanned level (146, 147, 152 in the walk, `tepP`; 323,
324, 329 in the release, `tepR`).

Under x86-TSO the same of the drained view (`lvl_tso`,
`level_covers_tso`, `level_quiet_tso`, `pop_takes_best_tso`), by
concurrency/lendlock_tso.lean's `sc_to_tso`.

The method is lendlock_flag.lean's: the carry a Bool of an
instruction (`lvOK`, `tblL`), the rest a case each.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## The clause and its windows -/

/-- Every thread enrolled on lock `b` says level `p` or worse. -/
def Scanned (g : Store) (b p : Nat) : Prop := ∀ w, g "on" w = b → p ≤ g "tpri" w

/-- A blocker that has said its level and not started its walk, or a
walker that stands at `b`, its chain held, and has not finished
lending there. The last conjunct is that the chain is held: a walk
standing at a lock that is not its own has let it go at 90. -/
def lendingWin (c : Cpu) (b : Nat) : Prop :=
  (78 ≤ c.pc ∧ c.pc ≤ 81 ∧ c.l "l" = b) ∨
  (82 ≤ c.pc ∧ c.pc ≤ 134 ∧ c.l "x" = b ∧ (c.l "x" = c.l "l" ∨ c.pc ≤ 90 ∨ 95 ≤ c.pc))

/-- A walker that has raised a sleeper of `b` and does not yet stand
at `b`. -/
def raisedWin (c : Cpu) (b : Nat) : Prop := 213 ≤ c.pc ∧ c.pc ≤ 214 ∧ c.l "l2" = b

def Win (c : Cpu) (b : Nat) : Prop := lendingWin c b ∨ raisedWin c b

/-- Enrolled and past the store of its level. -/
abbrev queuedP (p : Nat) : Prop := 78 ≤ p ∧ p ≤ 223

/-- The level clause: a record that lends, with no window open on
its lock, lends at least every sleeper's level. -/
def Lev (s : Sys n) : Prop :=
  ∀ b, b ≠ 0 → (∀ c, ¬ Win (s.cpu c) b) → s.g "inh" b ≠ 0 →
    ∀ k : Fin n, s.g "on" (k.val + 1) = b → queuedP (s.cpu k).pc →
      s.g "tepri" b ≤ s.g "tpri" (k.val + 1)

/-- What a CPU knows of the lock it scans or has scanned, by pc. -/
structure LevCpu (g : Store) (c : Cpu) : Prop where
  /-- Two else-jumps after a `ret` are never reached. -/
  dead : (c.pc = 105 ∨ c.pc = 312) → False
  /-- The walk's `turnstile_best`: the turnstile read, the levels
  below `q` empty, and its result to the lend. -/
  tqW : (96 ≤ c.pc ∧ c.pc ≤ 107) → c.l "tq" = g "lts" (c.l "x")
  scanQ : ((100 ≤ c.pc ∧ c.pc ≤ 103) ∨ c.pc = 107) → Scanned g (c.l "x") (c.l "q")
  scanQ1 : c.pc = 106 → Scanned g (c.l "x") (c.l "q" + 1)
  hZ : c.pc = 102 → c.l "h" = 0 → Scanned g (c.l "x") (c.l "q" + 1)
  scanned : (c.pc = 97 ∨ c.pc = 104 ∨ (108 ≤ c.pc ∧ c.pc ≤ 152)) →
    Scanned g (c.l "x") (c.l "p")
  /-- A free lock whose inheritor was read as nobody, and a record
  the waive has no need to clear, lend to nobody. -/
  inhNone : (((c.pc = 86 ∨ c.pc = 87) ∧ c.l "o" = 0) ∨ (88 ≤ c.pc ∧ c.pc ≤ 90) ∨
    (91 ≤ c.pc ∧ c.pc ≤ 93 ∧ c.l "x" = c.l "l") ∨ c.pc = 131) → g "inh" (c.l "x") = 0
  /-- lend_inherit in the walk: the level read, and the level left. -/
  eRd : c.pc = 121 → c.l "e" = g "tepri" (c.l "x")
  okZ : c.pc = 113 → c.l "ok" = 0
  okT : ((118 ≤ c.pc ∧ c.pc ≤ 119) ∨ (124 ≤ c.pc ∧ c.pc ≤ 127) ∨
    (c.pc = 128 ∧ c.l "ok" ≠ 0)) → g "tepri" (c.l "x") ≤ c.l "p"
  iW : c.pc = 130 → c.l "i" = g "inh" (c.l "x")
  tepP : c.pc = 147 → g "tepri" (c.l "x") ≤ c.l "p"
  /-- The walk has moved to the lock it raised a sleeper of, which
  is not its own. -/
  xL2 : c.pc = 214 → c.l "x" = c.l "l2" ∧ c.l "x" ≠ c.l "l"
  /-- The release's `turnstile_best`. -/
  tqR : (303 ≤ c.pc ∧ c.pc ≤ 314) → c.l "tq" = g "lts" (c.l "l")
  scanRq : ((307 ≤ c.pc ∧ c.pc ≤ 310) ∨ c.pc = 314) → Scanned g (c.l "l") (c.l "q")
  scanR1 : c.pc = 313 → Scanned g (c.l "l") (c.l "q" + 1)
  hZR : c.pc = 309 → c.l "h" = 0 → Scanned g (c.l "l") (c.l "q" + 1)
  scannedR : (c.pc = 304 ∨ c.pc = 311 ∨ (315 ≤ c.pc ∧ c.pc ≤ 329)) →
    Scanned g (c.l "l") (c.l "p")
  tepR : c.pc = 324 → g "tepri" (c.l "l") ≤ c.l "p"
  /-- The pop: the thread found is enrolled on the lock, at a level
  at least as good as every thread's enrolled on it. -/
  popB : (269 ≤ c.pc ∧ c.pc ≤ 279) →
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

theorem holds_ne0 {g : Store} {c : Cpu} (h : CpuOK g c) {y : Nat} (hy : Holds c y) : y ≠ 0 := by
  rcases hy with ⟨hp | hp, e⟩ | ⟨hp, e⟩ | ⟨hp, -, e⟩
  · have hp' : (30 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218) := hp
    have := h.lRange (by omega); omega
  · have hp' : 248 ≤ c.pc ∧ c.pc ≤ 343 := hp
    have := h.relL (by omega); omega
  · have hp' : (176 ≤ c.pc ∧ c.pc ≤ 179) ∨ (183 ≤ c.pc ∧ c.pc ≤ 186) ∨
      (189 ≤ c.pc ∧ c.pc ≤ 213) := hp
    have := h.l2Pos (by omega); omega
  · have hp' : c.pc = 214 ∨ (82 ≤ c.pc ∧ c.pc ≤ 90) ∨ (95 ≤ c.pc ∧ c.pc ≤ 162) := hp
    have := h.xB (by omega); omega

/-- A walk holds the chain of the lock it stands at. -/
theorem holds_x {c : Cpu} (h : (82 ≤ c.pc ∧ c.pc ≤ 90) ∨ (95 ≤ c.pc ∧ c.pc ≤ 162)) :
    Holds c (c.l "x") := by
  by_cases e : c.l "x" = c.l "l"
  · rw [e]
    exact outHolds (show (30 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218) by omega)
  · exact hopHolds (show c.pc = 214 ∨ (82 ≤ c.pc ∧ c.pc ≤ 90) ∨ (95 ≤ c.pc ∧ c.pc ≤ 162) by omega) e

theorem holds_rel {c : Cpu} (h : 248 ≤ c.pc ∧ c.pc ≤ 343) : Holds c (c.l "l") := relHolds h

/-- A CPU's clauses across a write by another: under a chain lock it
holds, what they read of the lock is as it was. -/
theorem LevCpu.frame {g g' : Store} {c : Cpu} (h : LevCpu g c)
    (hf : ∀ y, Holds c y → Same g g' y) : LevCpu g' c where
  dead := h.dead
  tqW hp := by rw [(hf _ (holds_x (by omega))).lts]; exact h.tqW hp
  scanQ hp := (h.scanQ hp).frame (hf _ (holds_x (by omega)))
  scanQ1 hp := (h.scanQ1 hp).frame (hf _ (holds_x (by omega)))
  hZ hp hh := (h.hZ hp hh).frame (hf _ (holds_x (by omega)))
  scanned hp := (h.scanned hp).frame (hf _ (holds_x (by omega)))
  inhNone hp := by
    have hh : Holds c (c.l "x") := by
      rcases hp with ⟨a, -⟩ | a | ⟨a1, a2, a3⟩ | a
      · exact holds_x (by omega)
      · exact holds_x (by omega)
      · rw [a3]
        exact outHolds (show (30 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218) by omega)
      · exact holds_x (by omega)
    rw [(hf _ hh).inh]; exact h.inhNone hp
  eRd hp := by rw [(hf _ (holds_x (by omega))).tep]; exact h.eRd hp
  okZ := h.okZ
  okT hp := by rw [(hf _ (holds_x (by omega))).tep]; exact h.okT hp
  iW hp := by rw [(hf _ (holds_x (by omega))).inh]; exact h.iW hp
  tepP hp := by rw [(hf _ (holds_x (by omega))).tep]; exact h.tepP hp
  xL2 := h.xL2
  tqR hp := by rw [(hf _ (holds_rel (by omega))).lts]; exact h.tqR hp
  scanRq hp := (h.scanRq hp).frame (hf _ (holds_rel (by omega)))
  scanR1 hp := (h.scanR1 hp).frame (hf _ (holds_rel (by omega)))
  hZR hp hh := (h.hZR hp hh).frame (hf _ (holds_rel (by omega)))
  scannedR hp := (h.scannedR hp).frame (hf _ (holds_rel (by omega)))
  tepR hp := by rw [(hf _ (holds_rel (by omega))).tep]; exact h.tepR hp
  popB hp := by
    have hs := hf _ (holds_rel (by omega))
    obtain ⟨a, b⟩ := h.popB hp
    refine ⟨(hs.on _).2 a, ?_⟩
    rw [hs.tp _ a]; exact b.frame hs

/-! ## Assembling a step -/

/-- The invariant after a step of CPU `k`, from its parts
(lend_walk2_level.lean's `Lvl.wr`): the stepping CPU's clauses; that
the step leaves alone what the clauses read of every lock whose
chain `k` does not hold; and of each lock that has no window of `k`
open after the step and lends, that the step changed nothing the
clause reads and closed no window, or that every thread enrolled on
it says a level no better than what is lent. -/
theorem Lvl.wr (hI : Inv s) (h : Lvl s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hc : LevCpu g' c')
    (hfr : ∀ y, y ≠ 0 → ¬ Holds (s.cpu k) y → Same s.g g' y)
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
      exact (h.cpu c).frame fun y hy =>
        hfr y (holds_ne0 (hI.cpu c) hy) (fun hk => e (hI.chains.one c k y hy hk))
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
theorem Lvl.keep (hI : Inv s) (h : Lvl s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (e1 : g' "on" = s.g "on") (e2 : g' "tpri" = s.g "tpri") (e3 : g' "inh" = s.g "inh")
    (e4 : g' "tepri" = s.g "tepri") (e5 : g' "lts" = s.g "lts")
    (hc : LevCpu g' c') (hw : ∀ b, Win (s.cpu k) b → Win c' b)
    (hs : queuedP c'.pc → queuedP (s.cpu k).pc) :
    Lvl { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine Lvl.wr hI h k hc (fun y _ _ => Same.of_eq e1 e2 e3 e4 e5 y) (fun b _ hnw _ => Or.inl ?_)
  refine ⟨by rw [e3], by rw [e4], fun a => hnw (hw b a), fun w e => ?_⟩
  rw [e1] at e
  exact lev_w hs e (by rw [e2])

/-- The same of a step out of a window, or one that writes the
record of the lock `x`: of every other lock nothing changed, and of
`x` the caller says why the clause holds or is empty. -/
theorem Lvl.out (hI : Inv s) (h : Lvl s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (x : Nat) (hc : LevCpu g' c')
    (hfr : ∀ y, y ≠ x → Same s.g g' y) (hx : Holds (s.cpu k) x)
    (e1 : g' "on" = s.g "on") (e2 : g' "tpri" = s.g "tpri")
    (hw : ∀ b, b ≠ x → Win (s.cpu k) b → Win c' b)
    (hs : queuedP c'.pc → queuedP (s.cpu k).pc)
    (hlx : ¬ Win c' x → g' "inh" x ≠ 0 →
      (g' "inh" x = s.g "inh" x ∧ g' "tepri" x = s.g "tepri" x ∧ ¬ Win (s.cpu k) x) ∨
      (∀ w, s.g "on" w = x → g' "tepri" x ≤ s.g "tpri" w)) :
    Lvl { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine Lvl.wr hI h k hc (fun y _ hy => hfr y (fun e => hy (e ▸ hx))) (fun b _ hnw hinh => ?_)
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

def rDead (p : Nat) : Bool := p == 105 || p == 312
def rScanQ (p : Nat) : Bool := rg 100 103 p || p == 107
def rScanned (p : Nat) : Bool := p == 97 || p == 104 || rg 108 152 p
def rOkT (p : Nat) : Bool := rg 118 119 p || rg 124 127 p
def rScanRq (p : Nat) : Bool := rg 307 310 p || p == 314
def rScannedR (p : Nat) : Bool := p == 304 || p == 311 || rg 315 329 p

/-- The pcs of `inhNone`. -/
def inhB (p : Nat) : Bool := rg 86 93 p || p == 131

/-- A step into `inhNone`'s pcs is from the same part of them, and
assigns none of its locals; 131 is entered by a case. -/
def inhStay (p q : Nat) (d : Option String) : Bool :=
  !inhB q || (inhB p && d != some "o" && d != some "x" && d != some "l" &&
    (!rg 86 87 q || rg 86 87 p) && (!rg 88 90 q || rg 88 90 p) && (!rg 91 93 q || rg 91 93 p) &&
    q != 131)

/-- A step leaves no window and assigns none of its locals. -/
def lWinStay (p q : Nat) (d : Option String) : Bool :=
  (!rg 78 81 p || (rg 78 81 q && d != some "l")) &&
  (!rg 82 134 p || (rg 82 134 q && d != some "x" && d != some "l" &&
    (rg 91 94 p || !rg 91 94 q))) &&
  (!rg 213 214 p || (rg 213 214 q && d != some "l2"))

/-- The stepping CPU's clauses, but `inhNone`, carried. -/
def lcOK (p q : Nat) (d : Option String) : Bool :=
  stayOK rDead [] p q d &&
  stayOK (rg 96 107) ["tq", "x"] p q d && stayOK rScanQ ["x", "q"] p q d &&
  stayOK (fun p => p == 106) ["x", "q"] p q d && stayOK (fun p => p == 102) ["h", "x", "q"] p q d &&
  stayOK rScanned ["x", "p"] p q d && stayOK (fun p => p == 121) ["e", "x"] p q d &&
  stayOK (fun p => p == 113) ["ok"] p q d && stayOK rOkT ["x", "p"] p q d && q != 128 &&
  stayOK (fun p => p == 130) ["i", "x"] p q d && stayOK (fun p => p == 147) ["x", "p"] p q d &&
  stayOK (fun p => p == 214) ["x", "l2", "l"] p q d &&
  stayOK (rg 303 314) ["tq", "l"] p q d && stayOK rScanRq ["l", "q"] p q d &&
  stayOK (fun p => p == 313) ["l", "q"] p q d && stayOK (fun p => p == 309) ["h", "l", "q"] p q d &&
  stayOK rScannedR ["l", "p"] p q d && stayOK (fun p => p == 324) ["l", "p"] p q d &&
  stayOK (rg 269 279) ["t", "l"] p q d

/-- The instruction writes none of the five words, brings its CPU
into no clause's range and out of no window, and assigns no local a
clause or a window reads. -/
def lvOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && ins.keepsW "tpri" && ins.keepsW "inh" && ins.keepsW "tepri" &&
  ins.keepsW "lts" &&
  (ins.nextPcs p).all fun q =>
    lcOK p q ins.def? && inhStay p q ins.def? && lWinStay p q ins.def? &&
    stayOK (rg 78 223) [] p q ins.def?

def lPcs : List Nat :=
  [38, 47, 66, 77, 81, 82, 84, 85, 87, 88, 90, 93, 95, 96, 99, 100, 101, 102, 103, 105, 106, 112,
   113, 117, 118, 120, 121, 123, 127, 128, 129, 130, 131, 134, 146, 147, 152, 212, 213, 214, 256,
   265, 279, 283, 302, 303, 306, 307, 308, 309, 310, 312, 313, 323, 324, 329]

set_option maxRecDepth 100000 in
theorem tblL : allPcs progL.1 351 (fun p => lPcs.contains p) lvOK = true := by
  decide +kernel

/-! ## The carry -/

theorem inh_sound {c c' : Cpu} {d : Option String} (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hk : inhStay c.pc c'.pc d = true)
    (hq : ((c'.pc = 86 ∨ c'.pc = 87) ∧ c'.l "o" = 0) ∨ (88 ≤ c'.pc ∧ c'.pc ≤ 90) ∨
      (91 ≤ c'.pc ∧ c'.pc ≤ 93 ∧ c'.l "x" = c'.l "l") ∨ c'.pc = 131) :
    (((c.pc = 86 ∨ c.pc = 87) ∧ c.l "o" = 0) ∨ (88 ≤ c.pc ∧ c.pc ≤ 90) ∨
      (91 ≤ c.pc ∧ c.pc ≤ 93 ∧ c.l "x" = c.l "l") ∨ c.pc = 131) ∧ c'.l "x" = c.l "x" := by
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k128⟩, k9⟩,
    k10⟩, k11⟩, k12⟩, k13⟩, k14⟩, k15⟩, k16⟩, k17⟩, k18⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hh => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq hh => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, -⟩ := stay_sound (R := rDead) k0
      (by simp only [rDead, Bool.or_eq_true, beq_iff_eq]; exact hq)
    exact h.dead (by simpa only [rDead, Bool.or_eq_true, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 96 107) k1 (rg_iff.2 hq)
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.tqW (rg_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScanQ) k2
      (by simp only [rScanQ, Bool.or_eq_true, rg_iff, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanQ (by simpa only [rScanQ, Bool.or_eq_true, rg_iff, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 106) k3 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanQ1 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 102) k4 (beq_iff_eq.2 hq)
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
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 121) k6 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "e" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.eRd (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 113) k7 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "ok" (by simp))]
    exact h.okZ (beq_iff_eq.1 a1)
  · have hq' : (118 ≤ c'.pc ∧ c'.pc ≤ 119) ∨ (124 ≤ c'.pc ∧ c'.pc ≤ 127) := by omega
    obtain ⟨a1, a2⟩ := stay_sound (R := rOkT) k8
      (by simp only [rOkT, Bool.or_eq_true, rg_iff]; exact hq')
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    have a1' : (118 ≤ c.pc ∧ c.pc ≤ 119) ∨ (124 ≤ c.pc ∧ c.pc ≤ 127) := by
      simpa only [rOkT, Bool.or_eq_true, rg_iff] using a1
    exact h.okT (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 130) k9 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "i" (by simp)), hl _ (a2 "x" (by simp))]
    exact h.iW (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 147) k10 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.tepP (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 214) k11 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "x" (by simp)), hl _ (a2 "l2" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.xL2 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 303 314) k12 (rg_iff.2 hq)
    rw [hl _ (a2 "tq" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.tqR (rg_iff.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScanRq) k13
      (by simp only [rScanRq, Bool.or_eq_true, rg_iff, beq_iff_eq]; exact hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanRq (by simpa only [rScanRq, Bool.or_eq_true, rg_iff, beq_iff_eq] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 313) k14 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.scanR1 (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 309) k15 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "h" (by simp))] at hh
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "q" (by simp))]
    exact h.hZR (beq_iff_eq.1 a1) hh
  · obtain ⟨a1, a2⟩ := stay_sound (R := rScannedR) k16
      (by simp only [rScannedR, Bool.or_eq_true, rg_iff, beq_iff_eq]; omega)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "p" (by simp))]
    simp only [rScannedR, Bool.or_eq_true, rg_iff, beq_iff_eq] at a1
    exact h.scannedR (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 324) k17 (beq_iff_eq.2 hq)
    rw [hl _ (a2 "l" (by simp)), hl _ (a2 "p" (by simp))]
    exact h.tepR (beq_iff_eq.1 a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 269 279) k18 (rg_iff.2 hq)
    rw [hl _ (a2 "t" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.popB (rg_iff.1 a1)

theorem neutral_l {k : Fin n} {v : Nat} {ins : Instr} (hI : Inv s) (h : Lvl s)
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
  refine Lvl.keep hI h k e1 e2 e3 e4 e5 ?_ (fun b hw => lwin_sound hl q3 hw) (fun hq' => ?_)
  · exact ((h.cpu k).frame (fun y _ => Same.of_eq e1 e2 e3 e4 e5 y)).keep hl q1 q2
  · obtain ⟨a, -⟩ := stay_sound (R := rg 78 223) q4 (rg_iff.2 hq')
    exact rg_iff.1 a

/-! ## What is read across the view -/

/-- lendlock_quiet.lean's `agent_holds` with the CPU named: an agent
inside a chain section is an agent of the CPU that holds the chain. -/
theorem agent_holds_of (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (i : Fin (n + n)) (hc : Concurrency.Turnstile2.inCrit (s2.cpu i)) :
    ∃ j : Fin n, (i = aI j ∨ i = mI j) ∧ Holds (s.cpu j) ((s2.cpu i).l "l") := by
  obtain ⟨W, -, hC2⟩ := hT.lists
  unfold Concurrency.Turnstile2.inCrit at hc
  rcases agent_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hC := hR.cpu j
    have hN : (s.cpu j).pc < 351 := by
      refine Classical.byContradiction fun hN => ?_
      rw [hC.apc, phiA_out hN] at hc; omega
    have hr := phiA_crit _ hN (by rw [← hC.apc]; exact hc)
    refine ⟨j, Or.inl rfl, Or.inl ⟨hr, l_of hR j ?_⟩⟩
    simp only [outerP, relP] at hr
    simp [lA, rg]; omega
  · have hC := hR.cpu j
    have hmpc := hC.mpc
    by_cases hx : hopOldP (s.cpu j).pc ∧ (s.cpu j).l "x" ≠ (s.cpu j).l "l"
    · refine ⟨j, Or.inr rfl, Or.inr (Or.inr ⟨hx.1, hx.2, ?_⟩)⟩
      have hp : 122 ≤ (s2.cpu (mI j)).pc ∧ (s2.cpu (mI j)).pc ≤ 123 := by
        rw [hmpc]; unfold phiM; simp only [eq_true hx, ↓reduceIte]; split <;> omega
      have hb := (hC2 (mI j)).bChain (by omega)
      have hlr := (hC2 (mI j)).lRange (by omega)
      rw [hC.mx hx.1 hx.2] at hb
      have hxB := (h.cpu j).xB (by simp only [hopOldP] at hx; omega)
      exact chain_inj hxB.2 _ hlr.1 hlr.2 hb.symm
    · rw [hmpc] at hc
      unfold phiM at hc
      simp only [eq_false hx, ↓reduceIte] at hc
      have hN : (s.cpu j).pc < 351 := by
        refine Classical.byContradiction fun hN => ?_
        rw [phiM0_big (by omega)] at hc; omega
      rcases phiM0_crit _ hN hc with hr | hr
      · refine ⟨j, Or.inr rfl, Or.inr (Or.inl ⟨hr, ?_⟩)⟩
        have := hC.lm "l2" (by simp only [hopNewP] at hr; simp [tracked, trM, bM, rg]; omega)
        simpa [ρm] using this
      · exact ((h.cpu j).dead (Or.inr hr)).elim

/-- The pcs of the three scans and of the pop up to its unlink:
neither agent of a CPU there is at a pc of turnstile2.lean's program
where `on` or `tpri` lags the lists. -/
abbrev scanP (p : Nat) : Prop :=
  (95 ≤ p ∧ p ≤ 107) ∨ (259 ≤ p ∧ p ≤ 272) ∨ (301 ≤ p ∧ p ≤ 314)

theorem phiA_nolag : ∀ p, p < 351 → scanP p →
    ¬ ((18 ≤ phiA p ∧ phiA p ≤ 34) ∨ phiA p = 64 ∨ (66 ≤ phiA p ∧ phiA p ≤ 70) ∨
      (107 ≤ phiA p ∧ phiA p ≤ 121)) := by
  decide +kernel

theorem phiM0_nolag : ∀ p, p < 351 → scanP p →
    ¬ ((18 ≤ phiM0 p ∧ phiM0 p ≤ 34) ∨ phiM0 p = 64 ∨ (66 ≤ phiM0 p ∧ phiM0 p ≤ 70) ∨
      (107 ≤ phiM0 p ∧ phiM0 p ≤ 121)) := by
  decide +kernel

theorem phiA_pop : ∀ p, p < 351 → 263 ≤ p → p ≤ 300 → phiA p = p - 209 := by
  decide +kernel

/-- With the holder of a lock's chain in a scan, no agent on the
lock is at a pc where `on` or `tpri` lags the lists
(turnstile2_export.lean's `best_is_min_held`, across the view). -/
theorem holder_no_lag (hI : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    {k : Fin n} {b : Nat} (hk : Holds (s.cpu k) b) (hp : scanP (s.cpu k).pc) :
    ∀ i, (s2.cpu i).l "l" = b → ¬ Concurrency.Turnstile2.lagging (s2.cpu i) := by
  intro i e hlag
  obtain ⟨j, hij, hj⟩ := agent_holds_of hI hT hR i
    (Concurrency.Turnstile2.inCrit_of_lagging hlag)
  rw [e] at hj
  have ejk := hI.chains.one j k b hj hk
  rw [ejk] at hij
  have hC := hR.cpu k
  have hp' : (95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 107) ∨ (259 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 272) ∨
      (301 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 314) := hp
  unfold Concurrency.Turnstile2.lagging at hlag
  rcases hij with rfl | rfl
  · rw [hC.apc] at hlag
    exact phiA_nolag _ (by omega) hp hlag
  · rw [hC.mpc] at hlag
    unfold phiM at hlag
    split at hlag
    · split at hlag <;> omega
    · exact phiM0_nolag _ (by omega) hp hlag

/-- **A thread that names a lock is on the list of the level it
says**, when the lock's chain is held by a CPU in a scan: the lock
names a turnstile, and that level of it has a head.
turnstile2_inv.lean's `onMem` of the state seen, no excuse standing. -/
theorem named_head (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hI : Inv s) (hR : Rel s s2)
    {k : Fin n} {b : Nat} (hk : Holds (s.cpu k) b) (hp : scanP (s.cpu k).pc) {τ : Nat}
    (hτ : s.g "on" τ = b) :
    s.g "lts" b ≠ 0 ∧ s.g "head" (s.g "lts" b * 4 + s.g "tpri" τ) ≠ 0 := by
  have hT := Concurrency.Turnstile2.inv_reach hn hr
  obtain ⟨W, hL, hC⟩ := hT.lists
  have hb0 := holds_ne0 (hI.cpu k) hk
  have noLag := holder_no_lag hI hT hR hk hp
  have mw : ∀ w, wL w = true → ∀ i, s2.g w i = s.g w i := hR.mem.lw
  have hτ2 : s2.g "on" τ = b := by rw [mw "on" (by decide)]; exact hτ
  have noex : ∀ c, ¬ (Concurrency.Turnstile2.unlinked (s2.cpu c) τ ∨
      Concurrency.Turnstile2.enrolling (s2.cpu c) τ ∨
      Concurrency.Turnstile2.priStale (s2.cpu c) τ) := fun c hx => by
    obtain ⟨e, hlag⟩ := Concurrency.Turnstile2.excuse_on hn hr hτ2 hx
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

/-- A lock that names no turnstile, its chain held by a CPU in a
scan, has no thread enrolled. -/
theorem none_enrolled (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hI : Inv s) (hR : Rel s s2)
    {k : Fin n} {b : Nat} (hk : Holds (s.cpu k) b) (hp : scanP (s.cpu k).pc)
    (h0 : s.g "lts" b = 0) (p : Nat) : Scanned s.g b p :=
  fun _ e => absurd h0 (named_head hn hr hI hR hk hp e).1

/-- A level of the lock's turnstile with no head, the levels below
it scanned: the next level is scanned. -/
theorem scan_next (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hI : Inv s) (hR : Rel s s2)
    {k : Fin n} {b q : Nat} (hk : Holds (s.cpu k) b) (hp : scanP (s.cpu k).pc)
    (hs : Scanned s.g b q) (h0 : s.g "head" (s.g "lts" b * 4 + q) = 0) :
    Scanned s.g b (q + 1) := fun w e => by
  have h1 := hs w e
  have h2 := (named_head hn hr hI hR hk hp e).2
  by_cases eq : s.g "tpri" w = q
  · rw [eq] at h2; exact absurd h0 h2
  · omega

/-- **What the pop's scan finds**, from its exit with a head read to
the unlink (265, 269 to 272): a thread enrolled on the lock, at a
level at least as good as every thread's enrolled on it.
turnstile2_export.lean's `wake_scan_best` and `best_is_min`. -/
theorem pop_best_view (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hI : Inv s) (hR : Rel s s2)
    (k : Fin n)
    (hp : ((s.cpu k).pc = 265 ∧ (s.cpu k).l "t" ≠ 0) ∨ (269 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 272)) :
    s.g "on" ((s.cpu k).l "t") = (s.cpu k).l "l" ∧
      Scanned s.g ((s.cpu k).l "l") (s.g "tpri" ((s.cpu k).l "t")) := by
  have hT := Concurrency.Turnstile2.inv_reach hn hr
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hN : (s.cpu k).pc < 351 := by omega
  have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := l_of hR k (by simp [lA, rg]; omega)
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by simp [tracked, trA, rg]; omega)
  have hpc : (s2.cpu (aI k)).pc = (s.cpu k).pc - 209 := by
    rw [hC.apc]; exact phiA_pop _ hN (by omega) (by omega)
  have hp2 : ((s2.cpu (aI k)).pc = 56 ∧ (s2.cpu (aI k)).l "t" ≠ 0) ∨
      (60 ≤ (s2.cpu (aI k)).pc ∧ (s2.cpu (aI k)).pc ≤ 63) := by
    rw [hpc, ht]; omega
  obtain ⟨hts, hq, hh⟩ := Concurrency.Turnstile2.wake_scan_best hn hr (aI k) hp2
  have hqt : (s2.cpu (aI k)).l "q" < Concurrency.Turnstile2.NPRIO ∧ (s2.cpu (aI k)).l "t" ≠ 0 := by
    rcases hp2 with ⟨a, b⟩ | a
    · exact ⟨((hC2 (aI k)).tHead (Or.inl a)).2, b⟩
    · exact ⟨((hC2 (aI k)).found a).2.1, ((hC2 (aI k)).found a).1⟩
  have hk : Holds (s.cpu k) ((s.cpu k).l "l") := holds_rel (by omega)
  have hl0 := holds_ne0 (hI.cpu k) hk
  have noLag := holder_no_lag hI hT hR hk
    (show (95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 107) ∨ (259 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 272) ∨
      (301 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 314) by omega)
  obtain ⟨hmin, hbest⟩ := Concurrency.Turnstile2.best_is_min hn hr hl0 noLag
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

/-- The thread a walk moves is enrolled on the lock it moves it on
(turnstile2_inv.lean's `onT`, of the second agent). -/
theorem move_on (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (k : Fin n)
    (hp : (s.cpu k).pc = 212) : s.g "on" ((s.cpu k).l "o") = (s.cpu k).l "l2" := by
  obtain ⟨W, -, hC2⟩ := hT.lists
  have hC := hR.cpu k
  have hpc : (s2.cpu (mI k)).pc = 121 := by
    rw [hC.mpc]; simp [phiM, hp, hopOldP, phiM0]
  have ho : (s2.cpu (mI k)).l "t" = (s.cpu k).l "o" := by
    simpa [ρm] using hC.lm "o" (by rw [hp]; decide)
  have h2 : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by rw [hp]; decide)
  have := ((hC2 (mI k)).onT (by omega)).1
  rw [ho, h2, hR.mem.lw "on" (by decide)] at this
  exact this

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
  have hq' : 78 ≤ _ ∧ _ ≤ 223 := hq
  dsimp only at hq'
  show 78 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 223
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
  refine Lvl.keep hI h k rfl rfl rfl rfl rfl ?_ (by winc $hp) (by qs)
  lk $hp))

section Cases

variable (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
  (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2) (hI : Inv s)
  (hF : FInv s) (hPop : Popped s) (hA : AsleepAbove s) (h : Lvl s) (k : Fin n) (v : Nat)
include hn hr hR hI hF hPop hA h

/-- The enrolment: the thread's own `on` word, clear before, under
its lock's chain. -/
theorem l_38 (hp : (s.cpu k).pc = 38) : Lvl (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  have hon0 : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun e => by
    have := (hA k e).1; omega
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") := outHolds (by rw [hp]; decide)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI h k ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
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
theorem l_47 (hp : (s.cpu k).pc = 47) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsBlk (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    rw [hts]; exact outHolds (by rw [hp]; decide)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simp [Store.set_def]) hi)
  lk hp

theorem l_256 (hp : (s.cpu k).pc = 256) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by
    rw [hts]; exact holds_rel (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simp [Store.set_def]) hi)
  lk hp

/-- The lock is given a turnstile, and loses it: its own chain held. -/
theorem l_66 (hp : (s.cpu k).pc = 66) : Lvl (step prog s k v) := by
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") := outHolds (by rw [hp]; decide)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI h k ?_ (fun y _ hny => same_lts (fun e => hny (e ▸ hh)))
    (fun b _ hnw _ => Or.inl ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp],
      fun w e => lev_w (by qs) (by simpa [Store.set_def] using e) (by simp [Store.set_def])⟩)
  lk hp

theorem l_283 (hp : (s.cpu k).pc = 283) : Lvl (step prog s k v) := by
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") := holds_rel (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI h k ?_ (fun y _ hny => same_lts (fun e => hny (e ▸ hh)))
    (fun b _ hnw _ => Or.inl ⟨by simp [Store.set_def], by simp [Store.set_def],
      by simp [Win, lendingWin, raisedWin, hp],
      fun w e => lev_w (by qs) (by simpa [Store.set_def] using e) (by simp [Store.set_def])⟩)
  lk hp

/-- The blocker says its level: its window opens on its own lock. -/
theorem l_77 (hp : (s.cpu k).pc = 77) : Lvl (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  have hon : s.g "on" (k.val + 1) = 0 ∨ s.g "on" (k.val + 1) = (s.cpu k).l "l" := by
    by_cases e : s.g "on" (k.val + 1) = 0
    · exact Or.inl e
    · exact Or.inr (hA k e).2
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") := outHolds (by rw [hp]; decide)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI h k ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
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

theorem l_81 (hp : (s.cpu k).pc = 81) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

/-- The loop's head: its test is `tt`. -/
theorem l_82 (hp : (s.cpu k).pc = 82) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  simp only [↓reduceIte]
  lkeep hp

theorem l_84 (hp : (s.cpu k).pc = 84) : Lvl (step prog s k v) := by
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
theorem l_85 (hp : (s.cpu k).pc = 85) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro hq
  simp [upd_apply] at hq
  simpa [upd_apply] using hq

theorem l_87 (hp : (s.cpu k).pc = 87) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · have ho : (s.cpu k).l "o" = 0 := by simpa using hc
    lkeep hp
  · lkeep hp

theorem l_88 (hp : (s.cpu k).pc = 88) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hx : (s.cpu k).l "x" = (s.cpu k).l "l" := by simpa using hc
    refine Lvl.keep hI h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
    · lk hp
    · simp only [Win, lendingWin, raisedWin, hp] at hw
      refine Or.inl (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_, Or.inl hx⟩)
      show (s.cpu k).l "x" = b
      omega

/-- The hop's chain dropped at a free lock that lends to nobody. -/
theorem l_90 (hp : (s.cpu k).pc = 90) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hne := (hI.cpu k).xNe (by omega)
  have h0 := hk.inhNone (Or.inr (Or.inl (by omega)))
  step_simp hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "x") ?_
    (fun y _ => Same.of_eq (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
      (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
      (by funext w; simp [Store.set_def]) y)
    (holds_x (by omega)) (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simpa [Store.set_def] using h0) hi)
  lk hp

/-- The walk ends at a free lock that lends to nobody: its window
closes with nothing lent. -/
theorem l_93 (hp : (s.cpu k).pc = 93) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI h k ?_ (fun y _ _ => Same.of_eq rfl rfl rfl rfl rfl y)
    (fun b _ hnw hinh => Or.inl ?_)
  · lk hp
  · refine ⟨rfl, rfl, fun hw => ?_, fun w e => lev_w (by qs) e rfl⟩
    simp only [Win, lendingWin, raisedWin, hp] at hw
    have hx : (s.cpu k).l "x" = b ∧ (s.cpu k).l "x" = (s.cpu k).l "l" := by omega
    exact hinh (by
      rw [← hx.1]
      exact hk.inhNone (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hx.2⟩))))

theorem l_95 (hp : (s.cpu k).pc = 95) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

/-- No turnstile: no thread is enrolled on the lock. -/
theorem l_96 (hp : (s.cpu k).pc = 96) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqW (by omega)
  have hnone := none_enrolled hn hr hI hR (k := k) (holds_x (by omega))
    (show (95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 107) ∨ (259 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 272) ∨
      (301 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 314) by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "tq" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hnone (by rw [← htq]; exact h0) _
  · lkeep hp

theorem l_99 (hp : (s.cpu k).pc = 99) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _ w _
  simp [upd_apply]

theorem l_100 (hp : (s.cpu k).pc = 100) : Lvl (step prog s k v) := by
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
theorem l_101 (hp : (s.cpu k).pc = 101) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqW (by omega)
  have hs := hk.scanQ (Or.inl (by omega))
  have hnext := scan_next hn hr hI hR (k := k) (holds_x (by omega))
    (show (95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 107) ∨ (259 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 272) ∨
      (301 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 314) by omega) hs
  step_simp hp prog_eq
  lkeep hp
  intro _ hh
  have h0 : s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0 := by
    simpa [upd_apply] using hh
  simpa [upd_apply] using hnext (by rw [← htq]; exact h0)

theorem l_102 (hp : (s.cpu k).pc = 102) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have h0 : (s.cpu k).l "h" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hk.hZ hp h0

theorem l_103 (hp : (s.cpu k).pc = 103) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ (Or.inl (by omega))
  step_simp hp prog_eq
  lkeep hp

theorem l_105 (hp : (s.cpu k).pc = 105) : Lvl (step prog s k v) :=
  ((h.cpu k).dead (Or.inl hp)).elim

theorem l_312 (hp : (s.cpu k).pc = 312) : Lvl (step prog s k v) :=
  ((h.cpu k).dead (Or.inr hp)).elim

theorem l_106 (hp : (s.cpu k).pc = 106) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanQ1 hp
  step_simp hp prog_eq
  lkeep hp

theorem l_112 (hp : (s.cpu k).pc = 112) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_113 (hp : (s.cpu k).pc = 113) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have h0 := hk.okZ hp
  step_simp hp prog_eq
  lkeep hp

set_option hygiene false in
/-- lend_inherit's writes of the record inside the walk's window
(117, 118, 123): of the lock the walk stands at, its window open. -/
macro "lwin " hp:ident " with " sm:term : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact holds_x (by omega)
  have hk := h.cpu k
  step_simp $hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "ts") ?_ (fun y hy => $sm hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun hnw _ => absurd (by simp [Win, lendingWin, upd_apply, hts]) hnw)
  lk $hp))

theorem l_117 (hp : (s.cpu k).pc = 117) : Lvl (step prog s k v) := by
  lwin hp with same_tep
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_118 (hp : (s.cpu k).pc = 118) : Lvl (step prog s k v) := by
  lwin hp with same_inh

theorem l_123 (hp : (s.cpu k).pc = 123) : Lvl (step prog s k v) := by
  lwin hp with same_tep
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_120 (hp : (s.cpu k).pc = 120) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _; simp [upd_apply, hts]

theorem l_121 (hp : (s.cpu k).pc = 121) : Lvl (step prog s k v) := by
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

theorem l_127 (hp : (s.cpu k).pc = 127) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hT := hk.okT (Or.inr (Or.inl (by omega)))
  step_simp hp prog_eq
  lkeep hp

/-- The lend accepted: the walk's window closes at a scanned level. -/
theorem l_128 (hp : (s.cpu k).pc = 128) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hsc := hk.scanned (Or.inr (Or.inr (by omega)))
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have hok : (s.cpu k).l "ok" ≠ 0 := by simpa using hc
    have hT := hk.okT (Or.inr (Or.inr ⟨hp, hok⟩))
    refine Lvl.out hI h k ((s.cpu k).l "x") ?_ (fun y _ => Same.of_eq rfl rfl rfl rfl rfl y)
      (holds_x (by omega)) rfl rfl (fun b hb hw => by wino hp) (by qs)
      (fun _ _ => Or.inr fun w e => Nat.le_trans hT (hsc w e))
    lk hp

theorem l_129 (hp : (s.cpu k).pc = 129) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _; simp [upd_apply, hts]

theorem l_130 (hp : (s.cpu k).pc = 130) : Lvl (step prog s k v) := by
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
theorem l_131 (hp : (s.cpu k).pc = 131) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have h0 := hk.inhNone (Or.inr (Or.inr (Or.inr hp)))
  step_simp hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "x") ?_ (fun y _ => Same.of_eq rfl rfl rfl rfl rfl y)
    (holds_x (by omega)) rfl rfl (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd h0 hi)
  lk hp

/-- The waive: the window closes with nothing lent. -/
theorem l_134 (hp : (s.cpu k).pc = 134) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact holds_x (by omega)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ hi => absurd (by simp [Store.set_def]) hi)
  lk hp

set_option hygiene false in
/-- A level written to the record outside a window (146, 152 in the
walk): a scanned level. -/
macro "ltep " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact holds_x (by omega)
  have hk := h.cpu k
  have hsc := hk.scanned (Or.inr (Or.inr (by omega)))
  step_simp $hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "ts") ?_ (fun y hy => same_tep hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      simpa [Store.set_def] using hsc w e)
  lk $hp))

theorem l_146 (hp : (s.cpu k).pc = 146) : Lvl (step prog s k v) := by
  ltep hp
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_152 (hp : (s.cpu k).pc = 152) : Lvl (step prog s k v) := by
  ltep hp

/-- The record given an inheritor outside a window: at the level
just written, a scanned one. -/
theorem l_147 (hp : (s.cpu k).pc = 147) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact holds_x (by omega)
  have hk := h.cpu k
  have hsc := hk.scanned (Or.inr (Or.inr (by omega)))
  have hT := hk.tepP hp
  step_simp hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      have := Nat.le_trans hT (hsc w e)
      simpa [Store.set_def] using this)
  lk hp

/-- The move's store of the level: of a thread enrolled on the hop's
lock, whose chain is held; the raised window opens. -/
theorem l_212 (hp : (s.cpu k).pc = 212) : Lvl (step prog s k v) := by
  have hon := move_on (Concurrency.Turnstile2.inv_reach hn hr) hR k hp
  have hh : Holds (s.cpu k) ((s.cpu k).l "l2") :=
    Or.inr (Or.inl ⟨show (176 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 179) ∨
      (183 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 186) ∨
      (189 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 213) by omega, rfl⟩)
  have hk := h.cpu k
  step_simp hp prog_eq
  refine Lvl.wr hI h k ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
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

theorem l_213 (hp : (s.cpu k).pc = 213) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hne := (hI.cpu k).hopNe (Or.inr (Or.inr (by omega)))
  step_simp hp prog_eq
  lkeep hp
  intro _
  simpa [upd_apply] using hne

/-- The walk comes to stand at the lock it raised a sleeper of: the
raised window becomes the lending one. -/
theorem l_214 (hp : (s.cpu k).pc = 214) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  obtain ⟨hx, -⟩ := hk.xL2 hp
  step_simp hp prog_eq
  refine Lvl.keep hI h k rfl rfl rfl rfl rfl ?_ (fun b hw => ?_) (by qs)
  · lk hp
  · simp only [Win, lendingWin, raisedWin, hp] at hw
    refine Or.inl (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, ?_,
      Or.inr (Or.inl (by dsimp only; omega))⟩)
    show (s.cpu k).l "x" = b
    omega

/-- The pop's scan ends with a head: the best sleeper. -/
theorem l_265 (hp : (s.cpu k).pc = 265) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hbest := fun ht => pop_best_view hn hr hI hR k (Or.inl ⟨hp, ht⟩)
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have ht : (s.cpu k).l "t" ≠ 0 := by simpa using hc
    lkeep hp
    intro _
    exact hbest ht

/-- The pop's clear of the popped thread's `on` word: a thread that
was enrolled on the popper's lock. -/
theorem l_279 (hp : (s.cpu k).pc = 279) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  obtain ⟨hon, -⟩ := hk.popB (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "l") := holds_rel (by omega)
  step_simp hp prog_eq
  refine Lvl.wr hI h k ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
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

theorem l_302 (hp : (s.cpu k).pc = 302) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp

theorem l_303 (hp : (s.cpu k).pc = 303) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqR (by omega)
  have hnone := none_enrolled hn hr hI hR (k := k) (holds_rel (by omega))
    (show (95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 107) ∨ (259 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 272) ∨
      (301 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 314) by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "tq" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hnone (by rw [← htq]; exact h0) _
  · lkeep hp

theorem l_306 (hp : (s.cpu k).pc = 306) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  lkeep hp
  intro _ w _
  simp [upd_apply]

theorem l_307 (hp : (s.cpu k).pc = 307) : Lvl (step prog s k v) := by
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

theorem l_308 (hp : (s.cpu k).pc = 308) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have htq := hk.tqR (by omega)
  have hs := hk.scanRq (Or.inl (by omega))
  have hnext := scan_next hn hr hI hR (k := k) (holds_rel (by omega))
    (show (95 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 107) ∨ (259 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 272) ∨
      (301 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 314) by omega) hs
  step_simp hp prog_eq
  lkeep hp
  intro _ hh
  have h0 : s.g "head" ((s.cpu k).l "tq" * 4 + (s.cpu k).l "q") = 0 := by
    simpa [upd_apply] using hh
  simpa [upd_apply] using hnext (by rw [← htq]; exact h0)

theorem l_309 (hp : (s.cpu k).pc = 309) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  step_simp hp prog_eq
  split <;> rename_i hc
  · lkeep hp
  · have h0 : (s.cpu k).l "h" = 0 := by simpa using hc
    lkeep hp
    intro _
    exact hk.hZR hp h0

theorem l_310 (hp : (s.cpu k).pc = 310) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanRq (Or.inl (by omega))
  step_simp hp prog_eq
  lkeep hp

theorem l_313 (hp : (s.cpu k).pc = 313) : Lvl (step prog s k v) := by
  have hk := h.cpu k
  have hs := hk.scanR1 hp
  step_simp hp prog_eq
  lkeep hp

set_option hygiene false in
/-- A level written to the record by the release (323, 329): a
scanned level. -/
macro "ltepR " hp:ident : tactic => `(tactic| (
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact holds_rel (by omega)
  have hk := h.cpu k
  have hsc := hk.scannedR (Or.inr (Or.inr (by omega)))
  step_simp $hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "ts") ?_ (fun y hy => same_tep hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino $hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      simpa [Store.set_def] using hsc w e)
  lk $hp))

theorem l_323 (hp : (s.cpu k).pc = 323) : Lvl (step prog s k v) := by
  ltepR hp
  intro _; simp [Store.set_def, upd_apply, hts]

theorem l_329 (hp : (s.cpu k).pc = 329) : Lvl (step prog s k v) := by
  ltepR hp

/-- The release lends to the thread it popped: at the level just
written, the best remaining. -/
theorem l_324 (hp : (s.cpu k).pc = 324) : Lvl (step prog s k v) := by
  have hts := (hF.cpu k).tsRel (by omega)
  have hh : Holds (s.cpu k) ((s.cpu k).l "ts") := by rw [hts]; exact holds_rel (by omega)
  have hk := h.cpu k
  have hsc := hk.scannedR (Or.inr (Or.inr (by omega)))
  have hT := hk.tepR hp
  step_simp hp prog_eq
  refine Lvl.out hI h k ((s.cpu k).l "ts") ?_ (fun y hy => same_inh hy) hh
    (by funext w; simp [Store.set_def]) (by funext w; simp [Store.set_def])
    (fun b hb hw => by wino hp) (by qs)
    (fun _ _ => Or.inr fun w e => by
      rw [hts] at e ⊢
      have := Nat.le_trans hT (hsc w e)
      simpa [Store.set_def] using this)
  lk hp

end Cases

/-! ## Every step, every reachable state -/

theorem lvl_step (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2) (hI : Inv s)
    (hF : FInv s) (hPop : Popped s) (hA : AsleepAbove s) (h : Lvl s) (k : Fin n) (v : Nat) :
    Lvl (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h
  have hN : (s.cpu k).pc < 351 := by omega
  cases hx : lPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblL hN hx
    rw [← progL.2] at hi
    exact neutral_l hI h hi ho
  | true =>
    simp only [lPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp
    · exact l_38 hn hr hR hI hF hPop hA h k v hp
    · exact l_47 hn hr hR hI hF hPop hA h k v hp
    · exact l_66 hn hr hR hI hF hPop hA h k v hp
    · exact l_77 hn hr hR hI hF hPop hA h k v hp
    · exact l_81 hn hr hR hI hF hPop hA h k v hp
    · exact l_82 hn hr hR hI hF hPop hA h k v hp
    · exact l_84 hn hr hR hI hF hPop hA h k v hp
    · exact l_85 hn hr hR hI hF hPop hA h k v hp
    · exact l_87 hn hr hR hI hF hPop hA h k v hp
    · exact l_88 hn hr hR hI hF hPop hA h k v hp
    · exact l_90 hn hr hR hI hF hPop hA h k v hp
    · exact l_93 hn hr hR hI hF hPop hA h k v hp
    · exact l_95 hn hr hR hI hF hPop hA h k v hp
    · exact l_96 hn hr hR hI hF hPop hA h k v hp
    · exact l_99 hn hr hR hI hF hPop hA h k v hp
    · exact l_100 hn hr hR hI hF hPop hA h k v hp
    · exact l_101 hn hr hR hI hF hPop hA h k v hp
    · exact l_102 hn hr hR hI hF hPop hA h k v hp
    · exact l_103 hn hr hR hI hF hPop hA h k v hp
    · exact l_105 hn hr hR hI hF hPop hA h k v hp
    · exact l_106 hn hr hR hI hF hPop hA h k v hp
    · exact l_112 hn hr hR hI hF hPop hA h k v hp
    · exact l_113 hn hr hR hI hF hPop hA h k v hp
    · exact l_117 hn hr hR hI hF hPop hA h k v hp
    · exact l_118 hn hr hR hI hF hPop hA h k v hp
    · exact l_120 hn hr hR hI hF hPop hA h k v hp
    · exact l_121 hn hr hR hI hF hPop hA h k v hp
    · exact l_123 hn hr hR hI hF hPop hA h k v hp
    · exact l_127 hn hr hR hI hF hPop hA h k v hp
    · exact l_128 hn hr hR hI hF hPop hA h k v hp
    · exact l_129 hn hr hR hI hF hPop hA h k v hp
    · exact l_130 hn hr hR hI hF hPop hA h k v hp
    · exact l_131 hn hr hR hI hF hPop hA h k v hp
    · exact l_134 hn hr hR hI hF hPop hA h k v hp
    · exact l_146 hn hr hR hI hF hPop hA h k v hp
    · exact l_147 hn hr hR hI hF hPop hA h k v hp
    · exact l_152 hn hr hR hI hF hPop hA h k v hp
    · exact l_212 hn hr hR hI hF hPop hA h k v hp
    · exact l_213 hn hr hR hI hF hPop hA h k v hp
    · exact l_214 hn hr hR hI hF hPop hA h k v hp
    · exact l_256 hn hr hR hI hF hPop hA h k v hp
    · exact l_265 hn hr hR hI hF hPop hA h k v hp
    · exact l_279 hn hr hR hI hF hPop hA h k v hp
    · exact l_283 hn hr hR hI hF hPop hA h k v hp
    · exact l_302 hn hr hR hI hF hPop hA h k v hp
    · exact l_303 hn hr hR hI hF hPop hA h k v hp
    · exact l_306 hn hr hR hI hF hPop hA h k v hp
    · exact l_307 hn hr hR hI hF hPop hA h k v hp
    · exact l_308 hn hr hR hI hF hPop hA h k v hp
    · exact l_309 hn hr hR hI hF hPop hA h k v hp
    · exact l_310 hn hr hR hI hF hPop hA h k v hp
    · exact l_312 hn hr hR hI hF hPop hA h k v hp
    · exact l_313 hn hr hR hI hF hPop hA h k v hp
    · exact l_323 hn hr hR hI hF hPop hA h k v hp
    · exact l_324 hn hr hR hI hF hPop hA h k v hp
    · exact l_329 hn hr hR hI hF hPop hA h k v hp

theorem lvl_init : Lvl (init n) where
  cpu := fun c => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro hq <;> simp [init] at hq
  lev := fun b _ _ hinh => absurd rfl hinh

/-- **The levels' invariant, of every reachable state.** -/
theorem lvl_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    Lvl s := by
  induction h with
  | refl => exact lvl_init
  | next i v hr ih =>
    obtain ⟨hI, -, s2, hr2, hR⟩ := vinv_reach hn hr
    exact lvl_step hn hr2 hR hI (finv_reach hn hr) (popped hn hr) (asleep_above hn hr) ih i v

/-! ## The theorems -/

/-- **A record lends at least every sleeper's level.** Of every
reachable state, of every lock `b` that lends with neither window
open on it, and every thread enrolled on `b` past its store of
`tpri` (lend_walk2_level.lean's `level_covers`). -/
theorem level_covers (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0)
    (hw : ∀ c : Fin n, ¬ lendingWin (s.cpu c) b ∧ ¬ raisedWin (s.cpu c) b)
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hq : 78 ≤ (s.cpu k).pc) : s.g "tepri" b ≤ s.g "tpri" (k.val + 1) := by
  have hpc := (asleep_above hn h k (by rw [hon]; exact hb)).1
  exact (lvl_reach hn h).lev b hb (fun c hc => hc.elim (hw c).1 (hw c).2) hl k hon ⟨hq, hpc.2⟩

/-- Both windows are inside `b`'s chain section. -/
theorem win_holds (hL : Lvl s) (c : Fin n) (b : Nat) (hw : Win (s.cpu c) b) :
    Holds (s.cpu c) b := by
  rcases hw with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3⟩
  · rw [← h3]
    exact outHolds (show (30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33) ∨
      (37 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218) by omega)
  · rw [← h3]
    by_cases e : (s.cpu c).l "x" = (s.cpu c).l "l"
    · rw [e]
      exact outHolds (show (30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33) ∨
        (37 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 218) by omega)
    · exact hopHolds (show (s.cpu c).pc = 214 ∨ (82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 90) ∨
        (95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 162) by omega) e
  · rw [← h3]
    by_cases e : (s.cpu c).pc = 213
    · exact Or.inr (Or.inl ⟨show (176 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 179) ∨
        (183 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 186) ∨
        (189 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 213) by omega, rfl⟩)
    · have e4 : (s.cpu c).pc = 214 := by omega
      obtain ⟨hx, hne⟩ := (hL.cpu c).xL2 e4
      rw [← hx]
      exact hopHolds (show (s.cpu c).pc = 214 ∨ (82 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 90) ∨
        (95 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 162) by omega) hne

/-- **With no chain lock held on `b`**, a record of `b` that lends,
lends at least every sleeper's level (lend_walk2_level.lean's
`level_quiet`). -/
theorem level_quiet (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) b)
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 78 ≤ (s.cpu k).pc) : s.g "tepri" b ≤ s.g "tpri" (k.val + 1) := by
  have hL := lvl_reach hn h
  exact level_covers hn h b hb (fun c =>
    ⟨fun hw => hq c (win_holds hL c b (Or.inl hw)),
     fun hw => hq c (win_holds hL c b (Or.inr hw))⟩) hl k hon hlo

/-- **A release pops the best sleeper.** From the end of the pop's
scan with a head read (265) to the clear of the popped thread's `on`
word (279), the thread found is enrolled on the lock and says a
level at least as good as every thread's enrolled on it
(lend_walk2_level.lean's `pop_takes_best`). -/
theorem pop_takes_best (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) (c : Fin n)
    (hp : ((s.cpu c).pc = 265 ∧ (s.cpu c).l "t" ≠ 0) ∨
      (269 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 279)) :
    s.g "on" ((s.cpu c).l "t") = (s.cpu c).l "l" ∧
    ∀ w, s.g "on" w = (s.cpu c).l "l" → s.g "tpri" ((s.cpu c).l "t") ≤ s.g "tpri" w := by
  rcases hp with hp | hp
  · obtain ⟨hI, -, s2, hr2, hR⟩ := vinv_reach hn h
    exact pop_best_view hn hr2 hI hR c (Or.inl hp)
  · exact ((lvl_reach hn h).cpu c).popB hp

/-- **The level a walk is about to lend is scanned**: from the end
of `turnstile_best` to the last write of the record (108 to 152),
`p` is at least as good as the level of every thread enrolled on
the lock the walk stands at. -/
theorem walk_scanned (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) (c : Fin n) (hp : 108 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 152) :
    ∀ w, s.g "on" w = (s.cpu c).l "x" → (s.cpu c).l "p" ≤ s.g "tpri" w :=
  ((lvl_reach hn h).cpu c).scanned (Or.inr (Or.inr hp))

/-- The same of the release, of the threads that remain after its
pop (315 to 329). -/
theorem release_scanned (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : Reach prog (init n) s) (c : Fin n) (hp : 315 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 329) :
    ∀ w, s.g "on" w = (s.cpu c).l "l" → (s.cpu c).l "p" ≤ s.g "tpri" w :=
  ((lvl_reach hn h).cpu c).scannedR (Or.inr (Or.inr hp))

/-! ## Under x86-TSO -/

section tso
variable {T : SysT n}

/-- The same of the drained view of every state the listing reaches
under x86-TSO (concurrency/lendlock_tso.lean's `sc_to_tso`). -/
theorem lvl_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : ReachT prog (initT n) T) :
    Lvl T.view := sc_to_tso hn (fun _ hs => lvl_reach hn hs) h

theorem level_covers_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (hb : b ≠ 0)
    (hw : ∀ c : Fin n, ¬ lendingWin (T.view.cpu c) b ∧ ¬ raisedWin (T.view.cpu c) b)
    (hl : T.view.g "inh" b ≠ 0) (k : Fin n) (hon : T.view.g "on" (k.val + 1) = b)
    (hq : 78 ≤ (T.view.cpu k).pc) : T.view.g "tepri" b ≤ T.view.g "tpri" (k.val + 1) :=
  level_covers hn (lendlock_view_tso hn h) b hb hw hl k hon hq

theorem level_quiet_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Holds (T.view.cpu c) b)
    (hl : T.view.g "inh" b ≠ 0) (k : Fin n) (hon : T.view.g "on" (k.val + 1) = b)
    (hlo : 78 ≤ (T.view.cpu k).pc) : T.view.g "tepri" b ≤ T.view.g "tpri" (k.val + 1) :=
  level_quiet hn (lendlock_view_tso hn h) b hb hq hl k hon hlo

theorem pop_takes_best_tso (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : ((T.view.cpu c).pc = 265 ∧ (T.view.cpu c).l "t" ≠ 0) ∨
      (269 ≤ (T.view.cpu c).pc ∧ (T.view.cpu c).pc ≤ 279)) :
    T.view.g "on" ((T.view.cpu c).l "t") = (T.view.cpu c).l "l" ∧
    ∀ w, T.view.g "on" w = (T.view.cpu c).l "l" →
      T.view.g "tpri" ((T.view.cpu c).l "t") ≤ T.view.g "tpri" w :=
  pop_takes_best hn (lendlock_view_tso hn h) c hp

end tso

/-- info: 'Concurrency.LendLock.lvl_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lvl_reach

/-- info: 'Concurrency.LendLock.level_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_covers

/-- info: 'Concurrency.LendLock.level_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_quiet

/-- info: 'Concurrency.LendLock.pop_takes_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_takes_best

end Concurrency.LendLock
