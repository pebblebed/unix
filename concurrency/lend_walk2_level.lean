-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_cover

/-!
# concurrency/lend_walk2_level.lean

The level a turnstile lends, against the levels of its sleepers: a
fourth invariant of lend_walk2.lean's program, `Lvl`, beside `Inv`,
`Cov` and `Cnt`, proved with the first two (`reach3`).

A level is better when its number is lower. A thread `w` asleep on
lock `b` (`on[w] = b`, its CPU at pcs 58 to 174, its level `tpri[w]`
written) is queued at `tpri[w]`; the lock's turnstile lends its
inheritor `inh[b]` the level `tepri[b]`. The clause (`Lev`,
`level_covers`): a turnstile that lends, lends at least every
sleeper's level, `tepri[b] ≤ tpri[w]`, except while a CPU is in one
of two windows for `b`, both inside b's chain lock section. They are
the two that concurrency/lend_walk2_sim.py's runs left (PLAN.md,
B1's w3):

  `lendingWin`  a CPU holding b's chain at pc 58 with `l = b`, or at
                59 to 109 with `x = b`: a blocker or a walker that
                has not finished lending at `b`
  `raisedWin`   a walker at 163 to 164 with `l2 = b`: it has raised
                a sleeper of `b` and not yet lent at `b`

No chain lock held on `b` closes both (`level_quiet`).

Why it holds, which is what the per-CPU clauses `LevOK` say:

  the scans     `turnstile_best` in the walk (pcs 72 to 82) and in
                the release (221 to 231) leaves `p` at or better
                than the level of every thread enrolled on the lock,
                and that stands until the level is lent (to pc 127,
                to 248): `Scanned`, with the loops' invariants. A
                turnstile is given an inheritor only at a level so
                scanned (pcs 93 and 122, 242), or raised to one (98,
                247); and at 93 and 98 the window is still open.
  the frame     under a lock's chain lock the threads enrolled on it
                and their levels are as the holder left them: a
                thread enrols holding its lock's chain (pc 33), is
                taken off by a pop under it (217) and clears a word
                already clear when it wakes (174); `tpri[w]` is
                written by `w` holding the chain of the lock it
                enrols on (57) and by a walker holding the chain of
                the lock `w` sleeps on (162, after the check at 150
                and 151 that `on[o]` is still `l2`: `oOn`). So
                another CPU's step leaves `Scanned` standing
                (`LevOK.frame`, by `Chains.one`).
  the windows   a window closes with the turnstile lending to nobody
                (the walk found the lock free and no inheritor,
                `inhNone`; the refused path's lend_waive), or at a
                scanned level (pc 103 with the lend accepted).

The pop's scan (pcs 204 to 215) has its invariant here too, though
`Lev` does not need it: the thread a release pops is queued at least
as well as every thread enrolled on the lock (`pop_takes_best`).

Under x86-TSO the same, the program having no plain store
(`level_covers_tso`, `pop_takes_best_tso`).

Not proved here: that a lock with sleepers and no section open has a
turnstile that lends at all (PLAN.md, B1's w5).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Base
open Model

variable {n : Nat} {s : Sys n}

/-! ## The clause and its windows -/

/-- Every thread below `lim` enrolled on lock `b` is queued at level
`p` or worse. -/
def Scanned (on tp : Nat → Nat) (b p lim : Nat) : Prop :=
  ∀ w, 1 ≤ w → w < lim → on w = b → p ≤ tp w

/-- A blocker or a walker holding b's chain that has not finished
lending at `b`. The last conjunct is that the chain is held: a walk
standing at a lock that is not its own has let it go at 68 to 71
(`lendingWin_iff`). -/
def lendingWin (c : Cpu) (b : Nat) : Prop :=
  (c.pc = 58 ∧ c.l "l" = b) ∨
  (59 ≤ c.pc ∧ c.pc ≤ 109 ∧ c.l "x" = b ∧ (c.l "x" = c.l "l" ∨ c.pc ≤ 67 ∨ 72 ≤ c.pc))

/-- A walker that has raised a sleeper of `b` and not yet lent at `b`. -/
def raisedWin (c : Cpu) (b : Nat) : Prop := 163 ≤ c.pc ∧ c.pc ≤ 164 ∧ c.l "l2" = b

def Win (c : Cpu) (b : Nat) : Prop := lendingWin c b ∨ raisedWin c b

/-- The window as lend_walk2_sim.py states it. -/
theorem lendingWin_iff (c : Cpu) (b : Nat) :
    lendingWin c b ↔
      Holds c b ∧ ((c.pc = 58 ∧ c.l "l" = b) ∨ (59 ≤ c.pc ∧ c.pc ≤ 109 ∧ c.l "x" = b)) := by
  unfold lendingWin Holds outer rel hopNew hopOld
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨Or.inl ⟨Or.inl (Or.inr (by omega)), h2.symm⟩, Or.inl ⟨h1, h2⟩⟩
    · refine ⟨?_, Or.inr ⟨h1, h2, h3⟩⟩
      by_cases e : c.l "x" = c.l "l"
      · exact Or.inl ⟨Or.inl (Or.inr (by omega)), by rw [← h3, e]⟩
      · exact Or.inr (Or.inr ⟨⟨by omega, e⟩, h3.symm⟩)
  · rintro ⟨hh, (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)⟩
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨h1, h2, h3, ?_⟩
      by_cases e : c.l "x" = c.l "l"
      · exact Or.inl e
      · rcases hh with ⟨_, hb⟩ | ⟨hn, _⟩ | ⟨⟨hp, _⟩, _⟩
        · exact absurd (h3.trans hb) e
        · omega
        · omega

/-- The level clause: a turnstile that lends, with no window open on
its lock, lends at least every sleeper's level. -/
def Lev {n : Nat} (s : Sys n) : Prop :=
  ∀ b, b ≠ 0 → (∀ c, ¬ Win (s.cpu c) b) → s.g "inh" b ≠ 0 →
    ∀ k : Fin n, s.g "on" (k.val + 1) = b → 58 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 174 →
      s.g "tepri" b ≤ s.g "tpri" (k.val + 1)

/-- What a CPU knows of the threads enrolled on the lock it scans or
has scanned, by pc. `on`, `tp` and `inh` are the `on`, `tpri` and
`inh` words. -/
structure LevOK (on tp inh : Nat → Nat) (c : Cpu) : Prop where
  /-- The walk's `turnstile_best`, and its result to the lend. -/
  scanW : ((73 ≤ c.pc ∧ c.pc ≤ 78) ∨ c.pc = 82) → Scanned on tp (c.l "x") (c.l "p") (c.l "w")
  scanW1 : (79 ≤ c.pc ∧ c.pc ≤ 81) → Scanned on tp (c.l "x") (c.l "p") (c.l "w" + 1)
  scanned : (83 ≤ c.pc ∧ c.pc ≤ 127) → Scanned on tp (c.l "x") (c.l "p") 5
  mW : c.pc = 75 → on (c.l "w") = c.l "x" → c.l "m" = c.l "x"
  qW : (77 ≤ c.pc ∧ c.pc ≤ 78) → on (c.l "w") = c.l "x" → c.l "q" ≤ tp (c.l "w")
  /-- A free lock whose inheritor was read as nobody lends to nobody. -/
  inhNone : ((63 ≤ c.pc ∧ c.pc ≤ 64 ∧ c.l "o" = 0) ∨ (65 ≤ c.pc ∧ c.pc ≤ 67) ∨
    (c.pc = 70 ∧ c.l "x" = c.l "l")) → inh (c.l "x") = 0
  /-- The sleeper a walk raises is asleep on the hop's lock. -/
  oOn : ((c.pc = 151 ∧ c.l "m" = c.l "l2") ∨ (156 ≤ c.pc ∧ c.pc ≤ 158) ∨ c.pc = 162) →
    on (c.l "o") = c.l "l2"
  xL2 : c.pc = 164 → c.l "x" = c.l "l2"
  /-- The level read of the sleeper a walk is about to raise. -/
  qO : (c.pc = 157 ∨ c.pc = 158 ∨ c.pc = 162) → c.l "q" = tp (c.l "o")
  pLtQ : (c.pc = 158 ∨ c.pc = 162) → c.l "p" < c.l "q"
  /-- A hop dropped: the walk stood at a lock that is not its own. -/
  xNe2 : (68 ≤ c.pc ∧ c.pc ≤ 69) → c.l "x" ≠ c.l "l"
  /-- The release's `turnstile_best`. -/
  scanR : ((222 ≤ c.pc ∧ c.pc ≤ 227) ∨ c.pc = 231) → Scanned on tp (c.l "l") (c.l "p") (c.l "w")
  scanR1 : (228 ≤ c.pc ∧ c.pc ≤ 230) → Scanned on tp (c.l "l") (c.l "p") (c.l "w" + 1)
  scannedR : (232 ≤ c.pc ∧ c.pc ≤ 248) → Scanned on tp (c.l "l") (c.l "p") 5
  mR : c.pc = 224 → on (c.l "w") = c.l "l" → c.l "m" = c.l "l"
  qR : (226 ≤ c.pc ∧ c.pc ≤ 227) → on (c.l "w") = c.l "l" → c.l "q" ≤ tp (c.l "w")
  qLtR : c.pc = 227 → c.l "q" < c.l "p"
  /-- The pop's scan: `bq` is the best level so far and `wk` has it. -/
  wk0 : (203 ≤ c.pc ∧ c.pc ≤ 204) → c.l "wk" = 0
  popW : ((205 ≤ c.pc ∧ c.pc ≤ 210) ∨ c.pc = 215) → Scanned on tp (c.l "l") (c.l "bq") (c.l "w")
  popW1 : (211 ≤ c.pc ∧ c.pc ≤ 214) → Scanned on tp (c.l "l") (c.l "bq") (c.l "w" + 1)
  popped : (216 ≤ c.pc ∧ c.pc ≤ 217) → Scanned on tp (c.l "l") (c.l "bq") 5
  wkBq : ((205 ≤ c.pc ∧ c.pc ≤ 210) ∨ (212 ≤ c.pc ∧ c.pc ≤ 217)) → c.l "wk" ≠ 0 →
    tp (c.l "wk") = c.l "bq"
  mP : c.pc = 207 → on (c.l "w") = c.l "l" → c.l "m" = c.l "l"
  qP : (209 ≤ c.pc ∧ c.pc ≤ 211) → c.l "q" = tp (c.l "w")
  qLtP : c.pc = 210 → c.l "q" < c.l "bq"
  bqQ : c.pc = 211 → c.l "bq" = c.l "q"

structure Lvl {n : Nat} (s : Sys n) : Prop where
  cpu : ∀ c, LevOK (s.g "on") (s.g "tpri") (s.g "inh") (s.cpu c)
  lev : Lev s

/-! ## The frame -/

theorem holds_pos {g : Store} {c : Cpu} (h : CpuOK g c) {y : Nat} (hy : Holds c y) : y ≠ 0 := by
  unfold Holds outer rel hopNew hopOld at hy
  rcases hy with ⟨hp | hp, e⟩ | ⟨hp, e⟩ | ⟨⟨hp, _⟩, e⟩
  · have := h.lRange (by omega) (by omega); omega
  · have := h.relL (by omega); omega
  · have := h.l2Pos (by omega); omega
  · have h1 := h.xAbove (by omega)
    have h2 := h.lRange (by omega) (by omega)
    omega

theorem holds_x59 {c : Cpu} (h : 59 ≤ c.pc ∧ c.pc ≤ 67) : Holds c (c.l "x") := by
  by_cases e : c.l "x" = c.l "l"
  · exact Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), e⟩
  · exact Or.inr (Or.inr ⟨⟨Or.inr (Or.inl ⟨by omega, by omega⟩), e⟩, rfl⟩)

theorem holds_l2 {c : Cpu} (h : (150 ≤ c.pc ∧ c.pc ≤ 152) ∨ (156 ≤ c.pc ∧ c.pc ≤ 159) ∨ c.pc = 162 ∨
    c.pc = 163) : Holds c (c.l "l2") := Or.inr (Or.inl ⟨h, rfl⟩)

theorem Scanned.frame {on tp on' tp' : Nat → Nat} {b p lim : Nat} (h : Scanned on tp b p lim)
    (hf : ∀ w, (on' w = b ↔ on w = b) ∧ (on w = b → tp' w = tp w)) : Scanned on' tp' b p lim :=
  fun w h1 h2 e => by
    have e' := (hf w).1.1 e
    rw [(hf w).2 e']; exact h w h1 h2 e'

/-- A CPU's clauses across a write by another: under a chain lock it
holds, the lock's inheritor, the threads enrolled on the lock and
their levels are as they were. -/
theorem LevOK.frame {g g' : Store} {c : Cpu} (h : LevOK (g "on") (g "tpri") (g "inh") c)
    (hc : CpuOK g c)
    (hf : ∀ y, Holds c y → y ≠ 0 → g' "inh" y = g "inh" y ∧
      ∀ w, (g' "on" w = y ↔ g "on" w = y) ∧ (g "on" w = y → g' "tpri" w = g "tpri" w)) :
    LevOK (g' "on") (g' "tpri") (g' "inh") c := by
  have hx : Holds c (c.l "x") →
      g' "inh" (c.l "x") = g "inh" (c.l "x") ∧ ∀ w, (g' "on" w = c.l "x" ↔ g "on" w = c.l "x") ∧
        (g "on" w = c.l "x" → g' "tpri" w = g "tpri" w) := fun hh => hf _ hh (holds_pos hc hh)
  have hl : (192 ≤ c.pc ∧ c.pc ≤ 255) →
      ∀ w, (g' "on" w = c.l "l" ↔ g "on" w = c.l "l") ∧
        (g "on" w = c.l "l" → g' "tpri" w = g "tpri" w) := fun a =>
    (hf _ (holds_rel a) (holds_pos hc (holds_rel a))).2
  have h2 : ((150 ≤ c.pc ∧ c.pc ≤ 152) ∨ (156 ≤ c.pc ∧ c.pc ≤ 159) ∨ c.pc = 162 ∨ c.pc = 163) →
      ∀ w, (g' "on" w = c.l "l2" ↔ g "on" w = c.l "l2") := fun a w =>
    ((hf _ (holds_l2 a) (holds_pos hc (holds_l2 a))).2 w).1
  constructor
  · intro hp; exact (h.scanW hp).frame (hx (holds_x (by omega))).2
  · intro hp; exact (h.scanW1 hp).frame (hx (holds_x (by omega))).2
  · intro hp; exact (h.scanned hp).frame (hx (holds_x (by omega))).2
  · intro hp e; exact h.mW hp (((hx (holds_x (by omega))).2 _).1.1 e)
  · intro hp e
    have a := (hx (holds_x (by omega))).2 (c.l "w")
    have e' := a.1.1 e
    rw [a.2 e']; exact h.qW hp e'
  · intro hp
    have hh : Holds c (c.l "x") := by
      rcases hp with a | a | a
      · exact holds_x59 (by omega)
      · exact holds_x59 (by omega)
      · exact Or.inl ⟨Or.inl (Or.inr (by omega)), a.2⟩
    rw [(hx hh).1]; exact h.inhNone hp
  · intro hp
    exact (h2 (by omega) _).2 (h.oOn hp)
  · exact h.xL2
  · intro hp
    have e := h.oOn (by omega)
    rw [((hf _ (holds_l2 (by omega)) (holds_pos hc (holds_l2 (by omega)))).2 _).2 e]
    exact h.qO hp
  · exact h.pLtQ
  · exact h.xNe2
  · intro hp; exact (h.scanR hp).frame (hl (by omega))
  · intro hp; exact (h.scanR1 hp).frame (hl (by omega))
  · intro hp; exact (h.scannedR hp).frame (hl (by omega))
  · intro hp e; exact h.mR hp ((hl (by omega) _).1.1 e)
  · intro hp e
    have a := hl (by omega) (c.l "w")
    have e' := a.1.1 e
    rw [a.2 e']; exact h.qR hp e'
  · exact h.qLtR
  · exact h.wk0
  · intro hp; exact (h.popW hp).frame (hl (by omega))
  · intro hp; exact (h.popW1 hp).frame (hl (by omega))
  · intro hp; exact (h.popped hp).frame (hl (by omega))
  · intro hp hw
    have e := hc.wkOn (by omega) hw
    rw [(hl (by omega) _).2 e]; exact h.wkBq hp hw
  · intro hp e; exact h.mP hp ((hl (by omega) _).1.1 e)
  · intro hp
    have e := hc.mOn (by omega)
    rw [(hl (by omega) _).2 e]; exact h.qP hp
  · exact h.qLtP
  · exact h.bqQ

/-! ## Assembling a step -/

/-- The invariant after a step of CPU `k`, from its parts: the
stepping CPU's clauses; that the step leaves alone the inheritor, the
enrolment and the levels of every lock whose chain `k` does not hold;
and of each lock that has no window of `k` open after the step and
lends, that the step changed nothing the clause reads and closed no
window, or that every thread enrolled on it is queued no better than
what is lent. -/
theorem Lvl.wr (hI : Inv s) (h : Lvl s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hc : LevOK (g' "on") (g' "tpri") (g' "inh") c')
    (hfr : ∀ y, y ≠ 0 → ¬ Holds (s.cpu k) y → g' "inh" y = s.g "inh" y ∧
      ∀ w, (g' "on" w = y ↔ s.g "on" w = y) ∧ (s.g "on" w = y → g' "tpri" w = s.g "tpri" w))
    (hlev : ∀ b, b ≠ 0 → ¬ Win c' b → g' "inh" b ≠ 0 →
      (g' "inh" b = s.g "inh" b ∧ g' "tepri" b = s.g "tepri" b ∧ ¬ Win (s.cpu k) b ∧
        ∀ w, g' "on" w = b → (w = k.val + 1 ∧ ¬ (58 ≤ c'.pc ∧ c'.pc ≤ 174)) ∨
          (s.g "on" w = b ∧ g' "tpri" w = s.g "tpri" w ∧
            (w = k.val + 1 → 58 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 174))) ∨
      (∀ w, 1 ≤ w → w < 5 → g' "on" w = b → g' "tepri" b ≤ g' "tpri" w)) :
    Lvl { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun c => ?_, fun b hb hnw hinh j hj hlo hhi => ?_⟩
  · show LevOK (g' "on") (g' "tpri") (g' "inh") (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hc
    · rw [upd_ne _ _ _ _ e]
      exact (h.cpu c).frame (hI.cpu c) (fun y hy hy0 =>
        hfr y hy0 (fun hk => e (hI.chains.one c k y hy hk)))
  · replace hnw : ∀ c, ¬ Win (upd s.cpu k c' c) b := hnw
    replace hinh : g' "inh" b ≠ 0 := hinh
    replace hj : g' "on" (j.val + 1) = b := hj
    replace hlo : 58 ≤ (upd s.cpu k c' j).pc := hlo
    replace hhi : (upd s.cpu k c' j).pc ≤ 174 := hhi
    show g' "tepri" b ≤ g' "tpri" (j.val + 1)
    have hnk : ¬ Win c' b := by have := hnw k; rwa [upd_same] at this
    rcases hlev b hb hnk hinh with ⟨e1, e2, e3, e4⟩ | d
    · rcases e4 _ hj with ⟨f0, f1⟩ | ⟨f1, f2, f3⟩
      · have e : j = k := Fin.ext (by omega)
        rw [e, upd_same] at hlo hhi
        exact absurd ⟨hlo, hhi⟩ f1
      rw [e2, f2]
      refine h.lev b hb (fun c hw => ?_) (by rw [← e1]; exact hinh) j f1 ?_ ?_
      · by_cases e : c = k
        · rw [e] at hw; exact e3 hw
        · have := hnw c; rw [upd_ne _ _ _ _ e] at this; exact this hw
      · by_cases e : j = k
        · rw [e]; exact (f3 (by rw [e])).1
        · rw [upd_ne _ _ _ _ e] at hlo; exact hlo
      · by_cases e : j = k
        · rw [e]; exact (f3 (by rw [e])).2
        · rw [upd_ne _ _ _ _ e] at hhi; exact hhi
    · have := hI.small
      have := j.isLt
      unfold NTHREADS at *
      exact d _ (by omega) (by omega) hj

/-- A step that writes none of the four words and closes no window. -/
theorem Lvl.keep (hI : Inv s) (h : Lvl s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hon : g' "on" = s.g "on") (htp : g' "tpri" = s.g "tpri")
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hc : LevOK (s.g "on") (s.g "tpri") (s.g "inh") c')
    (hw : ∀ b, Win (s.cpu k) b → Win c' b)
    (hs : 58 ≤ c'.pc → c'.pc ≤ 174 → 58 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 174) :
    Lvl { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine Lvl.wr hI h k c' g' (by rw [hon, htp, hi]; exact hc)
    (fun y _ _ => by rw [hon, htp, hi]; exact ⟨rfl, fun w => ⟨Iff.rfl, fun _ => rfl⟩⟩)
    (fun b _ hnw _ => Or.inl ?_)
  rw [hon, htp, hi, ht]
  refine ⟨rfl, rfl, fun a => hnw (hw b a), fun w e => ?_⟩
  by_cases ew : w = k.val + 1
  · by_cases hr : 58 ≤ c'.pc ∧ c'.pc ≤ 174
    · exact Or.inr ⟨e, rfl, fun _ => hs hr.1 hr.2⟩
    · exact Or.inl ⟨ew, hr⟩
  · exact Or.inr ⟨e, rfl, fun e' => absurd e' ew⟩


/-- One thread's part of `Lvl.wr`'s unchanged case, from what the
step does to the stepping CPU's pc. -/
theorem lev_w {k : Fin n} {c' : Cpu} {w : Nat} {P Q : Prop}
    (hs : 58 ≤ c'.pc → c'.pc ≤ 174 → 58 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 174) (h1 : P) (h2 : Q) :
    (w = k.val + 1 ∧ ¬ (58 ≤ c'.pc ∧ c'.pc ≤ 174)) ∨
      (P ∧ Q ∧ (w = k.val + 1 → 58 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 174)) := by
  by_cases ew : w = k.val + 1
  · by_cases hr : 58 ≤ c'.pc ∧ c'.pc ≤ 174
    · exact Or.inr ⟨h1, h2, fun _ => hs hr.1 hr.2⟩
    · exact Or.inl ⟨ew, hr⟩
  · exact Or.inr ⟨h1, h2, fun e' => absurd e' ew⟩

/-! ## The closers -/

/-- A store to one name leaves the others' words alone, as functions. -/
theorem Store.set_other (g : Store) (nm : String) (i v : Nat) (nm' : String) (h : nm' ≠ nm) :
    g.set nm i v nm' = g nm' := by
  funext j; simp [Store.set_def, h]

set_option hygiene false in
macro "lv_close " hp:ident : tactic => `(tactic| (
  constructor
  all_goals (first
      | (simp [upd_apply, Store.set_def, $hp:ident]; done)
      | (simp [upd_apply, Store.set_def, $hp:ident] <;> omega)
      | (have hf := hk.scanW; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.scanW1; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.scanned; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.mW; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.qW; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.inhNone; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.oOn; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.qO; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.pLtQ; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.xL2; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.xNe2; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.scanR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.scanR1; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.scannedR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.mR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.qR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.qLtR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.wk0; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.popW; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.popW1; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.popped; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.wkBq; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.mP; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.qP; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.qLtP; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.bqQ; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | skip)))

set_option hygiene false in
macro "win_c " hp:ident : tactic => `(tactic| (
  intro b hw
  simp [Win, lendingWin, raisedWin, $hp:ident, upd_apply] at hw ⊢ <;>
    first | exact hw | omega | (simp [hw]; done)))

set_option hygiene false in
macro "lv_fin " hp:ident : tactic => `(tactic| (
  refine Lvl.keep hI h k _ _ (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def])) ?_
    (by first | (simp [Win, lendingWin, raisedWin, $hp:ident, upd_apply]; done) | win_c $hp)
    (by simp [$hp:ident, upd_apply])
  lv_close $hp))

set_option hygiene false in
macro "lv_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog0_eq
  lv_fin $hp))

set_option hygiene false in
macro "lb_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog0_eq
  split <;> rename_i hc))

/-- The frame hypothesis of `Lvl.wr` for a step that writes none of
the `on`, `tpri` and `inh` words. -/
theorem fr_none {g g' : Store} (hon : g' "on" = g "on") (htp : g' "tpri" = g "tpri")
    (hi : g' "inh" = g "inh") (y : Nat) : g' "inh" y = g "inh" y ∧
      ∀ w, (g' "on" w = y ↔ g "on" w = y) ∧ (g "on" w = y → g' "tpri" w = g "tpri" w) := by
  rw [hon, htp, hi]; exact ⟨rfl, fun w => ⟨Iff.rfl, fun _ => rfl⟩⟩

/-! ## The step, by pc -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lvl_step_0_59 (hI : Inv s) (hC : Cov s) (h : Lvl s) (k : Fin n) (v : Nat)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 59) : Lvl (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  pc_cases (s.cpu k).pc : 0 .. 59 with hp
  · omega
  · lv_k hp   -- 0
  · lv_k hp   -- 1
  · lv_k hp   -- 2
  · lv_k hp   -- 3
  · lb_k hp   -- 4
    all_goals first | (exfalso; simp at hc; done) | lv_fin hp
  · lv_k hp   -- 5
  · lb_k hp   -- 6
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 7
  · lv_k hp   -- 8
  · lb_k hp   -- 9
    · lv_fin hp
    · lv_fin hp
  · lb_k hp   -- 10
    all_goals first | (exfalso; simp at hc; done) | lv_fin hp
  · have hk := h.cpu k   -- 11
    step_simp hp prog0_eq
    by_cases hb : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [hb, ↓reduceIte] <;> lv_fin hp
  · lb_k hp   -- 12
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 13
  · lv_k hp   -- 14
  · lv_k hp   -- 15
  · exact absurd hp (by have := hik.dead; omega)   -- 16
  · lv_k hp   -- 17
  · lv_k hp   -- 18
  · lv_k hp   -- 19
  · lv_k hp   -- 20
  · lb_k hp   -- 21
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 22
  · lv_k hp   -- 23
  · lv_k hp   -- 24
  · have hk := h.cpu k   -- 25
    step_simp hp prog0_eq
    by_cases hb : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [hb, ↓reduceIte] <;> lv_fin hp
  · lb_k hp   -- 26
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 27
  · lv_k hp   -- 28
  · lv_k hp   -- 29
  · lv_k hp   -- 30
  · lv_k hp   -- 31
  · exact absurd hp (by have := hik.dead; omega)   -- 32
  · have hk := h.cpu k   -- 33
    have hself := hik.self (by omega)
    have hid := hI.ids k
    have hon0 : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
      have := (hik.asleepAbove (by rw [hid]; exact hne)).1
      unfold blocking at this; omega
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hyl : (s.cpu k).l "l" ≠ y := fun e => hny (e ▸ holds_l (by omega))
      refine ⟨by simp [Store.set_def], fun w => ?_⟩
      by_cases ew : w = k.val + 1
      · subst ew
        simp only [Store.set_def, hself, hid, hon0, and_self, ↓reduceIte, true_and]
        exact ⟨⟨fun e => absurd e hyl, fun e => absurd e.symm hy0⟩, fun e => absurd e.symm hy0⟩
      · simp [Store.set_def, hself, hid, ew]
    · refine ⟨by simp [Store.set_def], by simp [Store.set_def],
        by simp [Win, lendingWin, raisedWin, hp], fun w ew => ?_⟩
      by_cases e : w = k.val + 1
      · exact Or.inl ⟨e, by simp [hp]⟩
      · exact Or.inr ⟨by simpa [Store.set_def, hself, hid, e] using ew, by simp [Store.set_def],
          fun e' => absurd e' e⟩
  · lv_k hp   -- 34
  · lv_k hp   -- 35
  · lv_k hp   -- 36
  · lb_k hp   -- 37
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 38
  · exact absurd hp (by have := hik.dead; omega)   -- 39
  · lv_k hp   -- 40
  · have hk := h.cpu k   -- 41
    have hts := hck.tsL (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hyl : y ≠ (s.cpu k).l "l" := fun e => hny (e ▸ holds_l (by omega))
      exact ⟨by simp [Store.set_def, hts, hyl], fun w => ⟨by simp [Store.set_def], fun _ => by simp [Store.set_def]⟩⟩
    · have hbl : b ≠ (s.cpu k).l "l" := fun e => hinh (by simp [Store.set_def, hts, e])
      exact ⟨by simp [Store.set_def, hts, hbl], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · lv_k hp   -- 42
  · lv_k hp   -- 43
  · lv_k hp   -- 44
  · lv_k hp   -- 45
  · lb_k hp   -- 46
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 47
  · lv_k hp   -- 48
  · lb_k hp   -- 49
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 50
  · lv_k hp   -- 51
  · exact absurd hp (by have := hik.dead; omega)   -- 52
  · lv_k hp   -- 53
  · lv_k hp   -- 54
  · lv_k hp   -- 55
  · lv_k hp   -- 56
  · have hk := h.cpu k   -- 57
    have hself := hik.self (by omega)
    have hid := hI.ids k
    have ha := hik.asleepAbove
    rw [hid] at ha
    have honl : s.g "on" (k.val + 1) = 0 ∨ s.g "on" (k.val + 1) = (s.cpu k).l "l" := by
      by_cases e : s.g "on" (k.val + 1) = 0
      · exact Or.inl e
      · exact Or.inr (ha e).2
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hyl : (s.cpu k).l "l" ≠ y := fun e => hny (e ▸ holds_l (by omega))
      refine ⟨by simp [Store.set_def], fun w => ⟨by simp [Store.set_def], fun ew => ?_⟩⟩
      have : w ≠ k.val + 1 := fun e => by
        rw [e] at ew; rcases honl with a | a
        · exact hy0 (by rw [← ew, a])
        · exact hyl (by rw [← a, ew])
      simp [Store.set_def, hself, hid, this]
    · have hbl : b ≠ (s.cpu k).l "l" := fun e =>
        hnw (by simp [Win, lendingWin, raisedWin, hp, upd_apply, e])
      refine ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => ?_⟩
      have ew' : s.g "on" w = b := by simpa [Store.set_def] using ew
      have : w ≠ k.val + 1 := fun e => by
        rw [e] at ew'; rcases honl with a | a
        · exact hb (by rw [← ew', a])
        · exact hbl (by rw [← ew', a])
      exact Or.inr ⟨ew', by simp [Store.set_def, hself, hid, this], fun e' => absurd e' this⟩
  · lv_k hp   -- 58
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lvl_step_59_99 (hI : Inv s) (hC : Cov s) (h : Lvl s) (k : Fin n) (v : Nat)
    (hlo : 59 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) : Lvl (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  pc_cases (s.cpu k).pc : 59 .. 99 with hp
  · omega
  · lb_k hp   -- 59
    all_goals first | (exfalso; simp at hc; done) | lv_fin hp
  · lv_k hp   -- 60
  · lb_k hp   -- 61
    · lv_fin hp
    · have hne : (s.cpu k).l "o" ≠ 0 := by simpa using hc
      lv_fin hp
  · lv_k hp   -- 62
  · lv_k hp   -- 63
  · lb_k hp   -- 64
    · have h0 : (s.cpu k).l "o" = 0 := by simpa using hc
      lv_fin hp
      · intro _; exact hk.inhNone (Or.inl ⟨by omega, by omega, h0⟩)
    · lv_fin hp
  · lb_k hp   -- 65
    · lv_fin hp
    · have hxl : (s.cpu k).l "x" = (s.cpu k).l "l" := by simpa using hc
      refine Lvl.keep hI h k _ _ rfl rfl rfl rfl ?_ (fun b hw => ?_) (by simp [hp, upd_apply])
      · lv_close hp
        · intro _; exact hk.inhNone (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · simp [Win, lendingWin, raisedWin, hp, upd_apply] at hw ⊢ <;> omega
  · lv_k hp   -- 66
  · have hk := h.cpu k   -- 67
    have h0 := hk.inhNone (Or.inr (Or.inl ⟨by omega, by omega⟩))
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y _ _ => fr_none (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) y) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
      · intro _; simpa [upd_apply] using hik.xNe (Or.inl ⟨by omega, by omega⟩)
    · have hbl : b ≠ (s.cpu k).l "x" := fun e => hinh (by simpa [Store.set_def, e] using h0)
      exact ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · lv_k hp   -- 68
  · have hk := h.cpu k   -- 69
    have hne := hk.xNe2 (by omega)
    step_simp hp prog0_eq
    lv_fin hp
  · have hk := h.cpu k   -- 70
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y _ _ => fr_none rfl rfl rfl y) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · by_cases hxl : (s.cpu k).l "x" = (s.cpu k).l "l"
      · have h0 := hk.inhNone (Or.inr (Or.inr ⟨hp, hxl⟩))
        have hbl : b ≠ (s.cpu k).l "x" := fun e => hinh (by rw [e]; exact h0)
        exact ⟨rfl, rfl, by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) ew rfl⟩
      · exact ⟨rfl, rfl, by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) ew rfl⟩
  · exact absurd hp (by have := hik.dead; omega)   -- 71
  · have hk := h.cpu k   -- 72
    step_simp hp prog0_eq
    lv_fin hp
    · intro _ w h1 h2; simp [upd_apply] at h2; omega
  · lb_k hp   -- 73
    · lv_fin hp
    · have hw5 : ¬ (s.cpu k).l "w" < 5 := fun hlt => hc (decide_eq_true hlt)
      lv_fin hp
      · intro _ w h1 h2 e
        exact hk.scanW (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e
  · lv_k hp   -- 74
  · lb_k hp   -- 75
    · lv_fin hp
    · have hmx : (s.cpu k).l "m" ≠ (s.cpu k).l "x" := by simpa using hc
      lv_fin hp
      · intro _ w h1 h2 e
        have h2' : w < (s.cpu k).l "w" + 1 := h2
        by_cases ew : w = (s.cpu k).l "w"
        · rw [ew] at e; exact absurd (hk.mW hp e) hmx
        · exact hk.scanW (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e
  · lv_k hp   -- 76
  · lb_k hp   -- 77
    · lv_fin hp
    · have hqp : ¬ (s.cpu k).l "q" < (s.cpu k).l "p" := fun hlt => hc (decide_eq_true hlt)
      lv_fin hp
      · intro _ w h1 h2 e
        have h2' : w < (s.cpu k).l "w" + 1 := h2
        show (s.cpu k).l "p" ≤ s.g "tpri" w
        by_cases ew : w = (s.cpu k).l "w"
        · rw [ew] at e ⊢
          have hq := hk.qW ⟨by omega, by omega⟩ e
          omega
        · exact hk.scanW (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e
  · have hk := h.cpu k   -- 78
    have hlt := hck.qLt hp
    step_simp hp prog0_eq
    lv_fin hp
    · intro _ w h1 h2 e
      have h2' : w < (s.cpu k).l "w" + 1 := by simpa [upd_apply] using h2
      have e' : s.g "on" w = (s.cpu k).l "x" := by simpa [upd_apply] using e
      have : (s.cpu k).l "q" ≤ s.g "tpri" w := by
        by_cases ew : w = (s.cpu k).l "w"
        · rw [ew] at e' ⊢
          have hq := hk.qW ⟨by omega, by omega⟩ e'
          omega
        · have := hk.scanW (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e'; omega
      simpa [upd_apply] using this
  · lv_k hp   -- 79
  · lv_k hp   -- 80
  · lv_k hp   -- 81
  · lv_k hp   -- 82
  · lv_k hp   -- 83
  · lv_k hp   -- 84
  · lv_k hp   -- 85
  · lb_k hp   -- 86
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 87
  · lv_k hp   -- 88
  · exact absurd hp (by have := hik.dead; omega)   -- 89
  · lb_k hp   -- 90
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 91
  · have hk := h.cpu k   -- 92
    have hts := hck.tsX (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y _ _ => fr_none (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) y) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hbl : b ≠ (s.cpu k).l "x" := fun e => hnw (by simp [Win, lendingWin, raisedWin, hp, upd_apply, e])
      exact ⟨by simp [Store.set_def], by simp [Store.set_def, hts, hbl], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · have hk := h.cpu k   -- 93
    have hts := hck.tsX (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hyl : y ≠ (s.cpu k).l "x" := fun e => hny (e ▸ holds_x (by omega))
      exact ⟨by simp [Store.set_def, hts, hyl], fun w => ⟨by simp [Store.set_def], fun _ => by simp [Store.set_def]⟩⟩
    · have hbl : b ≠ (s.cpu k).l "x" := fun e => hnw (by simp [Win, lendingWin, raisedWin, hp, upd_apply, e])
      exact ⟨by simp [Store.set_def, hts, hbl], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · lv_k hp   -- 94
  · lv_k hp   -- 95
  · lb_k hp   -- 96
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 97
  · have hk := h.cpu k   -- 98
    have hts := hck.tsX (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y _ _ => fr_none (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) y) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hbl : b ≠ (s.cpu k).l "x" := fun e => hnw (by simp [Win, lendingWin, raisedWin, hp, upd_apply, e])
      exact ⟨by simp [Store.set_def], by simp [Store.set_def, hts, hbl], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lvl_step_99_140 (hI : Inv s) (hC : Cov s) (h : Lvl s) (k : Fin n) (v : Nat)
    (hlo : 99 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 140) : Lvl (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  pc_cases (s.cpu k).pc : 99 .. 140 with hp
  · omega
  · lv_k hp   -- 99
  · lv_k hp   -- 100
  · lv_k hp   -- 101
  · lv_k hp   -- 102
  · lb_k hp   -- 103
    · lv_fin hp
    · have hok : (s.cpu k).l "ok" ≠ 0 := by simpa using hc
      have hg := hck.ok (Or.inr hp) hok
      have hsc := hk.scanned (by omega)
      refine Lvl.wr hI h k _ _ ?_ (fun y _ _ => fr_none rfl rfl rfl y) (fun b hb hnw hinh => ?_)
      · lv_close hp
      · by_cases hbl : b = (s.cpu k).l "x"
        · rw [hbl]
          exact Or.inr (fun w h1 h2 ew => Nat.le_trans hg.2 (hsc w h1 h2 ew))
        · exact Or.inl ⟨rfl, rfl, by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) ew rfl⟩
  · lv_k hp   -- 104
  · lb_k hp   -- 105
    · lv_fin hp
    · lv_fin hp
  · have hk := h.cpu k   -- 106
    have h0 := hck.none (Or.inr (Or.inl hp))
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y _ _ => fr_none rfl rfl rfl y) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hbl : b ≠ (s.cpu k).l "x" := fun e => hinh (by rw [e]; exact h0)
      exact ⟨rfl, rfl, by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) ew rfl⟩
  · exact absurd hp (by have := hik.dead; omega)   -- 107
  · lv_k hp   -- 108
  · have hk := h.cpu k   -- 109
    have hts := hck.tsX (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hyl : y ≠ (s.cpu k).l "x" := fun e => hny (e ▸ holds_x (by omega))
      exact ⟨by simp [Store.set_def, hts, hyl], fun w => ⟨by simp [Store.set_def], fun _ => by simp [Store.set_def]⟩⟩
    · have hbl : b ≠ (s.cpu k).l "x" := fun e => hinh (by simp [Store.set_def, hts, e])
      exact ⟨by simp [Store.set_def, hts, hbl], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · lv_k hp   -- 110
  · lv_k hp   -- 111
  · lv_k hp   -- 112
  · lv_k hp   -- 113
  · lv_k hp   -- 114
  · lb_k hp   -- 115
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 116
  · lv_k hp   -- 117
  · exact absurd hp (by have := hik.dead; omega)   -- 118
  · lb_k hp   -- 119
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 120
  · have hk := h.cpu k   -- 121
    have hts := hck.tsX (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y _ _ => fr_none (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) y) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hbl : b ≠ (s.cpu k).l "x" := fun e => hinh (by have := hck.none (by omega); simpa [Store.set_def, e] using this)
      exact ⟨by simp [Store.set_def], by simp [Store.set_def, hts, hbl], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · have hk := h.cpu k   -- 122
    have hts := hck.tsX (by omega)
    have hsc := hk.scanned (by omega)
    have hte := hck.tepEq (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => ?_)
    · lv_close hp
    · have hyl : y ≠ (s.cpu k).l "x" := fun e => hny (e ▸ holds_x (by omega))
      exact ⟨by simp [Store.set_def, hts, hyl], fun w => ⟨by simp [Store.set_def], fun _ => by simp [Store.set_def]⟩⟩
    · by_cases hbl : b = (s.cpu k).l "x"
      · refine Or.inr (fun w h1 h2 ew => ?_)
        have a := hsc w h1 h2 (by simpa [Store.set_def, hbl] using ew)
        simpa [Store.set_def, hbl, hte] using a
      · exact Or.inl ⟨by simp [Store.set_def, hts, hbl], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · lv_k hp   -- 123
  · lv_k hp   -- 124
  · lb_k hp   -- 125
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 126
  · exact absurd (Or.inr ⟨by omega, by omega⟩) hck.never   -- 127
  · lv_k hp   -- 128
  · lv_k hp   -- 129
  · lv_k hp   -- 130
  · lv_k hp   -- 131
  · lv_k hp   -- 132
  · lv_k hp   -- 133
  · lb_k hp   -- 134
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 135
  · lv_k hp   -- 136
  · lv_k hp   -- 137
  · lv_k hp   -- 138
  · lb_k hp   -- 139
    · lv_fin hp
    · lv_fin hp
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lvl_step_140_200 (hI : Inv s) (hC : Cov s) (h : Lvl s) (k : Fin n) (v : Nat)
    (hlo : 140 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 200) : Lvl (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  pc_cases (s.cpu k).pc : 140 .. 200 with hp
  · omega
  · lv_k hp   -- 140
  · exact absurd hp (by have := hik.dead; omega)   -- 141
  · lv_k hp   -- 142
  · lv_k hp   -- 143
  · lv_k hp   -- 144
  · lv_k hp   -- 145
  · lb_k hp   -- 146
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 147
  · lv_k hp   -- 148
  · lv_k hp   -- 149
  · lv_k hp   -- 150
  · lb_k hp   -- 151
    · lv_fin hp
    · have hm : (s.cpu k).l "m" = (s.cpu k).l "l2" := by simpa using hc
      lv_fin hp
      · intro _; exact hk.oOn (Or.inl ⟨hp, hm⟩)
  · lv_k hp   -- 152
  · lv_k hp   -- 153
  · lv_k hp   -- 154
  · exact absurd hp (by have := hik.dead; omega)   -- 155
  · lv_k hp   -- 156
  · lb_k hp   -- 157
    · lv_fin hp
      · intro _; exact of_decide_eq_true hc
    · lv_fin hp
  · lv_k hp   -- 158
  · lv_k hp   -- 159
  · lv_k hp   -- 160
  · lv_k hp   -- 161
  · have hk := h.cpu k   -- 162
    have hoo := hk.oOn (Or.inr (Or.inr hp))
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hyl : (s.cpu k).l "l2" ≠ y := fun e => hny (e ▸ holds_l2 (by omega))
      refine ⟨by simp [Store.set_def], fun w => ⟨by simp [Store.set_def], fun ew => ?_⟩⟩
      have : w ≠ (s.cpu k).l "o" := fun e => hyl (by rw [← hoo, ← e, ew])
      simp [Store.set_def, this]
    · have hbl : (s.cpu k).l "l2" ≠ b := fun e =>
        hnw (by simp [Win, lendingWin, raisedWin, hp, upd_apply, e])
      refine ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => ?_⟩
      have ew' : s.g "on" w = b := by simpa [Store.set_def] using ew
      have : w ≠ (s.cpu k).l "o" := fun e => hbl (by rw [← hoo, ← e, ew'])
      exact Or.inr ⟨ew', by simp [Store.set_def, this], fun _ => by rw [hp]; omega⟩
  · lv_k hp   -- 163
  · have hk := h.cpu k   -- 164
    have hx2 := hk.xL2 hp
    step_simp hp prog0_eq
    refine Lvl.keep hI h k _ _ rfl rfl rfl rfl ?_ (fun b hw => ?_) (by simp [hp, upd_apply])
    · lv_close hp
    · simp [Win, lendingWin, raisedWin, hp, upd_apply] at hw ⊢ <;> omega
  · lv_k hp   -- 165
  · lv_k hp   -- 166
  · lv_k hp   -- 167
  · lv_k hp   -- 168
  · lv_k hp   -- 169
  · lb_k hp   -- 170
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 171
  · lv_k hp   -- 172
  · lv_k hp   -- 173
  · have hk := h.cpu k   -- 174
    have hself := hik.self (by omega)
    have hid := hI.ids k
    have hw0 : s.g "on" (k.val + 1) = 0 := by have := hik.woke (by omega); rwa [hid] at this
    step_simp hp prog0_eq
    refine Lvl.keep hI h k _ _ ?_ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) ?_ (by win_c hp) (by simp [hp, upd_apply])
    · funext w
      by_cases e : w = k.val + 1 <;> simp [Store.set_def, hself, hid, e, hw0]
    lv_close hp
  · lv_k hp   -- 175
  · lv_k hp   -- 176
  · lv_k hp   -- 177
  · lv_k hp   -- 178
  · lb_k hp   -- 179
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 180
  · lv_k hp   -- 181
  · lv_k hp   -- 182
  · lv_k hp   -- 183
  · lv_k hp   -- 184
  · lv_k hp   -- 185
  · lv_k hp   -- 186
  · lv_k hp   -- 187
  · lb_k hp   -- 188
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 189
  · lv_k hp   -- 190
  · lv_k hp   -- 191
  · lv_k hp   -- 192
  · lv_k hp   -- 193
  · lv_k hp   -- 194
  · lb_k hp   -- 195
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 196
  · exact absurd hp (by have := hik.dead; omega)   -- 197
  · lv_k hp   -- 198
  · have hk := h.cpu k   -- 199
    have hts := hck.tsL (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hyl : y ≠ (s.cpu k).l "l" := fun e => hny (e ▸ holds_rel (by omega))
      exact ⟨by simp [Store.set_def, hts, hyl], fun w => ⟨by simp [Store.set_def], fun _ => by simp [Store.set_def]⟩⟩
    · have hbl : b ≠ (s.cpu k).l "l" := fun e => hinh (by simp [Store.set_def, hts, e])
      exact ⟨by simp [Store.set_def, hts, hbl], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lvl_step_200_259 (hI : Inv s) (hC : Cov s) (h : Lvl s) (k : Fin n) (v : Nat)
    (hlo : 200 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 259) : Lvl (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  pc_cases (s.cpu k).pc : 200 .. 259 with hp
  · omega
  · lv_k hp   -- 200
  · lv_k hp   -- 201
  · lv_k hp   -- 202
  · lv_k hp   -- 203
  · have hk := h.cpu k   -- 204
    step_simp hp prog0_eq
    lv_fin hp
    · intro _ w h1 h2; simp [upd_apply] at h2; omega
    · intro _ hwk; exact absurd (hk.wk0 ⟨by omega, by omega⟩) (by simpa [upd_apply] using hwk)
  · lb_k hp   -- 205
    · lv_fin hp
    · have hw5 : ¬ (s.cpu k).l "w" < 5 := fun hlt => hc (decide_eq_true hlt)
      lv_fin hp
      · intro _ w h1 h2 e
        exact hk.popW (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e
  · lv_k hp   -- 206
  · lb_k hp   -- 207
    · lv_fin hp
    · have hmx : (s.cpu k).l "m" ≠ (s.cpu k).l "l" := by simpa using hc
      lv_fin hp
      · intro _ w h1 h2 e
        have h2' : w < (s.cpu k).l "w" + 1 := h2
        by_cases ew : w = (s.cpu k).l "w"
        · rw [ew] at e; exact absurd (hk.mP hp e) hmx
        · exact hk.popW (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e
  · lv_k hp   -- 208
  · lb_k hp   -- 209
    · lv_fin hp
      · intro _; exact of_decide_eq_true hc
    · have hqp : ¬ (s.cpu k).l "q" < (s.cpu k).l "bq" := fun hlt => hc (decide_eq_true hlt)
      lv_fin hp
      · intro _ w h1 h2 e
        have h2' : w < (s.cpu k).l "w" + 1 := h2
        show (s.cpu k).l "bq" ≤ s.g "tpri" w
        by_cases ew : w = (s.cpu k).l "w"
        · rw [ew] at e ⊢
          have hq := hk.qP ⟨by omega, by omega⟩
          omega
        · exact hk.popW (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e
  · have hk := h.cpu k   -- 210
    have hlt := hk.qLtP hp
    step_simp hp prog0_eq
    lv_fin hp
    · intro _ w h1 h2 e
      have h2' : w < (s.cpu k).l "w" + 1 := by simpa [upd_apply] using h2
      have e' : s.g "on" w = (s.cpu k).l "l" := by simpa [upd_apply] using e
      have : (s.cpu k).l "q" ≤ s.g "tpri" w := by
        by_cases ew : w = (s.cpu k).l "w"
        · rw [ew] at e' ⊢
          have hq := hk.qP ⟨by omega, by omega⟩
          omega
        · have := hk.popW (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e'; omega
      simpa [upd_apply] using this
  · have hk := h.cpu k   -- 211
    have hq := hk.qP (by omega)
    have hbq := hk.bqQ hp
    step_simp hp prog0_eq
    lv_fin hp
  · lv_k hp   -- 212
  · lv_k hp   -- 213
  · lv_k hp   -- 214
  · lv_k hp   -- 215
  · lb_k hp   -- 216
    · lv_fin hp
    · lv_fin hp
  · have hk := h.cpu k   -- 217
    step_simp hp prog0_eq
    by_cases hw0 : (s.cpu k).l "wk" = 0
    · refine Lvl.keep hI h k _ _ ?_ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
        (by funext y; simp [Store.set_def]) ?_ (by win_c hp) (by simp [hp, upd_apply])
      · funext w
        by_cases e : w = 0 <;> simp [Store.set_def, hw0, e, hI.onDead 0 (Or.inl rfl)]
      lv_close hp
    · have hwl := hik.wkOn (by omega) hw0
      refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => Or.inl ?_)
      · lv_close hp
      · have hyl : (s.cpu k).l "l" ≠ y := fun e => hny (e ▸ holds_rel (by omega))
        refine ⟨by simp [Store.set_def], fun w => ?_⟩
        by_cases ew : w = (s.cpu k).l "wk"
        · rw [ew]
          simp only [Store.set_def, and_self, ↓reduceIte, true_and, hwl]
          exact ⟨⟨fun e => absurd e.symm hy0, fun e => absurd e hyl⟩, fun e => absurd e hyl⟩
        · simp [Store.set_def, ew]
      · refine ⟨by simp [Store.set_def], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => ?_⟩
        have hne : w ≠ (s.cpu k).l "wk" := fun e => by
          rw [e] at ew; simp [Store.set_def] at ew; exact hb ew.symm
        exact lev_w (by simp [hp]) (by simpa [Store.set_def, hne] using ew) (by simp [Store.set_def])
  · lv_k hp   -- 218
  · lb_k hp   -- 219
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 220
  · have hk := h.cpu k   -- 221
    step_simp hp prog0_eq
    lv_fin hp
    · intro _ w h1 h2; simp [upd_apply] at h2; omega
  · lb_k hp   -- 222
    · lv_fin hp
    · have hw5 : ¬ (s.cpu k).l "w" < 5 := fun hlt => hc (decide_eq_true hlt)
      lv_fin hp
      · intro _ w h1 h2 e
        exact hk.scanR (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e
  · lv_k hp   -- 223
  · lb_k hp   -- 224
    · lv_fin hp
    · have hmx : (s.cpu k).l "m" ≠ (s.cpu k).l "l" := by simpa using hc
      lv_fin hp
      · intro _ w h1 h2 e
        have h2' : w < (s.cpu k).l "w" + 1 := h2
        by_cases ew : w = (s.cpu k).l "w"
        · rw [ew] at e; exact absurd (hk.mR hp e) hmx
        · exact hk.scanR (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e
  · lv_k hp   -- 225
  · lb_k hp   -- 226
    · lv_fin hp
      · intro _; exact of_decide_eq_true hc
    · have hqp : ¬ (s.cpu k).l "q" < (s.cpu k).l "p" := fun hlt => hc (decide_eq_true hlt)
      lv_fin hp
      · intro _ w h1 h2 e
        have h2' : w < (s.cpu k).l "w" + 1 := h2
        show (s.cpu k).l "p" ≤ s.g "tpri" w
        by_cases ew : w = (s.cpu k).l "w"
        · rw [ew] at e ⊢
          have hq := hk.qR ⟨by omega, by omega⟩ e
          omega
        · exact hk.scanR (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e
  · have hk := h.cpu k   -- 227
    have hlt := hk.qLtR hp
    step_simp hp prog0_eq
    lv_fin hp
    · intro _ w h1 h2 e
      have h2' : w < (s.cpu k).l "w" + 1 := by simpa [upd_apply] using h2
      have e' : s.g "on" w = (s.cpu k).l "l" := by simpa [upd_apply] using e
      have : (s.cpu k).l "q" ≤ s.g "tpri" w := by
        by_cases ew : w = (s.cpu k).l "w"
        · rw [ew] at e' ⊢
          have hq := hk.qR ⟨by omega, by omega⟩ e'
          omega
        · have := hk.scanR (Or.inl ⟨by omega, by omega⟩) w h1 (by omega) e'; omega
      simpa [upd_apply] using this
  · lv_k hp   -- 228
  · lv_k hp   -- 229
  · lv_k hp   -- 230
  · lv_k hp   -- 231
  · lb_k hp   -- 232
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 233
  · lv_k hp   -- 234
  · lb_k hp   -- 235
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 236
  · lv_k hp   -- 237
  · exact absurd hp (by have := hik.dead; omega)   -- 238
  · lb_k hp   -- 239
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 240
  · have hk := h.cpu k   -- 241
    have hts := hck.tsL (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y _ _ => fr_none (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) y) (fun b hb hnw hinh => Or.inl ?_)
    · lv_close hp
    · have hbl : b ≠ (s.cpu k).l "l" := fun e => hinh (by have := hck.noneR (by omega); simpa [Store.set_def, e] using this)
      exact ⟨by simp [Store.set_def], by simp [Store.set_def, hts, hbl], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · have hk := h.cpu k   -- 242
    have hts := hck.tsL (by omega)
    have hsc := hk.scannedR (by omega)
    have hte := hck.tepEqR (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y hy0 hny => ?_) (fun b hb hnw hinh => ?_)
    · lv_close hp
    · have hyl : y ≠ (s.cpu k).l "l" := fun e => hny (e ▸ holds_rel (by omega))
      exact ⟨by simp [Store.set_def, hts, hyl], fun w => ⟨by simp [Store.set_def], fun _ => by simp [Store.set_def]⟩⟩
    · by_cases hbl : b = (s.cpu k).l "l"
      · refine Or.inr (fun w h1 h2 ew => ?_)
        have a := hsc w h1 h2 (by simpa [Store.set_def, hbl] using ew)
        simpa [Store.set_def, hbl, hte] using a
      · exact Or.inl ⟨by simp [Store.set_def, hts, hbl], by simp [Store.set_def], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · lv_k hp   -- 243
  · lv_k hp   -- 244
  · lb_k hp   -- 245
    · lv_fin hp
    · lv_fin hp
  · lv_k hp   -- 246
  · have hk := h.cpu k   -- 247
    have hts := hck.tsL (by omega)
    have hsc := hk.scannedR (by omega)
    step_simp hp prog0_eq
    refine Lvl.wr hI h k _ _ ?_ (fun y _ _ => fr_none (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) (Store.set_other _ _ _ _ _ (by decide)) y) (fun b hb hnw hinh => ?_)
    · lv_close hp
    · by_cases hbl : b = (s.cpu k).l "l"
      · refine Or.inr (fun w h1 h2 ew => ?_)
        have a := hsc w h1 h2 (by simpa [Store.set_def, hbl] using ew)
        simpa [Store.set_def, hbl, hts] using a
      · exact Or.inl ⟨by simp [Store.set_def], by simp [Store.set_def, hts, hbl], by simp [Win, lendingWin, raisedWin, hp] <;> omega, fun w ew => lev_w (by simp [hp]) (by simpa [Store.set_def] using ew) (by simp [Store.set_def])⟩
  · lv_k hp   -- 248
  · lv_k hp   -- 249
  · lv_k hp   -- 250
  · lv_k hp   -- 251
  · lv_k hp   -- 252
  · have hk := h.cpu k   -- 253
    step_simp hp prog0_eq
    by_cases hb : s.g "state" ((s.cpu k).l "wk") = 0 <;> simp only [hb, ↓reduceIte] <;> lv_fin hp
  · lv_k hp   -- 254
  · lv_k hp   -- 255
  · lv_k hp   -- 256
  · lv_k hp   -- 257
  · lv_k hp   -- 258
  · omega


/-! ## Every reachable state -/

theorem lvl_init : Lvl (init n) :=
  ⟨fun c => by constructor <;> simp [init], fun _ _ _ hb => absurd rfl hb⟩

theorem lvl_step (hI : Inv s) (hC : Cov s) (h : Lvl s) (k : Fin n) (v : Nat) :
    Lvl (step prog0 s k v) := by
  have hmax := (hI.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 59
  · exact lvl_step_0_59 hI hC h k v (by omega) h1
  by_cases h2 : (s.cpu k).pc < 99
  · exact lvl_step_59_99 hI hC h k v (by omega) h2
  by_cases h3 : (s.cpu k).pc < 140
  · exact lvl_step_99_140 hI hC h k v (by omega) h3
  by_cases h4 : (s.cpu k).pc < 200
  · exact lvl_step_140_200 hI hC h k v (by omega) h4
  · exact lvl_step_200_259 hI hC h k v (by omega) (by omega)

/-- The three invariants, of every reachable state. -/
theorem reach3 (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : Inv s ∧ Cov s ∧ Lvl s :=
  Reach.inv (P := fun s => Inv s ∧ Cov s ∧ Lvl s) ⟨inv_init hn, cov_init, lvl_init⟩
    (fun _ i v hP => ⟨inv_step hP.1 hP.2.1.lo i v, cov_step hP.1 hP.2.1 i v,
      lvl_step hP.1 hP.2.1 hP.2.2 i v⟩) h

theorem lvl_reach (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : Lvl s := (reach3 hn h).2.2

/-! ## The theorems -/

/-- **A turnstile lends at least every sleeper's level.** Of every
reachable state and every lock `b`: with neither window open on `b`
(no CPU holding b's chain that has not finished lending at `b`, no
walker that has raised a sleeper of `b` and not yet lent there), if
b's turnstile lends, the level it lends is at least as good as the
level at which each thread asleep on `b` is queued. -/
theorem level_covers (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (b : Nat) (hb : b ≠ 0)
    (hw : ∀ c : Fin n, ¬ lendingWin (s.cpu c) b ∧ ¬ raisedWin (s.cpu c) b)
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc ≤ 174) :
    s.g "tepri" b ≤ s.g "tpri" (k.val + 1) :=
  (lvl_reach hn h).lev b hb (fun c hc => hc.elim (hw c).1 (hw c).2) hl k hon hlo hhi

/-- Both windows are inside b's chain lock section. -/
theorem win_holds (hC : Cov s) (hL : Lvl s) (c : Fin n) (b : Nat)
    (hw : lendingWin (s.cpu c) b ∨ raisedWin (s.cpu c) b) : Holds (s.cpu c) b := by
  rcases hw with hw | ⟨h1, h2, h3⟩
  · exact ((lendingWin_iff _ _).1 hw).1
  · by_cases e : (s.cpu c).pc = 163
    · exact h3 ▸ holds_l2 (Or.inr (Or.inr (Or.inr e)))
    · have e4 : (s.cpu c).pc = 164 := by omega
      have hx := (hL.cpu c).xL2 e4
      exact Or.inr (Or.inr ⟨⟨Or.inl e4, (hC.cpu c).moved e4⟩, by rw [hx]; exact h3.symm⟩)

/-- **With no chain lock held on `b`**, a turnstile of `b` that lends,
lends at least every sleeper's level. -/
theorem level_quiet (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) b)
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc ≤ 174) :
    s.g "tepri" b ≤ s.g "tpri" (k.val + 1) := by
  obtain ⟨_, hC, hL⟩ := reach3 hn h
  exact level_covers hn h b hb (fun c =>
    ⟨fun hw => hq c (win_holds hC hL c b (Or.inl hw)),
     fun hw => hq c (win_holds hC hL c b (Or.inr hw))⟩) hl k hon hlo hhi

/-- **A release pops the best sleeper.** When the pop's scan is done
(pcs 216 and 217) and has found a thread, that thread is enrolled on
the lock and queued at least as well as every thread enrolled on it. -/
theorem pop_takes_best (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (c : Fin n)
    (hp : 216 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 217) (hwk : (s.cpu c).l "wk" ≠ 0) :
    s.g "on" ((s.cpu c).l "wk") = (s.cpu c).l "l" ∧
    ∀ j : Fin n, s.g "on" (j.val + 1) = (s.cpu c).l "l" →
      s.g "tpri" ((s.cpu c).l "wk") ≤ s.g "tpri" (j.val + 1) := by
  obtain ⟨hI, _, hL⟩ := reach3 hn h
  have hk := hL.cpu c
  refine ⟨(hI.cpu c).wkOn (by omega) hwk, fun j hj => ?_⟩
  rw [hk.wkBq (Or.inr ⟨by omega, by omega⟩) hwk]
  have := hI.small
  have := j.isLt
  unfold NTHREADS at *
  exact hk.popped hp _ (by omega) (by omega) hj

/-! ## Under x86-TSO -/

theorem level_covers_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T)
    (b : Nat) (hb : b ≠ 0)
    (hw : ∀ c : Fin n, ¬ lendingWin (T.toSC.cpu c) b ∧ ¬ raisedWin (T.toSC.cpu c) b)
    (hl : T.toSC.g "inh" b ≠ 0) (k : Fin n) (hon : T.toSC.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ (T.toSC.cpu k).pc) (hhi : (T.toSC.cpu k).pc ≤ 174) :
    T.toSC.g "tepri" b ≤ T.toSC.g "tpri" (k.val + 1) :=
  level_covers hn (ReachT_storeFree prog0_storeFree h).1 b hb hw hl k hon hlo hhi

theorem level_quiet_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (T.toSC.cpu c) b)
    (hl : T.toSC.g "inh" b ≠ 0) (k : Fin n) (hon : T.toSC.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ (T.toSC.cpu k).pc) (hhi : (T.toSC.cpu k).pc ≤ 174) :
    T.toSC.g "tepri" b ≤ T.toSC.g "tpri" (k.val + 1) :=
  level_quiet hn (ReachT_storeFree prog0_storeFree h).1 b hb hq hl k hon hlo hhi

theorem pop_takes_best_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T)
    (c : Fin n) (hp : 216 ≤ (T.toSC.cpu c).pc ∧ (T.toSC.cpu c).pc ≤ 217)
    (hwk : (T.toSC.cpu c).l "wk" ≠ 0) :
    T.toSC.g "on" ((T.toSC.cpu c).l "wk") = (T.toSC.cpu c).l "l" ∧
    ∀ j : Fin n, T.toSC.g "on" (j.val + 1) = (T.toSC.cpu c).l "l" →
      T.toSC.g "tpri" ((T.toSC.cpu c).l "wk") ≤ T.toSC.g "tpri" (j.val + 1) :=
  pop_takes_best hn (ReachT_storeFree prog0_storeFree h).1 c hp hwk

/-- info: 'Concurrency.LendWalk2.Base.level_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_covers
/-- info: 'Concurrency.LendWalk2.Base.level_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_quiet
/-- info: 'Concurrency.LendWalk2.Base.pop_takes_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_takes_best
/-- info: 'Concurrency.LendWalk2.Base.level_covers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_covers_tso
/-- info: 'Concurrency.LendWalk2.Base.level_quiet_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level_quiet_tso
/-- info: 'Concurrency.LendWalk2.Base.pop_takes_best_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_takes_best_tso

/-- The level invariant across the walk's end at the count's
comparison (lend_walk2.lean's `leave`). -/
theorem lvl_leave (hI : Inv s) (h : Lvl s) (k : Fin n) (hp : (s.cpu k).pc = 151) :
    Lvl (leave s k) := by
  have hk := h.cpu k
  unfold leave
  lv_fin hp

/-- info: 'Concurrency.LendWalk2.Base.lvl_leave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lvl_leave

end Concurrency.LendWalk2.Base
