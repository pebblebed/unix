-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_hopn

/-!
# concurrency/lendlock_warr.lean

The invariant behind E1, of concurrency/lendlock.lean's listing
(PLAN.md, "G8h"): lend_walk2_warr.lean's `Xa` at this listing's pcs,
its frame lemmas, and the table of the instructions that keep it by
their text. lendlock_warr_step.lean has the cases and the step;
lendlock_exact.lean states E1 and proves it of every run.

E1 says a level is no better than something standing warrants. `Xa`
says it of every level a thread has in hand, by the pc of the
thread's own CPU (`ExOK`): the level its scan of its own counts has
found (55 with the counts read as differing, 56), its result (57,
62), the level it is about to queue at (63 to 77) and the level it
is queued at (78 to 223) are warranted (`Warr`): the thread's base; a
record's level (`Warranted`); a lender that has counted the level
for it and not yet shown it in its record (`Cntg`: 117, 118, 123,
146, 147, 152, 323, 324, 329); or a record that lends it better,
with a walker that lent it, from 124 on, on its way to raise it
(`Hopw`).

It holds of a thread only while no waive has taken a loan from it:
`T`, a parameter here (lendlock_exact.lean's marks of a run). The
walk's waive is where E1 as first stated is false, of this listing
as of the family's program (lend_walk2_exact.lean's header has the
schedule; the walk's text is the same). `Owed`: a walker between its
waive and its count of it (135) owes the count to a thread that is
marked if it is enrolled.

What makes a raise (212) warranted is `Stands`: of a walker past its
read of the lock its thread sleeps on (160 to 212) that is still
live for it (`Lv`, a parameter: the thread's enrolment count as the
walker read it, and the thread past its own count), the loan it made
stands at its lock: the record still lends to that thread, at the
walker's level or better. With lendlock_hopn.lean's `WHop`, a record
that lends better than the walker's level has a walker from 124 on
that will raise the thread further.

NOT as the family has it, and why. (1) The pcs, lendlock_hopn.lean's
header: a level in hand for fifteen instructions before it is stored
(63 to 77), the raise a move of twenty-four instructions (189 to
212), the thread's sleep to 223 with its `on` word cleared by the
release that pops it (279). (2) The count is in the listing: its
step (39) and the walker's read of it (158) are instructions here,
and the frame lemmas ask of the parameters only what holds across
them too (`hFa` of threads other than the stepping one, `hLv` of a
walker past its read of its thread's lock). The spin and the
release's fast path write no word the invariant reads and are in no
range of it: they pass by the table.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model
open Concurrency.LendWalk2.Base (lk lockSum)

variable {n : Nat} {s : Sys n}

/-! ## Warrants -/

/-- A lender between its count of a level and its record's words. -/
abbrev wjA (p : Nat) : Prop :=
  p = 117 ∨ p = 118 ∨ p = 123 ∨ p = 146 ∨ p = 147 ∨ p = 152 ∨ p = 323 ∨ p = 324 ∨ p = 329

/-- Level `q` is warranted for thread `t` by what stands in memory:
it is t's base, or a record lends `t` the level `q` now. -/
def Warranted (g : Store) (t q : Nat) : Prop :=
  q = g "base" t ∨ ∃ b, 1 ≤ b ∧ b ≤ NLOCKS ∧ g "inh" b = t ∧ g "tepri" b = q

/-- A lender has counted level `q` for `t` and not yet shown it. -/
def Cntg (s : Sys n) (t q : Nat) : Prop :=
  ∃ c : Fin n, wjA (s.cpu c).pc ∧ (s.cpu c).l "t" = t ∧ (s.cpu c).l "p" = q

/-- A record lends `t` a level better than `q`, and a walker that
lent it, with the caller's condition `F`, is from 124 on, on its way
to raise `t`. -/
def Hopw (F : Fin n → Nat → Prop) (s : Sys n) (t q : Nat) : Prop :=
  ∃ (b : Nat) (c : Fin n), 1 ≤ b ∧ b ≤ NLOCKS ∧ s.g "inh" b = t ∧ s.g "tepri" b < q ∧
    WWit (s.g "on") (s.g "tepri") (s.cpu c) b t ∧ F c t ∧ 124 ≤ (s.cpu c).pc

/-- Level `q` is warranted for thread `t`. -/
def Warr (F : Fin n → Nat → Prop) (s : Sys n) (t q : Nat) : Prop :=
  Warranted s.g t q ∨ Cntg s t q ∨ Hopw F s t q

/-- The levels a thread has in hand, by the pc of its CPU: the one
its scan found (55, if the counts differ; 56), its result (57, 62),
the level to queue at (63 to 77), the level queued at (78 to 223). -/
def wants (c : Cpu) (tp q : Nat) : Prop :=
  (c.pc = 55 ∧ c.l "bk" ≠ c.l "ln" ∧ q = c.l "q") ∨ (c.pc = 56 ∧ q = c.l "q") ∨
  ((c.pc = 57 ∨ c.pc = 62) ∧ q = c.l "r") ∨ ((63 ≤ c.pc ∧ c.pc ≤ 77) ∧ q = c.l "p") ∨
  (78 ≤ c.pc ∧ c.pc ≤ 223 ∧ q = tp)

/-- What thread `w + 1`, enrolled, knows of its level. -/
structure ExOK (F : Fin n → Nat → Prop) (s : Sys n) (w : Fin n) : Prop where
  bs : (51 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 61) → (s.cpu w).l "b" = s.g "base" (w.val + 1)
  bk : (s.cpu w).pc = 54 →
    (s.cpu w).l "bk" = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
    Hopw F s (w.val + 1) ((s.cpu w).l "q")
  warr : ∀ q, wants (s.cpu w) (s.g "tpri" (w.val + 1)) q → Warr F s (w.val + 1) q

/-- Walker `c` is past its read of the lock `o` sleeps on, and `o`
is enrolled there still. -/
def RShape (on : Nat → Nat) (c : Cpu) (o : Nat) : Prop :=
  c.l "o" = o ∧ c.l "l2" = on o ∧
  (wLate c.pc ∨ ((c.pc = 177 ∨ c.pc = 178) ∧ c.l "ml" = c.l "l2"))

/-- The loan of a live walker stands: the record it lent at still
lends to its thread, at its level or better, and no other walker has
just lent there afresh. -/
def Stands (T : Nat → Prop) (Lv : Fin n → Nat → Prop) (s : Sys n) : Prop :=
  ∀ c j : Fin n, s.g "on" (j.val + 1) ≠ 0 → ¬ T (j.val + 1) → Lv c (j.val + 1) →
    RShape (s.g "on") (s.cpu c) (j.val + 1) →
    s.g "inh" ((s.cpu c).l "x") = j.val + 1 ∧ s.g "tepri" ((s.cpu c).l "x") ≤ (s.cpu c).l "p" ∧
    ∀ c2 : Fin n, (s.cpu c2).pc = 119 → (s.cpu c2).l "x" ≠ (s.cpu c).l "x"

/-- A walker between its waive and its count of it owes the count to
a thread that is marked if it is enrolled. -/
def Owed (T : Nat → Prop) (s : Sys n) : Prop :=
  ∀ (c j : Fin n), (s.cpu c).pc = 135 → (s.cpu c).l "i" = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
    T (j.val + 1)

/-- The invariant. `F` is the hop's condition on a witness, `T` the
threads a waive has taken a loan from, `Lv c o` that walker `c` is
live for thread `o`. -/
structure Xa (F : Fin n → Nat → Prop) (T : Nat → Prop) (Lv : Fin n → Nat → Prop) (s : Sys n) :
    Prop where
  pe : ∀ c : Fin n, (122 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 124) → (s.cpu c).l "p" < (s.cpu c).l "e"
  owed : Owed T s
  stands : Stands T Lv s
  ex : ∀ w : Fin n, s.g "on" (w.val + 1) ≠ 0 → ¬ T (w.val + 1) → ExOK F s w

variable {F F' : Fin n → Nat → Prop} {T T' : Nat → Prop} {Lv Lv' : Fin n → Nat → Prop}

/-! ## Carrying a warrant across a step -/

theorem Warranted.keep {g g' : Store} {t q : Nat} (h : Warranted g t q)
    (hb : g' "base" t = g "base" t)
    (hi : ∀ b, g "inh" b = t → g' "inh" b = t ∧ g' "tepri" b = g "tepri" b) :
    Warranted g' t q := by
  rcases h with h | ⟨b, b1, b2, bi, bt⟩
  · exact Or.inl (by rw [hb]; exact h)
  · exact Or.inr ⟨b, b1, b2, (hi b bi).1, by rw [(hi b bi).2]; exact bt⟩

theorem RShape.congr {on on' : Nat → Nat} {c : Cpu} {o : Nat} (h : RShape on c o)
    (ho : on' o = on o) : RShape on' c o := by
  unfold RShape at *
  rw [ho]; exact h

theorem RShape.pc {on : Nat → Nat} {c : Cpu} {o : Nat} (h : RShape on c o) :
    160 ≤ c.pc ∧ c.pc ≤ 212 := by
  obtain ⟨_, _, h3⟩ := h
  omega

/-- A walker on its way to raise `t` stays one: across a step of `k`
that leaves the lending words of the locks lending to `t` and t's
`on` word as they were. -/
theorem Hopw.keep {t q : Nat} (h : Hopw F s t q) (k : Fin n) (c' : Cpu) (g' : Store)
    (hi : ∀ b, s.g "inh" b = t → g' "inh" b = t ∧ g' "tepri" b = s.g "tepri" b)
    (hon : g' "on" t = s.g "on" t)
    (hFa : ∀ c, c ≠ k → F c t → F' c t)
    (hW : ∀ b, s.g "inh" b = t → s.g "tepri" b < q →
      WWit (s.g "on") (s.g "tepri") (s.cpu k) b t → F k t → 124 ≤ (s.cpu k).pc →
      WWit (s.g "on") (s.g "tepri") c' b t ∧ F' k t ∧ 124 ≤ c'.pc) :
    Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q := by
  obtain ⟨b, c, b1, b2, bi, bt, w, f, p99⟩ := h
  have hi' := hi b bi
  have hlt : g' "tepri" b < q := by rw [hi'.2]; exact bt
  by_cases e : c = k
  · rw [e] at w f p99
    obtain ⟨x1, x2, x3⟩ := hW b bi bt w f p99
    refine ⟨b, k, b1, b2, hi'.1, hlt, ?_, x2, ?_⟩
    · show WWit (g' "on") (g' "tepri") (upd s.cpu k c' k) b t
      rw [upd_same]; exact x1.congr hon hi'.2
    · show 124 ≤ (upd s.cpu k c' k).pc
      rw [upd_same]; exact x3
  · refine ⟨b, c, b1, b2, hi'.1, hlt, ?_, hFa c e f, ?_⟩
    · show WWit (g' "on") (g' "tepri") (upd s.cpu k c' c) b t
      rw [upd_ne _ _ _ _ e]; exact w.congr hon hi'.2
    · show 124 ≤ (upd s.cpu k c' c).pc
      rw [upd_ne _ _ _ _ e]; exact p99

/-- A warrant stays one, across such a step; a lender's count may
have become its turnstile's words. -/
theorem Warr.keep {t q : Nat} (h : Warr F s t q) (k : Fin n) (c' : Cpu) (g' : Store)
    (hb : g' "base" t = s.g "base" t)
    (hi : ∀ b, s.g "inh" b = t → g' "inh" b = t ∧ g' "tepri" b = s.g "tepri" b)
    (hon : g' "on" t = s.g "on" t)
    (hFa : ∀ c, c ≠ k → F c t → F' c t)
    (hA : wjA (s.cpu k).pc → (s.cpu k).l "t" = t → (s.cpu k).l "p" = q →
      (wjA c'.pc ∧ c'.l "t" = t ∧ c'.l "p" = q) ∨ Warranted g' t q)
    (hW : ∀ b, s.g "inh" b = t → s.g "tepri" b < q →
      WWit (s.g "on") (s.g "tepri") (s.cpu k) b t → F k t → 124 ≤ (s.cpu k).pc →
      WWit (s.g "on") (s.g "tepri") c' b t ∧ F' k t ∧ 124 ≤ c'.pc) :
    Warr F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q := by
  rcases h with a | ⟨c, ca, ct, cp⟩ | a
  · exact Or.inl (a.keep hb hi)
  · by_cases e : c = k
    · rw [e] at ca ct cp
      rcases hA ca ct cp with ⟨x1, x2, x3⟩ | x
      · refine Or.inr (Or.inl ⟨k, ?_, ?_, ?_⟩)
        · show wjA (upd s.cpu k c' k).pc
          rw [upd_same]; exact x1
        · show (upd s.cpu k c' k).l "t" = t
          rw [upd_same]; exact x2
        · show (upd s.cpu k c' k).l "p" = q
          rw [upd_same]; exact x3
      · exact Or.inl x
    · refine Or.inr (Or.inl ⟨c, ?_, ?_, ?_⟩)
      · show wjA (upd s.cpu k c' c).pc
        rw [upd_ne _ _ _ _ e]; exact ca
      · show (upd s.cpu k c' c).l "t" = t
        rw [upd_ne _ _ _ _ e]; exact ct
      · show (upd s.cpu k c' c).l "p" = q
        rw [upd_ne _ _ _ _ e]; exact cp
  · exact Or.inr (Or.inr (a.keep k c' g' hi hon hFa hW))

/-- A lowering (123): the record of `x` lends its thread a better
level than it did. A warrant by x's old level, or by a walker on its
way from `x`, becomes the lowering walker's, which is then at 124; a
count the lowering walker held is now x's level. -/
theorem Hopw.lower {t q : Nat} (k : Fin n) (c' : Cpu) (g' : Store) (x : Nat)
    (hx1 : 1 ≤ x) (hx2 : x ≤ NLOCKS)
    (hinh : g' "inh" = s.g "inh") (hon : g' "on" = s.g "on")
    (hte : ∀ y, y ≠ x → g' "tepri" y = s.g "tepri" y)
    (hlow : g' "tepri" x < s.g "tepri" x)
    (hFa : ∀ c, c ≠ k → F c t → F' c t)
    (hk99 : ¬ 124 ≤ (s.cpu k).pc)
    (hwit : s.g "inh" x = t → WWit (g' "on") (g' "tepri") c' x t ∧ F' k t ∧ 124 ≤ c'.pc)
    (h : Hopw F s t q ∨ (s.g "inh" x = t ∧ s.g "tepri" x ≤ q)) :
    Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q := by
  have mk : s.g "inh" x = t → s.g "tepri" x ≤ q →
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q := fun hi hq => by
    obtain ⟨w1, w2, w3⟩ := hwit hi
    refine ⟨x, k, hx1, hx2, by show g' "inh" x = t; rw [hinh]; exact hi,
      by show g' "tepri" x < q; omega, ?_, w2, ?_⟩
    · show WWit (g' "on") (g' "tepri") (upd s.cpu k c' k) x t
      rw [upd_same]; exact w1
    · show 124 ≤ (upd s.cpu k c' k).pc
      rw [upd_same]; exact w3
  rcases h with ⟨b, c, b1, b2, bi, bt, w, f, p99⟩ | ⟨hi, hq⟩
  · by_cases eb : b = x
    · rw [eb] at bi bt; exact mk bi (by omega)
    · have ec : c ≠ k := fun e => hk99 (e ▸ p99)
      refine ⟨b, c, b1, b2, by show g' "inh" b = t; rw [hinh]; exact bi,
        by show g' "tepri" b < q; rw [hte b eb]; exact bt, ?_, hFa c ec f, ?_⟩
      · show WWit (g' "on") (g' "tepri") (upd s.cpu k c' c) b t
        rw [upd_ne _ _ _ _ ec]; exact w.congr (by rw [hon]) (hte b eb)
      · show 124 ≤ (upd s.cpu k c' c).pc
        rw [upd_ne _ _ _ _ ec]; exact p99
  · exact mk hi hq

theorem Warr.lower {t q : Nat} (k : Fin n) (c' : Cpu) (g' : Store) (x : Nat)
    (hx1 : 1 ≤ x) (hx2 : x ≤ NLOCKS)
    (hb : g' "base" = s.g "base") (hinh : g' "inh" = s.g "inh") (hon : g' "on" = s.g "on")
    (hte : ∀ y, y ≠ x → g' "tepri" y = s.g "tepri" y)
    (hlow : g' "tepri" x < s.g "tepri" x)
    (hFa : ∀ c, c ≠ k → F c t → F' c t)
    (hk99 : ¬ 124 ≤ (s.cpu k).pc)
    (hwit : s.g "inh" x = t → WWit (g' "on") (g' "tepri") c' x t ∧ F' k t ∧ 124 ≤ c'.pc)
    (hk : wjA (s.cpu k).pc → (s.cpu k).l "t" = t → (s.cpu k).l "p" = q →
      s.g "inh" x = t ∧ g' "tepri" x = q)
    (h : Warr F s t q) :
    Warr F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q := by
  rcases h with (a | ⟨b, b1, b2, bi, bt⟩) | ⟨c, ca, ct, cp⟩ | a
  · exact Or.inl (show Warranted g' t q from Or.inl (by rw [hb]; exact a))
  · by_cases eb : b = x
    · rw [eb] at bi bt
      exact Or.inr (Or.inr (Hopw.lower k c' g' x hx1 hx2 hinh hon hte hlow hFa hk99 hwit
        (Or.inr ⟨bi, by omega⟩)))
    · exact Or.inl (show Warranted g' t q from
        Or.inr ⟨b, b1, b2, by rw [hinh]; exact bi, by rw [hte b eb]; exact bt⟩)
  · by_cases e : c = k
    · rw [e] at ca ct cp
      obtain ⟨x1, x2⟩ := hk ca ct cp
      exact Or.inl (show Warranted g' t q from Or.inr ⟨x, hx1, hx2, by rw [hinh]; exact x1, x2⟩)
    · refine Or.inr (Or.inl ⟨c, ?_, ?_, ?_⟩)
      · show wjA (upd s.cpu k c' c).pc
        rw [upd_ne _ _ _ _ e]; exact ca
      · show (upd s.cpu k c' c).l "t" = t
        rw [upd_ne _ _ _ _ e]; exact ct
      · show (upd s.cpu k c' c).l "p" = q
        rw [upd_ne _ _ _ _ e]; exact cp
  · exact Or.inr (Or.inr (Hopw.lower k c' g' x hx1 hx2 hinh hon hte hlow hFa hk99 hwit (Or.inl a)))

/-- A thread's clauses in a new state, from the old: its CPU's
classes have not grown, and each level still in hand is still
warranted. -/
theorem ExOK.move {w : Fin n} (h : ExOK F s w) (s' : Sys n)
    (hbs : (51 ≤ (s'.cpu w).pc ∧ (s'.cpu w).pc ≤ 61) →
      (51 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 61) ∧ (s'.cpu w).l "b" = (s.cpu w).l "b" ∧
      s'.g "base" (w.val + 1) = s.g "base" (w.val + 1))
    (hbk : (s'.cpu w).pc = 54 → (s.cpu w).pc = 54 ∧ (s'.cpu w).l "bk" = (s.cpu w).l "bk" ∧
      (s'.cpu w).l "q" = (s.cpu w).l "q" ∧
      (s'.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
        Hopw F' s' (w.val + 1) ((s.cpu w).l "q")))
    (hH : ∀ q, (s.cpu w).pc = 54 → Hopw F s (w.val + 1) q → Hopw F' s' (w.val + 1) q)
    (hwn : ∀ q, wants (s'.cpu w) (s'.g "tpri" (w.val + 1)) q →
      wants (s.cpu w) (s.g "tpri" (w.val + 1)) q)
    (hWr : ∀ q, wants (s.cpu w) (s.g "tpri" (w.val + 1)) q → Warr F s (w.val + 1) q →
      Warr F' s' (w.val + 1) q) :
    ExOK F' s' w := by
  refine ⟨fun hp => ?_, fun hp => ?_, fun q hq => hWr q (hwn q hq) (h.warr q (hwn q hq))⟩
  · obtain ⟨a, b, c⟩ := hbs hp
    rw [b, c]; exact h.bs a
  · obtain ⟨a, b, c, d⟩ := hbk hp
    rw [b, c]
    rcases h.bk a with x | x
    · rcases d with y | y
      · exact Or.inl (by rw [y]; exact x)
      · exact Or.inr y
    · exact Or.inr (hH _ a x)

/-- Another thread's clauses, across a step of `k`. -/
theorem ExOK.other {w : Fin n} (h : ExOK F s w) (k : Fin n) (c' : Cpu) (g' : Store) (hw : w ≠ k)
    (hb : g' "base" (w.val + 1) = s.g "base" (w.val + 1))
    (htp : g' "tpri" (w.val + 1) = s.g "tpri" (w.val + 1))
    (hbk : (s.cpu w).pc = 54 →
      g' "back" ((w.val + 1) * 4 + (s.cpu w).l "q") = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) ((s.cpu w).l "q"))
    (hH : ∀ q, (s.cpu w).pc = 54 → Hopw F s (w.val + 1) q →
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) q)
    (hWr : ∀ q, wants (s.cpu w) (s.g "tpri" (w.val + 1)) q → Warr F s (w.val + 1) q →
      Warr F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) q) :
    ExOK F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } w := by
  have hc : (upd s.cpu k c' w) = s.cpu w := upd_ne _ _ _ _ hw
  refine h.move _ (fun hp => ?_) (fun hp => ?_) hH (fun q hq => ?_) hWr
  · replace hp : 51 ≤ (upd s.cpu k c' w).pc ∧ (upd s.cpu k c' w).pc ≤ 61 := hp
    rw [hc] at hp
    exact ⟨hp, by show (upd s.cpu k c' w).l "b" = _; rw [hc], hb⟩
  · replace hp : (upd s.cpu k c' w).pc = 54 := hp
    rw [hc] at hp
    exact ⟨hp, by show (upd s.cpu k c' w).l "bk" = _; rw [hc],
      by show (upd s.cpu k c' w).l "q" = _; rw [hc], hbk hp⟩
  · replace hq : wants (upd s.cpu k c' w) (g' "tpri" (w.val + 1)) q := hq
    rw [hc, htp] at hq; exact hq

/-! ## The loans that stand, across a step -/

theorem Stands.wr (h : Stands T Lv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hLv : ∀ c (j : Fin n), Lv' c (j.val + 1) → RShape (s.g "on") (s.cpu c) (j.val + 1) →
      Lv c (j.val + 1))
    (hj : ∀ j : Fin n, g' "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) → (∃ c, Lv' c (j.val + 1)) →
      s.g "on" (j.val + 1) ≠ 0 ∧ ¬ T (j.val + 1) ∧ g' "on" (j.val + 1) = s.g "on" (j.val + 1))
    (hw : ∀ (j : Fin n) (b : Nat), s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) →
      s.g "inh" b = j.val + 1 →
      (∃ c : Fin n, RShape (s.g "on") (s.cpu c) (j.val + 1) ∧ (s.cpu c).l "x" = b) →
      g' "inh" b = j.val + 1 ∧ g' "tepri" b ≤ s.g "tepri" b)
    (k94 : c'.pc = 119 →
      ((s.cpu k).pc = 119 ∧ c'.l "x" = (s.cpu k).l "x") ∨ s.g "inh" (c'.l "x") = 0)
    (kR : ∀ j : Fin n, s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) → Lv' k (j.val + 1) →
      RShape (s.g "on") c' (j.val + 1) →
      (RShape (s.g "on") (s.cpu k) (j.val + 1) ∧ c'.l "x" = (s.cpu k).l "x" ∧
        c'.l "p" = (s.cpu k).l "p") ∨
      (g' "inh" (c'.l "x") = j.val + 1 ∧ g' "tepri" (c'.l "x") ≤ c'.l "p" ∧
        ∀ c2 : Fin n, c2 ≠ k → (s.cpu c2).pc = 119 → (s.cpu c2).l "x" ≠ c'.l "x")) :
    Stands T' Lv' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro c j hon' hT' hL' hR'
  replace hon' : g' "on" (j.val + 1) ≠ 0 := hon'
  replace hR' : RShape (g' "on") (upd s.cpu k c' c) (j.val + 1) := hR'
  obtain ⟨hon, hT, hoe⟩ := hj j hon' hT' ⟨c, hL'⟩
  show g' "inh" ((upd s.cpu k c' c).l "x") = j.val + 1 ∧
    g' "tepri" ((upd s.cpu k c' c).l "x") ≤ (upd s.cpu k c' c).l "p" ∧
    ∀ c2 : Fin n, (upd s.cpu k c' c2).pc = 119 → (upd s.cpu k c' c2).l "x" ≠ (upd s.cpu k c' c).l "x"
  by_cases e : c = k
  · rw [e] at hL' hR' ⊢
    rw [upd_same] at hR' ⊢
    have hpc := hR'.pc
    have key : g' "inh" (c'.l "x") = j.val + 1 ∧ g' "tepri" (c'.l "x") ≤ c'.l "p" ∧
        ∀ c2 : Fin n, c2 ≠ k → (s.cpu c2).pc = 119 → (s.cpu c2).l "x" ≠ c'.l "x" := by
      rcases kR j hon hT' hL' (hR'.congr hoe.symm) with ⟨r, ex, ep⟩ | r
      · obtain ⟨a1, a2, a3⟩ := h k j hon hT (hLv _ _ hL' r) r
        obtain ⟨b1, b2⟩ := hw j _ hon hT' a1 ⟨k, r, rfl⟩
        rw [ex, ep]
        exact ⟨b1, Nat.le_trans b2 a2, fun c2 _ => a3 c2⟩
      · exact r
    obtain ⟨a1, a2, a3⟩ := key
    refine ⟨a1, a2, fun c2 hc2 => ?_⟩
    by_cases e2 : c2 = k
    · rw [e2, upd_same] at hc2; omega
    · rw [upd_ne _ _ _ _ e2] at hc2 ⊢; exact a3 c2 e2 hc2
  · rw [upd_ne _ _ _ _ e] at hR' ⊢
    have r := hR'.congr hoe.symm
    obtain ⟨a1, a2, a3⟩ := h c j hon hT (hLv _ _ hL' r) r
    obtain ⟨b1, b2⟩ := hw j _ hon hT' a1 ⟨c, r, rfl⟩
    refine ⟨b1, Nat.le_trans b2 a2, fun c2 hc2 => ?_⟩
    by_cases e2 : c2 = k
    · rw [e2, upd_same] at hc2 ⊢
      rcases k94 hc2 with ⟨p94, ex⟩ | z
      · rw [ex]; exact a3 k p94
      · intro ex
        rw [ex, a1] at z; omega
    · rw [upd_ne _ _ _ _ e2] at hc2 ⊢; exact a3 c2 hc2

theorem Owed.wr (h : Owed T s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hon : ∀ j : Fin n, g' "on" (j.val + 1) ≠ 0 → s.g "on" (j.val + 1) ≠ 0)
    (hTk : ∀ t, T t → T' t)
    (k110 : c'.pc = 135 → ((s.cpu k).pc = 135 ∧ c'.l "i" = (s.cpu k).l "i") ∨
      ∀ j : Fin n, c'.l "i" = j.val + 1 → T' (j.val + 1)) :
    Owed T' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro c j hp hi ho
  replace hp : (upd s.cpu k c' c).pc = 135 := hp
  replace hi : (upd s.cpu k c' c).l "i" = j.val + 1 := hi
  have ho' := hon j ho
  by_cases e : c = k
  · rw [e, upd_same] at hp hi
    rcases k110 hp with ⟨p, ei⟩ | z
    · exact hTk _ (h k j p (by rw [← ei]; exact hi) ho')
    · exact z j hi
  · rw [upd_ne _ _ _ _ e] at hp hi
    exact hTk _ (h c j hp hi ho')

/-! ## The frame -/

/-- **The invariant across a step that writes no `on` word and
lowers no loan.** What the step may do to the lending words: clear a
turnstile, or rewrite one, only if it lends to a thread that is not
enrolled or is tainted after the step, or is the stepping thread's
own and no walker's loan stands there (`hinh`). Of the stepping CPU
the caller says what each role it may be in becomes (`k...`), and
shows its own thread's clauses (`kex`). -/
theorem Xa.frame (h : Xa F T Lv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hFa : ∀ c (w : Fin n), c ≠ k → w ≠ k → F c (w.val + 1) → F' c (w.val + 1))
    (hTk : ∀ t, T t → T' t)
    (hLv : ∀ c (j : Fin n), Lv' c (j.val + 1) → RShape (s.g "on") (s.cpu c) (j.val + 1) →
      Lv c (j.val + 1))
    (hon : g' "on" = s.g "on")
    (htp : ∀ w : Fin n, w ≠ k → g' "tpri" (w.val + 1) = s.g "tpri" (w.val + 1))
    (hbase : ∀ w : Fin n, s.g "on" (w.val + 1) ≠ 0 → g' "base" (w.val + 1) = s.g "base" (w.val + 1))
    (hinh : ∀ (j : Fin n) (b : Nat), s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) →
      s.g "inh" b = j.val + 1 →
      (j ≠ k ∨ ∃ c : Fin n, RShape (s.g "on") (s.cpu c) (j.val + 1) ∧ (s.cpu c).l "x" = b) →
      g' "inh" b = j.val + 1 ∧ g' "tepri" b = s.g "tepri" b)
    (hbk : ∀ w : Fin n, w ≠ k → s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) → (s.cpu w).pc = 54 →
      g' "back" ((w.val + 1) * 4 + (s.cpu w).l "q") = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) ((s.cpu w).l "q"))
    (kpe : (122 ≤ c'.pc ∧ c'.pc ≤ 124) → c'.l "p" < c'.l "e")
    (k110 : c'.pc = 135 → ((s.cpu k).pc = 135 ∧ c'.l "i" = (s.cpu k).l "i") ∨
      ∀ j : Fin n, c'.l "i" = j.val + 1 → T' (j.val + 1))
    (k94 : c'.pc = 119 →
      ((s.cpu k).pc = 119 ∧ c'.l "x" = (s.cpu k).l "x") ∨ s.g "inh" (c'.l "x") = 0)
    (kR : ∀ j : Fin n, s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) → Lv' k (j.val + 1) →
      RShape (s.g "on") c' (j.val + 1) →
      (RShape (s.g "on") (s.cpu k) (j.val + 1) ∧ c'.l "x" = (s.cpu k).l "x" ∧
        c'.l "p" = (s.cpu k).l "p") ∨
      (g' "inh" (c'.l "x") = j.val + 1 ∧ g' "tepri" (c'.l "x") ≤ c'.l "p" ∧
        ∀ c2 : Fin n, c2 ≠ k → (s.cpu c2).pc = 119 → (s.cpu c2).l "x" ≠ c'.l "x"))
    (kA : ∀ (w : Fin n) q, s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) → wjA (s.cpu k).pc →
      (s.cpu k).l "t" = w.val + 1 → (s.cpu k).l "p" = q →
      (wjA c'.pc ∧ c'.l "t" = w.val + 1 ∧ c'.l "p" = q) ∨ Warranted g' (w.val + 1) q)
    (kW : ∀ (w : Fin n) b q, s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) →
      (wants (s.cpu w) (s.g "tpri" (w.val + 1)) q ∨ (s.cpu w).pc = 54) →
      s.g "inh" b = w.val + 1 → s.g "tepri" b < q →
      WWit (s.g "on") (s.g "tepri") (s.cpu k) b (w.val + 1) → F k (w.val + 1) → 124 ≤ (s.cpu k).pc →
      WWit (s.g "on") (s.g "tepri") c' b (w.val + 1) ∧ F' k (w.val + 1) ∧ 124 ≤ c'.pc)
    (kex : s.g "on" (k.val + 1) ≠ 0 → ¬ T' (k.val + 1) →
      ExOK F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } k) :
    Xa F' T' Lv' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · show (122 ≤ (upd s.cpu k c' c).pc ∧ (upd s.cpu k c' c).pc ≤ 124) →
      (upd s.cpu k c' c).l "p" < (upd s.cpu k c' c).l "e"
    by_cases e : c = k
    · rw [e, upd_same]; exact kpe
    · rw [upd_ne _ _ _ _ e]; exact h.pe c
  · exact h.owed.wr k c' g' (fun j a => by rw [hon] at a; exact a) hTk k110
  · refine h.stands.wr k c' g' hLv (fun j a b _ => ?_) (fun j b a1 a2 a3 a4 => ?_) k94 kR
    · rw [hon] at a ⊢; exact ⟨a, hT' _ b, rfl⟩
    · obtain ⟨x1, x2⟩ := hinh j b a1 a2 a3 (by
        by_cases e : j = k
        · rw [e] at a4; exact Or.inr (by rw [e]; exact a4)
        · exact Or.inl e)
      exact ⟨x1, Nat.le_of_eq x2⟩
  · replace hw : g' "on" (w.val + 1) ≠ 0 := hw
    rw [hon] at hw
    by_cases e : w = k
    · rw [e] at hw hTw ⊢; exact kex hw hTw
    · have old := h.ex w hw (hT' _ hTw)
      have hi := fun b bi => hinh w b hw hTw bi (Or.inl e)
      have hone : g' "on" (w.val + 1) = s.g "on" (w.val + 1) := by rw [hon]
      refine old.other k c' g' e (hbase w hw) (htp w e) (hbk w e hw hTw) (fun q hp a => ?_)
        (fun q hq a => ?_)
      · exact a.keep k c' g' hi hone (fun c hc => hFa c w hc e)
          (fun b bi bt => kW w b q hw hTw (Or.inr hp) bi bt)
      · exact a.keep k c' g' (hbase w hw) hi hone (fun c hc => hFa c w hc e) (kA w q hw hTw)
          (fun b bi bt => kW w b q hw hTw (Or.inl hq) bi bt)

/-- The frame for a walker's step that keeps it asleep-bound (78 to
223 before and after) and leaves its own level as it was: its own
clause is carried like another thread's. -/
theorem Xa.frameQ (h : Xa F T Lv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hq : 78 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 223) (hq' : 78 ≤ c'.pc ∧ c'.pc ≤ 223)
    (hFa : ∀ c (w : Fin n), c ≠ k → F c (w.val + 1) → F' c (w.val + 1))
    (hTk : ∀ t, T t → T' t)
    (hLv : ∀ c (j : Fin n), Lv' c (j.val + 1) → RShape (s.g "on") (s.cpu c) (j.val + 1) →
      Lv c (j.val + 1))
    (hon : g' "on" = s.g "on")
    (htp : ∀ w : Fin n, g' "tpri" (w.val + 1) = s.g "tpri" (w.val + 1))
    (hbase : ∀ w : Fin n, s.g "on" (w.val + 1) ≠ 0 → g' "base" (w.val + 1) = s.g "base" (w.val + 1))
    (hinh : ∀ (j : Fin n) (b : Nat), s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) →
      s.g "inh" b = j.val + 1 → g' "inh" b = j.val + 1 ∧ g' "tepri" b = s.g "tepri" b)
    (hbk : ∀ w : Fin n, w ≠ k → s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) → (s.cpu w).pc = 54 →
      g' "back" ((w.val + 1) * 4 + (s.cpu w).l "q") = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) ((s.cpu w).l "q"))
    (kpe : (122 ≤ c'.pc ∧ c'.pc ≤ 124) → c'.l "p" < c'.l "e")
    (k110 : c'.pc = 135 → ((s.cpu k).pc = 135 ∧ c'.l "i" = (s.cpu k).l "i") ∨
      ∀ j : Fin n, c'.l "i" = j.val + 1 → T' (j.val + 1))
    (k94 : c'.pc = 119 →
      ((s.cpu k).pc = 119 ∧ c'.l "x" = (s.cpu k).l "x") ∨ s.g "inh" (c'.l "x") = 0)
    (kR : ∀ j : Fin n, s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) → Lv' k (j.val + 1) →
      RShape (s.g "on") c' (j.val + 1) →
      (RShape (s.g "on") (s.cpu k) (j.val + 1) ∧ c'.l "x" = (s.cpu k).l "x" ∧
        c'.l "p" = (s.cpu k).l "p") ∨
      (g' "inh" (c'.l "x") = j.val + 1 ∧ g' "tepri" (c'.l "x") ≤ c'.l "p" ∧
        ∀ c2 : Fin n, c2 ≠ k → (s.cpu c2).pc = 119 → (s.cpu c2).l "x" ≠ c'.l "x"))
    (kA : ∀ (w : Fin n) q, s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) → wjA (s.cpu k).pc →
      (s.cpu k).l "t" = w.val + 1 → (s.cpu k).l "p" = q →
      (wjA c'.pc ∧ c'.l "t" = w.val + 1 ∧ c'.l "p" = q) ∨ Warranted g' (w.val + 1) q)
    (kW : ∀ (w : Fin n) b q, s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) →
      (wants (s.cpu w) (s.g "tpri" (w.val + 1)) q ∨ (s.cpu w).pc = 54) →
      s.g "inh" b = w.val + 1 → s.g "tepri" b < q →
      WWit (s.g "on") (s.g "tepri") (s.cpu k) b (w.val + 1) → F k (w.val + 1) → 124 ≤ (s.cpu k).pc →
      WWit (s.g "on") (s.g "tepri") c' b (w.val + 1) ∧ F' k (w.val + 1) ∧ 124 ≤ c'.pc) :
    Xa F' T' Lv' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  refine h.frame k c' g' (fun c w hc _ => hFa c w hc) hTk hLv hon (fun w _ => htp w) hbase
    (fun j b a1 a2 a3 _ => hinh j b a1 a2 a3) hbk kpe k110 k94 kR kA kW (fun hw hTw => ?_)
  have old := h.ex k hw (hT' _ hTw)
  have hone : g' "on" (k.val + 1) = s.g "on" (k.val + 1) := by rw [hon]
  have hwq : ∀ q, wants (s.cpu k) (s.g "tpri" (k.val + 1)) q ↔ q = s.g "tpri" (k.val + 1) := by
    intro q; unfold wants; constructor
    · intro a; omega
    · intro a; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq.1, hq.2, a⟩)))
  refine old.move _ (fun hp => ?_) (fun hp => ?_) (fun q hp _ => by omega) (fun q hw' => ?_)
    (fun q hw' a => ?_)
  · replace hp : 51 ≤ (upd s.cpu k c' k).pc ∧ (upd s.cpu k c' k).pc ≤ 61 := hp
    rw [upd_same] at hp; omega
  · replace hp : (upd s.cpu k c' k).pc = 54 := hp
    rw [upd_same] at hp; omega
  · replace hw' : wants (upd s.cpu k c' k) (g' "tpri" (k.val + 1)) q := hw'
    rw [upd_same, htp] at hw'
    refine (hwq q).2 ?_
    unfold wants at hw'; omega
  · exact a.keep k c' g' (hbase k hw) (fun b bi => hinh k b hw hTw bi) hone (fun c hc => hFa c k hc)
      (kA k q hw hTw)
      (fun b bi bt => kW k b q hw hTw (Or.inl hw') bi bt)


/-- A thread's clauses across a walker's step that keeps the walker
asleep-bound: the walker's own thread like any other. -/
theorem ExOK.stepQ {w : Fin n} (old : ExOK F s w) (k : Fin n) (c' : Cpu) (g' : Store)
    (hq : 78 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 223) (hq' : 78 ≤ c'.pc ∧ c'.pc ≤ 223)
    (hb : g' "base" (w.val + 1) = s.g "base" (w.val + 1))
    (htp : g' "tpri" (w.val + 1) = s.g "tpri" (w.val + 1))
    (hbk : g' "back" = s.g "back")
    (hH : ∀ q, Hopw F s (w.val + 1) q →
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) q)
    (hWr : ∀ q, Warr F s (w.val + 1) q →
      Warr F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) q) :
    ExOK F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } w := by
  by_cases e : w = k
  · refine old.move _ (fun hp => ?_) (fun hp => ?_) (fun q _ a => hH q a) (fun q hw' => ?_)
      (fun q _ a => hWr q a)
    · replace hp : 51 ≤ (upd s.cpu k c' w).pc ∧ (upd s.cpu k c' w).pc ≤ 61 := hp
      rw [e, upd_same] at hp; omega
    · replace hp : (upd s.cpu k c' w).pc = 54 := hp
      rw [e, upd_same] at hp; omega
    · replace hw' : wants (upd s.cpu k c' w) (g' "tpri" (w.val + 1)) q := hw'
      rw [htp] at hw'
      rw [e, upd_same] at hw'
      rw [e]
      unfold wants at hw' ⊢
      omega
  · exact old.other k c' g' e hb htp (fun _ => Or.inl (by rw [hbk])) (fun q _ a => hH q a)
      (fun q _ a => hWr q a)

/-- A warrant across a step of a CPU that is in no lender's role and
writes none of the words a warrant reads. -/
theorem Warr.quiet {t q : Nat} (a : Warr F s t q) (k : Fin n) (c' : Cpu) (g' : Store)
    (hb : g' "base" = s.g "base") (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (ho : g' "on" = s.g "on") (hFa : ∀ c, c ≠ k → F c t → F' c t)
    (hA : ¬ wjA (s.cpu k).pc) (h124 : (s.cpu k).pc < 124) :
    Warr F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q :=
  a.keep k c' g' (by rw [hb]) (fun b bi => ⟨by rw [hi]; exact bi, by rw [ht]⟩) (by rw [ho]) hFa
    (fun x => absurd x hA) (fun b _ _ _ _ p124 => by omega)

/-- A count of the records that lend is some record's
(lend_walk2_warr_step.lean's `lockSum_pos`, which is not imported:
that module's tactics would be this family's by name). -/
theorem w_lockSum_pos (g : Store) (t p : Nat) :
    ∀ N, lockSum g t p N ≠ 0 → ∃ b, 1 ≤ b ∧ b ≤ N ∧ g "inh" b = t ∧ g "tepri" b = p
  | 0 => fun h => absurd rfl h
  | N + 1 => fun h => by
    simp only [lockSum] at h
    by_cases e : lk g t p (N + 1) = 0
    · obtain ⟨b, b1, b2, b3⟩ := w_lockSum_pos g t p N (by omega)
      exact ⟨b, b1, by omega, b3⟩
    · refine ⟨N + 1, by omega, Nat.le_refl _, ?_⟩
      unfold lk at e
      split at e
      · rename_i x; exact ⟨x.1.symm, x.2.symm⟩
      · exact absurd rfl e

theorem w_cpuSum_pos {cpu : Fin n → Cpu} {f : Cpu → Nat} (h : cpuSum cpu f ≠ 0) :
    ∃ c, f (cpu c) ≠ 0 :=
  Classical.byContradiction fun hn =>
    h (cpuSum_eq_zero fun c => Classical.byContradiction fun e => hn ⟨c, e⟩)

/-- A thread with its `on` word set is a thread. -/
theorem w_on_thread (hC : CInv s) {o : Nat} (h : s.g "on" o ≠ 0) : ∃ j : Fin n, j.val + 1 = o := by
  have h1 : ¬ (o = 0 ∨ n < o) := fun e => h (hC.onDead o e)
  exact ⟨⟨o - 1, by omega⟩, by show o - 1 + 1 = o; omega⟩

/-- The thread a release has popped is enrolled nowhere, from the end
of the pop to the wake. -/
theorem popped_on (hP : Popped s) (k : Fin n)
    (hp : 299 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 335) : s.g "on" ((s.cpu k).l "t") = 0 := by
  obtain ⟨_, _, _, _, e0, _⟩ := hP k (show popP (s.cpu k).pc by unfold popP; omega)
  have h0 := e0 (by omega)
  have hno : (290 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 298) = False := eq_false (by omega)
  simp only [pT, hno, ↓reduceIte] at h0
  exact h0

/-! ## What the caller keeps of the parameters -/

/-- The layers a step of `Xa` reads of the state before. -/
structure XPre (s : Sys n) : Prop extends HPre s where
  hop : WHop s

theorem xpre (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) : XPre s :=
  { hpre hn h with hop := whop_reach hn h }

/-- What the caller keeps of the parameters across a step of `k`:
the hop's condition survives, of another thread than one stepping
through its count, holds of a walker that has not read its thread's
count, and is implied by the count being as read; a mark stays but
for the thread's own enrolment, is set by a waive, and is set at an
enrolment with a waive's count owed; no walker past its read of its
thread's lock becomes live, none is live for a thread just enrolled,
and one at the raise is; and a walker that leaves at the comparison
did not satisfy the hop's condition. -/
structure XH (F F' : Fin n → Nat → Prop) (T T' : Nat → Prop) (Lv Lv' : Fin n → Nat → Prop)
    (s : Sys n) (k : Fin n) : Prop where
  fa : ∀ c (w : Fin n), c ≠ k → ((s.cpu k).pc = 39 → w ≠ k) → F c (w.val + 1) → F' c (w.val + 1)
  fk : ∀ o, (s.cpu k).l "o" = o → F k o → F' k o
  fn : (s.cpu k).pc ≤ 157 → ∀ o, F' k o
  fo : ∀ c o, c ≠ k → (s.cpu c).pc ≤ 158 → F' c o
  fh : ∀ c o, FreshC (s.g "ep") (s.cpu c) o → F c o
  tk : ∀ t, T t → T' t ∨ ((s.cpu k).pc = 38 ∧ t = k.val + 1)
  t134 : (s.cpu k).pc = 134 → T' (s.g "inh" ((s.cpu k).l "x"))
  t38 : (s.cpu k).pc = 38 → ∀ c : Fin n, (s.cpu c).pc = 135 → (s.cpu c).l "i" = k.val + 1 →
    T' (k.val + 1)
  lv : ∀ c (j : Fin n), Lv' c (j.val + 1) → RShape (s.g "on") (s.cpu c) (j.val + 1) →
    Lv c (j.val + 1)
  l38 : (s.cpu k).pc = 38 → ∀ c, ¬ Lv' c (k.val + 1)
  l212 : (s.cpu k).pc = 212 → Lv k ((s.cpu k).l "o")
  n178 : (s.cpu k).pc = 178 →
    ((s.cpu k).l "e1" ≠ (s.cpu k).l "e0" ∨ (s.cpu k).l "ml" ≠ (s.cpu k).l "l2") →
    ∀ b o, WWit (s.g "on") (s.g "tepri") (s.cpu k) b o → ¬ F k o

theorem XH.tk' {k : Fin n} (H : XH F F' T T' Lv Lv' s k) (h38 : (s.cpu k).pc ≠ 38) :
    ∀ t, T t → T' t := fun t a => (H.tk t a).elim id (fun b => absurd b.1 h38)

theorem XH.faw {k : Fin n} (H : XH F F' T T' Lv Lv' s k) :
    ∀ c (w : Fin n), c ≠ k → w ≠ k → F c (w.val + 1) → F' c (w.val + 1) :=
  fun c w hc hw => H.fa c w hc (fun _ => hw)

theorem XH.fa' {k : Fin n} (H : XH F F' T T' Lv Lv' s k) (h39 : (s.cpu k).pc ≠ 39) :
    ∀ c (w : Fin n), c ≠ k → F c (w.val + 1) → F' c (w.val + 1) :=
  fun c w hc => H.fa c w hc (fun e => absurd e h39)

/-! ## The table -/

abbrev xH1 (p : Nat) : Prop := 124 ≤ p ∧ p ≤ 159
abbrev xE (p : Nat) : Prop := 122 ≤ p ∧ p ≤ 124
abbrev xB (p : Nat) : Prop := 51 ≤ p ∧ p ≤ 61
abbrev xR (p : Nat) : Prop := p = 57 ∨ p = 62
abbrev xL (p : Nat) : Prop := 63 ≤ p ∧ p ≤ 77
abbrev xQ (p : Nat) : Prop := 78 ≤ p ∧ p ≤ 223

/-- The instruction at `p` keeps the invariant, by its text. -/
def xOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && ins.keepsW "tpri" && ins.keepsW "base" && ins.keepsW "inh" &&
  ins.keepsW "tepri" && ins.keepsW "back" &&
  (ins.nextPcs p).all fun q =>
    decide (wjA p → wjA q ∧ ins.def? ≠ some "t" ∧ ins.def? ≠ some "p") &&
    decide (xH1 p → xH1 q ∧ ins.def? ≠ some "x" ∧ ins.def? ≠ some "o" ∧ ins.def? ≠ some "p") &&
    decide ((wLate q ↔ wLate p) ∧ (wLate p → ins.def? ≠ some "x" ∧ ins.def? ≠ some "o" ∧
      ins.def? ≠ some "p" ∧ ins.def? ≠ some "l2")) &&
    decide (p ≠ 177 ∧ p ≠ 178 ∧ q ≠ 177 ∧ q ≠ 178 ∧ q ≠ 119 ∧ q ≠ 135 ∧ q ≠ 54 ∧ q ≠ 55 ∧
      q ≠ 56) &&
    decide (xE q → xE p ∧ ins.def? ≠ some "p" ∧ ins.def? ≠ some "e") &&
    decide (xB q → xB p ∧ ins.def? ≠ some "b") &&
    decide (xR q → xR p ∧ ins.def? ≠ some "r") &&
    decide (xL q → xL p ∧ ins.def? ≠ some "p") &&
    decide (xQ q → xQ p)

/-- What a CPU's step keeps of the roles the invariant reads. -/
structure KeepF (c c' : Cpu) : Prop where
  a : wjA c.pc → wjA c'.pc ∧ c'.l "t" = c.l "t" ∧ c'.l "p" = c.l "p"
  w : ∀ (on tep : Nat → Nat) b o, WWit on tep c b o → 124 ≤ c.pc →
    WWit on tep c' b o ∧ 124 ≤ c'.pc
  r : ∀ (on : Nat → Nat) o, RShape on c' o →
    RShape on c o ∧ c'.l "x" = c.l "x" ∧ c'.l "p" = c.l "p"
  n119 : c'.pc ≠ 119
  n135 : c'.pc ≠ 135
  n54 : c'.pc ≠ 54
  e : (122 ≤ c'.pc ∧ c'.pc ≤ 124) → (122 ≤ c.pc ∧ c.pc ≤ 124) ∧ c'.l "p" = c.l "p" ∧ c'.l "e" = c.l "e"
  b : (51 ≤ c'.pc ∧ c'.pc ≤ 61) → (51 ≤ c.pc ∧ c.pc ≤ 61) ∧ c'.l "b" = c.l "b"
  wn : ∀ tp q, wants c' tp q → wants c tp q

/-- An instruction that passes keeps them. -/
theorem x_of_ok {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (h : xOK c.pc ins = true) :
    KeepF c (execInstr g c v ins).2 := by
  simp only [xOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA, hH1⟩, hH2⟩, hN⟩, hE⟩, hB⟩, hR⟩, hL⟩, hQ⟩ := h.2 _ (Wait.exec_pc_mem g c v ins)
  obtain ⟨np7, np8, nq7, nq8, n119, n135, n54, n55, n56⟩ := hN
  have hl : ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
    fun y hy => Wait.exec_keeps g c v hy
  refine ⟨fun a => ?_, fun on tep b o w p124 => ?_, fun on o r => ?_, n119, n135, n54,
    fun a => ?_, fun a => ?_, fun tp q a => ?_⟩
  · obtain ⟨x1, x2, x3⟩ := hA a
    exact ⟨x1, hl _ x2, hl _ x3⟩
  · obtain ⟨w1, w2, w3, w4⟩ := w
    rcases w4 with d | d | d
    · obtain ⟨x1, x2, x3, x4⟩ := hH1 ⟨p124, d.2⟩
      exact ⟨⟨by rw [hl _ x2]; exact w1, by rw [hl _ x3]; exact w2, by rw [hl _ x4]; exact w3,
        Or.inl ⟨Or.inr x1.1, x1.2⟩⟩, x1.1⟩
    · obtain ⟨x2, x3, x4, x5⟩ := hH2.2 d.1
      have x1 := hH2.1.2 d.1
      exact ⟨⟨by rw [hl _ x2]; exact w1, by rw [hl _ x3]; exact w2, by rw [hl _ x4]; exact w3,
        Or.inr (Or.inl ⟨x1, by rw [hl _ x5]; exact d.2⟩)⟩, by omega⟩
    · exact absurd d.1 (by omega)
  · obtain ⟨r1, r2, r3⟩ := r
    have d : wLate (execInstr g c v ins).2.pc := by
      rcases r3 with d | d
      · exact d
      · exact absurd d.1 (by omega)
    have d0 := hH2.1.1 d
    obtain ⟨x2, x3, x4, x5⟩ := hH2.2 d0
    rw [hl _ x3] at r1
    rw [hl _ x5] at r2
    exact ⟨⟨r1, r2, Or.inl d0⟩, hl _ x2, hl _ x4⟩
  · obtain ⟨x1, x2, x3⟩ := hE a
    exact ⟨x1, hl _ x2, hl _ x3⟩
  · obtain ⟨x1, x2⟩ := hB a
    exact ⟨x1, hl _ x2⟩
  · unfold wants at a ⊢
    rcases a with a | a | a | a | a
    · exact absurd a.1 n55
    · exact absurd a.1 n56
    · obtain ⟨x1, x2⟩ := hR a.1
      exact Or.inr (Or.inr (Or.inl ⟨x1, by rw [← hl _ x2]; exact a.2⟩))
    · obtain ⟨x1, x2⟩ := hL a.1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x1, by rw [← hl _ x2]; exact a.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hQ ⟨a.1, a.2.1⟩).1, (hQ ⟨a.1, a.2.1⟩).2, a.2.2⟩)))

/-- The pcs that fail the check: the writers of the six words, the
thread's scan where a level comes to hand, the walker's steps into
and out of a role, and three pcs no run reaches. -/
def xX : List Nat :=
  [4, 38, 47, 48, 50, 53, 54, 55, 56, 61, 62, 77, 117, 118, 121, 123, 124, 134, 135, 146, 147,
   152, 153, 159, 165, 176, 177, 178, 182, 184, 191, 212, 256, 257, 279, 323, 324, 329, 330]

set_option maxRecDepth 100000 in
/-- Every other instruction passes: the program's text, read by the
kernel. -/
theorem tblX : allPcs progL.1 351 (fun p => xX.contains p) xOK = true := by
  decide +kernel

/-- **The frame by the table.** A step at a pc outside `xX` keeps
the invariant. -/
theorem Xa.table (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hlt : (s.cpu k).pc < 351) (hx : xX.contains (s.cpu k).pc = false) :
    Xa F' T' Lv' (step prog s k v) := by
  obtain ⟨ins, hi, hk⟩ := allPcs_get tblX hlt hx
  rw [← progL.2] at hi
  have kf := x_of_ok (g := s.g) (v := v) hk
  simp only [xOK, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hpl, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, -⟩ := hk
  have h38 : (s.cpu k).pc ≠ 38 := fun e => by rw [e] at hx; exact absurd hx (by decide)
  have hTk := H.tk' h38
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have e1 := exec_keepsW w1 s.g (s.cpu k) v
  have e2 := exec_keepsW w2 s.g (s.cpu k) v
  have e3 := exec_keepsW w3 s.g (s.cpu k) v
  have e4 := exec_keepsW w4 s.g (s.cpu k) v
  have e5 := exec_keepsW w5 s.g (s.cpu k) v
  have e6 := exec_keepsW w6 s.g (s.cpu k) v
  rw [step_plain hi hpl]
  refine h.frame k _ _ H.faw hTk H.lv e1 (fun w _ => by rw [e2]) (fun w _ => by rw [e3])
    (fun j b _ _ hi _ => ⟨by rw [e4]; exact hi, by rw [e5]⟩) (fun w _ _ _ _ => Or.inl (by rw [e6]))
    (fun a => ?_) (fun a => absurd a kf.n135) (fun a => absurd a kf.n119)
    (fun j _ _ _ r => Or.inl (kf.r _ _ r)) (fun w q _ _ a t p => ?_)
    (fun w b q _ _ _ _ _ wt f p124 => ?_) (fun hw hTw => ?_)
  · obtain ⟨x1, x2, x3⟩ := kf.e a
    rw [x2, x3]; exact h.pe k x1
  · obtain ⟨x1, x2, x3⟩ := kf.a a
    exact Or.inl ⟨x1, by rw [x2]; exact t, by rw [x3]; exact p⟩
  · obtain ⟨x1, x2⟩ := kf.w _ _ _ _ wt p124
    exact ⟨x1, H.fk _ wt.2.1 f, x2⟩
  · have old := h.ex k hw (hT' _ hTw)
    refine old.move _ (fun hp => ?_) (fun hp => ?_) (fun q hp _ => ?_) (fun q hq => ?_)
      (fun q hq a => ?_)
    · replace hp : 51 ≤ (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k).pc ∧
          (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k).pc ≤ 61 := hp
      rw [upd_same] at hp
      obtain ⟨x1, x2⟩ := kf.b hp
      exact ⟨x1, by show (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k).l "b" = _
                    rw [upd_same]; exact x2,
        by show (execInstr s.g (s.cpu k) v ins).1 "base" (k.val + 1) = _; rw [e3]⟩
    · replace hp : (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k).pc = 54 := hp
      rw [upd_same] at hp
      exact absurd hp kf.n54
    · exact absurd hp (fun e => by rw [e] at hx; exact absurd hx (by decide))
    · replace hq : wants (upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 k)
          ((execInstr s.g (s.cpu k) v ins).1 "tpri" (k.val + 1)) q := hq
      rw [upd_same, e2] at hq
      exact kf.wn _ _ hq
    · have h39 : (s.cpu k).pc ≠ 39 := fun e => by unfold wants at hq; omega
      refine a.keep k _ _ (by rw [e3]) (fun b bi => ⟨by rw [e4]; exact bi, by rw [e5]⟩)
        (by rw [e1]) (fun c hc => H.fa' h39 c k hc) (fun x t p => ?_) (fun b _ _ wt f p124 => ?_)
      · obtain ⟨x1, x2, x3⟩ := kf.a x
        exact Or.inl ⟨x1, by rw [x2]; exact t, by rw [x3]; exact p⟩
      · obtain ⟨x1, x2⟩ := kf.w _ _ _ _ wt p124
        exact ⟨x1, H.fk _ wt.2.1 f, x2⟩

end Concurrency.LendLock
