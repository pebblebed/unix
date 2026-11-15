-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_hopn

/-!
# concurrency/lend_walk2_warr.lean

The invariant behind E1, of the walk without the count (`prog0`),
with what the count adds as parameters (PLAN.md, B1's w13;
lend_walk2_exact.lean states E1 and instantiates this).

E1 says a level is no better than something standing warrants. The
invariant, `Xa`, says it of every level a thread has in hand, by the
pc of the thread's own CPU (`ExOK`): the level it is about to take
from its scan of its own counts (49 to 57) and the level it is
queued at (58 to 174) are warranted (`Warr`): the thread's base; a
turnstile's level; a lender that has counted the level for it and
not yet shown it (`Cntg`); or a turnstile that lends it better, with
a walker that lent it, from 99 on, on its way to raise it (`Hopw`).

It holds of a thread only while no waive has taken a loan from it:
`T t`, a parameter here, is "a waive (109) has taken a loan from
thread `t` since `t` enrolled, or stood between its waive and its
count of it (110) as `t` enrolled". The waive is where E1 as first
stated is false (lend_walk2_exact.lean's header has the schedule):
the walker's `o` is the owner it read at 60, the owner word changes
without the chain lock, and by 109 the inheritor it takes the loan
from may be the owner, asleep on the next lock at the level of that
loan. `owed` is the clause that makes the second half of `T` enough:
a walker at 110 owes a count to a thread that is tainted if enrolled.

What makes a raise (162) warranted is `Stands`: of a walker past its
read of the lock its thread sleeps on (134 to 162) that is still
live for it (`Lv`, a parameter: the thread's enrolment count as the
walker read it, and the thread past its own count), the loan it made
stands at its lock: the turnstile still lends to that thread, at the
walker's level or better. With lend_walk2_hopn.lean's `HopN`, a
turnstile that lends better than the walker's level has a walker
from 99 on that will raise the thread further.

The assembly: `Xa.frame` is the invariant across any step that
writes no `on` word and lowers no loan (the lending words may be
cleared, set where clear, or rewritten for a thread not enrolled);
the lowering (98), the three writes of `on` and the raise (162) are
lend_walk2_warr_step.lean's own cases.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Base
open Model

variable {n : Nat} {s : Sys n}

/-! ## Warrants -/

/-- Level `q` is warranted for thread `t` by what stands in memory:
it is t's base, or a turnstile lends `t` the level `q` now. -/
def Warranted (g : Store) (t q : Nat) : Prop :=
  q = g "base" t ∨ ∃ b, 1 ≤ b ∧ b ≤ NLOCKS ∧ g "inh" b = t ∧ g "tepri" b = q

/-- A lender has counted level `q` for `t` and not yet shown it. -/
def Cntg (s : Sys n) (t q : Nat) : Prop :=
  ∃ c : Fin n, jA (s.cpu c).pc ∧ (s.cpu c).l "t" = t ∧ (s.cpu c).l "p" = q

/-- A turnstile lends `t` a level better than `q`, and a walker that
lent it, with the caller's condition `F`, is from 99 on, on its way
to raise `t`. -/
def Hopw (F : Fin n → Nat → Prop) (s : Sys n) (t q : Nat) : Prop :=
  ∃ (b : Nat) (c : Fin n), 1 ≤ b ∧ b ≤ NLOCKS ∧ s.g "inh" b = t ∧ s.g "tepri" b < q ∧
    HopWit (s.g "on") (s.g "tepri") (s.cpu c) b t ∧ F c t ∧ 99 ≤ (s.cpu c).pc

/-- Level `q` is warranted for thread `t`. -/
def Warr (F : Fin n → Nat → Prop) (s : Sys n) (t q : Nat) : Prop :=
  Warranted s.g t q ∨ Cntg s t q ∨ Hopw F s t q

/-- The levels a thread has in hand, by the pc of its CPU: the one
its scan found (49, if the counts differ; 50), its result (51, 56),
the level to queue at (57), the level queued at (58 to 174). -/
def wants (c : Cpu) (tp q : Nat) : Prop :=
  (c.pc = 49 ∧ c.l "bk" ≠ c.l "ln" ∧ q = c.l "q") ∨ (c.pc = 50 ∧ q = c.l "q") ∨
  ((c.pc = 51 ∨ c.pc = 56) ∧ q = c.l "r") ∨ (c.pc = 57 ∧ q = c.l "p") ∨
  (58 ≤ c.pc ∧ c.pc ≤ 174 ∧ q = tp)

/-- What thread `w + 1`, enrolled, knows of its level. -/
structure ExOK (F : Fin n → Nat → Prop) (s : Sys n) (w : Fin n) : Prop where
  bs : (45 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 55) → (s.cpu w).l "b" = s.g "base" (w.val + 1)
  bk : (s.cpu w).pc = 48 →
    (s.cpu w).l "bk" = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
    Hopw F s (w.val + 1) ((s.cpu w).l "q")
  warr : ∀ q, wants (s.cpu w) (s.g "tpri" (w.val + 1)) q → Warr F s (w.val + 1) q

/-- Walker `c` is past its read of the lock `o` sleeps on, and `o`
is enrolled there still. -/
def RShape (on : Nat → Nat) (c : Cpu) (o : Nat) : Prop :=
  c.l "o" = o ∧ c.l "l2" = on o ∧
  ((134 ≤ c.pc ∧ c.pc ≤ 139) ∨ (142 ≤ c.pc ∧ c.pc ≤ 150) ∨ (156 ≤ c.pc ∧ c.pc ≤ 158) ∨
    c.pc = 162 ∨ (c.pc = 151 ∧ c.l "m" = c.l "l2"))

/-- The loan of a live walker stands: the turnstile it lent at still
lends to its thread, at its level or better, and no other walker has
just lent there afresh. -/
def Stands (T : Nat → Prop) (Lv : Fin n → Nat → Prop) (s : Sys n) : Prop :=
  ∀ c j : Fin n, s.g "on" (j.val + 1) ≠ 0 → ¬ T (j.val + 1) → Lv c (j.val + 1) →
    RShape (s.g "on") (s.cpu c) (j.val + 1) →
    s.g "inh" ((s.cpu c).l "x") = j.val + 1 ∧ s.g "tepri" ((s.cpu c).l "x") ≤ (s.cpu c).l "p" ∧
    ∀ c2 : Fin n, (s.cpu c2).pc = 94 → (s.cpu c2).l "x" ≠ (s.cpu c).l "x"

/-- A walker between its waive and its count of it owes the count to
a thread that is tainted if it is enrolled. -/
def Owed (T : Nat → Prop) (s : Sys n) : Prop :=
  ∀ (c j : Fin n), (s.cpu c).pc = 110 → (s.cpu c).l "i" = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
    T (j.val + 1)

/-- The invariant. `F` is the hop's condition on a witness, `T` the
threads a waive has taken a loan from, `Lv c o` that walker `c` is
live for thread `o`. -/
structure Xa (F : Fin n → Nat → Prop) (T : Nat → Prop) (Lv : Fin n → Nat → Prop) (s : Sys n) :
    Prop where
  pe : ∀ c : Fin n, (97 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 99) → (s.cpu c).l "p" < (s.cpu c).l "e"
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
    134 ≤ c.pc ∧ c.pc ≤ 162 := by
  obtain ⟨_, _, h3⟩ := h
  omega

/-- A walker on its way to raise `t` stays one: across a step of `k`
that leaves the lending words of the locks lending to `t` and t's
`on` word as they were. -/
theorem Hopw.keep {t q : Nat} (h : Hopw F s t q) (k : Fin n) (c' : Cpu) (g' : Store)
    (hi : ∀ b, s.g "inh" b = t → g' "inh" b = t ∧ g' "tepri" b = s.g "tepri" b)
    (hon : g' "on" t = s.g "on" t)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o)
    (hW : ∀ b, s.g "inh" b = t → s.g "tepri" b < q →
      HopWit (s.g "on") (s.g "tepri") (s.cpu k) b t → F k t → 99 ≤ (s.cpu k).pc →
      HopWit (s.g "on") (s.g "tepri") c' b t ∧ F' k t ∧ 99 ≤ c'.pc) :
    Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q := by
  obtain ⟨b, c, b1, b2, bi, bt, w, f, p99⟩ := h
  have hi' := hi b bi
  have hlt : g' "tepri" b < q := by rw [hi'.2]; exact bt
  by_cases e : c = k
  · rw [e] at w f p99
    obtain ⟨x1, x2, x3⟩ := hW b bi bt w f p99
    refine ⟨b, k, b1, b2, hi'.1, hlt, ?_, x2, ?_⟩
    · show HopWit (g' "on") (g' "tepri") (upd s.cpu k c' k) b t
      rw [upd_same]; exact x1.congr hon hi'.2
    · show 99 ≤ (upd s.cpu k c' k).pc
      rw [upd_same]; exact x3
  · refine ⟨b, c, b1, b2, hi'.1, hlt, ?_, hFa c t e f, ?_⟩
    · show HopWit (g' "on") (g' "tepri") (upd s.cpu k c' c) b t
      rw [upd_ne _ _ _ _ e]; exact w.congr hon hi'.2
    · show 99 ≤ (upd s.cpu k c' c).pc
      rw [upd_ne _ _ _ _ e]; exact p99

/-- A warrant stays one, across such a step; a lender's count may
have become its turnstile's words. -/
theorem Warr.keep {t q : Nat} (h : Warr F s t q) (k : Fin n) (c' : Cpu) (g' : Store)
    (hb : g' "base" t = s.g "base" t)
    (hi : ∀ b, s.g "inh" b = t → g' "inh" b = t ∧ g' "tepri" b = s.g "tepri" b)
    (hon : g' "on" t = s.g "on" t)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o)
    (hA : jA (s.cpu k).pc → (s.cpu k).l "t" = t → (s.cpu k).l "p" = q →
      (jA c'.pc ∧ c'.l "t" = t ∧ c'.l "p" = q) ∨ Warranted g' t q)
    (hW : ∀ b, s.g "inh" b = t → s.g "tepri" b < q →
      HopWit (s.g "on") (s.g "tepri") (s.cpu k) b t → F k t → 99 ≤ (s.cpu k).pc →
      HopWit (s.g "on") (s.g "tepri") c' b t ∧ F' k t ∧ 99 ≤ c'.pc) :
    Warr F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q := by
  rcases h with a | ⟨c, ca, ct, cp⟩ | a
  · exact Or.inl (a.keep hb hi)
  · by_cases e : c = k
    · rw [e] at ca ct cp
      rcases hA ca ct cp with ⟨x1, x2, x3⟩ | x
      · refine Or.inr (Or.inl ⟨k, ?_, ?_, ?_⟩)
        · show jA (upd s.cpu k c' k).pc
          rw [upd_same]; exact x1
        · show (upd s.cpu k c' k).l "t" = t
          rw [upd_same]; exact x2
        · show (upd s.cpu k c' k).l "p" = q
          rw [upd_same]; exact x3
      · exact Or.inl x
    · refine Or.inr (Or.inl ⟨c, ?_, ?_, ?_⟩)
      · show jA (upd s.cpu k c' c).pc
        rw [upd_ne _ _ _ _ e]; exact ca
      · show (upd s.cpu k c' c).l "t" = t
        rw [upd_ne _ _ _ _ e]; exact ct
      · show (upd s.cpu k c' c).l "p" = q
        rw [upd_ne _ _ _ _ e]; exact cp
  · exact Or.inr (Or.inr (a.keep k c' g' hi hon hFa hW))

/-- A lowering (98): the turnstile `x` lends its thread a better
level than it did. A warrant by x's old level, or by a walker on its
way from `x`, becomes the lowering walker's, which is then at 99; a
count the lowering walker held is now x's level. -/
theorem Hopw.lower {t q : Nat} (k : Fin n) (c' : Cpu) (g' : Store) (x : Nat)
    (hx1 : 1 ≤ x) (hx2 : x ≤ NLOCKS)
    (hinh : g' "inh" = s.g "inh") (hon : g' "on" = s.g "on")
    (hte : ∀ y, y ≠ x → g' "tepri" y = s.g "tepri" y)
    (hlow : g' "tepri" x < s.g "tepri" x)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o)
    (hk99 : ¬ 99 ≤ (s.cpu k).pc)
    (hwit : s.g "inh" x = t → HopWit (g' "on") (g' "tepri") c' x t ∧ F' k t ∧ 99 ≤ c'.pc)
    (h : Hopw F s t q ∨ (s.g "inh" x = t ∧ s.g "tepri" x ≤ q)) :
    Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q := by
  have mk : s.g "inh" x = t → s.g "tepri" x ≤ q →
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t q := fun hi hq => by
    obtain ⟨w1, w2, w3⟩ := hwit hi
    refine ⟨x, k, hx1, hx2, by show g' "inh" x = t; rw [hinh]; exact hi,
      by show g' "tepri" x < q; omega, ?_, w2, ?_⟩
    · show HopWit (g' "on") (g' "tepri") (upd s.cpu k c' k) x t
      rw [upd_same]; exact w1
    · show 99 ≤ (upd s.cpu k c' k).pc
      rw [upd_same]; exact w3
  rcases h with ⟨b, c, b1, b2, bi, bt, w, f, p99⟩ | ⟨hi, hq⟩
  · by_cases eb : b = x
    · rw [eb] at bi bt; exact mk bi (by omega)
    · have ec : c ≠ k := fun e => hk99 (e ▸ p99)
      refine ⟨b, c, b1, b2, by show g' "inh" b = t; rw [hinh]; exact bi,
        by show g' "tepri" b < q; rw [hte b eb]; exact bt, ?_, hFa c t ec f, ?_⟩
      · show HopWit (g' "on") (g' "tepri") (upd s.cpu k c' c) b t
        rw [upd_ne _ _ _ _ ec]; exact w.congr (by rw [hon]) (hte b eb)
      · show 99 ≤ (upd s.cpu k c' c).pc
        rw [upd_ne _ _ _ _ ec]; exact p99
  · exact mk hi hq

theorem Warr.lower {t q : Nat} (k : Fin n) (c' : Cpu) (g' : Store) (x : Nat)
    (hx1 : 1 ≤ x) (hx2 : x ≤ NLOCKS)
    (hb : g' "base" = s.g "base") (hinh : g' "inh" = s.g "inh") (hon : g' "on" = s.g "on")
    (hte : ∀ y, y ≠ x → g' "tepri" y = s.g "tepri" y)
    (hlow : g' "tepri" x < s.g "tepri" x)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o)
    (hk99 : ¬ 99 ≤ (s.cpu k).pc)
    (hwit : s.g "inh" x = t → HopWit (g' "on") (g' "tepri") c' x t ∧ F' k t ∧ 99 ≤ c'.pc)
    (hk : jA (s.cpu k).pc → (s.cpu k).l "t" = t → (s.cpu k).l "p" = q →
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
      · show jA (upd s.cpu k c' c).pc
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
    (hbs : (45 ≤ (s'.cpu w).pc ∧ (s'.cpu w).pc ≤ 55) →
      (45 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 55) ∧ (s'.cpu w).l "b" = (s.cpu w).l "b" ∧
      s'.g "base" (w.val + 1) = s.g "base" (w.val + 1))
    (hbk : (s'.cpu w).pc = 48 → (s.cpu w).pc = 48 ∧ (s'.cpu w).l "bk" = (s.cpu w).l "bk" ∧
      (s'.cpu w).l "q" = (s.cpu w).l "q" ∧
      (s'.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
        Hopw F' s' (w.val + 1) ((s.cpu w).l "q")))
    (hH : ∀ q, (s.cpu w).pc = 48 → Hopw F s (w.val + 1) q → Hopw F' s' (w.val + 1) q)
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
    (hbk : (s.cpu w).pc = 48 →
      g' "back" ((w.val + 1) * 4 + (s.cpu w).l "q") = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) ((s.cpu w).l "q"))
    (hH : ∀ q, (s.cpu w).pc = 48 → Hopw F s (w.val + 1) q →
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) q)
    (hWr : ∀ q, wants (s.cpu w) (s.g "tpri" (w.val + 1)) q → Warr F s (w.val + 1) q →
      Warr F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) q) :
    ExOK F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } w := by
  have hc : (upd s.cpu k c' w) = s.cpu w := upd_ne _ _ _ _ hw
  refine h.move _ (fun hp => ?_) (fun hp => ?_) hH (fun q hq => ?_) hWr
  · replace hp : 45 ≤ (upd s.cpu k c' w).pc ∧ (upd s.cpu k c' w).pc ≤ 55 := hp
    rw [hc] at hp
    exact ⟨hp, by show (upd s.cpu k c' w).l "b" = _; rw [hc], hb⟩
  · replace hp : (upd s.cpu k c' w).pc = 48 := hp
    rw [hc] at hp
    exact ⟨hp, by show (upd s.cpu k c' w).l "bk" = _; rw [hc],
      by show (upd s.cpu k c' w).l "q" = _; rw [hc], hbk hp⟩
  · replace hq : wants (upd s.cpu k c' w) (g' "tpri" (w.val + 1)) q := hq
    rw [hc, htp] at hq; exact hq

/-! ## The loans that stand, across a step -/

theorem Stands.wr (h : Stands T Lv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hLv : ∀ c o, Lv' c o → Lv c o)
    (hj : ∀ j : Fin n, g' "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) → (∃ c, Lv' c (j.val + 1)) →
      s.g "on" (j.val + 1) ≠ 0 ∧ ¬ T (j.val + 1) ∧ g' "on" (j.val + 1) = s.g "on" (j.val + 1))
    (hw : ∀ (j : Fin n) (b : Nat), s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) →
      s.g "inh" b = j.val + 1 →
      (∃ c : Fin n, RShape (s.g "on") (s.cpu c) (j.val + 1) ∧ (s.cpu c).l "x" = b) →
      g' "inh" b = j.val + 1 ∧ g' "tepri" b ≤ s.g "tepri" b)
    (k94 : c'.pc = 94 →
      ((s.cpu k).pc = 94 ∧ c'.l "x" = (s.cpu k).l "x") ∨ s.g "inh" (c'.l "x") = 0)
    (kR : ∀ j : Fin n, s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) → Lv' k (j.val + 1) →
      RShape (s.g "on") c' (j.val + 1) →
      (RShape (s.g "on") (s.cpu k) (j.val + 1) ∧ c'.l "x" = (s.cpu k).l "x" ∧
        c'.l "p" = (s.cpu k).l "p") ∨
      (g' "inh" (c'.l "x") = j.val + 1 ∧ g' "tepri" (c'.l "x") ≤ c'.l "p" ∧
        ∀ c2 : Fin n, c2 ≠ k → (s.cpu c2).pc = 94 → (s.cpu c2).l "x" ≠ c'.l "x")) :
    Stands T' Lv' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro c j hon' hT' hL' hR'
  replace hon' : g' "on" (j.val + 1) ≠ 0 := hon'
  replace hR' : RShape (g' "on") (upd s.cpu k c' c) (j.val + 1) := hR'
  obtain ⟨hon, hT, hoe⟩ := hj j hon' hT' ⟨c, hL'⟩
  show g' "inh" ((upd s.cpu k c' c).l "x") = j.val + 1 ∧
    g' "tepri" ((upd s.cpu k c' c).l "x") ≤ (upd s.cpu k c' c).l "p" ∧
    ∀ c2 : Fin n, (upd s.cpu k c' c2).pc = 94 → (upd s.cpu k c' c2).l "x" ≠ (upd s.cpu k c' c).l "x"
  by_cases e : c = k
  · rw [e] at hL' hR' ⊢
    rw [upd_same] at hR' ⊢
    have hpc := hR'.pc
    have key : g' "inh" (c'.l "x") = j.val + 1 ∧ g' "tepri" (c'.l "x") ≤ c'.l "p" ∧
        ∀ c2 : Fin n, c2 ≠ k → (s.cpu c2).pc = 94 → (s.cpu c2).l "x" ≠ c'.l "x" := by
      rcases kR j hon hT' hL' (hR'.congr hoe.symm) with ⟨r, ex, ep⟩ | r
      · obtain ⟨a1, a2, a3⟩ := h k j hon hT (hLv _ _ hL') r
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
    obtain ⟨a1, a2, a3⟩ := h c j hon hT (hLv _ _ hL') r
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
    (k110 : c'.pc = 110 → ((s.cpu k).pc = 110 ∧ c'.l "i" = (s.cpu k).l "i") ∨
      ∀ j : Fin n, c'.l "i" = j.val + 1 → T' (j.val + 1)) :
    Owed T' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro c j hp hi ho
  replace hp : (upd s.cpu k c' c).pc = 110 := hp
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
    (hFa : ∀ c o, c ≠ k → F c o → F' c o)
    (hTk : ∀ t, T t → T' t) (hLv : ∀ c o, Lv' c o → Lv c o)
    (hon : g' "on" = s.g "on")
    (htp : ∀ w : Fin n, w ≠ k → g' "tpri" (w.val + 1) = s.g "tpri" (w.val + 1))
    (hbase : ∀ w : Fin n, s.g "on" (w.val + 1) ≠ 0 → g' "base" (w.val + 1) = s.g "base" (w.val + 1))
    (hinh : ∀ (j : Fin n) (b : Nat), s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) →
      s.g "inh" b = j.val + 1 →
      (j ≠ k ∨ ∃ c : Fin n, RShape (s.g "on") (s.cpu c) (j.val + 1) ∧ (s.cpu c).l "x" = b) →
      g' "inh" b = j.val + 1 ∧ g' "tepri" b = s.g "tepri" b)
    (hbk : ∀ w : Fin n, w ≠ k → s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) → (s.cpu w).pc = 48 →
      g' "back" ((w.val + 1) * 4 + (s.cpu w).l "q") = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) ((s.cpu w).l "q"))
    (kpe : (97 ≤ c'.pc ∧ c'.pc ≤ 99) → c'.l "p" < c'.l "e")
    (k110 : c'.pc = 110 → ((s.cpu k).pc = 110 ∧ c'.l "i" = (s.cpu k).l "i") ∨
      ∀ j : Fin n, c'.l "i" = j.val + 1 → T' (j.val + 1))
    (k94 : c'.pc = 94 →
      ((s.cpu k).pc = 94 ∧ c'.l "x" = (s.cpu k).l "x") ∨ s.g "inh" (c'.l "x") = 0)
    (kR : ∀ j : Fin n, s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) → Lv' k (j.val + 1) →
      RShape (s.g "on") c' (j.val + 1) →
      (RShape (s.g "on") (s.cpu k) (j.val + 1) ∧ c'.l "x" = (s.cpu k).l "x" ∧
        c'.l "p" = (s.cpu k).l "p") ∨
      (g' "inh" (c'.l "x") = j.val + 1 ∧ g' "tepri" (c'.l "x") ≤ c'.l "p" ∧
        ∀ c2 : Fin n, c2 ≠ k → (s.cpu c2).pc = 94 → (s.cpu c2).l "x" ≠ c'.l "x"))
    (kA : ∀ (w : Fin n) q, s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) → jA (s.cpu k).pc →
      (s.cpu k).l "t" = w.val + 1 → (s.cpu k).l "p" = q →
      (jA c'.pc ∧ c'.l "t" = w.val + 1 ∧ c'.l "p" = q) ∨ Warranted g' (w.val + 1) q)
    (kW : ∀ (w : Fin n) b q, s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) →
      (wants (s.cpu w) (s.g "tpri" (w.val + 1)) q ∨ (s.cpu w).pc = 48) →
      s.g "inh" b = w.val + 1 → s.g "tepri" b < q →
      HopWit (s.g "on") (s.g "tepri") (s.cpu k) b (w.val + 1) → F k (w.val + 1) → 99 ≤ (s.cpu k).pc →
      HopWit (s.g "on") (s.g "tepri") c' b (w.val + 1) ∧ F' k (w.val + 1) ∧ 99 ≤ c'.pc)
    (kex : s.g "on" (k.val + 1) ≠ 0 → ¬ T' (k.val + 1) →
      ExOK F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } k) :
    Xa F' T' Lv' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · show (97 ≤ (upd s.cpu k c' c).pc ∧ (upd s.cpu k c' c).pc ≤ 99) →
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
      · exact a.keep k c' g' hi hone hFa (fun b bi bt => kW w b q hw hTw (Or.inr hp) bi bt)
      · exact a.keep k c' g' (hbase w hw) hi hone hFa (kA w q hw hTw)
          (fun b bi bt => kW w b q hw hTw (Or.inl hq) bi bt)

/-- The frame for a walker's step that keeps it asleep-bound (58 to
174 before and after) and leaves its own level as it was: its own
clause is carried like another thread's. -/
theorem Xa.frameQ (h : Xa F T Lv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hq : 58 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 174) (hq' : 58 ≤ c'.pc ∧ c'.pc ≤ 174)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o)
    (hTk : ∀ t, T t → T' t) (hLv : ∀ c o, Lv' c o → Lv c o)
    (hon : g' "on" = s.g "on")
    (htp : ∀ w : Fin n, g' "tpri" (w.val + 1) = s.g "tpri" (w.val + 1))
    (hbase : ∀ w : Fin n, s.g "on" (w.val + 1) ≠ 0 → g' "base" (w.val + 1) = s.g "base" (w.val + 1))
    (hinh : ∀ (j : Fin n) (b : Nat), s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) →
      s.g "inh" b = j.val + 1 → g' "inh" b = j.val + 1 ∧ g' "tepri" b = s.g "tepri" b)
    (hbk : ∀ w : Fin n, w ≠ k → s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) → (s.cpu w).pc = 48 →
      g' "back" ((w.val + 1) * 4 + (s.cpu w).l "q") = s.g "back" ((w.val + 1) * 4 + (s.cpu w).l "q") ∨
      Hopw F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (w.val + 1) ((s.cpu w).l "q"))
    (kpe : (97 ≤ c'.pc ∧ c'.pc ≤ 99) → c'.l "p" < c'.l "e")
    (k110 : c'.pc = 110 → ((s.cpu k).pc = 110 ∧ c'.l "i" = (s.cpu k).l "i") ∨
      ∀ j : Fin n, c'.l "i" = j.val + 1 → T' (j.val + 1))
    (k94 : c'.pc = 94 →
      ((s.cpu k).pc = 94 ∧ c'.l "x" = (s.cpu k).l "x") ∨ s.g "inh" (c'.l "x") = 0)
    (kR : ∀ j : Fin n, s.g "on" (j.val + 1) ≠ 0 → ¬ T' (j.val + 1) → Lv' k (j.val + 1) →
      RShape (s.g "on") c' (j.val + 1) →
      (RShape (s.g "on") (s.cpu k) (j.val + 1) ∧ c'.l "x" = (s.cpu k).l "x" ∧
        c'.l "p" = (s.cpu k).l "p") ∨
      (g' "inh" (c'.l "x") = j.val + 1 ∧ g' "tepri" (c'.l "x") ≤ c'.l "p" ∧
        ∀ c2 : Fin n, c2 ≠ k → (s.cpu c2).pc = 94 → (s.cpu c2).l "x" ≠ c'.l "x"))
    (kA : ∀ (w : Fin n) q, s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) → jA (s.cpu k).pc →
      (s.cpu k).l "t" = w.val + 1 → (s.cpu k).l "p" = q →
      (jA c'.pc ∧ c'.l "t" = w.val + 1 ∧ c'.l "p" = q) ∨ Warranted g' (w.val + 1) q)
    (kW : ∀ (w : Fin n) b q, s.g "on" (w.val + 1) ≠ 0 → ¬ T' (w.val + 1) →
      (wants (s.cpu w) (s.g "tpri" (w.val + 1)) q ∨ (s.cpu w).pc = 48) →
      s.g "inh" b = w.val + 1 → s.g "tepri" b < q →
      HopWit (s.g "on") (s.g "tepri") (s.cpu k) b (w.val + 1) → F k (w.val + 1) → 99 ≤ (s.cpu k).pc →
      HopWit (s.g "on") (s.g "tepri") c' b (w.val + 1) ∧ F' k (w.val + 1) ∧ 99 ≤ c'.pc) :
    Xa F' T' Lv' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  refine h.frame k c' g' hFa hTk hLv hon (fun w _ => htp w) hbase
    (fun j b a1 a2 a3 _ => hinh j b a1 a2 a3) hbk kpe k110 k94 kR kA kW (fun hw hTw => ?_)
  have old := h.ex k hw (hT' _ hTw)
  have hone : g' "on" (k.val + 1) = s.g "on" (k.val + 1) := by rw [hon]
  have hwq : ∀ q, wants (s.cpu k) (s.g "tpri" (k.val + 1)) q ↔ q = s.g "tpri" (k.val + 1) := by
    intro q; unfold wants; constructor
    · intro a; omega
    · intro a; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq.1, hq.2, a⟩)))
  refine old.move _ (fun hp => ?_) (fun hp => ?_) (fun q hp _ => by omega) (fun q hw' => ?_)
    (fun q hw' a => ?_)
  · replace hp : 45 ≤ (upd s.cpu k c' k).pc ∧ (upd s.cpu k c' k).pc ≤ 55 := hp
    rw [upd_same] at hp; omega
  · replace hp : (upd s.cpu k c' k).pc = 48 := hp
    rw [upd_same] at hp; omega
  · replace hw' : wants (upd s.cpu k c' k) (g' "tpri" (k.val + 1)) q := hw'
    rw [upd_same, htp] at hw'
    refine (hwq q).2 ?_
    unfold wants at hw'; omega
  · exact a.keep k c' g' (hbase k hw) (fun b bi => hinh k b hw hTw bi) hone hFa (kA k q hw hTw)
      (fun b bi bt => kW k b q hw hTw (Or.inl hw') bi bt)

end Concurrency.LendWalk2.Base
