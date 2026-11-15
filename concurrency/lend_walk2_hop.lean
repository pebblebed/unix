-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_level
import concurrency.lend_walk2_scan

/-!
# concurrency/lend_walk2_hop.lean

The cover with no chain lock held: what lend_walk2.lean's program
leaves of a lock nobody is working on (PLAN.md, B1's row, w5).

  `quiet_covers`   (1) With no chain lock held on `b`: if b's
                   turnstile lends, the effective priority of the
                   thread it lends to (lend.lean's `best`, from any
                   base, which lend_walk2_scan.lean connects to the
                   scan) is at least as good as the level of every
                   thread asleep on `b`. It is `level_quiet` and
                   `epri_covers`.
  `lent_queued`    (2) A thread `o` that b's turnstile lends to and
                   that is itself asleep on a lock is queued there at
                   least as well as what `b` lends it,
                   `tpri[o] ≤ tepri[b]`: the walk's hop. It holds
                   whenever no walker is between its lend at `b` and
                   its raise of `o` (`hopWin`: pcs 94 to 162 with
                   `x = b`).

(2) is not PLAN's statement, which excepted only a chain lock held on
`b`. That is false: a walker lets go of b's chain at 136 and raises
`o` at 162, under the next lock's chain, and in between `b` lends `o`
a level `o` is not yet queued at
(`lend_walk2_sim.py 150 n=4 stall=0.01 hopquiet`: seed 2046, step
42307, a walker at 137). The window is the walk's own shape, hand
over hand with the hands apart for an instant on a lock that is not
the walker's own; on its own lock it holds the chain to its sleep.

Why (2) holds is a fifth invariant, `Hop`, proved beside the other
four (`reach_hop`). Of a turnstile `b` lending to a thread `o` that
is enrolled on a lock, one of two things is so:

  `Direct`   `o` has not read past b's level: its scan of its own
             counts (pcs 45 to 55) stands at or before `tepri[b]`,
             and at that level reads the count standing
             (`lends_counted`: `back` is read first and only grows);
             or its result, and then its queued level `tpri[o]`, is
             at least as good as `tepri[b]`.
  `HopWit`   a walker that lent to `o` at `b`, at the level `b` still
             lends, is on its way to raise `o`: past its lend (94 to
             133), or past its read of the lock `o` sleeps on with
             that lock still the one (134 to 162).

A loan is made or raised only by a walk (pcs 93, 98, 122), which is
then the witness; the release's lend_inherit lends to the thread it
has popped, which is enrolled nowhere. A witness ends by raising `o`
(162), by finding it queued well enough already (157), or because `o`
is no longer enrolled where it was; a thread that enrols afresh
starts its scan at level 0. `tpri[o]` is only ever lowered while `o`
sleeps (162), so `Direct` stands across other CPUs' steps.

Under x86-TSO the same (`quiet_covers_tso`, `lent_queued_tso`).

Not proved: (3), that a lock with sleepers and no section open has a
turnstile that lends, or is free with a thread in transit
(lend_walk2_sim.py's `unlent_owner` and `unlent_free`, 0 in every
run). What its invariant would be is in PLAN.md.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Base
open Model

variable {n : Nat} {s : Sys n}

/-! ## The invariant -/

/-- Thread `o`, on CPU `c`, has not read past level `e`, or has read
its level and it is at least as good as `e`. `tp` and `lent` are the
`tpri` and `lent` words. -/
structure Direct (tp lent : Nat → Nat) (c : Cpu) (o e : Nat) : Prop where
  scan : (c.pc = 46 ∨ c.pc = 47 ∨ c.pc = 50 ∨ c.pc = 54) → c.l "q" ≤ e
  bkRd : c.pc = 48 → c.l "q" ≤ e ∧ (e = c.l "q" → c.l "bk" < lent (o * 4 + c.l "q"))
  lnRd : c.pc = 49 → c.l "q" ≤ e ∧ (e = c.l "q" → c.l "bk" ≠ c.l "ln")
  res : (c.pc = 51 ∨ c.pc = 56) → c.l "r" ≤ e
  nxt : c.pc = 53 → c.l "q" < e
  base : c.pc = 55 → c.l "b" ≤ e
  lvl : c.pc = 57 → c.l "p" ≤ e
  queued : (58 ≤ c.pc ∧ c.pc ≤ 174) → tp o ≤ e

/-- CPU `c` is a walker that lent to `o` at `b`, at the level `b`
lends, and is on its way to raise `o`. -/
def HopWit (on tep : Nat → Nat) (c : Cpu) (b o : Nat) : Prop :=
  c.l "x" = b ∧ c.l "o" = o ∧ c.l "p" ≤ tep b ∧
  ((94 ≤ c.pc ∧ c.pc ≤ 133) ∨
   (((134 ≤ c.pc ∧ c.pc ≤ 139) ∨ (142 ≤ c.pc ∧ c.pc ≤ 150) ∨ (156 ≤ c.pc ∧ c.pc ≤ 158) ∨
      c.pc = 162) ∧ c.l "l2" = on o) ∨
   (c.pc = 151 ∧ c.l "l2" = on o ∧ c.l "m" = c.l "l2"))

/-- The fifth invariant. `F c o` is a condition on the witness that
the caller chooses and keeps: `True` for this program
(`reach_hop`); for the walk with the enrolment count, that the count
of `o` is as walker `c` read it, once it has
(lend_walk2_epoch.lean's `Fresh`). The step theorem asks of it only
that it survive a step (`hFa`, `hFk`) and hold of a walker that has
just lent (`hFn`: a step from a pc before 132). -/
def Hop {n : Nat} (F : Fin n → Nat → Prop) (s : Sys n) : Prop :=
  ∀ b (j : Fin n), s.g "inh" b = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
    Direct (s.g "tpri") (s.g "lent") (s.cpu j) (j.val + 1) (s.g "tepri" b) ∨
    ∃ c : Fin n, HopWit (s.g "on") (s.g "tepri") (s.cpu c) b (j.val + 1) ∧ F c (j.val + 1)

variable {F F' : Fin n → Nat → Prop}

/-- The window of (2): a walker between its lend at `b` and its raise
of the thread it lent to. -/
def hopWin (c : Cpu) (b : Nat) : Prop := 94 ≤ c.pc ∧ c.pc ≤ 162 ∧ c.l "x" = b

theorem HopWit.win {on tep : Nat → Nat} {c : Cpu} {b o : Nat} (h : HopWit on tep c b o) :
    hopWin c b := by
  obtain ⟨h1, _, _, h4⟩ := h
  unfold hopWin; omega

theorem Direct.mono {tp lent lent' : Nat → Nat} {c : Cpu} {o e : Nat} (h : Direct tp lent c o e)
    (hl : ∀ i, lent i ≤ lent' i) : Direct tp lent' c o e :=
  { h with bkRd := fun hp => ⟨(h.bkRd hp).1, fun he => Nat.lt_of_lt_of_le ((h.bkRd hp).2 he) (hl _)⟩ }

theorem Direct.lower {tp tp' lent : Nat → Nat} {c : Cpu} {o e : Nat} (h : Direct tp lent c o e)
    (ht : tp' o ≤ tp o) : Direct tp' lent c o e :=
  { h with queued := fun hp => Nat.le_trans ht (h.queued hp) }

/-- A CPU outside the scan and the sleep satisfies `Direct` of every
level but for the queued one. -/
theorem Direct.of_out {tp lent : Nat → Nat} {c : Cpu} {o e : Nat}
    (hout : ¬ (46 ≤ c.pc ∧ c.pc ≤ 57)) (hq : (58 ≤ c.pc ∧ c.pc ≤ 174) → tp o ≤ e) :
    Direct tp lent c o e := by
  constructor
  all_goals first
    | exact hq
    | (intro hp; exfalso; omega)

theorem HopWit.congr {on on' tep tep' : Nat → Nat} {c : Cpu} {b o : Nat}
    (h : HopWit on tep c b o) (ho : on' o = on o) (ht : tep' b = tep b) : HopWit on' tep' c b o := by
  unfold HopWit at *
  rw [ho, ht]; exact h

/-- A thread asleep on a lock whose chain another CPU holds is past
its own section: it holds no chain of its own lock. -/
theorem asleep_past (hI : Inv s) {k j : Fin n} (hne : j ≠ k)
    (hon : s.g "on" (j.val + 1) ≠ 0) (hh : Holds (s.cpu k) (s.g "on" (j.val + 1))) :
    ¬ (33 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 167) := fun hp => by
  have ha := (hI.cpu j).asleepAbove
  rw [hI.ids j] at ha
  have hl := (ha hon).2
  exact hne (hI.chains.one j k _ (hl ▸ holds_l hp) hh)

/-- A witness past its read of the sleeper's lock is not the sleeper:
the lock is above where the walk stands, and a thread sleeps on its
own lock. -/
theorem wit_ne (hI : Inv s) {k j : Fin n} (hp : 134 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 163)
    (hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1)) (hon : s.g "on" (j.val + 1) ≠ 0) : j ≠ k := by
  intro e
  rw [e] at hl2 hon
  have ha := (hI.cpu k).asleepAbove
  rw [hI.ids k] at ha
  have h0 := (ha hon).2
  have h1 := (hI.cpu k).l2Above hp
  have h2 := (hI.cpu k).xAbove (by omega)
  omega

/-! ## Assembling a step -/

/-- The invariant after a step of CPU `k`: of each turnstile that
lends to an enrolled thread after the step, either the clause is
shown afresh, or the pair was there before and what its clause rested
on carries across. -/
theorem Hop.wr (h : Hop F s) (k : Fin n)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (c' : Cpu) (g' : Store)
    (hm : ∀ b (j : Fin n), g' "inh" b = j.val + 1 → g' "on" (j.val + 1) ≠ 0 →
      (Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b) ∨
        (HopWit (g' "on") (g' "tepri") c' b (j.val + 1) ∧ (s.cpu k).pc ≤ 131)) ∨
      (s.g "inh" b = j.val + 1 ∧ s.g "on" (j.val + 1) ≠ 0 ∧
        (Direct (s.g "tpri") (s.g "lent") (s.cpu j) (j.val + 1) (s.g "tepri" b) →
          Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b)) ∧
        (∀ c, c ≠ k → HopWit (s.g "on") (s.g "tepri") (s.cpu c) b (j.val + 1) →
          HopWit (g' "on") (g' "tepri") (s.cpu c) b (j.val + 1)) ∧
        (HopWit (s.g "on") (s.g "tepri") (s.cpu k) b (j.val + 1) →
          HopWit (g' "on") (g' "tepri") c' b (j.val + 1) ∨
          Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b)))) :
    Hop F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro b j hi hon
  replace hi : g' "inh" b = j.val + 1 := hi
  replace hon : g' "on" (j.val + 1) ≠ 0 := hon
  show Direct (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b) ∨
    ∃ c : Fin n, HopWit (g' "on") (g' "tepri") (upd s.cpu k c' c) b (j.val + 1) ∧ F' c (j.val + 1)
  rcases hm b j hi hon with (d | ⟨w, hlt⟩) | ⟨e1, e2, f1, f2, f3⟩
  · exact Or.inl d
  · exact Or.inr ⟨k, by rw [upd_same]; exact w, hFn hlt _⟩
  · rcases h b j e1 e2 with d | ⟨c, w, hf⟩
    · exact Or.inl (f1 d)
    · by_cases e : c = k
      · rw [e] at w hf
        rcases f3 w with a | a
        · exact Or.inr ⟨k, by rw [upd_same]; exact a, hFk _ hf⟩
        · exact Or.inl a
      · exact Or.inr ⟨c, by rw [upd_ne _ _ _ _ e]; exact f2 c e w, hFa c _ e hf⟩

/-- A step that writes the lending words of one lock `B` only, and
neither an `on` word nor a level: the other locks' clauses carry, and
`B`'s is shown afresh. -/
theorem Hop.wrB (h : Hop F s) (k : Fin n)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (c' : Cpu) (g' : Store) (B : Nat)
    (hon : g' "on" = s.g "on") (htp : g' "tpri" = s.g "tpri")
    (hi : ∀ y, y ≠ B → g' "inh" y = s.g "inh" y)
    (ht : ∀ y, y ≠ B → g' "tepri" y = s.g "tepri" y)
    (hl : ∀ i, s.g "lent" i ≤ g' "lent" i)
    (hD : ∀ b, b ≠ B → s.g "inh" b = k.val + 1 →
      Direct (s.g "tpri") (s.g "lent") (s.cpu k) (k.val + 1) (s.g "tepri" b) →
      Direct (s.g "tpri") (g' "lent") c' (k.val + 1) (s.g "tepri" b))
    (hW : ∀ b o, b ≠ B → s.g "on" o ≠ 0 → HopWit (s.g "on") (s.g "tepri") (s.cpu k) b o →
      HopWit (s.g "on") (s.g "tepri") c' b o)
    (hB : ∀ j : Fin n, g' "inh" B = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
      Direct (s.g "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" B) ∨
      (HopWit (s.g "on") (g' "tepri") c' B (j.val + 1) ∧ (s.cpu k).pc ≤ 131)) :
    Hop F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine h.wr k hFa hFk hFn c' g' (fun b j hi' hon' => ?_)
  rw [hon] at hon'
  rw [hon, htp]
  by_cases hb : b = B
  · rw [hb] at hi' ⊢
    exact Or.inl (hB j hi' hon')
  · rw [hi b hb] at hi'
    rw [ht b hb]
    refine Or.inr ⟨hi', hon', fun d => ?_, fun c _ w => w.congr rfl (ht b hb), fun w =>
      Or.inl ((hW b _ hb hon' w).congr rfl (ht b hb))⟩
    by_cases e : j = k
    · rw [e, upd_same]; rw [e] at hi' d; exact hD b hb hi' d
    · rw [upd_ne _ _ _ _ e]; exact d.mono hl

/-- A step that writes none of the four words. -/
theorem Hop.keep (h : Hop F s) (k : Fin n)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (c' : Cpu) (g' : Store)
    (hon : g' "on" = s.g "on") (htp : g' "tpri" = s.g "tpri")
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hl : ∀ i, s.g "lent" i ≤ g' "lent" i)
    (hD : ∀ b, s.g "inh" b = k.val + 1 →
      Direct (s.g "tpri") (s.g "lent") (s.cpu k) (k.val + 1) (s.g "tepri" b) →
      Direct (s.g "tpri") (g' "lent") c' (k.val + 1) (s.g "tepri" b))
    (hW : ∀ b o, s.g "on" o ≠ 0 → HopWit (s.g "on") (s.g "tepri") (s.cpu k) b o →
      HopWit (s.g "on") (s.g "tepri") c' b o) :
    Hop F' { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine h.wr k hFa hFk hFn c' g' (fun b j hi' hon' => Or.inr ?_)
  rw [hon] at hon'
  rw [hi] at hi'
  rw [hon, htp, ht]
  refine ⟨hi', hon', fun d => ?_, fun c _ w => w, fun w => Or.inl (hW b _ hon' w)⟩
  by_cases e : j = k
  · rw [e, upd_same]; rw [e] at hi' d; exact hD b hi' d
  · rw [upd_ne _ _ _ _ e]; exact d.mono hl

/-- A turnstile that lends is counted, of one state. -/
theorem counted (hN : Cnt s) (b : Nat) (hb : s.g "inh" b ≠ 0) :
    s.g "back" (s.g "inh" b * 4 + s.g "tepri" b) < s.g "lent" (s.g "inh" b * 4 + s.g "tepri" b) := by
  obtain ⟨h1, h2⟩ := hN.inhR b hb
  have hc := hN.cnt _ _ hb (hN.tepB b)
  have hle := lk_le_lockSum s.g (s.g "inh" b) (s.g "tepri" b) b NLOCKS h1 h2
  have : lk s.g (s.g "inh" b) (s.g "tepri" b) b = 1 := by simp [lk]
  omega

/-! ## The closers -/

set_option hygiene false in
macro "dr_close " hp:ident : tactic => `(tactic| (
  constructor
  all_goals (first
      | (simp [upd_apply, $hp:ident]; done)
      | (simp [upd_apply, $hp:ident] <;> omega)
      | (have hf := hd.scan; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hd.bkRd; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hd.lnRd; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hd.res; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hd.nxt; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hd.base; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hd.lvl; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | (have hf := hd.queued; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_other, Store.set_def, $hp:ident] using hf)
      | skip)))

set_option hygiene false in
macro "wit_c " hp:ident : tactic => `(tactic| (
  intro b o ho hw
  simp [HopWit, $hp:ident, upd_apply] at hw ⊢ <;>
    first | exact hw | omega | (simp [hw]; done) | (obtain ⟨w1, w2, w3, w4⟩ := hw; simp [w1, w2, w3, w4]; done)))

set_option hygiene false in
macro "lent_c" : tactic => `(tactic| (
  first
  | exact fun _ => Nat.le_refl _
  | exact fun i => set_add_ge _ _ _ _ _ i
  | (intro i; simp [Store.set_def]; done)))

set_option hygiene false in
macro "hp_fin " hp:ident : tactic => `(tactic| (
  refine Hop.keep h k hFa hFk hFn _ _ (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def])) (by lent_c) ?_
    (by first | (intro b o ho hw; simp [HopWit, $hp:ident] at hw; done) | wit_c $hp)
  intro b hb hd
  dr_close $hp))

set_option hygiene false in
macro "hp_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog0_eq
  hp_fin $hp))

set_option hygiene false in
macro "hb_k " hp:ident : tactic => `(tactic| (
  step_simp $hp prog0_eq
  split <;> rename_i hc))

/-! ## The step, by pc -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hop_step_0_59 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hN : Cnt s) (hT : TS s) (h : Hop F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 59) :
    Hop F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 0 .. 59 with hp
  · omega
  · hp_k hp   -- 0
  · hp_k hp   -- 1
  · hp_k hp   -- 2
  · hp_k hp   -- 3
  · hb_k hp   -- 4
    all_goals first | (exfalso; simp at hc; done) | hp_fin hp
  · hp_k hp   -- 5
  · hb_k hp   -- 6
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 7
  · hp_k hp   -- 8
  · hb_k hp   -- 9
    · hp_fin hp
    · hp_fin hp
  · hb_k hp   -- 10
    all_goals first | (exfalso; simp at hc; done) | hp_fin hp
  · step_simp hp prog0_eq   -- 11
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [h0, ↓reduceIte] <;> hp_fin hp
  · hb_k hp   -- 12
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 13
  · hp_k hp   -- 14
  · hp_k hp   -- 15
  · exact absurd hp (by have := hik.dead; omega)   -- 16
  · hp_k hp   -- 17
  · hp_k hp   -- 18
  · hp_k hp   -- 19
  · hp_k hp   -- 20
  · hb_k hp   -- 21
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 22
  · hp_k hp   -- 23
  · hp_k hp   -- 24
  · step_simp hp prog0_eq   -- 25
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0 <;> simp only [h0, ↓reduceIte] <;> hp_fin hp
  · hb_k hp   -- 26
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 27
  · hp_k hp   -- 28
  · hp_k hp   -- 29
  · hp_k hp   -- 30
  · hp_k hp   -- 31
  · exact absurd hp (by have := hik.dead; omega)   -- 32
  · have hself := hik.self (by omega)   -- 33
    have hid := hI.ids k
    have hon0 : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
      have := (hik.asleepAbove (by rw [hid]; exact hne)).1
      unfold blocking at this; omega
    step_simp hp prog0_eq
    refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => ?_)
    rw [Store.set_other _ _ _ _ "tpri" (by decide), Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
    by_cases e : j = k
    · refine Or.inl (Or.inl ?_)
      rw [e, upd_same]
      exact Direct.of_out (by simp [hp]) (by simp [hp])
    · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
      have hon' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def, hself, hid, hne] using hon
      refine Or.inr ⟨by simpa [Store.set_def] using hi, hon', fun d => ?_, fun c _ w =>
        w.congr (by simp [Store.set_def, hself, hid, hne]) rfl, fun w => ?_⟩
      · rw [upd_ne _ _ _ _ e]; exact d
      · exfalso; simp [HopWit, hp] at w
  · hp_k hp   -- 34
  · hp_k hp   -- 35
  · hp_k hp   -- 36
  · hb_k hp   -- 37
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 38
  · exact absurd hp (by have := hik.dead; omega)   -- 39
  · hp_k hp   -- 40
  · have hts := hck.tsL (by omega)   -- 41
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, hts])
  · hp_k hp   -- 42
  · hp_k hp   -- 43
  · hp_k hp   -- 44
  · hp_k hp   -- 45
  · hb_k hp   -- 46
    · hp_fin hp
    · have hqb : ¬ (s.cpu k).l "q" < (s.cpu k).l "b" := fun hlt => hc (decide_eq_true hlt)
      hp_fin hp
      · intro _; have := hd.scan (Or.inl hp); show (s.cpu k).l "b" ≤ _; omega
  · have hts := hT k (by omega) (by omega)   -- 47
    have hself := hik.self (by omega)
    have hid := hI.ids k
    step_simp hp prog0_eq
    hp_fin hp
    · intro _
      have hsc := hd.scan (Or.inr (Or.inl hp))
      refine ⟨by simpa [upd_apply] using hsc, fun he => ?_⟩
      have hcn := counted hN b (by rw [hb]; omega)
      rw [hb] at hcn
      have he' : s.g "tepri" b = (s.cpu k).l "q" := by simpa [upd_apply] using he
      simp only [upd_apply, String.reduceEq, ↓reduceIte]
      rw [hts, hself, hid, ← he']; exact hcn
  · have hts := hT k (by omega) (by omega)   -- 48
    have hself := hik.self (by omega)
    have hid := hI.ids k
    step_simp hp prog0_eq
    hp_fin hp
    · intro _
      have hbk := hd.bkRd hp
      refine ⟨by simpa [upd_apply] using hbk.1, fun he => ?_⟩
      have := hbk.2 (by simpa [upd_apply] using he)
      simp only [upd_apply, String.reduceEq, ↓reduceIte]
      rw [hts, hself, hid]; omega
  · hb_k hp   -- 49
    · hp_fin hp
      · intro _; exact (hd.lnRd hp).1
    · have heq : (s.cpu k).l "bk" = (s.cpu k).l "ln" := by simpa using hc
      hp_fin hp
      · intro _
        have h1 := (hd.lnRd hp).1
        have h2 : s.g "tepri" b ≠ (s.cpu k).l "q" := fun he => (hd.lnRd hp).2 he heq
        show (s.cpu k).l "q" < _; omega
  · step_simp hp prog0_eq   -- 50
    hp_fin hp
  · hp_k hp   -- 51
  · exact absurd hp (by have := hik.dead; omega)   -- 52
  · step_simp hp prog0_eq   -- 53
    hp_fin hp
    · intro _; have := hd.nxt hp; simp [upd_apply]; omega
  · hp_k hp   -- 54
  · step_simp hp prog0_eq   -- 55
    hp_fin hp
  · step_simp hp prog0_eq   -- 56
    hp_fin hp
  · have hself := hik.self (by omega)   -- 57
    have hid := hI.ids k
    step_simp hp prog0_eq
    refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => Or.inr ⟨by simpa [Store.set_def] using hi,
      by simpa [Store.set_def] using hon, fun d => ?_, fun c _ w =>
        w.congr (by simp [Store.set_def]) (by simp [Store.set_def]), fun w => ?_⟩)
    · rw [Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
      by_cases e : j = k
      · rw [e, upd_same]; rw [e] at d
        refine Direct.of_out (by simp [hp]) (fun _ => ?_)
        have := d.lvl hp
        simpa [Store.set_def, hself, hid] using this
      · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
        rw [upd_ne _ _ _ _ e]
        exact d.lower (by simp [Store.set_def, hself, hid, hne])
    · exfalso; simp [HopWit, hp] at w
  · hp_k hp   -- 58
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hop_step_59_99 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (h : Hop F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 59 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) :
    Hop F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 59 .. 99 with hp
  · omega
  · hb_k hp   -- 59
    all_goals first | (exfalso; simp at hc; done) | hp_fin hp
  · hp_k hp   -- 60
  · hb_k hp   -- 61
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 62
  · hp_k hp   -- 63
  · hb_k hp   -- 64
    · hp_fin hp
    · hp_fin hp
  · hb_k hp   -- 65
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 66
  · hp_k hp   -- 67
  · hp_k hp   -- 68
  · hp_k hp   -- 69
  · hp_k hp   -- 70
  · exact absurd hp (by have := hik.dead; omega)   -- 71
  · hp_k hp   -- 72
  · hb_k hp   -- 73
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 74
  · hb_k hp   -- 75
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 76
  · hb_k hp   -- 77
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 78
  · hp_k hp   -- 79
  · hp_k hp   -- 80
  · hp_k hp   -- 81
  · hp_k hp   -- 82
  · hp_k hp   -- 83
  · hp_k hp   -- 84
  · hp_k hp   -- 85
  · hb_k hp   -- 86
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 87
  · hp_k hp   -- 88
  · exact absurd hp (by have := hik.dead; omega)   -- 89
  · hb_k hp   -- 90
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 91
  · have hts := hck.tsX (by omega)   -- 92
    have h0 := hck.none (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, h0])
  · have hts := hck.tsX (by omega)   -- 93
    have hto := hck.tO (by omega)
    have hte := hck.tepEq (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have ho : (s.cpu k).l "o" = j.val + 1 := by simpa [Store.set_def, hts, hto] using hi
      refine Or.inr ⟨?_, by omega⟩
      unfold HopWit
      exact ⟨by simp [upd_apply], by simpa [upd_apply] using ho, by simp [Store.set_def, upd_apply, hte],
        Or.inl ⟨by simp [hp], by simp [hp]⟩⟩
  · hp_k hp   -- 94
  · hp_k hp   -- 95
  · hb_k hp   -- 96
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 97
  · have hts := hck.tsX (by omega)   -- 98
    have hm := hck.mine (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have ho : (s.cpu k).l "o" = j.val + 1 := by rw [← hm]; simpa [Store.set_def] using hi
      refine Or.inr ⟨?_, by omega⟩
      unfold HopWit
      exact ⟨by simp [upd_apply], by simpa [upd_apply] using ho, by simp [Store.set_def, upd_apply, hts],
        Or.inl ⟨by simp [hp], by simp [hp]⟩⟩
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hop_step_99_140 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (h : Hop F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 99 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 140) :
    Hop F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 99 .. 140 with hp
  · omega
  · hp_k hp   -- 99
  · hp_k hp   -- 100
  · hp_k hp   -- 101
  · hp_k hp   -- 102
  · hb_k hp   -- 103
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 104
  · hb_k hp   -- 105
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 106
  · exact absurd hp (by have := hik.dead; omega)   -- 107
  · hp_k hp   -- 108
  · have hts := hck.tsX (by omega)   -- 109
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, hts])
  · hp_k hp   -- 110
  · hp_k hp   -- 111
  · hp_k hp   -- 112
  · hp_k hp   -- 113
  · hp_k hp   -- 114
  · hb_k hp   -- 115
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 116
  · hp_k hp   -- 117
  · exact absurd hp (by have := hik.dead; omega)   -- 118
  · hb_k hp   -- 119
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 120
  · have hts := hck.tsX (by omega)   -- 121
    have h0 := hck.none (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, h0])
  · have hts := hck.tsX (by omega)   -- 122
    have hto := hck.tO (by omega)
    have hte := hck.tepEq (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "x") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have ho : (s.cpu k).l "o" = j.val + 1 := by simpa [Store.set_def, hts, hto] using hi
      refine Or.inr ⟨?_, by omega⟩
      unfold HopWit
      exact ⟨by simp [upd_apply], by simpa [upd_apply] using ho, by simp [Store.set_def, upd_apply, hte],
        Or.inl ⟨by simp [hp], by simp [hp]⟩⟩
  · hp_k hp   -- 123
  · hp_k hp   -- 124
  · hb_k hp   -- 125
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 126
  · exact absurd (Or.inr ⟨by omega, by omega⟩) hck.never   -- 127
  · hp_k hp   -- 128
  · hp_k hp   -- 129
  · hp_k hp   -- 130
  · hp_k hp   -- 131
  · hp_k hp   -- 132
  · step_simp hp prog0_eq   -- 133
    refine Hop.keep h k hFa hFk hFn _ _ rfl rfl rfl rfl (by lent_c) ?_ (fun b o ho hw => ?_)
    · intro b hb hd; dr_close hp
    · obtain ⟨w1, w2, w3, w4⟩ := hw
      unfold HopWit
      exact ⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2, by simpa [upd_apply] using w3,
        Or.inr (Or.inl ⟨Or.inl ⟨by simp [hp], by simp [hp]⟩, by simp [upd_apply, w2]⟩)⟩
  · hb_k hp   -- 134
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 135
  · hp_k hp   -- 136
  · hp_k hp   -- 137
  · hp_k hp   -- 138
  · hb_k hp   -- 139
    · have h0 : (s.cpu k).l "l2" = 0 := by simpa using hc
      refine Hop.keep h k hFa hFk hFn _ _ rfl rfl rfl rfl (by lent_c) ?_ (fun b o ho hw => ?_)
      · intro b hb hd; dr_close hp
      · exfalso; obtain ⟨_, _, _, w4⟩ := hw; rcases w4 with a | a | a <;> omega
    · hp_fin hp
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hop_step_140_200 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (h : Hop F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 140 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 200) :
    Hop F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 140 .. 200 with hp
  · omega
  · hp_k hp   -- 140
  · exact absurd hp (by have := hik.dead; omega)   -- 141
  · hp_k hp   -- 142
  · hp_k hp   -- 143
  · hp_k hp   -- 144
  · hp_k hp   -- 145
  · hb_k hp   -- 146
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 147
  · hp_k hp   -- 148
  · hp_k hp   -- 149
  · step_simp hp prog0_eq   -- 150
    refine Hop.keep h k hFa hFk hFn _ _ rfl rfl rfl rfl (by lent_c) ?_ (fun b o ho hw => ?_)
    · intro b hb hd; dr_close hp
    · obtain ⟨w1, w2, w3, w4⟩ := hw
      have hl2 : (s.cpu k).l "l2" = s.g "on" o := by rcases w4 with a | a | a <;> omega
      unfold HopWit
      exact ⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2, by simpa [upd_apply] using w3,
        Or.inr (Or.inr ⟨by simp [hp], by simpa [upd_apply] using hl2, by simp [upd_apply, w2, hl2]⟩)⟩
  · hb_k hp   -- 151
    · have hm : (s.cpu k).l "m" ≠ (s.cpu k).l "l2" := by simpa using hc
      refine Hop.keep h k hFa hFk hFn _ _ rfl rfl rfl rfl (by lent_c) ?_ (fun b o ho hw => ?_)
      · intro b hb hd; dr_close hp
      · exfalso; obtain ⟨_, _, _, w4⟩ := hw; rcases w4 with a | a | a <;> omega
    · hp_fin hp
  · hp_k hp   -- 152
  · hp_k hp   -- 153
  · hp_k hp   -- 154
  · exact absurd hp (by have := hik.dead; omega)   -- 155
  · hp_k hp   -- 156
  · have hq := hlk.qO (Or.inl hp)   -- 157
    hb_k hp
    · hp_fin hp
    · have hqp : ¬ (s.cpu k).l "p" < (s.cpu k).l "q" := fun hlt => hc (decide_eq_true hlt)
      refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => Or.inr ⟨hi, hon, fun d => ?_, fun c _ w => w, fun w => Or.inr ?_⟩)
      · by_cases e : j = k
        · rw [e, upd_same]; rw [e] at d
          exact Direct.of_out (by simp) (fun _ => d.queued (by omega))
        · rw [upd_ne _ _ _ _ e]; exact d
      · obtain ⟨w1, w2, w3, w4⟩ := w
        have hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by rcases w4 with a | a | a <;> omega
        have hjk := wit_ne hI (k := k) (j := j) (by omega) hl2 hon
        rw [upd_ne _ _ _ _ hjk]
        have hpast := asleep_past hI hjk hon (by rw [← hl2]; exact holds_l2 (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        refine Direct.of_out (by omega) (fun _ => ?_)
        show s.g "tpri" (j.val + 1) ≤ s.g "tepri" b
        rw [← w2, ← hq]; omega
  · hp_k hp   -- 158
  · hp_k hp   -- 159
  · hp_k hp   -- 160
  · hp_k hp   -- 161
  · have hoo := hlk.oOn (Or.inr (Or.inr hp))   -- 162
    have hq := hlk.qO (Or.inr (Or.inr hp))
    have hpq := hlk.pLtQ (Or.inr hp)
    step_simp hp prog0_eq
    refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => ?_)
    have hon' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def] using hon
    refine Or.inr ⟨by simpa [Store.set_def] using hi, hon', fun d => ?_, fun c _ w =>
      w.congr (by simp [Store.set_def]) (by simp [Store.set_def]), fun w => Or.inr ?_⟩
    · rw [Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
      have hlow : (s.g.set "tpri" ((s.cpu k).l "o") ((s.cpu k).l "p")) "tpri" (j.val + 1) ≤
          s.g "tpri" (j.val + 1) := by
        by_cases e : j.val + 1 = (s.cpu k).l "o"
        · rw [e]; simp [Store.set_def]; omega
        · simp [Store.set_def, e]
      by_cases e : j = k
      · rw [e, upd_same]; rw [e] at d hlow
        exact Direct.of_out (by simp [hp]) (fun _ => Nat.le_trans hlow (d.queued (by omega)))
      · rw [upd_ne _ _ _ _ e]; exact d.lower hlow
    · rw [Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
      obtain ⟨w1, w2, w3, w4⟩ := w
      have hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by rcases w4 with a | a | a <;> omega
      have hjk := wit_ne hI (k := k) (j := j) (by omega) hl2 hon'
      rw [upd_ne _ _ _ _ hjk]
      have hpast := asleep_past hI hjk hon' (by rw [← hl2]; exact holds_l2 (Or.inr (Or.inr (Or.inl hp))))
      refine Direct.of_out (by omega) (fun _ => ?_)
      simpa [Store.set_def, w2] using w3
  · hp_k hp   -- 163
  · hp_k hp   -- 164
  · hp_k hp   -- 165
  · hp_k hp   -- 166
  · hp_k hp   -- 167
  · hp_k hp   -- 168
  · hp_k hp   -- 169
  · hb_k hp   -- 170
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 171
  · hp_k hp   -- 172
  · hp_k hp   -- 173
  · have hself := hik.self (by omega)   -- 174
    have hid := hI.ids k
    have hw0 : s.g "on" (k.val + 1) = 0 := by have := hik.woke (by omega); rwa [hid] at this
    step_simp hp prog0_eq
    refine Hop.keep h k hFa hFk hFn _ _ ?_ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (by funext y; simp [Store.set_def]) (by lent_c) ?_ (by wit_c hp)
    · funext w
      by_cases e : w = k.val + 1 <;> simp [Store.set_def, hself, hid, e, hw0]
    · intro b hb hd; dr_close hp
  · hp_k hp   -- 175
  · hp_k hp   -- 176
  · hp_k hp   -- 177
  · hp_k hp   -- 178
  · hb_k hp   -- 179
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 180
  · hp_k hp   -- 181
  · hp_k hp   -- 182
  · hp_k hp   -- 183
  · hp_k hp   -- 184
  · hp_k hp   -- 185
  · hp_k hp   -- 186
  · hp_k hp   -- 187
  · hb_k hp   -- 188
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 189
  · hp_k hp   -- 190
  · hp_k hp   -- 191
  · hp_k hp   -- 192
  · hp_k hp   -- 193
  · hp_k hp   -- 194
  · hb_k hp   -- 195
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 196
  · exact absurd hp (by have := hik.dead; omega)   -- 197
  · hp_k hp   -- 198
  · have hts := hck.tsL (by omega)   -- 199
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, hts])
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hop_step_200_259 (hI : Inv s) (hC : Cov s) (hL : Lvl s) (h : Hop F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o)
    (hlo : 200 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 259) :
    Hop F' (step prog0 s k v) := by
  have hik := hI.cpu k
  have hck := hC.cpu k
  have hlk := hL.cpu k
  pc_cases (s.cpu k).pc : 200 .. 259 with hp
  · omega
  · hp_k hp   -- 200
  · hp_k hp   -- 201
  · hp_k hp   -- 202
  · hp_k hp   -- 203
  · hp_k hp   -- 204
  · hb_k hp   -- 205
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 206
  · hb_k hp   -- 207
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 208
  · hb_k hp   -- 209
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 210
  · hp_k hp   -- 211
  · hp_k hp   -- 212
  · hp_k hp   -- 213
  · hp_k hp   -- 214
  · hp_k hp   -- 215
  · hb_k hp   -- 216
    · hp_fin hp
    · hp_fin hp
  · step_simp hp prog0_eq   -- 217
    refine h.wr k hFa hFk hFn _ _ (fun b j hi hon => ?_)
    have hne : j.val + 1 ≠ (s.cpu k).l "wk" := fun e => hon (by simp [Store.set_def, e])
    have hon' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def, hne] using hon
    rw [Store.set_other _ _ _ _ "tpri" (by decide), Store.set_other _ _ _ _ "lent" (by decide), Store.set_other _ _ _ _ "tepri" (by decide)]
    refine Or.inr ⟨by simpa [Store.set_def] using hi, hon', fun d => ?_, fun c _ w =>
      w.congr (by simp [Store.set_def, hne]) rfl, fun w => ?_⟩
    · by_cases e : j = k
      · rw [e, upd_same]; rw [e] at d
        exact Direct.of_out (by simp [hp]) (by simp [hp])
      · rw [upd_ne _ _ _ _ e]; exact d
    · exfalso; simp [HopWit, hp] at w
  · hp_k hp   -- 218
  · hb_k hp   -- 219
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 220
  · hp_k hp   -- 221
  · hb_k hp   -- 222
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 223
  · hb_k hp   -- 224
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 225
  · hb_k hp   -- 226
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 227
  · hp_k hp   -- 228
  · hp_k hp   -- 229
  · hp_k hp   -- 230
  · hp_k hp   -- 231
  · hb_k hp   -- 232
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 233
  · hp_k hp   -- 234
  · hb_k hp   -- 235
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 236
  · hp_k hp   -- 237
  · exact absurd hp (by have := hik.dead; omega)   -- 238
  · hb_k hp   -- 239
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 240
  · have hts := hck.tsL (by omega)   -- 241
    have h0 := hck.noneR (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      exact absurd hi (by simp [Store.set_def, h0])
  · have hts := hck.tsL (by omega)   -- 242
    have htw := hck.tWk (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have hw : (s.cpu k).l "wk" = j.val + 1 := by simpa [Store.set_def, hts, htw] using hi
      obtain ⟨_, _, _, _, _, e0, _⟩ := hI.popped k (by omega) (by omega)
      rw [hw] at e0; exact absurd e0 hon
  · hp_k hp   -- 243
  · hp_k hp   -- 244
  · hb_k hp   -- 245
    · hp_fin hp
    · hp_fin hp
  · hp_k hp   -- 246
  · have hts := hck.tsL (by omega)   -- 247
    have hm := hck.mineR (by omega)
    step_simp hp prog0_eq
    refine h.wrB k hFa hFk hFn _ _ ((s.cpu k).l "l") (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy]) (by lent_c) ?_ ?_ ?_
    · intro b hbB hb hd; dr_close hp
    · intro b o hbB ho hw
      simp [HopWit, hp, upd_apply] at hw ⊢ <;> first | exact hw | omega
    · intro j hi hon
      have hw : (s.cpu k).l "wk" = j.val + 1 := by rw [← hm]; simpa [Store.set_def] using hi
      obtain ⟨_, _, _, _, _, e0, _⟩ := hI.popped k (by omega) (by omega)
      rw [hw] at e0; exact absurd e0 hon
  · hp_k hp   -- 248
  · hp_k hp   -- 249
  · hp_k hp   -- 250
  · hp_k hp   -- 251
  · hp_k hp   -- 252
  · step_simp hp prog0_eq   -- 253
    by_cases h0 : s.g "state" ((s.cpu k).l "wk") = 0 <;> simp only [h0, ↓reduceIte] <;> hp_fin hp
  · hp_k hp   -- 254
  · hp_k hp   -- 255
  · hp_k hp   -- 256
  · hp_k hp   -- 257
  · hp_k hp   -- 258
  · omega


/-- The walk's end at the count's comparison (lend_walk2.lean's
`leave`): a walker at 151 put at 152 whatever it read. A witness
there would be lost, so the caller shows the walker is none: with the
count, a walker that finds the count changed does not satisfy `F`. -/
theorem hop_leave (h : Hop F s) (k : Fin n) (hp : (s.cpu k).pc = 151)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o)
    (hno : ∀ b o, HopWit (s.g "on") (s.g "tepri") (s.cpu k) b o → ¬ F k o) :
    Hop F' (leave s k) := by
  intro b j hi hon
  rcases h b j hi hon with d | ⟨c, w, hf⟩
  · left
    show Direct _ _ (upd s.cpu k { s.cpu k with pc := 152 } j) _ _
    by_cases e : j = k
    · rw [e, upd_same]; rw [e] at d
      exact Direct.of_out (by show ¬ (46 ≤ 152 ∧ 152 ≤ 57); omega) (fun _ => d.queued (by omega))
    · rw [upd_ne _ _ _ _ e]; exact d
  · by_cases e : c = k
    · rw [e] at w hf; exact absurd hf (hno b _ w)
    · exact Or.inr ⟨c, by show HopWit _ _ (upd s.cpu k _ c) _ _; rw [upd_ne _ _ _ _ e]; exact w,
        hFa c _ e hf⟩

/-! ## Every reachable state -/

theorem hop_init : Hop F (init n) := fun _ _ hi _ => by simp [init] at hi

theorem hop_step (hI : Inv s) (hC : Cov s) (hL : Lvl s) (hN : Cnt s) (hT : TS s) (h : Hop F s)
    (k : Fin n) (v : Nat)
    (hFa : ∀ c o, c ≠ k → F c o → F' c o) (hFk : ∀ o, F k o → F' k o)
    (hFn : (s.cpu k).pc ≤ 131 → ∀ o, F' k o) :
    Hop F' (step prog0 s k v) := by
  have hmax := (hI.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 59
  · exact hop_step_0_59 hI hC hL hN hT h k v hFa hFk hFn (by omega) h1
  by_cases h2 : (s.cpu k).pc < 99
  · exact hop_step_59_99 hI hC hL h k v hFa hFk hFn (by omega) h2
  by_cases h3 : (s.cpu k).pc < 140
  · exact hop_step_99_140 hI hC hL h k v hFa hFk hFn (by omega) h3
  by_cases h4 : (s.cpu k).pc < 200
  · exact hop_step_140_200 hI hC hL h k v hFa hFk hFn (by omega) h4
  · exact hop_step_200_259 hI hC hL h k v hFa hFk hFn (by omega) (by omega)

/-- The fifth invariant, of every reachable state: each step uses the
other four of the state before it. -/
theorem reach_hop (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : Hop (fun _ _ => True) s :=
  (Reach.inv (P := fun s => Reach prog0 (init n) s ∧ Hop (fun _ _ => True) s) ⟨Reach.refl, hop_init⟩
    (fun _ i v hP => ⟨Reach.next i v hP.1,
      hop_step (reach3 hn hP.1).1 (reach3 hn hP.1).2.1 (reach3 hn hP.1).2.2 (cnt_reach hn hP.1)
        (ts_reach hn hP.1) hP.2 i v (fun _ _ _ _ => trivial) (fun _ _ => trivial)
        (fun _ _ => trivial)⟩) h).2

/-! ## The theorems -/

/-- **(1) With no chain lock held on `b`**, a turnstile of `b` that
lends leaves the thread it lends to an effective priority (lend.lean's
`best`, from any base) at least as good as the level of every thread
asleep on `b`. -/
theorem quiet_covers (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) b)
    (hl : s.g "inh" b ≠ 0) (k : Fin n) (hon : s.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc ≤ 174) (base : Nat) :
    Concurrency.Lend.best s.g (s.g "inh" b) base ≤ s.g "tpri" (k.val + 1) :=
  Nat.le_trans (epri_covers hn h b hl base) (level_quiet hn h b hb hq hl k hon hlo hhi)

/-- **(2) The hop.** A thread that b's turnstile lends to and that is
itself asleep on a lock is queued there at least as well as what `b`
lends it, whenever no walker is between its lend at `b` and its raise
of the thread it lent to. -/
theorem lent_queued (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (b : Nat) (j : Fin n)
    (hi : s.g "inh" b = j.val + 1) (hon : s.g "on" (j.val + 1) ≠ 0)
    (hlo : 58 ≤ (s.cpu j).pc) (hhi : (s.cpu j).pc ≤ 174)
    (hw : ∀ c : Fin n, ¬ hopWin (s.cpu c) b) :
    s.g "tpri" (j.val + 1) ≤ s.g "tepri" b := by
  rcases reach_hop hn h b j hi hon with d | ⟨c, w, _⟩
  · exact d.queued ⟨hlo, hhi⟩
  · exact absurd w.win (hw c)

/-- (1) and (2) along a chain: with no chain lock held on `b` and no
walker in `b`'s hop window, a thread asleep on `b` at level `p` and a
thread `o` that `b` lends to, itself asleep, give `o` queued at `p` or
better: the level has travelled one lock up. -/
theorem hop_travels (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (b : Nat) (hb : b ≠ 0)
    (hq : ∀ c : Fin n, ¬ Holds (s.cpu c) b) (hw : ∀ c : Fin n, ¬ hopWin (s.cpu c) b)
    (j : Fin n) (hi : s.g "inh" b = j.val + 1) (hon : s.g "on" (j.val + 1) ≠ 0)
    (hlo : 58 ≤ (s.cpu j).pc) (hhi : (s.cpu j).pc ≤ 174)
    (k : Fin n) (hk : s.g "on" (k.val + 1) = b)
    (klo : 58 ≤ (s.cpu k).pc) (khi : (s.cpu k).pc ≤ 174) :
    s.g "tpri" (j.val + 1) ≤ s.g "tpri" (k.val + 1) :=
  Nat.le_trans (lent_queued hn h b j hi hon hlo hhi hw)
    (level_quiet hn h b hb hq (by rw [hi]; omega) k hk klo khi)

/-! ## Under x86-TSO -/

theorem quiet_covers_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T)
    (b : Nat) (hb : b ≠ 0) (hq : ∀ c : Fin n, ¬ Holds (T.toSC.cpu c) b)
    (hl : T.toSC.g "inh" b ≠ 0) (k : Fin n) (hon : T.toSC.g "on" (k.val + 1) = b)
    (hlo : 58 ≤ (T.toSC.cpu k).pc) (hhi : (T.toSC.cpu k).pc ≤ 174) (base : Nat) :
    Concurrency.Lend.best T.toSC.g (T.toSC.g "inh" b) base ≤ T.toSC.g "tpri" (k.val + 1) :=
  quiet_covers hn (ReachT_storeFree prog0_storeFree h).1 b hb hq hl k hon hlo hhi base

theorem lent_queued_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T)
    (b : Nat) (j : Fin n) (hi : T.toSC.g "inh" b = j.val + 1) (hon : T.toSC.g "on" (j.val + 1) ≠ 0)
    (hlo : 58 ≤ (T.toSC.cpu j).pc) (hhi : (T.toSC.cpu j).pc ≤ 174)
    (hw : ∀ c : Fin n, ¬ hopWin (T.toSC.cpu c) b) :
    T.toSC.g "tpri" (j.val + 1) ≤ T.toSC.g "tepri" b :=
  lent_queued hn (ReachT_storeFree prog0_storeFree h).1 b j hi hon hlo hhi hw

/-- info: 'Concurrency.LendWalk2.Base.quiet_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quiet_covers
/-- info: 'Concurrency.LendWalk2.Base.lent_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_queued
/-- info: 'Concurrency.LendWalk2.Base.hop_travels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_travels
/-- info: 'Concurrency.LendWalk2.Base.quiet_covers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quiet_covers_tso
/-- info: 'Concurrency.LendWalk2.Base.lent_queued_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_queued_tso

end Concurrency.LendWalk2.Base
