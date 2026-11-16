-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_epoch

/-!
# concurrency/lendlock_hopn.lean

The hop's invariant with the narrow witness, of
concurrency/lendlock.lean's listing (PLAN.md, "G8h"):
lend_walk2_hopn.lean's `HopN` and lend_walk2_epoch.lean's facts of
the enrolment count, carried to this listing's pcs. It is what
lendlock_warr.lean's E1 rests on, and it is stated here, not there,
so that the raise's case there reads it of the state before.

Of every state the listing reaches on at most four CPUs (`n + n ≤ 8`,
the view's bound), under SC.

`whop_reach : WHop s`: of a record `b` lending to a thread enrolled on
a lock, the thread has not read past b's level (`WDir`: its scan of
its own counts, 52 to 62, stands at or before the level and reads the
count standing; or its result, 63 to 77, and then the level it is
queued at, 78 to 223, is at least as good), or a walker that lent to
it at `b` is on its way to raise it (`WWit`) and the thread's count
is as that walker read it (`FreshC`).

NOT as the family has it, and why.
(1) The witness's pcs. lend_walk2_hopn.lean's are 94, 99 to 133 and,
with the thread's lock read, 134 to 162; here 119, 124 to 159, then
160 to 165, 167 to 176, 183 to 185 and the move, 189 to 212 but for
192 (turnstile_change_pri's return when the thread is at the level
already, which the walk's own test at 184 has excluded:
lendlock_epoch.lean's `upq`; 167 is a jump no run reaches). The
family's raise is one exchange; here it is the move's twenty-four
instructions, and the witness stands through them to the store of
the level (212).
(2) The count is in the listing (39, 158, 177, 178), where the
family's `prog0` has none and `prog` is seen through a map. So
`FreshC` is a clause of the state, not a parameter.
(3) The thread's level is stored (77) fifteen instructions after it
is computed (62): `lvl` is of 63 to 77.
(4) A release lends to the thread it popped (324, 329) after the
pop's clear of that thread's `on` word (279), so it makes no witness:
the family's woken thread clears its own word.
The spin and the release's fast path touch no word either layer
reads.

The method is lendlock_count.lean's: a Bool of an instruction
(`hpOK`), one `decide +kernel` over the listing, the
rest a case each.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model
open Concurrency.LendWalk2.Base (lk lockSum lk_le_lockSum)

variable {n : Nat} {s : Sys n}

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-! ## The hop's invariant -/

/-- Thread `o`, on CPU `c`, has not read past level `e`, or has read
its level and it is at least as good as `e`. `tp` and `lent` are the
`tpri` and `lent` words. -/
structure WDir (tp lent : Nat → Nat) (c : Cpu) (o e : Nat) : Prop where
  scan : (c.pc = 52 ∨ c.pc = 53 ∨ c.pc = 56 ∨ c.pc = 60) → c.l "q" ≤ e
  bkRd : c.pc = 54 → c.l "q" ≤ e ∧ (e = c.l "q" → c.l "bk" < lent (o * 4 + c.l "q"))
  lnRd : c.pc = 55 → c.l "q" ≤ e ∧ (e = c.l "q" → c.l "bk" ≠ c.l "ln")
  res : (c.pc = 57 ∨ c.pc = 62) → c.l "r" ≤ e
  nxt : (c.pc = 58 ∨ c.pc = 59) → c.l "q" < e
  base : c.pc = 61 → c.l "b" ≤ e
  lvl : (63 ≤ c.pc ∧ c.pc ≤ 77) → c.l "p" ≤ e
  queued : (78 ≤ c.pc ∧ c.pc ≤ 223) → tp o ≤ e

/-- A walker that has lent and not yet read the lock its thread
sleeps on. -/
abbrev wEarly (p : Nat) : Prop := (p = 119 ∨ 124 ≤ p) ∧ p ≤ 159

/-- A walker past that read, to the move's last store, but for the
comparison's two pcs (167 and 193 are jumps no run reaches; 166 is
the walk's return for a thread that sleeps on no lock, and 192 the
move's for a thread at the level already). -/
abbrev wLate (p : Nat) : Prop :=
  (160 ≤ p ∧ p ≤ 165) ∨ (167 ≤ p ∧ p ≤ 176) ∨ (183 ≤ p ∧ p ≤ 185) ∨ (189 ≤ p ∧ p ≤ 191) ∨
  (193 ≤ p ∧ p ≤ 212)

/-- CPU `c` is a walker that lent to `o` at `b`, at the level `b`
lends, and is on its way to raise `o`. -/
def WWit (on tep : Nat → Nat) (c : Cpu) (b o : Nat) : Prop :=
  c.l "x" = b ∧ c.l "o" = o ∧ c.l "p" ≤ tep b ∧
  (wEarly c.pc ∨ (wLate c.pc ∧ c.l "l2" = on o) ∨
   ((c.pc = 177 ∨ c.pc = 178) ∧ c.l "l2" = on o ∧ c.l "ml" = c.l "l2"))

/-- The count of thread `o` is as walker `c` read it, once it has. -/
def FreshC (ep : Nat → Nat) (c : Cpu) (o : Nat) : Prop := wReadE0 c.pc → c.l "e0" = ep o

/-- **The hop's invariant.** -/
def WHop (s : Sys n) : Prop :=
  ∀ b (j : Fin n), s.g "inh" b = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
    WDir (s.g "tpri") (s.g "lent") (s.cpu j) (j.val + 1) (s.g "tepri" b) ∨
    ∃ c : Fin n, WWit (s.g "on") (s.g "tepri") (s.cpu c) b (j.val + 1) ∧
      FreshC (s.g "ep") (s.cpu c) (j.val + 1)

theorem WDir.mono {tp lent lent' : Nat → Nat} {c : Cpu} {o e : Nat} (h : WDir tp lent c o e)
    (hl : ∀ i, lent i ≤ lent' i) : WDir tp lent' c o e :=
  { h with bkRd := fun hp => ⟨(h.bkRd hp).1, fun he => Nat.lt_of_lt_of_le ((h.bkRd hp).2 he) (hl _)⟩ }

theorem WDir.lower {tp tp' lent : Nat → Nat} {c : Cpu} {o e : Nat} (h : WDir tp lent c o e)
    (ht : tp' o ≤ tp o) : WDir tp' lent c o e :=
  { h with queued := fun hp => Nat.le_trans ht (h.queued hp) }

/-- A CPU outside the scan satisfies `WDir` of every level but for
the queued one. -/
theorem WDir.of_out {tp lent : Nat → Nat} {c : Cpu} {o e : Nat}
    (hout : ¬ (52 ≤ c.pc ∧ c.pc ≤ 77)) (hq : (78 ≤ c.pc ∧ c.pc ≤ 223) → tp o ≤ e) :
    WDir tp lent c o e := by
  constructor
  all_goals first
    | exact hq
    | (intro hp; exfalso; omega)

theorem WWit.congr {on on' tep tep' : Nat → Nat} {c : Cpu} {b o : Nat}
    (h : WWit on tep c b o) (ho : on' o = on o) (ht : tep' b = tep b) : WWit on' tep' c b o := by
  unfold WWit at *
  rw [ho, ht]; exact h

/-- The window of a witness. -/
theorem WWit.pc {on tep : Nat → Nat} {c : Cpu} {b o : Nat} (h : WWit on tep c b o) :
    119 ≤ c.pc ∧ c.pc ≤ 212 := by
  obtain ⟨_, _, _, h4⟩ := h
  omega

/-- A witness past its read of the sleeper's lock is not the sleeper:
the lock is above where the walk stands, and a thread sleeps on its
own lock. -/
theorem wwit_ne (hA : AsleepAbove s) (hO : OInv s) {k j : Fin n}
    (hp : 160 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 213)
    (hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1)) (hon : s.g "on" (j.val + 1) ≠ 0) : j ≠ k := by
  intro e
  rw [e] at hl2 hon
  have h0 := (hA k hon).2
  have h1 := (hO k).l2Above hp
  have h2 := (hO k).xAbove (by omega)
  omega

/-- A thread asleep on a lock whose chain another CPU holds is past
its own section: it is in its sleep loop. -/
theorem w_asleep_past (hI : Inv s) (hA : AsleepAbove s) {k j : Fin n} (hne : j ≠ k)
    (hon : s.g "on" (j.val + 1) ≠ 0) (hh : Holds (s.cpu k) (s.g "on" (j.val + 1))) :
    219 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 223 := by
  obtain ⟨hpc, hl⟩ := hA j hon
  have : ¬ (37 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 218) := fun hq =>
    hne (hI.chains.one j k _ (by rw [hl]; exact outHolds (Or.inr hq)) hh)
  omega

/-! ## Assembling a step -/

/-- The invariant after a step of CPU `k`: of each record that lends
to an enrolled thread after the step, either the clause is shown
afresh, or the pair was there before and what its clause rested on
carries across. -/
theorem WHop.wr (h : WHop s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hm : ∀ b (j : Fin n), g' "inh" b = j.val + 1 → g' "on" (j.val + 1) ≠ 0 →
      (WDir (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b) ∨
        (WWit (g' "on") (g' "tepri") c' b (j.val + 1) ∧ FreshC (g' "ep") c' (j.val + 1))) ∨
      (s.g "inh" b = j.val + 1 ∧ s.g "on" (j.val + 1) ≠ 0 ∧
        (WDir (s.g "tpri") (s.g "lent") (s.cpu j) (j.val + 1) (s.g "tepri" b) →
          WDir (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b)) ∧
        (∀ c, c ≠ k → WWit (s.g "on") (s.g "tepri") (s.cpu c) b (j.val + 1) →
          FreshC (s.g "ep") (s.cpu c) (j.val + 1) →
          WWit (g' "on") (g' "tepri") (s.cpu c) b (j.val + 1) ∧
            FreshC (g' "ep") (s.cpu c) (j.val + 1)) ∧
        (WWit (s.g "on") (s.g "tepri") (s.cpu k) b (j.val + 1) →
          FreshC (s.g "ep") (s.cpu k) (j.val + 1) →
          (WWit (g' "on") (g' "tepri") c' b (j.val + 1) ∧ FreshC (g' "ep") c' (j.val + 1)) ∨
          WDir (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b)))) :
    WHop { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  intro b j hi hon
  replace hi : g' "inh" b = j.val + 1 := hi
  replace hon : g' "on" (j.val + 1) ≠ 0 := hon
  show WDir (g' "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" b) ∨
    ∃ c : Fin n, WWit (g' "on") (g' "tepri") (upd s.cpu k c' c) b (j.val + 1) ∧
      FreshC (g' "ep") (upd s.cpu k c' c) (j.val + 1)
  rcases hm b j hi hon with (d | w) | ⟨e1, e2, f1, f2, f3⟩
  · exact Or.inl d
  · exact Or.inr ⟨k, by rw [upd_same]; exact w⟩
  · rcases h b j e1 e2 with d | ⟨c, w, hf⟩
    · exact Or.inl (f1 d)
    · by_cases e : c = k
      · rw [e] at w hf
        rcases f3 w hf with a | a
        · exact Or.inr ⟨k, by rw [upd_same]; exact a⟩
        · exact Or.inl a
      · exact Or.inr ⟨c, by rw [upd_ne _ _ _ _ e]; exact f2 c e w hf⟩

/-- A step that writes the lending words of one lock `B` only, and
neither an `on` word, a level nor a count: the other locks' clauses
carry, and `B`'s is shown afresh. -/
theorem WHop.wrB (h : WHop s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt} (B : Nat)
    (hon : g' "on" = s.g "on") (htp : g' "tpri" = s.g "tpri") (hep : g' "ep" = s.g "ep")
    (hi : ∀ y, y ≠ B → g' "inh" y = s.g "inh" y)
    (ht : ∀ y, y ≠ B → g' "tepri" y = s.g "tepri" y)
    (hl : ∀ i, s.g "lent" i ≤ g' "lent" i)
    (hD : ∀ b, b ≠ B → s.g "inh" b = k.val + 1 →
      WDir (s.g "tpri") (s.g "lent") (s.cpu k) (k.val + 1) (s.g "tepri" b) →
      WDir (s.g "tpri") (g' "lent") c' (k.val + 1) (s.g "tepri" b))
    (hW : ∀ b o, b ≠ B → WWit (s.g "on") (s.g "tepri") (s.cpu k) b o →
      FreshC (s.g "ep") (s.cpu k) o →
      WWit (s.g "on") (s.g "tepri") c' b o ∧ FreshC (s.g "ep") c' o)
    (hB : ∀ j : Fin n, g' "inh" B = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
      WDir (s.g "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (g' "tepri" B) ∨
      (WWit (s.g "on") (g' "tepri") c' B (j.val + 1) ∧ FreshC (s.g "ep") c' (j.val + 1))) :
    WHop { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine h.wr k (fun b j hi' hon' => ?_)
  rw [hon] at hon'
  rw [hon, htp, hep]
  by_cases hb : b = B
  · rw [hb] at hi' ⊢
    exact Or.inl (hB j hi' hon')
  · rw [hi b hb] at hi'
    rw [ht b hb]
    refine Or.inr ⟨hi', hon', fun d => ?_, fun c _ w f => ⟨w.congr rfl (ht b hb), f⟩, fun w f =>
      Or.inl ?_⟩
    · by_cases e : j = k
      · rw [e, upd_same]; rw [e] at hi' d; exact hD b hb hi' d
      · rw [upd_ne _ _ _ _ e]; exact d.mono hl
    · obtain ⟨a1, a2⟩ := hW b _ hb w f
      exact ⟨a1.congr rfl (ht b hb), a2⟩

/-- A step that writes none of the five words. A witness that ends
shows its thread queued well enough. -/
theorem WHop.keep (h : WHop s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hon : g' "on" = s.g "on") (htp : g' "tpri" = s.g "tpri") (hep : g' "ep" = s.g "ep")
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hl : ∀ i, s.g "lent" i ≤ g' "lent" i)
    (hD : ∀ b, s.g "inh" b = k.val + 1 →
      WDir (s.g "tpri") (s.g "lent") (s.cpu k) (k.val + 1) (s.g "tepri" b) →
      WDir (s.g "tpri") (g' "lent") c' (k.val + 1) (s.g "tepri" b))
    (hW : ∀ b (j : Fin n), s.g "inh" b = j.val + 1 → s.g "on" (j.val + 1) ≠ 0 →
      WWit (s.g "on") (s.g "tepri") (s.cpu k) b (j.val + 1) →
      FreshC (s.g "ep") (s.cpu k) (j.val + 1) →
      (WWit (s.g "on") (s.g "tepri") c' b (j.val + 1) ∧ FreshC (s.g "ep") c' (j.val + 1)) ∨
      WDir (s.g "tpri") (g' "lent") (upd s.cpu k c' j) (j.val + 1) (s.g "tepri" b)) :
    WHop { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine h.wr k (fun b j hi' hon' => Or.inr ?_)
  rw [hon] at hon'
  rw [hi] at hi'
  rw [hon, htp, ht, hep]
  refine ⟨hi', hon', fun d => ?_, fun c _ w f => ⟨w, f⟩, fun w f => hW b j hi' hon' w f⟩
  by_cases e : j = k
  · rw [e, upd_same]; rw [e] at hi' d; exact hD b hi' d
  · rw [upd_ne _ _ _ _ e]; exact d.mono hl

/-! ## The table -/

def dScanB (p : Nat) : Bool := p == 52 || p == 53 || p == 56 || p == 60
def dResB (p : Nat) : Bool := p == 57 || p == 62
def dNxtB (p : Nat) : Bool := p == 58 || p == 59
def wEB (p : Nat) : Bool := (p == 119 || decide (124 ≤ p)) && decide (p ≤ 159)
def wLB (p : Nat) : Bool :=
  rg 160 165 p || rg 167 176 p || rg 183 185 p || rg 189 191 p || rg 193 212 p

theorem wEB_iff {p : Nat} : wEB p = true ↔ wEarly p := by
  simp only [wEB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]

theorem wLB_iff {p : Nat} : wLB p = true ↔ wLate p := by
  simp only [wLB, Bool.or_eq_true, rg_iff]; omega

/-- The instruction writes none of the words the invariant reads,
moves the thread's scan to no new place, and keeps a witness a
witness and its reading its reading. -/
def hpOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && ins.keepsW "tpri" && ins.keepsW "inh" && ins.keepsW "tepri" &&
  ins.keepsW "lent" && ins.keepsW "ep" &&
  (ins.nextPcs p).all fun q =>
    stayOK dScanB ["q"] p q ins.def? && stayOK dResB ["r"] p q ins.def? &&
    stayOK dNxtB ["q"] p q ins.def? && stayOK (rg 63 77) ["p"] p q ins.def? &&
    stayOK (rg 78 223) [] p q ins.def? && !(q == 54) && !(q == 55) && !(q == 61) &&
    (!wEB p || (wEB q && ins.def? != some "x" && ins.def? != some "o" && ins.def? != some "p")) &&
    (!wLB p || (wLB q && ins.def? != some "x" && ins.def? != some "o" && ins.def? != some "p" &&
      ins.def? != some "l2")) &&
    !(p == 177) && !(p == 178) && stayOK reB ["e0"] p q ins.def?

/-- What a CPU's step keeps of the roles the invariant reads. -/
structure HKeep (c c' : Cpu) : Prop where
  d : ∀ (tp lent : Nat → Nat) o e, WDir tp lent c o e → WDir tp lent c' o e
  w : ∀ (on tep : Nat → Nat) b o, WWit on tep c b o → WWit on tep c' b o
  f : ∀ (ep : Nat → Nat) o, FreshC ep c o → FreshC ep c' o

theorem wh_of_ok {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (h : hpOK c.pc ins = true) :
    HKeep c (execInstr g c v ins).2 := by
  simp only [hpOK, Bool.and_eq_true, List.all_eq_true] at h
  have hq := h.2 _ (Wait.exec_pc_mem g c v ins)
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, n54⟩, n55⟩, n61⟩, kE⟩, kL⟩, n177⟩, n178⟩, kF⟩ := hq
  have hl : ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
    fun y hy => Wait.exec_keeps g c v hy
  refine ⟨fun tp lent o e d => ⟨fun a => ?_, fun a => absurd a n54, fun a => absurd a n55,
    fun a => ?_, fun a => ?_, fun a => absurd a n61, fun a => ?_, fun a => ?_⟩,
    fun on tep b o w => ?_, fun ep o f a => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := dScanB) k1
      (by simp only [dScanB, Bool.or_eq_true, beq_iff_eq]; omega)
    simp only [dScanB, Bool.or_eq_true, beq_iff_eq] at a1
    rw [hl _ (a2 "q" (by simp))]; exact d.scan (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := dResB) k2
      (by simp only [dResB, Bool.or_eq_true, beq_iff_eq]; omega)
    simp only [dResB, Bool.or_eq_true, beq_iff_eq] at a1
    rw [hl _ (a2 "r" (by simp))]; exact d.res a1
  · obtain ⟨a1, a2⟩ := stay_sound (R := dNxtB) k3
      (by simp only [dNxtB, Bool.or_eq_true, beq_iff_eq]; omega)
    simp only [dNxtB, Bool.or_eq_true, beq_iff_eq] at a1
    rw [hl _ (a2 "q" (by simp))]; exact d.nxt a1
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 63 77) k4 (rg_iff.2 a)
    rw [hl _ (a2 "p" (by simp))]; exact d.lvl (rg_iff.1 a1)
  · obtain ⟨a1, -⟩ := stay_sound (R := rg 78 223) k5 (rg_iff.2 a)
    exact d.queued (rg_iff.1 a1)
  · obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne, ne_eq] at kE kL
    rcases w4 with a | a | a
    · rcases kE with x | ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩
      · rw [wEB_iff.2 a] at x; exact absurd x (by decide)
      · exact ⟨by rw [hl _ x2]; exact w1, by rw [hl _ x3]; exact w2, by rw [hl _ x4]; exact w3,
          Or.inl (wEB_iff.1 x1)⟩
    · rcases kL with x | ⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩
      · rw [wLB_iff.2 a.1] at x; exact absurd x (by decide)
      · exact ⟨by rw [hl _ x2]; exact w1, by rw [hl _ x3]; exact w2, by rw [hl _ x4]; exact w3,
          Or.inr (Or.inl ⟨wLB_iff.1 x1, by rw [hl _ x5]; exact a.2⟩)⟩
    · exact absurd a.1 (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := reB) kF (reB_iff.2 a)
    rw [hl _ (a2 "e0" (by simp))]; exact f (reB_iff.1 a1)

def hpPcs : List Nat :=
  [38, 39, 47, 51, 52, 53, 54, 55, 56, 59, 61, 62, 77, 116, 117, 118, 122, 123, 134, 145, 146,
   147, 151, 152, 158, 159, 165, 176, 177, 178, 182, 184, 191, 212, 256, 279, 322, 323, 324, 328,
   329]

set_option maxRecDepth 100000 in
theorem tblH : allPcs progL.1 351 (fun p => hpPcs.contains p) hpOK = true := by
  decide +kernel

theorem neutral_wh {k : Fin n} {v : Nat} {ins : Instr} (h : WHop s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : hpOK (s.cpu k).pc ins = true) :
    WHop (step prog s k v) := by
  have kf := wh_of_ok (g := s.g) (v := v) hx
  simp only [hpOK, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨hpl, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, -⟩ := hx
  have e5 := exec_keepsW w5 s.g (s.cpu k) v
  rw [step_plain hi hpl]
  exact h.keep k (exec_keepsW w1 _ _ _) (exec_keepsW w2 _ _ _) (exec_keepsW w6 _ _ _)
    (exec_keepsW w3 _ _ _) (exec_keepsW w4 _ _ _) (fun i => by rw [e5]; exact Nat.le_refl _)
    (fun b _ d => by rw [e5]; exact kf.d _ _ _ _ d)
    (fun b j _ _ w f => Or.inl ⟨kf.w _ _ _ _ w, kf.f _ _ f⟩)

/-! ## The cases by name -/

theorem wset_other (g : Store) (nm : String) (i v : Nat) (nm' : String) (h : nm' ≠ nm) :
    g.set nm i v nm' = g nm' := by
  funext j; simp [Store.set_def, h]

theorem lent_add (g : Store) (a v i : Nat) :
    g "lent" i ≤ (g.set "lent" a (g "lent" a + v)) "lent" i := by
  by_cases e : i = a
  · subst e; simp [Store.set_def]
  · simp [Store.set_def, e]

/-- A record that lends is counted (lendlock_count.lean's
`lends_counted`, of the layer). -/
theorem w_counted (hN : Cnt s) (b : Nat) (hb : s.g "inh" b ≠ 0) :
    s.g "back" (s.g "inh" b * 4 + s.g "tepri" b) < s.g "lent" (s.g "inh" b * 4 + s.g "tepri" b) := by
  obtain ⟨h1, h2⟩ := hN.inhR b hb
  have hc := hN.cnt _ _ hb (hN.tepB b)
  have hle := lk_le_lockSum s.g (s.g "inh" b) (s.g "tepri" b) b NLOCKS h1 h2
  have : lk s.g (s.g "inh" b) (s.g "tepri" b) b = 1 := by simp [lk]
  omega

/-- A word the step does not write. -/
macro "wsw" : tactic => `(tactic| (first | rfl | (funext y; simp [Store.set_def])))

/-- `lent` only grows. -/
macro "wlent" : tactic => `(tactic| (
  first | (intro i; simp [Store.set_def]; done) | exact fun i => lent_add _ _ _ i))

/-- `WDir` of a CPU that the step leaves outside the scan. -/
macro "wd_out " d:ident : tactic => `(tactic| (
  refine WDir.of_out ?_ ?_
  · simp
  · first | (simp; done) | (intro _; exact ($d).queued (by omega))))

/-- The clauses of `WDir` out of force at the new pc are closed; the
ones in force are left, in order. -/
macro "wd_split" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (simp; done) | skip))

set_option hygiene false in
/-- The stepping CPU is no witness at this pc. -/
macro "wnw" : tactic => `(tactic| (exfalso; simp [WWit, wEarly, wLate, hp] at w; done))

set_option hygiene false in
/-- A witness that has not read its thread's lock stays one. -/
macro "wws_e" : tactic => `(tactic| (
  obtain ⟨w1, w2, w3, w4⟩ := w
  exact Or.inl ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
    by simpa [upd_apply] using w3, Or.inl (by simp [wEarly])⟩, fun hq => by simp [wReadE0] at hq⟩))

set_option hygiene false in
/-- A witness past that read stays one. -/
macro "wws_l" : tactic => `(tactic| (
  obtain ⟨w1, w2, w3, w4⟩ := w
  have hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by rcases w4 with a | a | a <;> omega
  exact Or.inl ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
    by simpa [upd_apply] using w3, Or.inr (Or.inl ⟨by simp [wLate], by simpa [upd_apply] using hl2⟩)⟩,
    fun hq => by simpa [upd_apply] using f (by simp [wReadE0, hp])⟩))

/-- The thread enrols: its scan has not begun. -/
theorem wh_38 (hI : Inv s) (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 38) :
    WHop (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hid := hI.ids k
  step_simp hp prog_eq
  refine h.wr k (fun b j hi hon => ?_)
  rw [wset_other _ _ _ _ "tpri" (by decide), wset_other _ _ _ _ "lent" (by decide), wset_other _ _ _ _ "tepri" (by decide), wset_other _ _ _ _ "ep" (by decide)]
  by_cases e : j = k
  · refine Or.inl (Or.inl ?_)
    rw [e, upd_same]
    exact WDir.of_out (by simp) (by simp)
  · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
    have hon' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def, hself, hid, hne] using hon
    refine Or.inr ⟨by simpa [Store.set_def] using hi, hon', fun d => ?_, fun c _ w f =>
      ⟨w.congr (by simp [Store.set_def, hself, hid, hne]) rfl, f⟩, fun w _ => ?_⟩
    · rw [upd_ne _ _ _ _ e]; exact d
    · wnw

/-- The count: the thread's own scan has not begun, and no other
thread's count moves. -/
theorem wh_39 (hI : Inv s) (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 39) :
    WHop (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hid := hI.ids k
  step_simp hp prog_eq
  refine h.wr k (fun b j hi hon => ?_)
  rw [wset_other _ _ _ _ "tpri" (by decide), wset_other _ _ _ _ "lent" (by decide), wset_other _ _ _ _ "tepri" (by decide), wset_other _ _ _ _ "on" (by decide)]
  by_cases e : j = k
  · refine Or.inl (Or.inl ?_)
    rw [e, upd_same]
    exact WDir.of_out (by simp) (by simp)
  · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
    refine Or.inr ⟨by simpa [Store.set_def] using hi, by simpa [Store.set_def] using hon,
      fun d => ?_, fun c _ w f =>
        ⟨w, fun hq => by simpa [Store.set_def, hself, hid, hne] using f hq⟩, fun w _ => ?_⟩
    · rw [upd_ne _ _ _ _ e]; exact d
    · wnw

/-- A record cleared: by lend_return, by the waive. -/
theorem wh_clr (hF : FInv s) (h : WHop s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 256 ∨ (s.cpu k).pc = 134) :
    WHop (step prog s k v) := by
  have hts : (s.cpu k).pc = 134 → (s.cpu k).l "ts" = (s.cpu k).l "x" :=
    fun a => (hF.cpu k).tsX (by omega)
  rcases hp with hp | hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.wrB k ((s.cpu k).l "ts") (by wsw) (by wsw) (by wsw)
      (fun y hy => by simp [Store.set_def, hy]) (fun y hy => by simp [Store.set_def, hy]) (by wlent)
      (fun b _ _ d => ?_) (fun b o hb w f => ?_) (fun j hi hon => ?_)
    · wd_out d
    · first | wnw | exact absurd (w.1.symm.trans (hts hp).symm) hb
    · exact absurd hi (by simp [Store.set_def])

/-- The level of a record that lends to nobody. -/
theorem wh_tep0 (hF : FInv s) (hV : Cov s) (h : WHop s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 146 ∨ (s.cpu k).pc = 323) :
    WHop (step prog s k v) := by
  have hts : (s.cpu k).pc = 146 → (s.cpu k).l "ts" = (s.cpu k).l "x" :=
    fun a => (hF.cpu k).tsX (by omega)
  have hn := (hV.cpu k).none (by omega)
  rcases hp with hp | hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.wrB k ((s.cpu k).l "ts") (by wsw) (by wsw) (by wsw)
      (fun y hy => by simp [Store.set_def, hy]) (fun y hy => by simp [Store.set_def, hy]) (by wlent)
      (fun b _ _ d => ?_) (fun b o hb w f => ?_) (fun j hi hon => ?_)
    · wd_out d
    · first | wnw | exact absurd (w.1.symm.trans (hts hp).symm) hb
    · exact absurd hi (by simp [Store.set_def, hn])

/-- A walk's fresh loan: the walker is its witness. -/
theorem wh_inh (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : WHop s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 118 ∨ (s.cpu k).pc = 147) : WHop (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hte := (hV.cpu k).tepEq (by omega)
  rcases hp with hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.wrB k ((s.cpu k).l "ts") (by wsw) (by wsw) (by wsw)
      (fun y hy => by simp [Store.set_def, hy]) (fun y hy => by simp [Store.set_def, hy]) (by wlent)
      (fun b _ _ d => ?_) (fun b o hb w f => ?_) (fun j hi hon => ?_)
    · wd_out d
    · first | wnw | exact absurd (w.1.symm.trans hts.symm) hb
    · have ho : (s.cpu k).l "o" = j.val + 1 := by simpa [Store.set_def, hto] using hi
      refine Or.inr ⟨⟨?_, ?_, ?_, Or.inl ?_⟩, fun hq => ?_⟩
      · simp [upd_apply, hts]
      · simpa [upd_apply] using ho
      · simp [Store.set_def, upd_apply, hte]
      · simp [wEarly]
      · exfalso; simp [wReadE0] at hq

/-- A walk lowers a loan: the walker is its witness. -/
theorem wh_low (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : WHop s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 123) : WHop (step prog s k v) := by
  have hts := (hF.cpu k).tsX (by omega)
  have hto := (hC.cpu k).tO (by omega)
  have hm := (hV.cpu k).mine (by omega)
  step_simp hp prog_eq
  refine h.wrB k ((s.cpu k).l "ts") (by wsw) (by wsw) (by wsw)
      (fun y hy => by simp [Store.set_def, hy]) (fun y hy => by simp [Store.set_def, hy]) (by wlent)
      (fun b _ _ d => ?_) (fun b o hb w f => ?_) (fun j hi hon => ?_)
  · wd_out d
  · wnw
  · have ho : (s.cpu k).l "o" = j.val + 1 := by
      rw [← hto, ← hm]; simpa [Store.set_def] using hi
    refine Or.inr ⟨⟨?_, ?_, ?_, Or.inl ?_⟩, fun hq => ?_⟩
    · simp [upd_apply, hts]
    · simpa [upd_apply] using ho
    · simp [Store.set_def, upd_apply]
    · simp [wEarly]
    · exfalso; simp [wReadE0] at hq

/-- A release lends to the thread it popped, which is enrolled
nowhere. -/
theorem wh_rel (hP : Popped s) (hV : Cov s) (h : WHop s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 324 ∨ (s.cpu k).pc = 329) : WHop (step prog s k v) := by
  have hon0 : s.g "on" ((s.cpu k).l "t") = 0 := by
    obtain ⟨_, _, _, _, e0, _⟩ := hP k (show popP (s.cpu k).pc by unfold popP; omega)
    have := e0 (by omega)
    rcases hp with hp | hp <;> simpa [pT, hp] using this
  rcases hp with hp | hp
  · step_simp hp prog_eq
    refine h.wrB k ((s.cpu k).l "ts") (by wsw) (by wsw) (by wsw)
      (fun y hy => by simp [Store.set_def, hy]) (fun y hy => by simp [Store.set_def, hy]) (by wlent)
      (fun b _ _ d => ?_) (fun b o hb w f => ?_) (fun j hi hon => ?_)
    · wd_out d
    · wnw
    · have ht : (s.cpu k).l "t" = j.val + 1 := by simpa [Store.set_def] using hi
      rw [ht] at hon0; exact absurd hon0 hon
  · have hm := (hV.cpu k).mine (by omega)
    step_simp hp prog_eq
    refine h.wrB k ((s.cpu k).l "ts") (by wsw) (by wsw) (by wsw)
      (fun y hy => by simp [Store.set_def, hy]) (fun y hy => by simp [Store.set_def, hy]) (by wlent)
      (fun b _ _ d => ?_) (fun b o hb w f => ?_) (fun j hi hon => ?_)
    · wd_out d
    · wnw
    · have ht : (s.cpu k).l "t" = j.val + 1 := by rw [← hm]; simpa [Store.set_def] using hi
      rw [ht] at hon0; exact absurd hon0 hon

/-- A count added. -/
theorem wh_lent (h : WHop s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 116 ∨ (s.cpu k).pc = 122 ∨ (s.cpu k).pc = 145 ∨ (s.cpu k).pc = 322 ∨
      (s.cpu k).pc = 328) : WHop (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    step_simp hp prog_eq
    refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
    · wd_out d
    · first | wnw | wws_e

set_option hygiene false in
/-- The thread's own scan: the frame, `WDir` at the new pc left. -/
macro "whk_scan" : tactic => `(tactic| (
  refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b hb d => ?_) (fun b j _ _ w _ => by wnw)
  wd_split))

theorem wh_51 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 51) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  whk_scan

theorem wh_52 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 52) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · whk_scan
    intro _; exact d.scan (Or.inl hp)
  · have hqb : ¬ (s.cpu k).l "q" < (s.cpu k).l "b" := fun hlt => hc (decide_eq_true hlt)
    whk_scan
    intro _; have := d.scan (Or.inl hp); show (s.cpu k).l "b" ≤ _; omega

/-- The scan reads `back`: a record that lends at this level is
counted. -/
theorem wh_53 (hI : Inv s) (hN : Cnt s) (hE : EpInv s) (h : WHop s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 53) : WHop (step prog s k v) := by
  have ht := (hE k).tS (by omega)
  have hid := hI.ids k
  step_simp hp prog_eq
  whk_scan
  intro _
  have hsc := d.scan (Or.inr (Or.inl hp))
  refine ⟨by simpa [upd_apply] using hsc, fun he => ?_⟩
  have hcn := w_counted hN b (by rw [hb]; omega)
  rw [hb] at hcn
  have he' : s.g "tepri" b = (s.cpu k).l "q" := by simpa [upd_apply] using he
  simp only [upd_apply, String.reduceEq, ↓reduceIte]
  rw [ht, hid, ← he']; exact hcn

theorem wh_54 (hI : Inv s) (hE : EpInv s) (h : WHop s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 54) : WHop (step prog s k v) := by
  have ht := (hE k).tS (by omega)
  have hid := hI.ids k
  step_simp hp prog_eq
  whk_scan
  intro _
  have hbk := d.bkRd hp
  refine ⟨by simpa [upd_apply] using hbk.1, fun he => ?_⟩
  have := hbk.2 (by simpa [upd_apply] using he)
  simp only [upd_apply, String.reduceEq, ↓reduceIte]
  rw [ht, hid]; omega

theorem wh_55 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 55) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · whk_scan
    intro _; exact (d.lnRd hp).1
  · have heq : (s.cpu k).l "bk" = (s.cpu k).l "ln" := by simpa using hc
    whk_scan
    intro _
    have h1 := (d.lnRd hp).1
    have h2 : s.g "tepri" b ≠ (s.cpu k).l "q" := fun he => (d.lnRd hp).2 he heq
    show (s.cpu k).l "q" < _; omega

theorem wh_56 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  whk_scan
  intro _; simpa [upd_apply] using d.scan (Or.inr (Or.inr (Or.inl hp)))

theorem wh_59 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 59) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  whk_scan
  intro _; have := d.nxt (Or.inr hp); simp [upd_apply]; omega

theorem wh_61 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 61) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  whk_scan
  intro _; simpa [upd_apply] using d.base hp

theorem wh_62 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 62) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  whk_scan
  intro _; simpa [upd_apply] using d.res (Or.inr hp)

/-- The thread's level is stored: it is the level it computed. -/
theorem wh_77 (hI : Inv s) (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 77) :
    WHop (step prog s k v) := by
  have hself := (hI.cpu k).selfId (by omega)
  have hid := hI.ids k
  step_simp hp prog_eq
  refine h.wr k (fun b j hi hon => ?_)
  rw [wset_other _ _ _ _ "lent" (by decide), wset_other _ _ _ _ "tepri" (by decide), wset_other _ _ _ _ "ep" (by decide), wset_other _ _ _ _ "on" (by decide)]
  refine Or.inr ⟨by simpa [Store.set_def] using hi, by simpa [Store.set_def] using hon,
    fun d => ?_, fun c _ w f => ⟨w, f⟩, fun w _ => ?_⟩
  · by_cases e : j = k
    · rw [e, upd_same]; rw [e] at d
      refine WDir.of_out (by simp) (fun _ => ?_)
      have := d.lvl (by omega)
      simpa [Store.set_def, hself, hid] using this
    · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
      rw [upd_ne _ _ _ _ e]
      exact d.lower (by simp [Store.set_def, hself, hid, hne])
  · wnw

/-- The walker reads its thread's count. -/
theorem wh_158 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 158) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
  · wd_out d
  · obtain ⟨w1, w2, w3, w4⟩ := w
    exact Or.inl ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
      by simpa [upd_apply] using w3, Or.inl (by simp [wEarly])⟩, fun _ => by simp [upd_apply, w2]⟩

/-- The walker reads the lock its thread sleeps on. -/
theorem wh_159 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 159) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
  · wd_out d
  · obtain ⟨w1, w2, w3, w4⟩ := w
    exact Or.inl ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
      by simpa [upd_apply] using w3,
      Or.inr (Or.inl ⟨by simp [wLate], by simp [upd_apply, w2]⟩)⟩, fun hq => by simpa [upd_apply] using f (by simp [wReadE0, hp])⟩

/-- The thread sleeps on no lock: it is not enrolled. -/
theorem wh_165 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 165) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "l2" = 0 := by simpa using hc
    refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ hon w f => ?_)
    · wd_out d
    · exfalso
      obtain ⟨_, _, _, w4⟩ := w
      rcases w4 with a | a | a <;> omega
  · refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
    · wd_out d
    · wws_l

/-- The second read of the thread's lock, under that lock's chain. -/
theorem wh_176 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 176) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
  · wd_out d
  · obtain ⟨w1, w2, w3, w4⟩ := w
    have hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by rcases w4 with a | a | a <;> omega
    exact Or.inl ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
      by simpa [upd_apply] using w3,
      Or.inr (Or.inr ⟨by simp, by simpa [upd_apply] using hl2, by simp [upd_apply, w2, hl2]⟩)⟩, fun hq => by simpa [upd_apply] using f (by simp [wReadE0, hp])⟩

theorem wh_177 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 177) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
  · wd_out d
  · obtain ⟨w1, w2, w3, w4⟩ := w
    have hx : (s.cpu k).l "l2" = s.g "on" (j.val + 1) ∧ (s.cpu k).l "ml" = (s.cpu k).l "l2" := by
      rcases w4 with a | a | a <;> omega
    exact Or.inl ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
      by simpa [upd_apply] using w3,
      Or.inr (Or.inr ⟨by simp, by simpa [upd_apply] using hx.1, by simpa [upd_apply] using hx.2⟩)⟩, fun hq => by simpa [upd_apply] using f (by simp [wReadE0, hp])⟩

/-- The comparison: a witness whose reading is the count passes. -/
theorem wh_178 (hE : EpInv s) (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 178) :
    WHop (step prog s k v) := by
  have h1 := (hE k).e1rd hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
    · wd_out d
    · exfalso
      obtain ⟨w1, w2, w3, w4⟩ := w
      have hx : (s.cpu k).l "l2" = s.g "on" (j.val + 1) ∧ (s.cpu k).l "ml" = (s.cpu k).l "l2" := by
        rcases w4 with a | a | a <;> omega
      have e1 := h1 hx.2
      have e0 := f (by simp [wReadE0, hp])
      rw [w2] at e1
      have hno : ¬ ((s.cpu k).l "e1" ≠ (s.cpu k).l "e0" ∨ (s.cpu k).l "ml" ≠ (s.cpu k).l "l2") := by
        omega
      exact hno (by simpa [Bool.or_eq_true, bne_iff_ne] using hc)
  · refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
    · wd_out d
    · obtain ⟨w1, w2, w3, w4⟩ := w
      have hx : (s.cpu k).l "l2" = s.g "on" (j.val + 1) ∧ (s.cpu k).l "ml" = (s.cpu k).l "l2" := by
        rcases w4 with a | a | a <;> omega
      exact Or.inl ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
      by simpa [upd_apply] using w3,
        Or.inr (Or.inl ⟨by simp [wLate], by simpa [upd_apply] using hx.1⟩)⟩, fun hq => by simpa [upd_apply] using f (by simp [wReadE0, hp])⟩

/-- The walk's test: a thread queued well enough already. -/
theorem wh_184 (hI : Inv s) (hA : AsleepAbove s) (hO : OInv s) (hM : WMoveUp s) (h : WHop s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 184) : WHop (step prog s k v) := by
  have hq := (hM k).qRead hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
    · wd_out d
    · wws_l
  · have hqp : ¬ (s.cpu k).l "p" < (s.cpu k).l "q" := fun hlt => hc (decide_eq_true hlt)
    refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ hon w f => Or.inr ?_)
    · wd_out d
    · obtain ⟨w1, w2, w3, w4⟩ := w
      have hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by rcases w4 with a | a | a <;> omega
      have hjk := wwit_ne hA hO (k := k) (j := j) (by omega) hl2 hon
      rw [upd_ne _ _ _ _ hjk]
      have hpast := w_asleep_past hI hA hjk hon
        (by rw [← hl2]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩))
      refine WDir.of_out (by omega) (fun _ => ?_)
      show s.g "tpri" (j.val + 1) ≤ s.g "tepri" b
      rw [← w2, ← hq]; omega

/-- The move's own test: the walk's has excluded it. -/
theorem wh_191 (hM : WMoveUp s) (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 191) :
    WHop (step prog s k v) := by
  have hu := (hM k).upq (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · exfalso
    have : (s.cpu k).l "q" = (s.cpu k).l "p" := by simpa using hc
    omega
  · refine h.keep k (by wsw) (by wsw) (by wsw) (by wsw) (by wsw) (by wlent) (fun b _ d => ?_) (fun b j _ _ w f => ?_)
    · wd_out d
    · wws_l

/-- The raise: the thread is queued at the walker's level. -/
theorem wh_212 (hI : Inv s) (hA : AsleepAbove s) (hO : OInv s) (hM : WMoveUp s) (h : WHop s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 212) : WHop (step prog s k v) := by
  have hpq := (hM k).up (Or.inr (by omega))
  step_simp hp prog_eq
  refine h.wr k (fun b j hi hon => ?_)
  rw [wset_other _ _ _ _ "lent" (by decide), wset_other _ _ _ _ "tepri" (by decide), wset_other _ _ _ _ "ep" (by decide), wset_other _ _ _ _ "on" (by decide)]
  have hon' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def] using hon
  refine Or.inr ⟨by simpa [Store.set_def] using hi, hon', fun d => ?_, fun c _ w f => ⟨w, f⟩,
    fun w _ => Or.inr ?_⟩
  · have hlow : (s.g.set "tpri" ((s.cpu k).l "o") ((s.cpu k).l "p")) "tpri" (j.val + 1) ≤
        s.g "tpri" (j.val + 1) := by
      by_cases e : j.val + 1 = (s.cpu k).l "o"
      · rw [e]; simp [Store.set_def]; omega
      · simp [Store.set_def, e]
    by_cases e : j = k
    · rw [e, upd_same]; rw [e] at d hlow
      exact WDir.of_out (by simp) (fun _ => Nat.le_trans hlow (d.queued (by omega)))
    · rw [upd_ne _ _ _ _ e]; exact d.lower hlow
  · obtain ⟨w1, w2, w3, w4⟩ := w
    have hl2 : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by rcases w4 with a | a | a <;> omega
    have hjk := wwit_ne hA hO (k := k) (j := j) (by omega) hl2 hon'
    rw [upd_ne _ _ _ _ hjk]
    have hpast := w_asleep_past hI hA hjk hon'
      (by rw [← hl2]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩))
    refine WDir.of_out (by omega) (fun _ => ?_)
    simpa [Store.set_def, w2] using w3

/-- The pop's clear of the thread's `on` word. -/
theorem wh_279 (h : WHop s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 279) :
    WHop (step prog s k v) := by
  step_simp hp prog_eq
  refine h.wr k (fun b j hi hon => ?_)
  have hne : j.val + 1 ≠ (s.cpu k).l "t" := fun e => hon (by simp [Store.set_def, e])
  have hon' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def, hne] using hon
  rw [wset_other _ _ _ _ "tpri" (by decide), wset_other _ _ _ _ "lent" (by decide), wset_other _ _ _ _ "tepri" (by decide), wset_other _ _ _ _ "ep" (by decide)]
  refine Or.inr ⟨by simpa [Store.set_def] using hi, hon', fun d => ?_, fun c _ w f =>
    ⟨w.congr (by simp [Store.set_def, hne]) rfl, f⟩, fun w _ => ?_⟩
  · by_cases e : j = k
    · rw [e, upd_same]; rw [e] at d
      exact WDir.of_out (by simp) (by simp)
    · rw [upd_ne _ _ _ _ e]; exact d
  · wnw

/-! ## Every step, every reachable state -/

/-- The layers a step of the hop's invariant reads of the state
before. -/
structure HPre (s : Sys n) : Prop where
  inv : Inv s
  fin : FInv s
  cand : CInv s
  cov : Cov s
  cnt : Cnt s
  ord : OInv s
  pop : Popped s
  asl : AsleepAbove s
  mv : WMoveUp s
  won : WalkerOn s
  ep : EpInv s

theorem hpre (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) : HPre s :=
  ⟨(vinv_reach hn h).inv, finv_reach hn h, cinv_reach hn h, cov_reach hn h, cnt_reach hn h,
    ord_reach hn h, popped hn h, asleep_above hn h, wmoveup_reach hn h, walker_on hn h,
    ep_reach hn h⟩

theorem whop_step (P : HPre s) (h : WHop s) (k : Fin n) (v : Nat) : WHop (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h
  have hN : (s.cpu k).pc < 351 := by omega
  cases hx : hpPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblH hN hx
    rw [← progL.2] at hi
    exact neutral_wh h hi ho
  | true =>
    simp only [hpPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have hnv := (P.cov.cpu k).never
    have hdd := (P.inv.cpu k).dead
    have a1 := wh_clr P.fin h k v
    have a2 := wh_tep0 P.fin P.cov h k v
    have a3 := wh_inh P.fin P.cand P.cov h k v
    have a4 := wh_rel P.pop P.cov h k v
    have a5 := wh_lent h k v
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    all_goals first
      | exact wh_38 P.inv h k v hp | exact wh_39 P.inv h k v hp
      | exact wh_51 h k v hp | exact wh_52 h k v hp | exact wh_53 P.inv P.cnt P.ep h k v hp
      | exact wh_54 P.inv P.ep h k v hp | exact wh_55 h k v hp | exact wh_56 h k v hp
      | exact wh_59 h k v hp | exact wh_61 h k v hp | exact wh_62 h k v hp
      | exact wh_77 P.inv h k v hp | exact wh_low P.fin P.cand P.cov h k v hp
      | exact wh_158 h k v hp | exact wh_159 h k v hp | exact wh_165 h k v hp
      | exact wh_176 h k v hp | exact wh_177 h k v hp | exact wh_178 P.ep h k v hp
      | exact wh_184 P.inv P.asl P.ord P.mv h k v hp | exact wh_191 P.mv h k v hp
      | exact wh_212 P.inv P.asl P.ord P.mv h k v hp | exact wh_279 h k v hp
      | exact a1 (by omega) | exact a2 (by omega) | exact a3 (by omega) | exact a4 (by omega)
      | exact a5 (by omega) | exact absurd (by omega) hnv | exact absurd (Or.inr hp) hdd

theorem whop_init : WHop (init n) := fun _ _ hi _ => by simp [init] at hi

/-- **The hop's invariant, of every reachable state.** -/
theorem whop_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    WHop s := by
  induction h with
  | refl => exact whop_init
  | next i v hr ih => exact whop_step (hpre hn hr) ih i v

/-- info: 'Concurrency.LendLock.whop_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whop_reach

end Concurrency.LendLock
