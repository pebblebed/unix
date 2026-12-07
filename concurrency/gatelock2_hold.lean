-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_sleep

/-!
# concurrency/gatelock2_hold.lean

Whom a gate word can name, of concurrency/gatelock2.lean's listing,
on every state reached on at most `MAX_CPUS = 8` CPUs under SC
(Linear PEB-1144). The converse of concurrency/gatelock2_gate.lean:
there, a CPU that holds a gate finds the word its thread's; here,
a gate word that names a thread finds that thread's CPU where a
holder stands.

* `gate_back`: if `gate[y]` names CPU `c`'s thread, then `owner[y]`
  names it too, or `y` is the lock `l` of `c` and `c` stands in
  `holdP`: at the end of an acquire, the gate won or about to be
  found handed (21 to 25, 49 to 53); asleep or just woken, where a
  release hands the gate (246 to 254); or in a release before the
  gate is let go (272 to 275, and the slow path to 543 or 545).
* `gate_alive`: a lock whose gate names a thread is alive.
* `handed_asleep`: the hand-off writes the thread the release has
  just popped, which is another thread, in its sleep loop on this
  lock, off `on`, `BLOCKED`. (That the thread has LOST is not said here.)

The method is concurrency/gatelock2_gate.lean's. It stands on the
sleeper's layer for one fact: where the popped thread is.

This is concurrency/gatelock_hold.lean at this listing's pcs, with
the release's retake of the gate (307 to 312), which that listing
has not. There a release on the slow path with `hg = 0` never has
the gate. Here one that freed the gate on the fast path and found
the flag set on its second look takes the gate again by a
compare-and-swap, and for two lines (308, 309) HAS THE GATE WITH
`hg` STILL 0: that clause mapped by pc is false (gatelock2_sim.py,
`holdlit`). `slow0` says it with the retake's answer `gt`; `slowP`
is the old clause on the pop's side. A release that loses the
retake goes to its walk (313 to 460) with the gate not its
thread's, so `holdP` leaves the walk out: a gate never names a
thread in the losing release's walk.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
-- `hput_k` is one macro for a gate freed and a gate handed on: where the
-- word written is the literal none, `simp` needs no hypothesis.
set_option linter.unnecessarySimpa false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)

variable {n : Nat} {s : Sys n}

/-- Where a CPU can stand with the gate of its lock `l` in its
thread's name and the owner word not. -/
abbrev holdP (p : Nat) : Prop :=
  (21 ≤ p ∧ p ≤ 25) ∨ (49 ≤ p ∧ p ≤ 53) ∨ (246 ≤ p ∧ p ≤ 254) ∨ (272 ≤ p ∧ p ≤ 275) ∨
  (282 ≤ p ∧ p ≤ 312) ∨ (461 ≤ p ∧ p ≤ 465) ∨ (468 ≤ p ∧ p ≤ 543) ∨ p = 545

def holdB (p : Nat) : Bool :=
  rg 21 25 p || rg 49 53 p || rg 246 254 p || rg 272 275 p || rg 282 312 p ||
  rg 461 465 p || rg 468 543 p || p == 545

theorem holdB_iff {p : Nat} : holdB p = true ↔ holdP p := by
  simp only [holdB, holdP, rg, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

/-- The pop's side of the wake, to the gate freed or handed on. -/
def slowB (p : Nat) : Bool := rg 461 465 p || rg 468 543 p || p == 545

/-- An instruction that stays in the slow path before the split
(282 to 312) is not one of the retake's two tests. -/
def retStay (p q : Nat) : Bool := !rg 282 312 q || (p != 308 && p != 309)

/-- The per-CPU clauses: where a CPU stands and its gate is NOT its
thread's. -/
structure HoldCpu (g : Store) (c : Cpu) : Prop where
  /-- At the tests of the gate's compare-and-swap, a gate that is
  the thread's was won or found handed. -/
  mineW : (c.pc = 23 ∨ c.pc = 49) → g "gate" (c.l "l") = c.id + 1 →
    (c.l "gt" = 0 ∨ c.l "gt" = c.id + 1)
  hg1 : (273 ≤ c.pc ∧ c.pc ≤ 275) → c.l "hg" ≠ 0
  /-- The fast path past its free of the gate. -/
  freed : (276 ≤ c.pc ∧ c.pc ≤ 281) → g "gate" (c.l "l") ≠ c.id + 1
  /-- The slow path entered by the second look, to the split. The
  gate is not the thread's, unless its retake has just won it: at
  the retake's test (308) and the line after (309) `gt` is then
  none. -/
  slow0 : (282 ≤ c.pc ∧ c.pc ≤ 312) → c.l "hg" = 0 →
    ((c.pc = 308 ∨ c.pc = 309) → c.l "gt" ≠ 0) → g "gate" (c.l "l") ≠ c.id + 1
  /-- The pop's side: `hg` is never 0 there
  (gatelock2_gate.lean, `hg_tests_dead`); kept in the shape of
  gatelock_hold.lean's clause. -/
  slowP : ((461 ≤ c.pc ∧ c.pc ≤ 465) ∨ (468 ≤ c.pc ∧ c.pc ≤ 543) ∨ c.pc = 545) →
    c.l "hg" = 0 → g "gate" (c.l "l") ≠ c.id + 1
  /-- A thread handed the gate in its sleep loop is off `on`: it was
  popped first. -/
  handOn : (246 ≤ c.pc ∧ c.pc ≤ 250) → g "gate" (c.l "l") = c.id + 1 → g "on" (c.id + 1) = 0

/-- **Whom a gate names.** -/
structure HInv (s : Sys n) : Prop where
  cpu : ∀ c, HoldCpu s.g (s.cpu c)
  back : ∀ (c : Fin n) (y : Nat), s.g "gate" y = c.val + 1 →
    s.g "owner" y = c.val + 1 ∨ ((s.cpu c).l "l" = y ∧ holdP (s.cpu c).pc)

/-! ## The statements -/

def GateBack (s : Sys n) : Prop :=
  ∀ (c : Fin n) (y : Nat), s.g "gate" y = c.val + 1 →
    s.g "owner" y = c.val + 1 ∨ ((s.cpu c).l "l" = y ∧ holdP (s.cpu c).pc)

/-- A lock whose gate names a thread is alive. -/
def GateAlive (s : Sys n) : Prop :=
  ∀ y, s.g "gate" y ≠ 0 → s.g "gets" y % 2 = 0

/-- At the hand-off the thread written is another thread, in its
sleep loop on this lock, off `on`, `BLOCKED`. -/
def HandedAsleep (s : Sys n) : Prop :=
  ∀ k : Fin n, (s.cpu k).pc = 543 → ∃ j : Fin n, j ≠ k ∧ j.val + 1 = (s.cpu k).l "t" ∧
    (246 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 250) ∧ (s.cpu j).l "l" = (s.cpu k).l "l" ∧
    s.g "on" ((s.cpu k).l "t") = 0 ∧ s.g "state" ((s.cpu k).l "t") = BLOCKED

/-! ## The table -/

def holdStay (p q : Nat) (d : Option String) : Bool :=
  !holdB p || (holdB q && d != some "l")

/-- An instruction that writes neither word, brings its CPU into no
clause's range and takes it out of no holder's place. -/
def holdOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "gate" && ins.keepsW "owner" && ins.keepsW "on" &&
  (ins.nextPcs p).all fun q =>
    stayOK (fun p => p == 23 || p == 49) ["gt", "l"] p q ins.def? &&
    stayOK (rg 273 275) ["hg"] p q ins.def? &&
    stayOK (rg 276 281) ["l"] p q ins.def? &&
    stayOK slowB ["hg", "l"] p q ins.def? &&
    stayOK (rg 246 250) ["l"] p q ins.def? &&
    stayOK (rg 282 312) ["hg", "l", "gt"] p q ins.def? && retStay p q &&
    holdStay p q ins.def?

def holdPcs : List Nat :=
  [22, 23, 48, 49, 56, 245, 254, 271, 272, 274, 275, 281, 307, 308, 309, 312, 464, 465, 484,
   540, 543, 545]

set_option maxRecDepth 100000 in
theorem tblHold : allPcs progL.1 598 (fun p => holdPcs.contains p) holdOK = true := by
  decide +kernel

theorem HoldCpu.keep {g : Store} {c c' : Cpu} {d : Option String} (h : HoldCpu g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (k1 : stayOK (fun p => p == 23 || p == 49) ["gt", "l"] c.pc c'.pc d = true)
    (k2 : stayOK (rg 273 275) ["hg"] c.pc c'.pc d = true)
    (k3 : stayOK (rg 276 281) ["l"] c.pc c'.pc d = true)
    (k4 : stayOK slowB ["hg", "l"] c.pc c'.pc d = true)
    (k5 : stayOK (rg 246 250) ["l"] c.pc c'.pc d = true)
    (k6 : stayOK (rg 282 312) ["hg", "l", "gt"] c.pc c'.pc d = true)
    (k7 : retStay c.pc c'.pc = true) : HoldCpu g c' := by
  refine ⟨fun hq hm => ?_, fun hq => ?_, fun hq => ?_, fun hq h0 _ => ?_, fun hq h0 => ?_,
    fun hq hm => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 23 || p == 49) k1 (by simpa using hq)
    rw [hl _ (a2 "l" (by simp)), hid] at hm
    rw [hl _ (a2 "gt" (by simp)), hid]; exact h.mineW (by simpa using a1) hm
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 273 275) k2 (by simpa [rg] using hq)
    rw [hl _ (a2 "hg" (by simp))]; exact h.hg1 (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 276 281) k3 (by simpa [rg] using hq)
    rw [hl _ (a2 "l" (by simp)), hid]; exact h.freed (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 282 312) k6 (by simpa [rg] using hq)
    rw [hl _ (a2 "hg" (by simp))] at h0
    rw [hl _ (a2 "l" (by simp)), hid]
    have hne : c.pc ≠ 308 ∧ c.pc ≠ 309 := by
      have hq' : rg 282 312 c'.pc = true := by simpa [rg] using hq
      simpa [retStay, hq'] using k7
    exact h.slow0 (by simpa [rg] using a1) h0 (fun hh => by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := slowB) k4 (by simpa [slowB, rg, or_assoc] using hq)
    rw [hl _ (a2 "hg" (by simp))] at h0
    rw [hl _ (a2 "l" (by simp)), hid]
    exact h.slowP (by simpa [slowB, rg, or_assoc] using a1) h0
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 246 250) k5 (by simpa [rg] using hq)
    rw [hl _ (a2 "l" (by simp)), hid] at hm
    rw [hid]; exact h.handOn (by simpa [rg] using a1) hm

/-- A CPU's clauses across another's write: its gate does not become
its thread's, unless it is asleep where a release hands a gate. -/
theorem HoldCpu.frame {g g' : Store} {c : Cpu} (h : HoldCpu g c)
    (hG : g' "gate" (c.l "l") = c.id + 1 →
      g "gate" (c.l "l") = c.id + 1 ∨ ((246 ≤ c.pc ∧ c.pc ≤ 250) ∧ g' "on" (c.id + 1) = 0))
    (hO : g "on" (c.id + 1) = 0 → g' "on" (c.id + 1) = 0) : HoldCpu g' c where
  mineW := fun hp hm => by
    rcases hG hm with a | a
    · exact h.mineW hp a
    · omega
  hg1 := h.hg1
  freed := fun hp hm => by
    rcases hG hm with a | a
    · exact h.freed hp a
    · omega
  slow0 := fun hp h0 hgt hm => by
    rcases hG hm with a | a
    · exact h.slow0 hp h0 hgt a
    · omega
  slowP := fun hp h0 hm => by
    rcases hG hm with a | a
    · exact h.slowP hp h0 a
    · omega
  handOn := fun hp hm => by
    rcases hG hm with a | a
    · exact hO (h.handOn hp a)
    · exact a.2

theorem HInv.mk' (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hk : HoldCpu g' c') (ho : ∀ c, c ≠ k → HoldCpu g' (s.cpu c))
    (hbk : ∀ y, g' "gate" y = k.val + 1 →
      g' "owner" y = k.val + 1 ∨ (c'.l "l" = y ∧ holdP c'.pc))
    (hbo : ∀ c : Fin n, c ≠ k → ∀ y, g' "gate" y = c.val + 1 →
      g' "owner" y = c.val + 1 ∨ ((s.cpu c).l "l" = y ∧ holdP (s.cpu c).pc)) :
    HInv { g := g', cpu := upd s.cpu k c', ctx := ctx } where
  cpu c := by
    show HoldCpu g' (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ e]; exact ho c e
  back c y hy := by
    show g' "owner" y = c.val + 1 ∨ ((upd s.cpu k c' c).l "l" = y ∧ holdP (upd s.cpu k c' c).pc)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hbk y hy
    · rw [upd_ne _ _ _ _ e]; exact hbo c e y hy

/-- A step that writes neither word. What is asked of the stepping
CPU: its clauses, and that it does not leave a holder's place with
the gate still its thread's and the lock not owned. -/
theorem HInv.loc (hH : HInv s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (h1 : g' "gate" = s.g "gate") (h2 : g' "owner" = s.g "owner") (hk : HoldCpu g' c')
    (hb : s.g "gate" ((s.cpu k).l "l") = k.val + 1 → holdP (s.cpu k).pc →
      c'.l "l" = (s.cpu k).l "l" ∧ holdP c'.pc)
    (hO : ∀ c : Fin n, c ≠ k → s.g "on" ((s.cpu c).id + 1) = 0 →
      g' "on" ((s.cpu c).id + 1) = 0 := by intro _ _ a; exact a) :
    HInv { g := g', cpu := upd s.cpu k c', ctx := ctx } :=
  HInv.mk' k hk (fun c hck => (hH.cpu c).frame (fun a => Or.inl (by rw [h1] at a; exact a))
      (hO c hck))
    (fun y hy => by
      rw [h1] at hy; rw [h2]
      rcases hH.back k y hy with a | ⟨a1, a2⟩
      · exact Or.inl a
      · subst a1; obtain ⟨b1, b2⟩ := hb hy a2; exact Or.inr ⟨b1, b2⟩)
    (fun c _ y hy => by rw [h1] at hy; rw [h2]; exact hH.back c y hy)

theorem neutral_h {k : Fin n} {v : Nat} {ins : Instr} (hH : HInv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : holdOK (s.cpu k).pc ins = true) :
    HInv (step prog s k v) := by
  simp only [holdOK, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  obtain ⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q6⟩, q7⟩, q8⟩, q5⟩ :=
    hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  have e1 := exec_keepsW k1 s.g (s.cpu k) v
  have e2 := exec_keepsW k2 s.g (s.cpu k) v
  have e3 := exec_keepsW k3 s.g (s.cpu k) v
  refine hH.loc k e1 e2 (((hH.cpu k).frame (fun a => Or.inl (by rw [e1] at a; exact a))
    (fun a => by rw [e3]; exact a)).keep hl hid q1 q2 q3 q4 q6 q7 q8) (fun _ hp => ?_)
    (fun _ _ a => by rw [e3]; exact a)
  simp only [holdStay, holdB_iff.2 hp, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    bne_iff_ne, ne_eq] at q5
  exact ⟨hl _ q5.2, holdB_iff.1 q5.1⟩

/-! ## The cases by name -/

theorem ids_ne (hI : Inv s) {c k : Fin n} (hck : c ≠ k) : c.val + 1 ≠ k.val + 1 :=
  fun e => hck (Fin.ext (by omega))

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The clauses of CPU `k` after a step that writes no gate: out of
range gone, in range carried. -/
macro "hk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first
    | (intro hq; simp at hq; done)
    | (intro hq; dsimp only at hq; omega)
    | (intro hq hm
       have hf := (hH.cpu k).mineW (by dsimp only at hq; omega)
         (by simpa [upd_apply] using hm)
       first | (simp [upd_apply]; done) | simpa [upd_apply] using hf)
    | (intro hq
       have hf := (hH.cpu k).hg1 (by dsimp only at hq; omega)
       first | (simp [upd_apply]; done) | simpa [upd_apply] using hf)
    | (intro hq hm
       exact (hH.cpu k).freed (by dsimp only at hq; omega) (by simpa [upd_apply] using hm))
    | (intro hq h0 _ hm
       exact (hH.cpu k).slow0 (by dsimp only at hq; omega) (by simpa [upd_apply] using h0)
         (fun hh => by omega) (by simpa [upd_apply] using hm))
    | (intro hq h0 hm
       exact (hH.cpu k).slowP (by dsimp only at hq; omega) (by simpa [upd_apply] using h0)
         (by simpa [upd_apply] using hm))
    | (intro hq hm
       exact (hH.cpu k).handOn (by dsimp only at hq; omega) (by simpa [upd_apply] using hm)))))

set_option hygiene false in
/-- The gate's compare-and-swap, at 22 and at 48. -/
macro "hcas_k " hp:ident : tactic => `(tactic| (
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine HInv.mk' k ?_ (fun c hck => (hH.cpu c).frame (fun a => ?_)
      (fun a => by simpa [Store.set_def] using a)) (fun y hy => ?_) (fun c hck y hy => ?_)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _; exact Or.inl (by simp [upd_apply])
      all_goals (intro hq; dsimp only at hq; omega)
    · by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
      · rw [e] at a
        have a' : (s.cpu k).id + 1 = (s.cpu c).id + 1 := by simpa [Store.set_def, hself] using a
        rw [hI.ids c, hidk] at a'
        exact absurd a'.symm (ids_ne hI hck)
      · exact Or.inl (by simpa [Store.set_def, e] using a)
    · by_cases e : y = (s.cpu k).l "l"
      · exact Or.inr ⟨by simp [upd_apply, e], by dsimp only [holdP]; omega⟩
      · have hy' : s.g "gate" y = k.val + 1 := by simpa [Store.set_def, e] using hy
        rcases hH.back k y hy' with a | ⟨a, -⟩
        · exact Or.inl (by simpa [Store.set_def] using a)
        · exact absurd a.symm e
    · by_cases e : y = (s.cpu k).l "l"
      · have a' : (s.cpu k).id + 1 = c.val + 1 := by simpa [Store.set_def, e, hself] using hy
        rw [hidk] at a'
        exact absurd a'.symm (ids_ne hI hck)
      · have hy' : s.g "gate" y = c.val + 1 := by simpa [Store.set_def, e] using hy
        simpa [Store.set_def] using hH.back c y hy'
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hH.loc k rfl rfl ?_ (fun _ hh => ⟨by simp [upd_apply], by
      dsimp only [holdP] at hh ⊢; omega⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ hm
      exact Or.inr (by simpa [upd_apply] using hm)
    all_goals (intro hq; dsimp only at hq; omega)))

theorem h_22 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 22) :
    HInv (step prog s k v) := by
  hcas_k hp

theorem h_48 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 48) :
    HInv (step prog s k v) := by
  hcas_k hp

set_option hygiene false in
/-- The test of the gate's compare-and-swap. Lost: the gate is not
the thread's. -/
macro "hwon_k " hp:ident : tactic => `(tactic| (
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  have hm := (hH.cpu k).mineW (by omega)
  step_simp $hp prog_eq
  split <;> rename_i hc
  · refine hH.loc k rfl rfl ?_ (fun _ hh => ⟨rfl, by dsimp only [holdP] at hh ⊢; omega⟩)
    hk $hp
  · refine hH.loc k rfl rfl ?_ (fun hg _ => ?_)
    · hk $hp
    · rw [← hidk] at hg
      exact absurd (by simpa [hself] using hm hg) hc))

theorem h_23 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 23) :
    HInv (step prog s k v) := by
  hwon_k hp

theorem h_49 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49) :
    HInv (step prog s k v) := by
  hwon_k hp

/-- The owner word won: the gate's holder is the lock's owner. -/
theorem h_254 (hI : Inv s) (hG : GInv s) (hH : HInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 254) : HInv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (hI.cpu k).selfId (by omega)
  have hidk := hI.ids k
  obtain ⟨hg, h0⟩ := (hG.cpu k).gateH (by omega)
  step_simp hp prog_eq
  simp only [h0, ↓reduceIte]
  refine HInv.mk' k ?_ (fun c _ => (hH.cpu c).frame (fun a =>
      Or.inl (by simpa [Store.set_def] using a)) (fun a => by simpa [Store.set_def] using a))
    (fun y hy => Or.inl ?_) (fun c hck y hy => ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro hq; dsimp only at hq; omega)
  · have hy' : s.g "gate" y = k.val + 1 := by simpa [Store.set_def] using hy
    by_cases e : y = (s.cpu k).l "l"
    · simp [Store.set_def, e, hself, hidk]
    · rcases hH.back k y hy' with a | ⟨a, -⟩
      · simpa [Store.set_def, e] using a
      · exact absurd a.symm e
  · have hy' : s.g "gate" y = c.val + 1 := by simpa [Store.set_def] using hy
    have e : y ≠ (s.cpu k).l "l" := fun e => by
      rw [e, hg, hidk] at hy'; exact ids_ne hI hck hy'.symm
    simpa [Store.set_def, e] using hH.back c y hy'

/-- The owner word cleared: the release holds the gate. -/
theorem h_271 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 271) :
    HInv (step prog s k v) := by
  have hidk := hI.ids k
  have hr := (hI.cpu k).relL (by omega)
  have hto : s.g "owner" ((s.cpu k).l "l") = k.val + 1 := by
    rw [← hidk, hr.1]; exact (hI.cpu k).topOwned (Or.inl (by omega)) (hr.1 ▸ hr.2)
  step_simp hp prog_eq
  refine HInv.mk' k ?_ (fun c _ => (hH.cpu c).frame (fun a =>
      Or.inl (by simpa [Store.set_def] using a)) (fun a => by simpa [Store.set_def] using a))
    (fun y hy => ?_) (fun c hck y hy => ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro hq; dsimp only at hq; omega)
  · have hy' : s.g "gate" y = k.val + 1 := by simpa [Store.set_def] using hy
    by_cases e : y = (s.cpu k).l "l"
    · exact Or.inr ⟨by simp [upd_apply, e], by dsimp only [holdP]; omega⟩
    · rcases hH.back k y hy' with a | ⟨a, -⟩
      · exact Or.inl (by simpa [Store.set_def, e] using a)
      · exact absurd a.symm e
  · have hy' : s.g "gate" y = c.val + 1 := by simpa [Store.set_def] using hy
    rcases hH.back c y hy' with a | a
    · have e : y ≠ (s.cpu k).l "l" := fun e => by
        rw [e, hto] at a; exact ids_ne hI hck a.symm
      exact Or.inl (by simpa [Store.set_def, e] using a)
    · exact Or.inr a

theorem h_272 (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 272) :
    HInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hH.loc k rfl rfl ?_ (fun _ _ => ⟨by simp [upd_apply], by dsimp only [holdP]; omega⟩)
  hk hp
  intro _; simp [upd_apply]

theorem h_274 (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 274) :
    HInv (step prog s k v) := by
  have h1 := (hH.cpu k).hg1 (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hH.loc k rfl rfl ?_ (fun _ _ => ⟨rfl, by dsimp only [holdP]; omega⟩)
    hk hp
  · refine hH.loc k rfl rfl ?_ (fun _ _ => ⟨rfl, by dsimp only [holdP]; omega⟩)
    hk hp
    intro _ h0; exact absurd (by simpa using h0) h1

set_option hygiene false in
/-- A write of the gate of its lock by the CPU that holds it, the
word written not another CPU's thread unless `hto` says where that
CPU stands. -/
macro "hput_k " hp:ident : tactic => `(tactic| (
  have hidk := hI.ids k
  step_simp $hp prog_eq
  refine HInv.mk' k ?_ (fun c hck => (hH.cpu c).frame (fun a => ?_)
    (fun a => by simpa [Store.set_def] using a)) (fun y hy => ?_) (fun c hck y hy => ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro hq; dsimp only at hq; omega)
      | (intro _; simpa [upd_apply, Store.set_def] using hnk)
  · by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · rw [e] at a
      have a' : wv = (s.cpu c).id + 1 := by simpa [Store.set_def] using a
      rw [hI.ids c] at a'
      obtain ⟨-, b2, b3⟩ := hto c hck a'
      exact Or.inr ⟨b2, by rw [hI.ids c]; simpa [Store.set_def] using b3⟩
    · exact Or.inl (by simpa [Store.set_def, e] using a)
  · have e : y ≠ (s.cpu k).l "l" := fun e => by
      rw [e] at hy
      exact hnk (by rw [hidk]; simpa [Store.set_def] using hy)
    have hy' : s.g "gate" y = k.val + 1 := by simpa [Store.set_def, e] using hy
    rcases hH.back k y hy' with a | ⟨a, -⟩
    · exact Or.inl (by simpa [Store.set_def] using a)
    · exact absurd a.symm e
  · by_cases e : y = (s.cpu k).l "l"
    · have a' : wv = c.val + 1 := by simpa [Store.set_def, e] using hy
      obtain ⟨b1, b2, -⟩ := hto c hck a'
      exact Or.inr ⟨by rw [b1, e], by dsimp only [holdP]; omega⟩
    · have hy' : s.g "gate" y = c.val + 1 := by simpa [Store.set_def, e] using hy
      simpa [Store.set_def] using hH.back c y hy'))

/-- Where the gate is freed: the word written is no thread. -/
theorem free_to {c : Fin n} {k : Fin n} (hck : c ≠ k) (a : (0 : Nat) = c.val + 1) :
    (s.cpu c).l "l" = (s.cpu k).l "l" ∧ (246 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 250) ∧
      s.g "on" (c.val + 1) = 0 :=
  absurd a (by omega)

theorem h_275 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 275) :
    HInv (step prog s k v) := by
  have hnk : (0 : Nat) ≠ (s.cpu k).id + 1 := by omega
  have hto : ∀ c : Fin n, c ≠ k → (0 : Nat) = c.val + 1 →
      (s.cpu c).l "l" = (s.cpu k).l "l" ∧ (246 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 250) ∧
        s.g "on" (c.val + 1) = 0 :=
    fun c hck a => free_to hck a
  let wv : Nat := 0
  hput_k hp

theorem h_465 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 465) :
    HInv (step prog s k v) := by
  have hnk : (0 : Nat) ≠ (s.cpu k).id + 1 := by omega
  have hto : ∀ c : Fin n, c ≠ k → (0 : Nat) = c.val + 1 →
      (s.cpu c).l "l" = (s.cpu k).l "l" ∧ (246 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 250) ∧
        s.g "on" (c.val + 1) = 0 :=
    fun c hck a => free_to hck a
  let wv : Nat := 0
  hput_k hp

theorem h_545 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 545) :
    HInv (step prog s k v) := by
  have hnk : (0 : Nat) ≠ (s.cpu k).id + 1 := by omega
  have hto : ∀ c : Fin n, c ≠ k → (0 : Nat) = c.val + 1 →
      (s.cpu c).l "l" = (s.cpu k).l "l" ∧ (246 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 250) ∧
        s.g "on" (c.val + 1) = 0 :=
    fun c hck a => free_to hck a
  let wv : Nat := 0
  hput_k hp

/-- The thread a release at the hand-off has popped. -/
theorem handed_of (hI : Inv s) (hPop : Popped s) {k : Fin n} (hp : (s.cpu k).pc = 543) :
    ∃ j : Fin n, j ≠ k ∧ j.val + 1 = (s.cpu k).l "t" ∧
      (246 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 250) ∧ (s.cpu j).l "l" = (s.cpu k).l "l" ∧
      s.g "on" ((s.cpu k).l "t") = 0 ∧ s.g "state" ((s.cpu k).l "t") = BLOCKED := by
  obtain ⟨j, ej, hjp, hjl, hon, hst⟩ := hPop k (by unfold popP; omega)
  have ht : pT (s.cpu k) = (s.cpu k).l "t" := by simp [pT, hp]
  rw [ht] at ej hst hon
  exact ⟨j, fun e => by rw [e] at hjp; omega, ej, hjp, hjl, hon (by omega), hst⟩

/-- The hand-off: the gate names the thread popped, asleep on this
lock. -/
theorem h_543 (hI : Inv s) (hPop : Popped s) (hH : HInv s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 543) : HInv (step prog s k v) := by
  obtain ⟨j, hjk, ej, hjp, hjl, hon, -⟩ := handed_of hI hPop hp
  have hnk : (s.cpu k).l "t" ≠ (s.cpu k).id + 1 := by
    rw [← ej, hI.ids k]; exact ids_ne hI hjk
  have hto : ∀ c : Fin n, c ≠ k → (s.cpu k).l "t" = c.val + 1 →
      (s.cpu c).l "l" = (s.cpu k).l "l" ∧ (246 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 250) ∧
        s.g "on" (c.val + 1) = 0 :=
    fun c _ a => by
      have e : c = j := Fin.ext (by omega)
      subst e; exact ⟨hjl, hjp, by rw [← a]; exact hon⟩
  let wv : Nat := (s.cpu k).l "t"
  hput_k hp

theorem h_281 (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 281) :
    HInv (step prog s k v) := by
  have hf := (hH.cpu k).freed (by omega)
  step_simp hp prog_eq
  refine hH.loc k rfl rfl ?_ (fun _ hh => by dsimp only [holdP] at hh; omega)
  hk hp
  intro _ _ _ hm; exact hf (by simpa [upd_apply] using hm)

set_option hygiene false in
/-- The slow path's two tests of `hg`. Clear: the gate is not the
thread's. -/
macro "hhg_k " hp:ident : tactic => `(tactic| (
  have hidk := hI.ids k
  have hs := (hH.cpu k).slowP (by omega)
  step_simp $hp prog_eq
  split <;> rename_i hc
  · refine hH.loc k rfl rfl ?_ (fun _ _ => ⟨rfl, by dsimp only [holdP]; omega⟩)
    hk $hp
  · refine hH.loc k rfl rfl ?_ (fun hg _ => ?_)
    · hk $hp
    · rw [← hidk] at hg
      exact absurd hg (hs (by simpa using hc))))

theorem h_464 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 464) :
    HInv (step prog s k v) := by
  hhg_k hp

theorem h_540 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 540) :
    HInv (step prog s k v) := by
  hhg_k hp

/-- The retake of the gate by a release that freed it on the fast
path and found the flag set on its second look. Won: the gate is
its thread's again, and `gt` is none. Lost: the word is as it was,
not its thread's. -/
theorem h_307 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 307) :
    HInv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (hI.cpu k).selfOff (by omega)
  have hidk := hI.ids k
  by_cases h0 : s.g "gate" ((s.cpu k).l "l") = 0
  · step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    refine HInv.mk' k ?_ (fun c hck => (hH.cpu c).frame (fun a => ?_)
      (fun a => by simpa [Store.set_def] using a)) (fun y hy => ?_) (fun c hck y hy => ?_)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (intro hq; dsimp only at hq; omega)
        | (intro _ _ hgt _; exact absurd (by simp [upd_apply]) (hgt (Or.inl rfl)))
    · by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
      · rw [e] at a
        have a' : (s.cpu k).id + 1 = (s.cpu c).id + 1 := by simpa [Store.set_def, hself] using a
        rw [hI.ids c, hidk] at a'
        exact absurd a'.symm (ids_ne hI hck)
      · exact Or.inl (by simpa [Store.set_def, e] using a)
    · by_cases e : y = (s.cpu k).l "l"
      · exact Or.inr ⟨by simp [upd_apply, e], by dsimp only [holdP]; omega⟩
      · have hy' : s.g "gate" y = k.val + 1 := by simpa [Store.set_def, e] using hy
        rcases hH.back k y hy' with a | ⟨a, -⟩
        · exact Or.inl (by simpa [Store.set_def] using a)
        · exact absurd a.symm e
    · by_cases e : y = (s.cpu k).l "l"
      · have a' : (s.cpu k).id + 1 = c.val + 1 := by simpa [Store.set_def, e, hself] using hy
        rw [hidk] at a'
        exact absurd a'.symm (ids_ne hI hck)
      · have hy' : s.g "gate" y = c.val + 1 := by simpa [Store.set_def, e] using hy
        simpa [Store.set_def] using hH.back c y hy'
  · step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    refine hH.loc k rfl rfl ?_ (fun _ hh => ⟨by simp [upd_apply], by
      dsimp only [holdP] at hh ⊢; omega⟩)
    hk hp

/-- The retake's test. -/
theorem h_308 (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 308) :
    HInv (step prog s k v) := by
  have hs := (hH.cpu k).slow0 (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hH.loc k rfl rfl ?_ (fun _ _ => ⟨rfl, by dsimp only [holdP]; omega⟩)
    hk hp
    intro _ _ hgt _; exact absurd (by simpa using hc) (hgt (Or.inr rfl))
  · refine hH.loc k rfl rfl ?_ (fun _ _ => ⟨rfl, by dsimp only [holdP]; omega⟩)
    hk hp
    intro _ h0 _ hm
    exact hs (by simpa [upd_apply] using h0) (fun _ => by simpa using hc)
      (by simpa [upd_apply] using hm)

theorem h_309 (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 309) :
    HInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hH.loc k rfl rfl ?_ (fun _ _ => ⟨by simp [upd_apply], by dsimp only [holdP]; omega⟩)
  hk hp
  intro _ h0; simp [upd_apply] at h0

/-- The split. A release without the gate goes to its walk, and
its lock's gate is not its thread's: it is no holder there. -/
theorem h_312 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 312) :
    HInv (step prog s k v) := by
  have hidk := hI.ids k
  have hs := (hH.cpu k).slow0 (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine hH.loc k rfl rfl ?_ (fun hg _ => ?_)
    · hk hp
    · rw [← hidk] at hg
      exact absurd hg (hs (by simpa using hc) (fun hh => by omega))
  · refine hH.loc k rfl rfl ?_ (fun _ _ => ⟨rfl, by dsimp only [holdP]; omega⟩)
    hk hp
    intro _ h0 _; exact absurd (by simpa [upd_apply] using h0) (by simpa using hc)

/-- The enrolment: another thread's `on` word is not written. -/
theorem h_56 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56) :
    HInv (step prog s k v) := by
  have hself : (s.cpu k).l "self" = (s.cpu k).id + 1 := (hI.cpu k).selfId (by omega)
  step_simp hp prog_eq
  refine hH.loc k (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def]) ?_
    (fun _ hh => by dsimp only [holdP] at hh; omega) (fun c hck a => ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro hq; dsimp only at hq; omega)
  · have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
      rw [hself, hI.ids c, hI.ids k]; exact ids_ne hI hck
    simpa [Store.set_def, hne] using a

/-- The pop: the `on` word written is cleared. -/
theorem h_484 (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 484) :
    HInv (step prog s k v) := by
  step_simp hp prog_eq
  refine hH.loc k (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def]) ?_
    (fun _ _ => ⟨by simp [upd_apply], by dsimp only [holdP]; omega⟩) (fun c _ a => ?_)
  · hk hp
  · simp only [Store.set_def]; split
    · rfl
    · exact a

/-- Into the sleep loop: the gate is not the thread's, which does
not own the lock it sleeps on. -/
theorem h_245 (hI : Inv s) (hH : HInv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 245) :
    HInv (step prog s k v) := by
  have hc := hI.cpu k
  have hidk := hI.ids k
  have hnown : s.g "owner" ((s.cpu k).l "l") ≠ (s.cpu k).id + 1 := fun e => by
    obtain ⟨t0, a, _⟩ := hc.ownsA (Or.inl (by omega)) _ e
    have b := (hc.tcK (Or.inl (by omega))).2 t0
    have c1 := hc.ncK (by omega)
    have c2 := hc.lAbove (by omega)
    omega
  have hng : s.g "gate" ((s.cpu k).l "l") ≠ (s.cpu k).id + 1 := fun e => by
    rw [hidk] at e hnown
    rcases hH.back k _ e with a | ⟨-, a⟩
    · exact hnown a
    · dsimp only [holdP] at a; omega
  step_simp hp prog_eq
  refine hH.loc k (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def]) ?_
    (fun _ hh => by dsimp only [holdP] at hh; omega)
    (fun c _ a => by simpa [Store.set_def] using a)
  hk hp
  intro _ hm
  exact absurd (by simpa [upd_apply, Store.set_def] using hm) hng

/-! ## Every step, every reachable state -/

theorem hinv_step (hI : Inv s) (hG : GInv s) (hPop : Popped s) (hH : HInv s)
    (k : Fin n) (v : Nat) : HInv (step prog s k v) := by
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hH
  have hN : (s.cpu k).pc < 598 := by omega
  cases hx : holdPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblHold hN hx
    rw [← progL.2] at hi
    exact neutral_h hH hi ho
  | true =>
    simp only [holdPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp
    · exact h_22 hI hH k v hp
    · exact h_23 hI hH k v hp
    · exact h_48 hI hH k v hp
    · exact h_49 hI hH k v hp
    · exact h_56 hI hH k v hp
    · exact h_245 hI hH k v hp
    · exact h_254 hI hG hH k v hp
    · exact h_271 hI hH k v hp
    · exact h_272 hH k v hp
    · exact h_274 hH k v hp
    · exact h_275 hI hH k v hp
    · exact h_281 hH k v hp
    · exact h_307 hI hH k v hp
    · exact h_308 hH k v hp
    · exact h_309 hH k v hp
    · exact h_312 hI hH k v hp
    · exact h_464 hI hH k v hp
    · exact h_465 hI hH k v hp
    · exact h_484 hH k v hp
    · exact h_540 hI hH k v hp
    · exact h_543 hI hPop hH k v hp
    · exact h_545 hI hH k v hp

theorem hinv_init : HInv (init n) where
  cpu := fun c => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hq <;> simp [init] at hq
  back := fun c y hy => by simp [init] at hy

/-- **Whom a gate names, of every reachable state.** -/
theorem hinv_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : HInv s := by
  induction h with
  | refl => exact hinv_init
  | next i v hr ih =>
    exact hinv_step (inv_reach hr) (ginv_reach hr) (popped hn hr) ih i v

/-! ## The theorems -/

/-- **A gate names its lock's owner, or a thread at a holder's
place on that lock.** -/
theorem gate_back (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : GateBack s :=
  (hinv_reach hn h).back

/-- A gate's holder holds a reference on the lock or owns it. -/
theorem gate_alive_of (hI : Inv s) (hB : ∀ y, s.g "gate" y ≤ n) (hH : HInv s) {y : Nat}
    (hy : s.g "gate" y ≠ 0) : s.g "gets" y % 2 = 0 := by
  have hle := hB y
  have hpos : 1 ≤ s.g "gate" y := by omega
  let c : Fin n := ⟨s.g "gate" y - 1, by omega⟩
  have hc : s.g "gate" y = c.val + 1 := by show _ = s.g "gate" y - 1 + 1; omega
  rcases hH.back c y hc with a | ⟨a1, a2⟩
  · exact owned_alive hI (by rw [a]; omega)
  · rw [← a1]
    exact inUse_alive hI (by unfold inUse; dsimp only [holdP] at a2; omega)

/-- **A lock whose gate names a thread is alive.** -/
theorem gate_alive (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : GateAlive s :=
  fun _ hy => gate_alive_of (inv_reach h) (claim_reach hn h).gateB (hinv_reach hn h) hy

/-- **The hand-off is to the thread just popped, asleep.** -/
theorem handed_asleep (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) : HandedAsleep s :=
  fun _ hp => handed_of (inv_reach h) (popped hn h) hp

/-- info: 'Concurrency.GateLock2.gate_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gate_back

/-- info: 'Concurrency.GateLock2.gate_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gate_alive

/-- info: 'Concurrency.GateLock2.handed_asleep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handed_asleep

end Concurrency.GateLock2
