-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_life

/-!
# files/pipe_life_step.lean

The steps of files/pipe_life.lean's invariant `J` that its table does
not cover, the 52 of `special2`, a lemma each (`J.s5` ...).
files/pipe_safe.lean puts them together.

* 38 instructions that write none of the lifetime's words and leave
  their CPU's view as it was (an assignment or a test that moves a
  role from one local to another, a load of a count under the lock):
  `J.k1`, closed by one macro with the CPU's own facts opened at the
  pc.
* The stores of an end's count under the lock (`J.recount`: 221,
  255), which need the lock's mutual exclusion (files/pipe_lock.lean's
  `Inv`): the end is no more the closer's, its reference still is.
* The closer's count of `closed`, after its release and its wake
  (`J.unref`: 230, 261): its reference goes; if it read 1, the
  references were one, its own, so nobody else has anything of the
  pipe and it is the one who frees. No lock is held and none is
  needed: the count is the atomic word.
* The free (`J.free`: 232, 263).
* The allocator: its claim of a pipe that is not live (`J.claim`: 8),
  its stores of the two counts (`J.mkstore`: 14, 15) and its last
  store, of `closed`, after which the pipe has two ends in the
  maker's hands and neither gone (`J.mkdone`: 16).
* The box: an end given to it (`J.giveR`, `J.giveW`: 26, 39) and
  taken from it (`J.takeR`, `J.takeW`: 34, 47).

`J.change` is the lemma they go through: a step that changes one
pipe's roles or counts keeps the invariant if its clauses hold of
that pipe afterwards.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-! ## The instructions with a case of their own -/

set_option maxRecDepth 100000 in
theorem p5 : prog[5]? = some (.br (.and (.eq (.var "re") (.lit 0)) (.eq (.var "we") (.lit 0))) 25) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p7 : prog[7]? = some (.br (.ne (.var "np") (.lit 0)) 22) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p8 : prog[8]? = some (.cas "ok" (Ref.at "plive" (.var "np")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p9 : prog[9]? = some (.br (.eq (.var "ok") (.lit 0)) 20) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p16 : prog[16]? = some (.store (Ref.at "readers" (.var "np")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p17 : prog[17]? = some (.store (Ref.at "writers" (.var "np")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p18 : prog[18]? = some (.xchg "_" (Ref.at "closed" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p20 : prog[20]? = some (.assign "np" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p22 : prog[22]? = some (.assign "re" (.var "np")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p23 : prog[23]? = some (.assign "we" (.var "np")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p27 : prog[27]? = some (.br (.ne (.var "re") (.lit 0)) 33) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p28 : prog[28]? = some (.cas "bx" (Ref.scalar "boxr") (.lit 0) (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p29 : prog[29]? = some (.br (.eq (.var "bx") (.lit 0)) 32) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p30 : prog[30]? = some (.assign "re" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p35 : prog[35]? = some (.br (.eq (.var "re") (.lit 0)) 38) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p36 : prog[36]? = some (.xchg "re" (Ref.scalar "boxr") (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p40 : prog[40]? = some (.br (.ne (.var "we") (.lit 0)) 46) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p41 : prog[41]? = some (.cas "bx" (Ref.scalar "boxw") (.lit 0) (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p42 : prog[42]? = some (.br (.eq (.var "bx") (.lit 0)) 45) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p43 : prog[43]? = some (.assign "we" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p48 : prog[48]? = some (.br (.eq (.var "we") (.lit 0)) 51) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p49 : prog[49]? = some (.xchg "we" (Ref.scalar "boxw") (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p53 : prog[53]? = some (.br (.eq (.var "re") (.lit 1)) 213) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p54 : prog[54]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p215 : prog[215]? = some (.br (.ne (.var "we") (.lit 0)) 447) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p216 : prog[216]? = some (.assign "p" (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p449 : prog[449]? = some (.br (.ne (.var "re") (.lit 0)) 479) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p450 : prog[450]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p451 : prog[451]? = some (.assign "re" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p452 : prog[452]? = some (.assign "rdr" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p462 : prog[462]? = some (.br (.ne (.var "rdr") (.lit 0)) 466) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p463 : prog[463]? = some (.load "e" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p464 : prog[464]? = some (.store (Ref.at "readers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p470 : prog[470]? = some (.br (.ne (.var "rdr") (.lit 0)) 473) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p474 : prog[474]? = some (.fetchAdd "o" (Ref.at "closed" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p475 : prog[475]? = some (.br (.eq (.var "o") (.lit 1)) 478) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p476 : prog[476]? = some (.xchg "_" (Ref.at "plive" (.var "p")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p481 : prog[481]? = some (.br (.ne (.var "we") (.lit 0)) 511) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p482 : prog[482]? = some (.assign "p" (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p483 : prog[483]? = some (.assign "we" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p484 : prog[484]? = some (.assign "rdr" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p494 : prog[494]? = some (.br (.ne (.var "rdr") (.lit 0)) 498) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p498 : prog[498]? = some (.load "e" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p499 : prog[499]? = some (.store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p502 : prog[502]? = some (.br (.ne (.var "rdr") (.lit 0)) 505) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p506 : prog[506]? = some (.fetchAdd "o" (Ref.at "closed" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p507 : prog[507]? = some (.br (.eq (.var "o") (.lit 1)) 510) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p508 : prog[508]? = some (.xchg "_" (Ref.at "plive" (.var "p")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p513 : prog[513]? = some (.br (.ne (.var "re") (.lit 0)) 536) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p514 : prog[514]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p538 : prog[538]? = some (.br (.ne (.var "we") (.lit 0)) 562) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p539 : prog[539]? = some (.assign "p" (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p563 : prog[563]? = some (.br (.eq (.var "re") (.lit 2)) 651) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p564 : prog[564]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl

/-! ## A step that changes no role -/

/-- A step that writes none of the lifetime's words and leaves its
CPU's view as it was. -/
theorem J.k1 (h : J s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins)
    (hs : ∀ a b, ins ≠ Instr.switch a b) (hc : ∀ t p, ins ≠ Instr.ctxinit t p)
    (hlw : (match ins.wref? with | some r => !lifeWord r.name | none => true) = true)
    (hall : view (execInstr s.g (s.cpu k) v ins).2 = view (s.cpu k) ∧
      LocOK (execInstr s.g (s.cpu k) v ins).2 ∧
      GlobOK (execInstr s.g (s.cpu k) v ins).1 (execInstr s.g (s.cpu k) v ins).2 ∧
      MkOK (execInstr s.g (s.cpu k) v ins).1 (execInstr s.g (s.cpu k) v ins).2) :
    J (step prog s k v) := by
  rw [Model.step_exec prog s k v hins hs hc]
  refine h.same k _ _ hall.1 (fun w i hlw' => ?_) hall.2.1 hall.2.2.1 hall.2.2.2
  refine exec_g_frame ins _ _ v (fun r hr e => ?_)
  rw [hr] at hlw
  simp only [Bool.not_eq_true'] at hlw
  rw [← e.1, hlw'] at hlw; cases hlw

theorem globOK_def (g : Store) (c : Cpu) : GlobOK g c ↔
    ((inR [(464, 464)] c.pc = true → c.l "e" = g "readers" (c.l "p")) ∧
     (inR [(499, 499)] c.pc = true → c.l "e" = g "writers" (c.l "p"))) := by
  simp [GlobOK, gfacts]

set_option hygiene false in
/-- `k`'s own facts at the pc `hp` names, each reduced to what it says
there. -/
macro "open_k " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := h.loc k
    obtain ⟨g1, g2⟩ := (globOK_def _ _).1 (h.glob k)
    obtain ⟨m1, m2⟩ := h.mkc k
    simp only [$hp:ident, re0Pc, we0Pc, rdPc, wrPc, renzPc, wenzPc, npnzPc, pnzPc, rdr1Pc, rdr0Pc,
      dead2Pc, mkRPc, mkWPc, inR, List.any_cons, List.any_nil,
      Nat.reduceLeDiff, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.or_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.true_or,
      Bool.false_eq_true, true_implies, false_implies]
      at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 g1 g2 m1 m2))

set_option hygiene false in
/-- `LocOK`, `GlobOK` and `MkOK` of the post-state, with `k`'s facts
open. -/
macro "own_close " hp:ident : tactic =>
  `(tactic| (
    refine ⟨?_, ?_, ?_⟩
    · constructor <;>
        simp [execInstr, $hp:ident, re0Pc, we0Pc, rdPc, wrPc, renzPc, wenzPc, npnzPc, pnzPc, rdr1Pc,
          rdr0Pc, dead2Pc, inR, upd_apply, Expr.eval, Cond.eval,
          Store.set_def, *] <;> omega
    · rw [globOK_def]
      refine ⟨?_, ?_⟩ <;>
        simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, *] <;> omega
    · constructor <;>
        simp [execInstr, $hp:ident, mkRPc, mkWPc, inR, upd_apply, Expr.eval, Cond.eval,
          Store.set_def, *] <;> omega))

set_option hygiene false in
macro "k1_close " hp:ident : tactic =>
  `(tactic| (
    refine ⟨?_, ?_⟩
    · simp [view, rEd, wEd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident, upd_apply,
        Expr.eval, Cond.eval, *] <;> omega
    · own_close $hp))

set_option hygiene false in
macro "k1 " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    refine h.k1 k v hinsN (by intro a b e; cases e) (by intro a b e; cases e) (by decide) ?_
    open_k $hp
    k1_close $hp))

set_option hygiene false in
macro "k1b " hp:ident pn:ident cnd:term : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    refine h.k1 k v hinsN (by intro a b e; cases e) (by intro a b e; cases e) (by decide) ?_
    open_k $hp
    by_cases hcnd : $cnd
    · first | (exfalso; omega) | k1_close $hp
    · first | (exfalso; omega) | k1_close $hp))

theorem J.s5 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 5) : J (step prog s k v) := by
  k1b hp p5 ((s.cpu k).l "re" = 0 ∧ (s.cpu k).l "we" = 0)
theorem J.s7 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 7) : J (step prog s k v) := by
  k1b hp p7 ((s.cpu k).l "np" ≠ 0)
theorem J.s9 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 9) : J (step prog s k v) := by
  k1b hp p9 ((s.cpu k).l "ok" = 0)
theorem J.s20 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 20) : J (step prog s k v) := by
  k1 hp p20
theorem J.s22 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 22) : J (step prog s k v) := by
  k1 hp p22
theorem J.s23 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 23) : J (step prog s k v) := by
  k1 hp p23
theorem J.s27 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 27) : J (step prog s k v) := by
  k1b hp p27 ((s.cpu k).l "re" ≠ 0)
theorem J.s29 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 29) : J (step prog s k v) := by
  k1b hp p29 ((s.cpu k).l "bx" = 0)
theorem J.s30 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 30) : J (step prog s k v) := by
  k1 hp p30
theorem J.s35 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 35) : J (step prog s k v) := by
  k1b hp p35 ((s.cpu k).l "re" = 0)
theorem J.s40 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 40) : J (step prog s k v) := by
  k1b hp p40 ((s.cpu k).l "we" ≠ 0)
theorem J.s42 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 42) : J (step prog s k v) := by
  k1b hp p42 ((s.cpu k).l "bx" = 0)
theorem J.s43 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 43) : J (step prog s k v) := by
  k1 hp p43
theorem J.s48 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 48) : J (step prog s k v) := by
  k1b hp p48 ((s.cpu k).l "we" = 0)
theorem J.s53 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 53) : J (step prog s k v) := by
  k1b hp p53 ((s.cpu k).l "re" = 1)
theorem J.s54 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 54) : J (step prog s k v) := by
  k1 hp p54
theorem J.s215 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 215) : J (step prog s k v) := by
  k1b hp p215 ((s.cpu k).l "we" ≠ 0)
theorem J.s216 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 216) : J (step prog s k v) := by
  k1 hp p216
theorem J.s449 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 449) : J (step prog s k v) := by
  k1b hp p449 ((s.cpu k).l "re" ≠ 0)
theorem J.s450 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 450) : J (step prog s k v) := by
  k1 hp p450
theorem J.s451 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 451) : J (step prog s k v) := by
  k1 hp p451
theorem J.s452 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 452) : J (step prog s k v) := by
  k1 hp p452
theorem J.s462 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 462) : J (step prog s k v) := by
  k1b hp p462 ((s.cpu k).l "rdr" ≠ 0)
theorem J.s463 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 463) : J (step prog s k v) := by
  k1 hp p463
theorem J.s470 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 470) : J (step prog s k v) := by
  k1b hp p470 ((s.cpu k).l "rdr" ≠ 0)
theorem J.s475 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 475) : J (step prog s k v) := by
  k1b hp p475 ((s.cpu k).l "o" = 1)
theorem J.s481 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 481) : J (step prog s k v) := by
  k1b hp p481 ((s.cpu k).l "we" ≠ 0)
theorem J.s482 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 482) : J (step prog s k v) := by
  k1 hp p482
theorem J.s483 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 483) : J (step prog s k v) := by
  k1 hp p483
theorem J.s484 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 484) : J (step prog s k v) := by
  k1 hp p484
theorem J.s494 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 494) : J (step prog s k v) := by
  k1b hp p494 ((s.cpu k).l "rdr" ≠ 0)
theorem J.s498 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 498) : J (step prog s k v) := by
  k1 hp p498
theorem J.s502 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 502) : J (step prog s k v) := by
  k1b hp p502 ((s.cpu k).l "rdr" ≠ 0)
theorem J.s507 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 507) : J (step prog s k v) := by
  k1b hp p507 ((s.cpu k).l "o" = 1)
theorem J.s513 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 513) : J (step prog s k v) := by
  k1b hp p513 ((s.cpu k).l "re" ≠ 0)
theorem J.s514 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 514) : J (step prog s k v) := by
  k1 hp p514
theorem J.s538 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 538) : J (step prog s k v) := by
  k1b hp p538 ((s.cpu k).l "we" ≠ 0)
theorem J.s539 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 539) : J (step prog s k v) := by
  k1 hp p539
theorem J.s563 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 563) : J (step prog s k v) := by
  k1b hp p563 ((s.cpu k).l "re" = 2)
theorem J.s564 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 564) : J (step prog s k v) := by
  k1 hp p564

/-! ## A step that changes one pipe's roles or counts -/

/-- 1 if `x` is `p`. -/
def ind (x p : Nat) : Nat := if x = p then 1 else 0

theorem ind_congr {a b q : Nat} (h : a = q ↔ b = q) : ind a q = ind b q := by
  unfold ind
  by_cases ha : a = q
  · simp [ha, h.1 ha]
  · have hb : ¬ b = q := fun e => ha (h.2 e)
    simp [ha, hb]

theorem refs_ind (V : View) (p : Nat) : V.refs p = ind V.r p + ind V.w p + ind V.cl p := rfl

theorem gfacts_words : ∀ t ∈ gfacts, t.w = "readers" ∨ t.w = "writers" := by decide

theorem mk_of_mkR {c : Cpu} (h : mkRPc c.pc = true) : (view c).mkr = c.l "np" := by
  have : c.pc = 17 ∨ c.pc = 18 := by
    simp only [mkRPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq] at h
    omega
  rcases this with e | e <;> simp [view, mKd, inR, e, Src.eval]

theorem mk_of_mkW {c : Cpu} (h : mkWPc c.pc = true) : (view c).mkr = c.l "np" :=
  mk_of_mkR (by
    simp only [mkWPc, mkRPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq] at h ⊢
    omega)

/-- The others' facts about the counts survive a step that changes
the counts of `P` alone, if none of them has read `P`'s counts and
none is making `P`. -/
theorem J.others_ctl (h : J s) (k : Fin n) (g' : Store) (P : Nat)
    (hw : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "closed") → i ≠ P →
      g' w i = s.g w i)
    (hctl : ∀ c, c ≠ k → ∀ t ∈ gfacts, inR t.rng (s.cpu c).pc = true → (s.cpu c).l "p" ≠ P)
    (hnomk : ∀ c, c ≠ k → (view (s.cpu c)).mkr ≠ P) :
    ∀ c, c ≠ k → GlobOK g' (s.cpu c) ∧ MkOK g' (s.cpu c) := by
  intro c hck
  refine ⟨fun t ht hrr => ?_, fun hh => ?_, fun hh => ?_⟩
  · have hne := hctl c hck t ht hrr
    rw [hw _ _ (by rcases gfacts_words t ht with e | e <;> simp [e]) hne]
    exact h.glob c t ht hrr
  · have hne : (s.cpu c).l "np" ≠ P := fun e => hnomk c hck (by rw [mk_of_mkR hh, e])
    rw [hw _ _ (Or.inr (Or.inl rfl)) hne]; exact (h.mkc c).rd hh
  · have hne : (s.cpu c).l "np" ≠ P := fun e => hnomk c hck (by rw [mk_of_mkW hh, e])
    rw [hw _ _ (Or.inr (Or.inr (Or.inl rfl))) hne]; exact (h.mkc c).wr hh

/-- And a step that changes no count of ends at all. -/
theorem J.others_same (h : J s) (k : Fin n) (g' : Store)
    (hw : ∀ w i, (w = "readers" ∨ w = "writers") → g' w i = s.g w i) :
    ∀ c, c ≠ k → GlobOK g' (s.cpu c) ∧ MkOK g' (s.cpu c) := by
  intro c _
  refine ⟨fun t ht hrr => ?_, fun hh => ?_, fun hh => ?_⟩
  · rw [hw _ _ (gfacts_words t ht)]; exact h.glob c t ht hrr
  · rw [hw _ _ (Or.inl rfl)]; exact (h.mkc c).rd hh
  · rw [hw _ _ (Or.inr rfl)]; exact (h.mkc c).wr hh

/-- **One pipe's change.** A step of `k` that changes the lifetime's
words and its own roles for the pipe `P` only keeps the invariant if
the invariant's clauses hold of `P` afterwards: every other pipe's
are carried over. -/
theorem J.change (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) (P : Nat)
    (hl : LocOK c') (hg : GlobOK g' c') (hm : MkOK g' c')
    (hw : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "closed") → i ≠ P →
      g' w i = s.g w i)
    (hbr : ∀ q, q ≠ P → q ≠ 0 → (g' "boxr" 0 = q ↔ s.g "boxr" 0 = q))
    (hbw : ∀ q, q ≠ P → q ≠ 0 → (g' "boxw" 0 = q ↔ s.g "boxw" 0 = q))
    (hvq : ∀ q, q ≠ P → q ≠ 0 →
      ((view c').r = q ↔ (view (s.cpu k)).r = q) ∧ ((view c').w = q ↔ (view (s.cpu k)).w = q) ∧
      ((view c').cl = q ↔ (view (s.cpu k)).cl = q) ∧
      ((view c').fr = q ↔ (view (s.cpu k)).fr = q) ∧ ((view c').mkr = q ↔ (view (s.cpu k)).mkr = q))
    (hothers : ∀ c, c ≠ k → GlobOK g' (s.cpu c) ∧ MkOK g' (s.cpu c))
    (hliveP : ((∃ c, (view (upd s.cpu k c' c)).stake P) ∨ g' "boxr" 0 = P ∨ g' "boxw" 0 = P) →
      g' "plive" P = 1)
    (hcntP : g' "plive" P = 1 → (∀ c, (view (upd s.cpu k c' c)).mkr ≠ P) →
      g' "readers" P = cpuSum (upd s.cpu k c') (fun c => if (view c).r = P then 1 else 0) +
        (if g' "boxr" 0 = P then 1 else 0) ∧
      g' "writers" P = cpuSum (upd s.cpu k c') (fun c => if (view c).w = P then 1 else 0) +
        (if g' "boxw" 0 = P then 1 else 0) ∧
      g' "closed" P + cpuSum (upd s.cpu k c') (fun c => (view c).refs P) +
        ((if g' "boxr" 0 = P then 1 else 0) + (if g' "boxw" 0 = P then 1 else 0)) = 2)
    (haloneP : ∀ c, (view (upd s.cpu k c' c)).fr = P ∨ (view (upd s.cpu k c' c)).mkr = P →
      (∀ c'', c'' ≠ c → ¬ (view (upd s.cpu k c' c'')).stake P) ∧ g' "boxr" 0 ≠ P ∧ g' "boxw" 0 ≠ P)
    (hfrzP : ∀ c, (view (upd s.cpu k c' c)).fr = P → g' "closed" P = 2) :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  -- a stake in another pipe was a stake before
  have hstq : ∀ c q, q ≠ P → (view (upd s.cpu k c' c)).stake q → (view (s.cpu c)).stake q := by
    intro c q hq
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      rintro ⟨hq0, hs⟩
      obtain ⟨a1, a2, a4, a5, a6⟩ := hvq q hq hq0
      refine ⟨hq0, ?_⟩
      rcases hs with hs | hs | hs | hs | hs
      · exact Or.inl (a1.1 hs)
      · exact Or.inr (Or.inl (a2.1 hs))
      · exact Or.inr (Or.inr (Or.inl (a4.1 hs)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (a5.1 hs))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (a6.1 hs))))
    · simp [upd_ne _ _ _ _ hck]
  have hmkq : ∀ c q, q ≠ P → q ≠ 0 →
      ((view (upd s.cpu k c' c)).mkr = q ↔ (view (s.cpu c)).mkr = q) := by
    intro c q hq hq0
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; exact (hvq q hq hq0).2.2.2.2
    · simp [upd_ne _ _ _ _ hck]
  have hfrq : ∀ c q, q ≠ P → q ≠ 0 →
      ((view (upd s.cpu k c' c)).fr = q ↔ (view (s.cpu c)).fr = q) := by
    intro c q hq hq0
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; exact (hvq q hq hq0).2.2.2.1
    · simp [upd_ne _ _ _ _ hck]
  have hsumq : ∀ (f : View → Nat) q, q ≠ P → q ≠ 0 →
      ((f (view c') = q ↔ f (view (s.cpu k)) = q)) →
      cpuSum (upd s.cpu k c') (fun c => if f (view c) = q then 1 else 0) =
        cpuSum s.cpu (fun c => if f (view c) = q then 1 else 0) := by
    intro f q _ _ hiff
    have := cpuSum_upd s.cpu k c' (fun c => if f (view c) = q then 1 else 0)
    have e : (if f (view c') = q then 1 else 0) = (if f (view (s.cpu k)) = q then 1 else 0) :=
      ind_congr hiff
    simp only [e] at this
    omega
  have hrefq : ∀ q, q ≠ P → q ≠ 0 →
      cpuSum (upd s.cpu k c') (fun c => (view c).refs q) =
        cpuSum s.cpu (fun c => (view c).refs q) := by
    intro q hq hq0
    have := cpuSum_upd s.cpu k c' (fun c => (view c).refs q)
    obtain ⟨a1, a2, a4, -, -⟩ := hvq q hq hq0
    have e : (view c').refs q = (view (s.cpu k)).refs q := by
      rw [refs_ind, refs_ind, ind_congr a1, ind_congr a2, ind_congr a4]
    simp only [e] at this
    omega
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c p hs => ?_, ?_, ?_, fun p hp hlv hmm => ?_,
    fun p hp hlv hmm => ?_, fun p hp hlv hmm => ?_, fun c p hp hf => ?_, fun c p hp hf => ?_⟩
  · by_cases hck : c = k
    · rw [hck]; simpa using hl
    · simpa [upd_ne _ _ _ _ hck] using h.loc c
  · by_cases hck : c = k
    · rw [hck]; simpa using hg
    · simp only [upd_ne _ _ _ _ hck]
      exact (hothers c hck).1
  · by_cases hck : c = k
    · rw [hck]; simpa using hm
    · simp only [upd_ne _ _ _ _ hck]
      exact (hothers c hck).2
  · by_cases hpP : p = P
    · rw [hpP]; exact hliveP (Or.inl ⟨c, by rw [← hpP]; exact hs⟩)
    · show g' "plive" p = 1
      rw [hw _ _ (Or.inl rfl) hpP]; exact h.live c p (hstq c p hpP hs)
  · intro hb
    show g' "plive" (g' "boxr" 0) = 1
    by_cases hbP : g' "boxr" 0 = P
    · rw [hbP]; exact hliveP (Or.inr (Or.inl hbP))
    · have hb0 : s.g "boxr" 0 = g' "boxr" 0 := (hbr _ hbP hb).1 rfl
      rw [hw _ _ (Or.inl rfl) hbP, ← hb0]
      exact h.boxr (by rw [hb0]; exact hb)
  · intro hb
    show g' "plive" (g' "boxw" 0) = 1
    by_cases hbP : g' "boxw" 0 = P
    · rw [hbP]; exact hliveP (Or.inr (Or.inr hbP))
    · have hb0 : s.g "boxw" 0 = g' "boxw" 0 := (hbw _ hbP hb).1 rfl
      rw [hw _ _ (Or.inl rfl) hbP, ← hb0]
      exact h.boxw (by rw [hb0]; exact hb)
  · by_cases hpP : p = P
    · rw [hpP] at hlv hmm ⊢; exact (hcntP hlv hmm).1
    · show g' "readers" p = _ + (if g' "boxr" 0 = p then 1 else 0)
      have hlv' : s.g "plive" p = 1 := by rw [← hw _ _ (Or.inl rfl) hpP]; exact hlv
      have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ p := fun c e => hmm c ((hmkq c p hpP hp).2 e)
      rw [hw _ _ (Or.inr (Or.inl rfl)) hpP, h.cntR p hp hlv' hmm',
        hsumq (fun V => V.r) p hpP hp (hvq p hpP hp).1]
      have : ind (g' "boxr" 0) p = ind (s.g "boxr" 0) p := ind_congr (hbr p hpP hp)
      simp only [ind] at this
      rw [this]
  · by_cases hpP : p = P
    · rw [hpP] at hlv hmm ⊢; exact (hcntP hlv hmm).2.1
    · show g' "writers" p = _ + (if g' "boxw" 0 = p then 1 else 0)
      have hlv' : s.g "plive" p = 1 := by rw [← hw _ _ (Or.inl rfl) hpP]; exact hlv
      have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ p := fun c e => hmm c ((hmkq c p hpP hp).2 e)
      rw [hw _ _ (Or.inr (Or.inr (Or.inl rfl))) hpP, h.cntW p hp hlv' hmm',
        hsumq (fun V => V.w) p hpP hp (hvq p hpP hp).2.1]
      have : ind (g' "boxw" 0) p = ind (s.g "boxw" 0) p := ind_congr (hbw p hpP hp)
      simp only [ind] at this
      rw [this]
  · by_cases hpP : p = P
    · rw [hpP] at hlv hmm ⊢; exact (hcntP hlv hmm).2.2
    · show g' "closed" p + _ + ((if g' "boxr" 0 = p then 1 else 0) +
        (if g' "boxw" 0 = p then 1 else 0)) = 2
      have hlv' : s.g "plive" p = 1 := by rw [← hw _ _ (Or.inl rfl) hpP]; exact hlv
      have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ p := fun c e => hmm c ((hmkq c p hpP hp).2 e)
      have b1 : ind (g' "boxr" 0) p = ind (s.g "boxr" 0) p := ind_congr (hbr p hpP hp)
      have b2 : ind (g' "boxw" 0) p = ind (s.g "boxw" 0) p := ind_congr (hbw p hpP hp)
      simp only [ind] at b1 b2
      rw [hw _ _ (Or.inr (Or.inr (Or.inr rfl))) hpP, hrefq p hpP hp, b1, b2]
      exact h.cntC p hp hlv' hmm'
  · by_cases hpP : p = P
    · rw [hpP] at hf ⊢; exact haloneP c hf
    · have hf' : (view (s.cpu c)).fr = p ∨ (view (s.cpu c)).mkr = p := by
        rcases hf with e | e
        · exact Or.inl ((hfrq c p hpP hp).1 e)
        · exact Or.inr ((hmkq c p hpP hp).1 e)
      obtain ⟨h1, h2, h3⟩ := h.alone c p hp hf'
      refine ⟨fun c'' hcc hs => h1 c'' hcc (hstq c'' p hpP hs), ?_, ?_⟩
      · show g' "boxr" 0 ≠ p
        exact fun e => h2 ((hbr p hpP hp).1 e)
      · show g' "boxw" 0 ≠ p
        exact fun e => h3 ((hbw p hpP hp).1 e)
  · by_cases hpP : p = P
    · rw [hpP] at hf ⊢; exact hfrzP c hf
    · have := h.frz c p hp ((hfrq c p hpP hp).1 hf)
      show g' "closed" p = 2
      rw [hw _ _ (Or.inr (Or.inr (Or.inr rfl))) hpP]
      exact this

/-! ## What the lock and the counts give -/

theorem gfact_held : ∀ t ∈ gfacts, ∀ pc, inR t.rng pc = true → heldPc pc = true := by
  intro t ht pc hr
  simp only [gfacts, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    (simp only [inR, heldPc, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
     omega)

/-- Under `P`'s lock nobody else has read `P`'s counts. -/
theorem ctl_of_lock (hI : Inv s) (k : Fin n) (hk : heldPc (s.cpu k).pc = true) :
    ∀ c, c ≠ k → ∀ t ∈ gfacts, inR t.rng (s.cpu c).pc = true →
      (s.cpu c).l "p" ≠ (s.cpu k).l "p" := by
  intro c hck t ht hr e
  have hc := gfact_held t ht _ hr
  refine hck (mutex_l hI c k (Or.inl hc) (Or.inl hk) ?_)
  rw [(hI.cpu c).lp (held_lp hc), (hI.cpu k).lp (held_lp hk), e]

/-- A CPU with a stake in `P` shares it with no one who frees or makes
`P`. -/
theorem J.no_fm (h : J s) (k : Fin n) {P : Nat} (hst : (view (s.cpu k)).stake P) :
    ∀ c, c ≠ k → (view (s.cpu c)).fr ≠ P ∧ (view (s.cpu c)).mkr ≠ P := by
  intro c hck
  constructor
  · exact fun e => (h.alone c P hst.1 (Or.inl e)).1 k (Ne.symm hck) hst
  · exact fun e => (h.alone c P hst.1 (Or.inr e)).1 k (Ne.symm hck) hst

/-- Both ends gone: nobody has an end or a closer's reference, and no
box. -/
theorem J.zero (h : J s) {P : Nat} (hP : P ≠ 0) (hlv : s.g "plive" P = 1)
    (hnm : ∀ c, (view (s.cpu c)).mkr ≠ P) (hz : s.g "closed" P = 2) :
    (∀ c, (view (s.cpu c)).r ≠ P ∧ (view (s.cpu c)).w ≠ P ∧ (view (s.cpu c)).cl ≠ P) ∧
    s.g "boxr" 0 ≠ P ∧ s.g "boxw" 0 ≠ P := by
  have hc := h.cntC P hP hlv hnm
  rw [hz] at hc
  have h0 : cpuSum s.cpu (fun c => (view c).refs P) = 0 := by omega
  refine ⟨fun c => ?_, fun e => ?_, fun e => ?_⟩
  · have z := cpuSum_zero h0 c
    simp only [View.refs] at z
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> (rw [ite_eq_left e] at z; omega)
  · rw [ite_eq_left e] at hc; omega
  · rw [ite_eq_left e] at hc; omega

/-! ## A count's store under the lock -/

/-- A role that is as it was, or has moved between `P` and none. -/
def moved (a b P : Nat) : Prop := a = b ∨ (a = 0 ∧ b = P) ∨ (a = P ∧ b = 0)

theorem moved_iff {a b P q : Nat} (h : moved a b P) (hq : q ≠ P) (hq0 : q ≠ 0) : a = q ↔ b = q := by
  unfold moved at h; omega

theorem J.pos (h : J s) (k : Fin n) {P : Nat} (hst : (view (s.cpu k)).stake P)
    (hmk : (view (s.cpu k)).mkr ≠ P) :
    ((view (s.cpu k)).r = P → 1 ≤ s.g "readers" P) ∧ ((view (s.cpu k)).w = P → 1 ≤ s.g "writers" P) := by
  have hlv := h.live k P hst
  have hnm : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c => by
    by_cases hck : c = k
    · rw [hck]; exact hmk
    · exact (h.no_fm k hst c hck).2
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := h.cntR P hst.1 hlv hnm
    have := cpuSum_ge s.cpu (fun c => if (view c).r = P then 1 else 0) k
    simp only [e, ite_true] at this
    omega
  · have := h.cntW P hst.1 hlv hnm
    have := cpuSum_ge s.cpu (fun c => if (view c).w = P then 1 else 0) k
    simp only [e, ite_true] at this
    omega

/-- **A count moves with its role.** Under `P`'s lock, a step that
changes `P`'s counts of ends by what its CPU's ends of `P` change by,
and leaves its references as many. -/
theorem J.recount (hI : Inv s) (h : J s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hheld : heldPc (s.cpu k).pc = true)
    (hst : (view (s.cpu k)).stake ((s.cpu k).l "p"))
    (hfrP : (view (s.cpu k)).fr = 0) (hmkP : (view (s.cpu k)).mkr = 0)
    (hv : moved (view c').r (view (s.cpu k)).r ((s.cpu k).l "p") ∧
      moved (view c').w (view (s.cpu k)).w ((s.cpu k).l "p") ∧
      moved (view c').cl (view (s.cpu k)).cl ((s.cpu k).l "p") ∧
      (view c').fr = 0 ∧ (view c').mkr = 0)
    (hpl : ∀ i, g' "plive" i = s.g "plive" i) (hcd : ∀ i, g' "closed" i = s.g "closed" i)
    (hbxr : g' "boxr" 0 = s.g "boxr" 0) (hbxw : g' "boxw" 0 = s.g "boxw" 0)
    (hwo : ∀ w i, (w = "readers" ∨ w = "writers") → i ≠ (s.cpu k).l "p" →
      g' w i = s.g w i)
    (hcnt : g' "readers" ((s.cpu k).l "p") + ind (view (s.cpu k)).r ((s.cpu k).l "p") =
        s.g "readers" ((s.cpu k).l "p") + ind (view c').r ((s.cpu k).l "p") ∧
      g' "writers" ((s.cpu k).l "p") + ind (view (s.cpu k)).w ((s.cpu k).l "p") =
        s.g "writers" ((s.cpu k).l "p") + ind (view c').w ((s.cpu k).l "p") ∧
      (view c').refs ((s.cpu k).l "p") = (view (s.cpu k)).refs ((s.cpu k).l "p"))
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hP := hst.1
  obtain ⟨hr, hwv, hcl, hfr', hmk'⟩ := hv
  have hnofm := h.no_fm k hst
  have hlv := h.live k _ hst
  have hnm : ∀ c, (view (s.cpu c)).mkr ≠ (s.cpu k).l "p" := by
    intro c
    by_cases hck : c = k
    · rw [hck, hmkP]; exact Ne.symm hP
    · exact (hnofm c hck).2
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  have hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "closed") →
      i ≠ (s.cpu k).l "p" → g' w i = s.g w i := by
    rintro w i (rfl | rfl | rfl | rfl) hi
    · exact hpl i
    · exact hwo _ i (Or.inl rfl) hi
    · exact hwo _ i (Or.inr rfl) hi
    · exact hcd i
  refine h.change k c' g' ((s.cpu k).l "p") hown.1 hown.2.1 hown.2.2 hw4
    (fun _ _ _ => by rw [hbxr]) (fun _ _ _ => by rw [hbxw]) (fun q hq hq0 => ?_)
    (h.others_ctl k g' _ hw4 (ctl_of_lock hI k hheld) (fun c hck => (hnofm c hck).2))
    (fun _ => by rw [hpl]; exact hlv) (fun _ _ => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · refine ⟨moved_iff hr hq hq0, moved_iff hwv hq hq0, moved_iff hcl hq hq0, ?_, ?_⟩
    · rw [hfr', hfrP]
    · rw [hmk', hmkP]
  · have b1 := h.cntR _ hP hlv hnm
    have b2 := h.cntW _ hP hlv hnm
    have b3 := h.cntC _ hP hlv hnm
    have c1 : cpuSum (upd s.cpu k c') (fun c => if (view c).r = (s.cpu k).l "p" then 1 else 0) +
          ind (view (s.cpu k)).r ((s.cpu k).l "p") =
        cpuSum s.cpu (fun c => if (view c).r = (s.cpu k).l "p" then 1 else 0) +
          ind (view c').r ((s.cpu k).l "p") := cpuSum_upd s.cpu k c' _
    have c2 : cpuSum (upd s.cpu k c') (fun c => if (view c).w = (s.cpu k).l "p" then 1 else 0) +
          ind (view (s.cpu k)).w ((s.cpu k).l "p") =
        cpuSum s.cpu (fun c => if (view c).w = (s.cpu k).l "p" then 1 else 0) +
          ind (view c').w ((s.cpu k).l "p") := cpuSum_upd s.cpu k c' _
    have c3 := cpuSum_upd s.cpu k c' (fun c => (view c).refs ((s.cpu k).l "p"))
    simp only [hcnt.2.2] at c3
    rw [hbxr, hbxw, hcd]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hfr', hmk'] at hf
      rcases hf with e | e <;> exact hP e.symm
    · rw [hvk c hck] at hf
      rcases hf with e | e
      · exact (hnofm c hck).1 e
      · exact (hnofm c hck).2 e
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hfr'] at hf; exact hP hf.symm
    · rw [hvk c hck] at hf
      exact (hnofm c hck).1 hf

set_option hygiene false in
macro "recount " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    open_k $hp
    have hst : (view (s.cpu k)).stake ((s.cpu k).l "p") := by
      simp [View.stake, view, rEd, wEd, cLd, fRd, mKd, inR, $hp:ident, Src.eval, *]
    have hpos := h.pos k hst (by
      simp [view, mKd, inR, $hp:ident, Src.eval] <;> omega)
    simp [view, rEd, wEd, inR, $hp:ident, Src.eval, *] at hpos
    refine J.recount hI h k _ _ (by simp [$hp:ident, heldPc, inR]) hst
      (by simp [view, fRd, inR, $hp:ident, Src.eval]) (by simp [view, mKd, inR, $hp:ident, Src.eval])
      ?_ (by intro i; simp [execInstr, Store.set_def, Expr.eval])
      (by intro i; simp [execInstr, Store.set_def, Expr.eval])
      (by simp [execInstr, Store.set_def, Expr.eval]) (by simp [execInstr, Store.set_def, Expr.eval])
      (by intro w i hw hi; rcases hw with rfl | rfl <;> simp [execInstr, Store.set_def, Expr.eval, hi])
      ?_ ?_
    · simp [moved, view, rEd, wEd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
        upd_apply, Expr.eval, *] <;> omega
    · simp [ind, View.refs, view, rEd, wEd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
        upd_apply, Expr.eval, Store.set_def, *] <;> omega
    · own_close $hp))

theorem J.s464 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 464) :
    J (step prog s k v) := by
  recount hp p464
theorem J.s499 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 499) :
    J (step prog s k v) := by
  recount hp p499

/-! ## A pipe nobody else has a stake in -/

/-- Whoever has read a pipe's count under its lock has a stake in it. -/
theorem gfact_stake {c : Cpu} (hl : LocOK c) :
    ∀ t ∈ gfacts, inR t.rng c.pc = true → (view c).stake (c.l "p") := by
  intro t ht hr
  have hpc : c.pc = 464 ∨ c.pc = 499 := by
    simp only [gfacts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      (simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hr
       omega)
  have hpnz : c.l "p" ≠ 0 := hl.pnz (by
    simp only [pnzPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    omega)
  refine ⟨hpnz, ?_⟩
  rcases hpc with e | e <;> simp [view, rEd, wEd, cLd, fRd, mKd, inR, e, Src.eval]

/-- If nobody else has a stake in `P`, nobody else has read its counts
or is making it. -/
theorem J.ctl_of_alone (h : J s) (k : Fin n) {P : Nat} (hP : P ≠ 0)
    (hno : ∀ c, c ≠ k → ¬ (view (s.cpu c)).stake P) :
    (∀ c, c ≠ k → ∀ t ∈ gfacts, inR t.rng (s.cpu c).pc = true → (s.cpu c).l "p" ≠ P) ∧
    (∀ c, c ≠ k → (view (s.cpu c)).mkr ≠ P) := by
  refine ⟨fun c hck t ht hr e => hno c hck ?_, fun c hck e => hno c hck ?_⟩
  · rw [← e]; exact gfact_stake (h.loc c) t ht hr
  · exact ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr e)))⟩

/-! ## A reference let go, and the last of them -/

/-- **The count of `closed`.** A closer, its section left and its wake
made, counts its end gone: its reference is no more. If the count was
1, the other end went before it, the references were this one alone,
and the closer is the one who frees, with nobody else at the pipe: no
end in a hand or a box, no other closer between its section and its
own count. -/
theorem J.unref (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hcl : (view (s.cpu k)).cl = P) (hfr0 : (view (s.cpu k)).fr = 0)
    (hmk0 : (view (s.cpu k)).mkr = 0)
    (hr : (view c').r = (view (s.cpu k)).r) (hwv : (view c').w = (view (s.cpu k)).w)
    (hcl' : (view c').cl = 0) (hmk' : (view c').mkr = 0)
    (hfr' : (view c').fr = if s.g "closed" P = 1 then P else 0)
    (hgg : g' = s.g.set "closed" P (s.g "closed" P + 1))
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hst : (view (s.cpu k)).stake P := ⟨hP, Or.inr (Or.inr (Or.inl hcl))⟩
  have hnofm := h.no_fm k hst
  have hlv := h.live k P hst
  have hnm : ∀ c, (view (s.cpu c)).mkr ≠ P := by
    intro c
    by_cases hck : c = k
    · rw [hck, hmk0]; exact Ne.symm hP
    · exact (hnofm c hck).2
  have hgw : ∀ w i, w ≠ "closed" → g' w i = s.g w i := by
    intro w i hne; rw [hgg]; simp [Store.set_def, hne]
  have hgi : ∀ i, i ≠ P → g' "closed" i = s.g "closed" i := by
    intro i hne; rw [hgg]; simp [Store.set_def, hne]
  have hgc : g' "closed" P = s.g "closed" P + 1 := by rw [hgg]; simp [Store.set_def]
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  have b1 := h.cntR P hP hlv hnm
  have b2 := h.cntW P hP hlv hnm
  have b3 := h.cntC P hP hlv hnm
  have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
  have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
  have c3 := cpuSum_upd s.cpu k c' (fun c => (view c).refs P)
  simp only [hr] at c1
  simp only [hwv] at c2
  have e3 : (view (s.cpu k)).refs P = (view c').refs P + 1 := by
    simp only [View.refs, hr, hwv, hcl, hcl', ite_eq_right (Ne.symm hP), ite_eq_left]
  have hsum : cpuSum (upd s.cpu k c') (fun c => (view c).refs P) + 1 =
      cpuSum s.cpu (fun c => (view c).refs P) := by omega
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2
    (fun w i hw hi => by
      rcases hw with rfl | rfl | rfl | rfl
      · exact hgw _ i (by decide)
      · exact hgw _ i (by decide)
      · exact hgw _ i (by decide)
      · exact hgi i hi)
    (fun _ _ _ => by rw [hgw _ _ (by decide)]) (fun _ _ _ => by rw [hgw _ _ (by decide)])
    (fun q hq hq0 => ?_)
    (h.others_same k g' (fun w i hw => hgw w i (by rcases hw with e | e <;> rw [e] <;> decide)))
    (fun _ => by rw [hgw _ _ (by decide)]; exact hlv)
    (fun _ _ => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · rw [hr, hwv, hcl', hcl, hmk', hmk0, hfr', hfr0]
    refine ⟨Iff.rfl, Iff.rfl, ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩, ?_, Iff.rfl⟩
    by_cases e1 : s.g "closed" P = 1
    · rw [ite_eq_left e1]; exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩
    · rw [ite_eq_right e1]
  · rw [hgw "readers" P (by decide), hgw "writers" P (by decide), hgw "boxr" 0 (by decide),
      hgw "boxw" 0 (by decide), hgc]
    refine ⟨by omega, by omega, by omega⟩
  · by_cases hck : c = k
    · rw [hck] at hf ⊢; simp only [upd_same] at hf
      rw [hfr', hmk'] at hf
      have e1 : s.g "closed" P = 1 := by
        by_cases e1 : s.g "closed" P = 1
        · exact e1
        · rw [ite_eq_right e1] at hf; rcases hf with e | e <;> exact absurd e.symm hP
      have hs0 : cpuSum (upd s.cpu k c') (fun c => (view c).refs P) = 0 := by omega
      refine ⟨fun c'' hcc hs => ?_, ?_, ?_⟩
      · have z := cpuSum_zero hs0 c''
        rw [hvk c'' hcc] at hs
        simp only [upd_ne _ _ _ _ hcc, View.refs] at z
        rcases hs with ⟨-, hs | hs | hs | hs | hs⟩
        · rw [ite_eq_left hs] at z; omega
        · rw [ite_eq_left hs] at z; omega
        · rw [ite_eq_left hs] at z; omega
        · exact (hnofm c'' hcc).1 hs
        · exact (hnofm c'' hcc).2 hs
      · rw [hgw _ _ (by decide)]; intro e; rw [ite_eq_left e] at b3; omega
      · rw [hgw _ _ (by decide)]; intro e; rw [ite_eq_left e] at b3; omega
    · exfalso
      rw [hvk c hck] at hf
      rcases hf with e | e
      · exact (hnofm c hck).1 e
      · exact (hnofm c hck).2 e
  · by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf; rw [hfr'] at hf
      by_cases e1 : s.g "closed" P = 1
      · rw [hgc, e1]
      · rw [ite_eq_right e1] at hf; exact absurd hf.symm hP
    · exfalso
      rw [hvk c hck] at hf
      exact (hnofm c hck).1 hf

set_option hygiene false in
macro "stepk " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    open_k $hp))

set_option hygiene false in
macro "vw " hp:ident : tactic =>
  `(tactic| (simp [view, rEd, wEd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
      upd_apply, Expr.eval, *]))

theorem J.s474 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 474) : J (step prog s k v) := by
  stepk hp p474
  refine h.unref k _ _ (P := (s.cpu k).l "p") (by assumption) (by vw hp) (by vw hp) (by vw hp)
    (by vw hp) (by vw hp) (by vw hp) (by vw hp) (by vw hp) (by simp [execInstr, Expr.eval]) ?_
  own_close hp
theorem J.s506 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 506) : J (step prog s k v) := by
  stepk hp p506
  refine h.unref k _ _ (P := (s.cpu k).l "p") (by assumption) (by vw hp) (by vw hp) (by vw hp)
    (by vw hp) (by vw hp) (by vw hp) (by vw hp) (by vw hp) (by simp [execInstr, Expr.eval]) ?_
  own_close hp

/-! ## The free -/

theorem J.free (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hfr : (view (s.cpu k)).fr = P) (hmk0 : (view (s.cpu k)).mkr = 0)
    (hv : view c' = { view (s.cpu k) with fr := 0 })
    (hgg : g' = s.g.set "plive" P 0)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hst : (view (s.cpu k)).stake P := ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl hfr)))⟩
  obtain ⟨hno, hb1, hb2⟩ := h.alone k P hP (Or.inl hfr)
  have hz := h.frz k P hP hfr
  have hlv := h.live k P hst
  have hnm : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c => by
    by_cases hck : c = k
    · rw [hck, hmk0]; exact Ne.symm hP
    · exact fun e => hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr e)))⟩
  obtain ⟨hzero, -, -⟩ := h.zero hP hlv hnm hz
  obtain ⟨hctl, hnomk⟩ := h.ctl_of_alone k hP hno
  have hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "closed") → i ≠ P →
      g' w i = s.g w i := by
    intro w i _ hi; rw [hgg]; simp [Store.set_def, hi]
  have hbr : g' "boxr" 0 = s.g "boxr" 0 := by rw [hgg]; simp [Store.set_def]
  have hbw : g' "boxw" 0 = s.g "boxw" 0 := by rw [hgg]; simp [Store.set_def]
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  have hk' : ¬ (view c').stake P := by
    rintro ⟨-, hs⟩
    rw [hv] at hs
    obtain ⟨z1, z2, z3⟩ := hzero k
    simp only [hmk0] at hs
    rcases hs with hs | hs | hs | hs | hs
    · exact z1 hs
    · exact z2 hs
    · exact z3 hs
    · exact hP hs.symm
    · exact hP hs.symm
  have hnone : ∀ c, ¬ (view (upd s.cpu k c' c)).stake P := fun c => by
    by_cases hck : c = k
    · rw [hck]; simpa using hk'
    · rw [hvk c hck]; exact hno c hck
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2 hw4 (fun _ _ _ => by rw [hbr])
    (fun _ _ _ => by rw [hbw]) (fun q hq hq0 => ?_) (h.others_ctl k g' P hw4 hctl hnomk)
    (fun hh => ?_) (fun hl _ => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · rw [hv]
    refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, ?_, Iff.rfl⟩
    simp only
    rw [hfr]
    exact ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩
  · exfalso
    rcases hh with ⟨c, hc⟩ | hh | hh
    · exact hnone c hc
    · rw [hbr] at hh; exact hb1 hh
    · rw [hbw] at hh; exact hb2 hh
  · exfalso; rw [hgg] at hl; simp [Store.set_def] at hl
  · exfalso
    rcases hf with e | e
    · exact hnone c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl e)))⟩
    · exact hnone c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr e)))⟩
  · exfalso
    exact hnone c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl hf)))⟩

set_option hygiene false in
macro "free " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    open_k $hp
    refine J.free h k _ _ (P := (s.cpu k).l "p") (by assumption)
      (by simp [view, fRd, inR, $hp:ident, Src.eval, *])
      (by simp [view, mKd, inR, $hp:ident, Src.eval]) ?_
      (by simp [execInstr, Expr.eval]) ?_
    · simp [view, rEd, wEd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident, upd_apply,
        Expr.eval, *]
    · own_close $hp))

theorem J.s476 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 476) : J (step prog s k v) := by
  free hp p476
theorem J.s508 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 508) : J (step prog s k v) := by
  free hp p508

/-! ## The allocator -/

/-- The claim: a pipe that was not live has its maker, alone. -/
theorem J.claim (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hdead : s.g "plive" P = 0) (hfr0 : (view (s.cpu k)).fr = 0)
    (hmk0 : (view (s.cpu k)).mkr = 0)
    (hv : view c' = { view (s.cpu k) with mkr := P })
    (hgg : g' = s.g.set "plive" P 1)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hno : ∀ c, ¬ (view (s.cpu c)).stake P := fun c hs => by
    have := h.live c P hs; omega
  obtain ⟨hctl, hnomk⟩ := h.ctl_of_alone k hP (fun c _ => hno c)
  have hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "closed") → i ≠ P →
      g' w i = s.g w i := by
    intro w i _ hi; rw [hgg]; simp [Store.set_def, hi]
  have hbr : g' "boxr" 0 = s.g "boxr" 0 := by rw [hgg]; simp [Store.set_def]
  have hbw : g' "boxw" 0 = s.g "boxw" 0 := by rw [hgg]; simp [Store.set_def]
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  have hb1 : s.g "boxr" 0 ≠ P := fun e => by
    have := h.boxr (by rw [e]; exact hP); rw [e] at this; omega
  have hb2 : s.g "boxw" 0 ≠ P := fun e => by
    have := h.boxw (by rw [e]; exact hP); rw [e] at this; omega
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2 hw4 (fun _ _ _ => by rw [hbr])
    (fun _ _ _ => by rw [hbw]) (fun q hq hq0 => ?_) (h.others_ctl k g' P hw4 hctl hnomk)
    (fun _ => by rw [hgg]; simp [Store.set_def]) (fun _ hmm => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · rw [hv]
    refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ?_⟩
    simp only
    rw [hmk0]
    exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩
  · exfalso
    have := hmm k
    simp only [upd_same] at this
    rw [hv] at this
    exact this rfl
  · by_cases hck : c = k
    · rw [hck]
      refine ⟨fun c'' hcc hs => ?_, by rw [hbr]; exact hb1, by rw [hbw]; exact hb2⟩
      rw [hvk c'' hcc] at hs
      exact hno c'' hs
    · exfalso
      rw [hvk c hck] at hf
      rcases hf with e | e
      · exact hno c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl e)))⟩
      · exact hno c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr e)))⟩
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hv] at hf; simp only at hf
      rw [hfr0] at hf; exact hP hf.symm
    · rw [hvk c hck] at hf
      exact hno c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl hf)))⟩

/-- The maker's stores of the two counts of ends. -/
theorem J.mkstore (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hmk : (view (s.cpu k)).mkr = P) (hfr0 : (view (s.cpu k)).fr = 0)
    (hv : view c' = view (s.cpu k))
    (hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "closed") → i ≠ P →
      g' w i = s.g w i)
    (hpl : g' "plive" P = s.g "plive" P)
    (hbr : g' "boxr" 0 = s.g "boxr" 0) (hbw : g' "boxw" 0 = s.g "boxw" 0)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hst : (view (s.cpu k)).stake P := ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr hmk)))⟩
  obtain ⟨hno, hb1, hb2⟩ := h.alone k P hP (Or.inr hmk)
  obtain ⟨hctl, hnomk⟩ := h.ctl_of_alone k hP hno
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2 hw4 (fun _ _ _ => by rw [hbr])
    (fun _ _ _ => by rw [hbw]) (fun q _ _ => by rw [hv]; simp)
    (h.others_ctl k g' P hw4 hctl hnomk)
    (fun _ => by rw [hpl]; exact h.live k P hst) (fun _ hmm => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · exfalso
    have := hmm k
    simp only [upd_same] at this
    rw [hv] at this
    exact this hmk
  · by_cases hck : c = k
    · rw [hck]
      refine ⟨fun c'' hcc hs => ?_, by rw [hbr]; exact hb1, by rw [hbw]; exact hb2⟩
      rw [hvk c'' hcc] at hs
      exact hno c'' hcc hs
    · exfalso
      rw [hvk c hck] at hf
      rcases hf with e | e
      · exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl e)))⟩
      · exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr e)))⟩
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hv, hfr0] at hf; exact hP hf.symm
    · rw [hvk c hck] at hf
      exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl hf)))⟩

/-- The maker's last store: the pipe has its two ends, in the maker's
hands, and neither gone. -/
theorem J.mkdone (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hmk : (view (s.cpu k)).mkr = P) (hfr0 : (view (s.cpu k)).fr = 0)
    (hr0 : (view (s.cpu k)).r = 0) (hw0 : (view (s.cpu k)).w = 0) (hcl0 : (view (s.cpu k)).cl = 0)
    (hv : view c' = { view (s.cpu k) with r := P, w := P, mkr := 0 })
    (hgg : g' = s.g.set "closed" P 0)
    (hR1 : s.g "readers" P = 1) (hW1 : s.g "writers" P = 1)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hst : (view (s.cpu k)).stake P := ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr hmk)))⟩
  obtain ⟨hno, hb1, hb2⟩ := h.alone k P hP (Or.inr hmk)
  obtain ⟨hctl, hnomk⟩ := h.ctl_of_alone k hP hno
  have hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "closed") → i ≠ P →
      g' w i = s.g w i := by
    intro w i _ hi; rw [hgg]; simp [Store.set_def, hi]
  have hbr : g' "boxr" 0 = s.g "boxr" 0 := by rw [hgg]; simp [Store.set_def]
  have hbw : g' "boxw" 0 = s.g "boxw" 0 := by rw [hgg]; simp [Store.set_def]
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  have hsum0 : ∀ (f : View → Nat), f (view (s.cpu k)) = 0 →
      (∀ c, c ≠ k → f (view (s.cpu c)) ≠ P) →
      cpuSum s.cpu (fun c => if f (view c) = P then 1 else 0) = 0 := by
    intro f hk hoth
    refine cpuSum_eq_zero (fun c => ?_)
    by_cases hck : c = k
    · rw [hck, hk]; simp [Ne.symm hP]
    · simp [hoth c hck]
  have nr : ∀ c, c ≠ k → (view (s.cpu c)).r ≠ P := fun c hck e => hno c hck ⟨hP, Or.inl e⟩
  have nw : ∀ c, c ≠ k → (view (s.cpu c)).w ≠ P := fun c hck e => hno c hck ⟨hP, Or.inr (Or.inl e)⟩
  have ncl : ∀ c, c ≠ k → (view (s.cpu c)).cl ≠ P := fun c hck e =>
    hno c hck ⟨hP, Or.inr (Or.inr (Or.inl e))⟩
  have hrefs0 : cpuSum s.cpu (fun c => (view c).refs P) = 0 := by
    refine cpuSum_eq_zero (fun c => ?_)
    by_cases hck : c = k
    · rw [hck]; simp [View.refs, hr0, hw0, hcl0, Ne.symm hP]
    · simp [View.refs, nr c hck, nw c hck, ncl c hck]
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2 hw4 (fun _ _ _ => by rw [hbr])
    (fun _ _ _ => by rw [hbw]) (fun q hq hq0 => ?_) (h.others_ctl k g' P hw4 hctl hnomk)
    (fun _ => by rw [hgg]; simpa [Store.set_def] using h.live k P hst) (fun _ _ => ?_)
    (fun c hf => ?_) (fun c hf => ?_)
  · rw [hv]
    simp only
    rw [hr0, hw0, hmk]
    exact ⟨⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩,
      ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩, trivial, trivial,
      ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩⟩
  · have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 : cpuSum (upd s.cpu k c') (fun c => (view c).refs P) + (view (s.cpu k)).refs P =
        cpuSum s.cpu (fun c => (view c).refs P) + (view c').refs P := cpuSum_upd s.cpu k c' _
    have rk : (view (s.cpu k)).refs P = 0 := by simp [View.refs, hr0, hw0, hcl0, Ne.symm hP]
    have rc : (view c').refs P = 2 := by rw [hv]; simp [View.refs, hcl0, Ne.symm hP]
    rw [hsum0 (fun V => V.r) hr0 nr] at c1
    rw [hsum0 (fun V => V.w) hw0 nw] at c2
    rw [hrefs0, rk, rc] at c3
    rw [hv] at c1 c2
    simp only [hr0, hw0, Ne.symm hP, ite_true, ite_false] at c1 c2
    rw [hbr, hbw]
    simp only [hb1, hb2, ite_false]
    rw [hgg]
    simp only [Store.set_def, String.reduceEq, false_and, true_and, and_self, ite_true, ite_false,
      hR1, hW1]
    omega
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hv] at hf; simp only at hf
      rw [hfr0] at hf
      rcases hf with e | e <;> exact hP e.symm
    · rw [hvk c hck] at hf
      rcases hf with e | e
      · exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl e)))⟩
      · exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr e)))⟩
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hv] at hf; simp only at hf
      rw [hfr0] at hf; exact hP hf.symm
    · rw [hvk c hck] at hf
      exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl hf)))⟩

/-! ## The box -/

/-- An end goes into the BOX: its holder has it no more, the box has. -/
theorem J.giveR (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hr : (view (s.cpu k)).r = P) (hfr0 : (view (s.cpu k)).fr = 0)
    (hmk0 : (view (s.cpu k)).mkr = 0) (hb0 : s.g "boxr" 0 = 0)
    (hv : view c' = { view (s.cpu k) with r := 0 })
    (hgg : g' = s.g.set "boxr" 0 P)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hst : (view (s.cpu k)).stake P := ⟨hP, Or.inl hr⟩
  have hgw : ∀ w i, w ≠ "boxr" → g' w i = s.g w i := by
    intro w i hw; rw [hgg]; simp [Store.set_def, hw]
  have hgb : g' "boxr" 0 = P := by rw [hgg]; simp [Store.set_def]
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2
    (fun w i hw _ => hgw w i (by rcases hw with e | e | e | e <;> rw [e] <;> decide))
    (fun q hq hq0 => ?_) (fun q hq hq0 => ?_) (fun q hq hq0 => ?_)
    (h.others_same k g' (fun w i hw => hgw w i (by rcases hw with e | e <;> rw [e] <;> decide)))
    (fun _ => by rw [hgw _ _ (by decide)]; exact h.live k P hst)
    (fun _ hmm => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · first
      | (rw [hgb, hb0]; exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩)
      | rw [hgw _ _ (by decide)]
  · first
      | (rw [hgb, hb0]; exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩)
      | rw [hgw _ _ (by decide)]
  · rw [hv]
    simp only
    rw [hr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first | trivial | exact Iff.rfl | exact ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩
  · have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c => by
      by_cases hck : c = k
      · rw [hck, hmk0]; exact Ne.symm hP
      · have := hmm c; rwa [hvk c hck] at this
    have hl' : s.g "plive" P = 1 := h.live k P hst
    have e1 := h.cntR P hP hl' hmm'
    have e2 := h.cntW P hP hl' hmm'
    have e3 := h.cntC P hP hl' hmm'
    have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 : cpuSum (upd s.cpu k c') (fun c => (view c).refs P) + (view (s.cpu k)).refs P =
        cpuSum s.cpu (fun c => (view c).refs P) + (view c').refs P := cpuSum_upd s.cpu k c' _
    have rr : (view (s.cpu k)).refs P = (view c').refs P + 1 := by
      rw [hv]; simp only [View.refs, hr, Ne.symm hP, ite_false, ↓reduceIte] <;> omega
    rw [hv] at c1 c2
    simp only [hr, Ne.symm hP, ite_false, ↓reduceIte] at c1 c2
    rw [hgb, hgw "readers" _ (by decide), hgw "writers" _ (by decide), hgw "closed" _ (by decide),
      hgw "boxw" _ (by decide)]
    rw [hb0] at e1 e3
    simp only [Ne.symm hP, ite_false, ↓reduceIte] at e1 e2 e3 ⊢
    omega
  · exfalso
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hf; rw [hv] at hf; simp only at hf
      rw [hfr0, hmk0] at hf
      rcases hf with e | e <;> exact hP e.symm
    · rw [hvk c hck] at hf
      exact (h.alone c P hP hf).1 k (Ne.symm hck) hst
  · exfalso
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hf; rw [hv] at hf; simp only at hf
      rw [hfr0] at hf; exact hP hf.symm
    · rw [hvk c hck] at hf
      exact (h.alone c P hP (Or.inl hf)).1 k (Ne.symm hck) hst

/-- An end comes out of the BOX. -/
theorem J.takeR (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hbx : s.g "boxr" 0 = P) (hr0 : (view (s.cpu k)).r = 0)
    (hv : view c' = { view (s.cpu k) with r := P })
    (hgg : g' = s.g.set "boxr" 0 0)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hgw : ∀ w i, w ≠ "boxr" → g' w i = s.g w i := by
    intro w i hw; rw [hgg]; simp [Store.set_def, hw]
  have hgb : g' "boxr" 0 = 0 := by rw [hgg]; simp [Store.set_def]
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  have hl' : s.g "plive" P = 1 := by
    have := h.boxr (by rw [hbx]; exact hP); rwa [hbx] at this
  have hold : ∀ c, (view (upd s.cpu k c' c)).fr = P ∨ (view (upd s.cpu k c' c)).mkr = P →
      (view (s.cpu c)).fr = P ∨ (view (s.cpu c)).mkr = P := by
    intro c hf
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hf; rw [hv] at hf; exact hf
    · rwa [hvk c hck] at hf
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2
    (fun w i hw _ => hgw w i (by rcases hw with e | e | e | e <;> rw [e] <;> decide))
    (fun q hq hq0 => ?_) (fun q hq hq0 => ?_) (fun q hq hq0 => ?_)
    (h.others_same k g' (fun w i hw => hgw w i (by rcases hw with e | e <;> rw [e] <;> decide)))
    (fun _ => by rw [hgw _ _ (by decide)]; exact hl')
    (fun _ hmm => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · first
      | (rw [hgb, hbx]; exact ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩)
      | rw [hgw _ _ (by decide)]
  · first
      | (rw [hgb, hbx]; exact ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩)
      | rw [hgw _ _ (by decide)]
  · rw [hv]
    simp only
    rw [hr0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first | trivial | exact Iff.rfl | exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩
  · have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c e =>
      (h.alone c P hP (Or.inr e)).2.1 hbx
    have e1 := h.cntR P hP hl' hmm'
    have e2 := h.cntW P hP hl' hmm'
    have e3 := h.cntC P hP hl' hmm'
    have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 : cpuSum (upd s.cpu k c') (fun c => (view c).refs P) + (view (s.cpu k)).refs P =
        cpuSum s.cpu (fun c => (view c).refs P) + (view c').refs P := cpuSum_upd s.cpu k c' _
    have rr : (view c').refs P = (view (s.cpu k)).refs P + 1 := by
      rw [hv]; simp only [View.refs, hr0, Ne.symm hP, ite_false, ↓reduceIte] <;> omega
    rw [hv] at c1 c2
    simp only [hr0, Ne.symm hP, ite_false, ↓reduceIte] at c1 c2
    rw [hgb, hgw "readers" _ (by decide), hgw "writers" _ (by decide), hgw "closed" _ (by decide),
      hgw "boxw" _ (by decide)]
    rw [hbx] at e1 e3
    simp only [Ne.symm hP, ite_false, ↓reduceIte] at e1 e2 e3 ⊢
    omega
  · exact absurd hbx (h.alone c P hP (hold c hf)).2.1
  · exact absurd hbx (h.alone c P hP (hold c (Or.inl hf))).2.1

/-- An end goes into the BOX: its holder has it no more, the box has. -/
theorem J.giveW (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hr : (view (s.cpu k)).w = P) (hfr0 : (view (s.cpu k)).fr = 0)
    (hmk0 : (view (s.cpu k)).mkr = 0) (hb0 : s.g "boxw" 0 = 0)
    (hv : view c' = { view (s.cpu k) with w := 0 })
    (hgg : g' = s.g.set "boxw" 0 P)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hst : (view (s.cpu k)).stake P := ⟨hP, Or.inr (Or.inl hr)⟩
  have hgw : ∀ w i, w ≠ "boxw" → g' w i = s.g w i := by
    intro w i hw; rw [hgg]; simp [Store.set_def, hw]
  have hgb : g' "boxw" 0 = P := by rw [hgg]; simp [Store.set_def]
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2
    (fun w i hw _ => hgw w i (by rcases hw with e | e | e | e <;> rw [e] <;> decide))
    (fun q hq hq0 => ?_) (fun q hq hq0 => ?_) (fun q hq hq0 => ?_)
    (h.others_same k g' (fun w i hw => hgw w i (by rcases hw with e | e <;> rw [e] <;> decide)))
    (fun _ => by rw [hgw _ _ (by decide)]; exact h.live k P hst)
    (fun _ hmm => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · first
      | (rw [hgb, hb0]; exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩)
      | rw [hgw _ _ (by decide)]
  · first
      | (rw [hgb, hb0]; exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩)
      | rw [hgw _ _ (by decide)]
  · rw [hv]
    simp only
    rw [hr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first | trivial | exact Iff.rfl | exact ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩
  · have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c => by
      by_cases hck : c = k
      · rw [hck, hmk0]; exact Ne.symm hP
      · have := hmm c; rwa [hvk c hck] at this
    have hl' : s.g "plive" P = 1 := h.live k P hst
    have e1 := h.cntR P hP hl' hmm'
    have e2 := h.cntW P hP hl' hmm'
    have e3 := h.cntC P hP hl' hmm'
    have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 : cpuSum (upd s.cpu k c') (fun c => (view c).refs P) + (view (s.cpu k)).refs P =
        cpuSum s.cpu (fun c => (view c).refs P) + (view c').refs P := cpuSum_upd s.cpu k c' _
    have rr : (view (s.cpu k)).refs P = (view c').refs P + 1 := by
      rw [hv]; simp only [View.refs, hr, Ne.symm hP, ite_false, ↓reduceIte] <;> omega
    rw [hv] at c1 c2
    simp only [hr, Ne.symm hP, ite_false, ↓reduceIte] at c1 c2
    rw [hgb, hgw "readers" _ (by decide), hgw "writers" _ (by decide), hgw "closed" _ (by decide),
      hgw "boxr" _ (by decide)]
    rw [hb0] at e2 e3
    simp only [Ne.symm hP, ite_false, ↓reduceIte] at e1 e2 e3 ⊢
    omega
  · exfalso
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hf; rw [hv] at hf; simp only at hf
      rw [hfr0, hmk0] at hf
      rcases hf with e | e <;> exact hP e.symm
    · rw [hvk c hck] at hf
      exact (h.alone c P hP hf).1 k (Ne.symm hck) hst
  · exfalso
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hf; rw [hv] at hf; simp only at hf
      rw [hfr0] at hf; exact hP hf.symm
    · rw [hvk c hck] at hf
      exact (h.alone c P hP (Or.inl hf)).1 k (Ne.symm hck) hst

/-- An end comes out of the BOX. -/
theorem J.takeW (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hbx : s.g "boxw" 0 = P) (hr0 : (view (s.cpu k)).w = 0)
    (hv : view c' = { view (s.cpu k) with w := P })
    (hgg : g' = s.g.set "boxw" 0 0)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hgw : ∀ w i, w ≠ "boxw" → g' w i = s.g w i := by
    intro w i hw; rw [hgg]; simp [Store.set_def, hw]
  have hgb : g' "boxw" 0 = 0 := by rw [hgg]; simp [Store.set_def]
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  have hl' : s.g "plive" P = 1 := by
    have := h.boxw (by rw [hbx]; exact hP); rwa [hbx] at this
  have hold : ∀ c, (view (upd s.cpu k c' c)).fr = P ∨ (view (upd s.cpu k c' c)).mkr = P →
      (view (s.cpu c)).fr = P ∨ (view (s.cpu c)).mkr = P := by
    intro c hf
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hf; rw [hv] at hf; exact hf
    · rwa [hvk c hck] at hf
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2
    (fun w i hw _ => hgw w i (by rcases hw with e | e | e | e <;> rw [e] <;> decide))
    (fun q hq hq0 => ?_) (fun q hq hq0 => ?_) (fun q hq hq0 => ?_)
    (h.others_same k g' (fun w i hw => hgw w i (by rcases hw with e | e <;> rw [e] <;> decide)))
    (fun _ => by rw [hgw _ _ (by decide)]; exact hl')
    (fun _ hmm => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · first
      | (rw [hgb, hbx]; exact ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩)
      | rw [hgw _ _ (by decide)]
  · first
      | (rw [hgb, hbx]; exact ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩)
      | rw [hgw _ _ (by decide)]
  · rw [hv]
    simp only
    rw [hr0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first | trivial | exact Iff.rfl | exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩
  · have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c e =>
      (h.alone c P hP (Or.inr e)).2.2 hbx
    have e1 := h.cntR P hP hl' hmm'
    have e2 := h.cntW P hP hl' hmm'
    have e3 := h.cntC P hP hl' hmm'
    have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 : cpuSum (upd s.cpu k c') (fun c => (view c).refs P) + (view (s.cpu k)).refs P =
        cpuSum s.cpu (fun c => (view c).refs P) + (view c').refs P := cpuSum_upd s.cpu k c' _
    have rr : (view c').refs P = (view (s.cpu k)).refs P + 1 := by
      rw [hv]; simp only [View.refs, hr0, Ne.symm hP, ite_false, ↓reduceIte] <;> omega
    rw [hv] at c1 c2
    simp only [hr0, Ne.symm hP, ite_false, ↓reduceIte] at c1 c2
    rw [hgb, hgw "readers" _ (by decide), hgw "writers" _ (by decide), hgw "closed" _ (by decide),
      hgw "boxr" _ (by decide)]
    rw [hbx] at e2 e3
    simp only [Ne.symm hP, ite_false, ↓reduceIte] at e1 e2 e3 ⊢
    omega
  · exact absurd hbx (h.alone c P hP (hold c hf)).2.2
  · exact absurd hbx (h.alone c P hP (hold c (Or.inl hf))).2.2

/-! ## Their instructions -/

theorem J.same3 (h : J s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hv : view c' = view (s.cpu k))
    (hw : ∀ w i, lifeWord w = true → g' w i = s.g w i)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } :=
  h.same k c' g' hv hw hown.1 hown.2.1 hown.2.2

theorem J.s8 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 8) : J (step prog s k v) := by
  stepk hp p8
  by_cases hd : s.g "plive" ((s.cpu k).l "np") = 0
  · refine h.claim k _ _ (P := (s.cpu k).l "np") (by assumption) hd (by vw hp) (by vw hp) ?_
      (by simp [execInstr, Expr.eval, hd]) ?_
    · vw hp
    · own_close hp
  · refine h.same3 k _ _ ?_ (by intro w i _; simp [execInstr, Expr.eval, hd]) ?_
    · vw hp
    · own_close hp

theorem J.s16 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 16) : J (step prog s k v) := by
  stepk hp p16
  refine h.mkstore k _ _ (P := (s.cpu k).l "np") (by assumption) (by vw hp) (by vw hp) (by vw hp)
    (by intro w i _ hi; simp [execInstr, Store.set_def, Expr.eval, hi])
    (by simp [execInstr, Store.set_def, Expr.eval]) (by simp [execInstr, Store.set_def, Expr.eval])
    (by simp [execInstr, Store.set_def, Expr.eval]) ?_
  own_close hp

theorem J.s17 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 17) : J (step prog s k v) := by
  stepk hp p17
  refine h.mkstore k _ _ (P := (s.cpu k).l "np") (by assumption) (by vw hp) (by vw hp) (by vw hp)
    (by intro w i _ hi; simp [execInstr, Store.set_def, Expr.eval, hi])
    (by simp [execInstr, Store.set_def, Expr.eval]) (by simp [execInstr, Store.set_def, Expr.eval])
    (by simp [execInstr, Store.set_def, Expr.eval]) ?_
  own_close hp

theorem J.s18 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 18) : J (step prog s k v) := by
  stepk hp p18
  refine h.mkdone k _ _ (P := (s.cpu k).l "np") (by assumption) (by vw hp) (by vw hp) (by vw hp)
    (by vw hp) (by vw hp) ?_ (by simp [execInstr, Expr.eval]) (by assumption) (by assumption) ?_
  · vw hp
  · own_close hp

theorem J.s28 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 28) : J (step prog s k v) := by
  stepk hp p28
  by_cases hb : s.g "boxr" 0 = 0
  · refine h.giveR k _ _ (P := (s.cpu k).l "re") (by assumption) (by vw hp) (by vw hp) (by vw hp) hb
      ?_ (by simp [execInstr, Expr.eval, hb]) ?_
    · vw hp
    · own_close hp
  · refine h.same3 k _ _ ?_ (by intro w i _; simp [execInstr, Expr.eval, hb]) ?_
    · vw hp
    · own_close hp

theorem J.s41 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 41) : J (step prog s k v) := by
  stepk hp p41
  by_cases hb : s.g "boxw" 0 = 0
  · refine h.giveW k _ _ (P := (s.cpu k).l "we") (by assumption) (by vw hp) (by vw hp) (by vw hp) hb
      ?_ (by simp [execInstr, Expr.eval, hb]) ?_
    · vw hp
    · own_close hp
  · refine h.same3 k _ _ ?_ (by intro w i _; simp [execInstr, Expr.eval, hb]) ?_
    · vw hp
    · own_close hp

theorem J.s36 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 36) : J (step prog s k v) := by
  stepk hp p36
  by_cases hb : s.g "boxr" 0 = 0
  · refine h.same3 k _ _ ?_ ?_ ?_
    · vw hp
    · intro w i _
      by_cases e : w = "boxr" ∧ i = 0
      · rw [e.1, e.2]; simp [execInstr, Expr.eval, Store.set_def, hb]
      · simp [execInstr, Expr.eval, Store.set_def, e]
    · own_close hp
  · refine h.takeR k _ _ (P := s.g "boxr" 0) hb rfl (by vw hp) ?_ (by simp [execInstr, Expr.eval]) ?_
    · vw hp
    · own_close hp

theorem J.s49 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49) : J (step prog s k v) := by
  stepk hp p49
  by_cases hb : s.g "boxw" 0 = 0
  · refine h.same3 k _ _ ?_ ?_ ?_
    · vw hp
    · intro w i _
      by_cases e : w = "boxw" ∧ i = 0
      · rw [e.1, e.2]; simp [execInstr, Expr.eval, Store.set_def, hb]
      · simp [execInstr, Expr.eval, Store.set_def, e]
    · own_close hp
  · refine h.takeW k _ _ (P := s.g "boxw" 0) hb rfl (by vw hp) ?_ (by simp [execInstr, Expr.eval]) ?_
    · vw hp
    · own_close hp

end Files.Pipe2
