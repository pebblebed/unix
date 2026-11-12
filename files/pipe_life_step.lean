-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_life

/-!
# files/pipe_life_step.lean

The steps of files/pipe_life.lean's invariant `J` that its table does
not cover, the 84 of `special2`, a lemma each (`J.s5` ...).
files/pipe_safe.lean puts them together.

* 62 instructions that write none of the lifetime's words and leave
  their CPU's view as it was (an assignment or a test that moves a
  role from one local to another, a load of a count under the lock):
  `J.k1`, closed by one macro with the CPU's own facts opened at the
  pc.
* The closer's two verdicts in each copy (`J.s229`, `J.s252`,
  `J.s286`, `J.s309`): having read the three counts zero under the
  lock, it is the one who frees, alone with the pipe (`J.verdict`).
* The releases after which a closer that does not free has nothing of
  the pipe (`J.drop`: 255, 312).
* The stores of a count under the lock (`J.recount`: an end's count
  down, the pin up, the pin down), which need the lock's mutual
  exclusion (files/pipe_lock.lean's `Inv`).
* The free (`J.free`: 258, 315).
* The allocator: its claim of a pipe that is not live (`J.claim`: 8),
  its stores of the two counts (`J.mkstore`: 12, 13) and its last
  store, after which the pipe has two ends in the maker's hands
  (`J.mkdone`: 14).
* The box: an end given to it (`J.giveR`, `J.giveW`: 26, 39) and
  taken from it (`J.takeR`, `J.takeW`: 34, 47).

`J.change` is the lemma they go through: a step that changes one
pipe's roles or counts keeps the invariant if its clauses hold of
that pipe afterwards.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-! ## The instructions with a case of their own -/

set_option maxRecDepth 100000 in
theorem p5 : prog[5]? = some (.br (.and (.eq (.var "re") (.lit 0)) (.eq (.var "we") (.lit 0))) 23) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p7 : prog[7]? = some (.br (.ne (.var "np") (.lit 0)) 20) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p8 : prog[8]? = some (.cas "ok" (Ref.at "plive" (.var "np")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p9 : prog[9]? = some (.br (.eq (.var "ok") (.lit 0)) 18) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p12 : prog[12]? = some (.store (Ref.at "readers" (.var "np")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p13 : prog[13]? = some (.store (Ref.at "writers" (.var "np")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p14 : prog[14]? = some (.store (Ref.at "pins" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p18 : prog[18]? = some (.assign "np" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p20 : prog[20]? = some (.assign "re" (.var "np")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p21 : prog[21]? = some (.assign "we" (.var "np")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p25 : prog[25]? = some (.br (.ne (.var "re") (.lit 0)) 31) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p26 : prog[26]? = some (.cas "bx" (Ref.scalar "boxr") (.lit 0) (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p27 : prog[27]? = some (.br (.eq (.var "bx") (.lit 0)) 30) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p28 : prog[28]? = some (.assign "re" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p33 : prog[33]? = some (.br (.eq (.var "re") (.lit 0)) 36) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p34 : prog[34]? = some (.xchg "re" (Ref.scalar "boxr") (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p38 : prog[38]? = some (.br (.ne (.var "we") (.lit 0)) 44) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p39 : prog[39]? = some (.cas "bx" (Ref.scalar "boxw") (.lit 0) (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p40 : prog[40]? = some (.br (.eq (.var "bx") (.lit 0)) 43) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p41 : prog[41]? = some (.assign "we" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p46 : prog[46]? = some (.br (.eq (.var "we") (.lit 0)) 49) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p47 : prog[47]? = some (.xchg "we" (Ref.scalar "boxw") (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p51 : prog[51]? = some (.br (.ne (.var "re") (.lit 0)) 115) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p52 : prog[52]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p117 : prog[117]? = some (.br (.ne (.var "we") (.lit 0)) 204) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p118 : prog[118]? = some (.assign "p" (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p206 : prog[206]? = some (.br (.ne (.var "re") (.lit 0)) 261) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p207 : prog[207]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p208 : prog[208]? = some (.assign "re" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p209 : prog[209]? = some (.assign "rdr" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p219 : prog[219]? = some (.br (.ne (.var "rdr") (.lit 0)) 223) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p220 : prog[220]? = some (.load "e" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p221 : prog[221]? = some (.store (Ref.at "readers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p225 : prog[225]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p226 : prog[226]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p227 : prog[227]? = some (.load "pn" (Ref.at "pins" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p228 : prog[228]? = some (.assign "last" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p229 : prog[229]? = some (.br (.and (.eq (.var "rd") (.lit 0)) (.and (.eq (.var "wr") (.lit 0)) (.eq (.var "pn") (.lit 0)))) 232) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p230 : prog[230]? = some (.assign "last" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p231 : prog[231]? = some (.jmp 233) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p232 : prog[232]? = some (.store (Ref.at "pins" (.var "p")) (.add (.var "pn") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p234 : prog[234]? = some (.br (.eq (.var "last") (.lit 0)) 257) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p235 : prog[235]? = some (.br (.ne (.var "rdr") (.lit 0)) 238) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p248 : prog[248]? = some (.load "pn" (Ref.at "pins" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p249 : prog[249]? = some (.store (Ref.at "pins" (.var "p")) (.sub (.var "pn") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p250 : prog[250]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p251 : prog[251]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p252 : prog[252]? = some (.br (.and (.eq (.var "rd") (.lit 0)) (.and (.eq (.var "wr") (.lit 0)) (.eq (.var "pn") (.lit 1)))) 255) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p253 : prog[253]? = some (.assign "last" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p254 : prog[254]? = some (.jmp 255) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p255 : prog[255]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p257 : prog[257]? = some (.br (.ne (.var "last") (.lit 0)) 260) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p258 : prog[258]? = some (.xchg "_" (Ref.at "plive" (.var "p")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p263 : prog[263]? = some (.br (.ne (.var "we") (.lit 0)) 318) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p264 : prog[264]? = some (.assign "p" (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p265 : prog[265]? = some (.assign "we" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p266 : prog[266]? = some (.assign "rdr" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p276 : prog[276]? = some (.br (.ne (.var "rdr") (.lit 0)) 280) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p280 : prog[280]? = some (.load "e" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p281 : prog[281]? = some (.store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p282 : prog[282]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p283 : prog[283]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p284 : prog[284]? = some (.load "pn" (Ref.at "pins" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p285 : prog[285]? = some (.assign "last" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p286 : prog[286]? = some (.br (.and (.eq (.var "rd") (.lit 0)) (.and (.eq (.var "wr") (.lit 0)) (.eq (.var "pn") (.lit 0)))) 289) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p287 : prog[287]? = some (.assign "last" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p288 : prog[288]? = some (.jmp 290) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p289 : prog[289]? = some (.store (Ref.at "pins" (.var "p")) (.add (.var "pn") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p291 : prog[291]? = some (.br (.eq (.var "last") (.lit 0)) 314) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p292 : prog[292]? = some (.br (.ne (.var "rdr") (.lit 0)) 295) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p305 : prog[305]? = some (.load "pn" (Ref.at "pins" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p306 : prog[306]? = some (.store (Ref.at "pins" (.var "p")) (.sub (.var "pn") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p307 : prog[307]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p308 : prog[308]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p309 : prog[309]? = some (.br (.and (.eq (.var "rd") (.lit 0)) (.and (.eq (.var "wr") (.lit 0)) (.eq (.var "pn") (.lit 1)))) 312) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p310 : prog[310]? = some (.assign "last" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p311 : prog[311]? = some (.jmp 312) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p312 : prog[312]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p314 : prog[314]? = some (.br (.ne (.var "last") (.lit 0)) 317) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p315 : prog[315]? = some (.xchg "_" (Ref.at "plive" (.var "p")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p320 : prog[320]? = some (.br (.ne (.var "re") (.lit 0)) 342) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p321 : prog[321]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p343 : prog[343]? = some (.br (.ne (.var "we") (.lit 0)) 365) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem p344 : prog[344]? = some (.assign "p" (.var "we")) := by rw [prog_eq]; rfl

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
    ((inR [(221, 221)] c.pc = true → c.l "e" = g "readers" (c.l "p")) ∧
     (inR [(281, 281)] c.pc = true → c.l "e" = g "writers" (c.l "p")) ∧
     (inR [(226, 232), (251, 252)] c.pc = true → c.l "rd" = g "readers" (c.l "p")) ∧
     (inR [(283, 289), (308, 309)] c.pc = true → c.l "rd" = g "readers" (c.l "p")) ∧
     (inR [(227, 232), (252, 252)] c.pc = true → c.l "wr" = g "writers" (c.l "p")) ∧
     (inR [(284, 289), (309, 309)] c.pc = true → c.l "wr" = g "writers" (c.l "p")) ∧
     (inR [(228, 232), (249, 249)] c.pc = true → c.l "pn" = g "pins" (c.l "p")) ∧
     (inR [(285, 289), (306, 306)] c.pc = true → c.l "pn" = g "pins" (c.l "p")) ∧
     (inR [(250, 252)] c.pc = true → c.l "pn" = g "pins" (c.l "p") + 1) ∧
     (inR [(307, 309)] c.pc = true → c.l "pn" = g "pins" (c.l "p") + 1)) := by
  simp [GlobOK, gfacts]

set_option hygiene false in
/-- `k`'s own facts at the pc `hp` names, each reduced to what it says
there. -/
macro "open_k " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ := h.loc k
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := (globOK_def _ _).1 (h.glob k)
    obtain ⟨m1, m2⟩ := h.mkc k
    simp only [$hp:ident, re0Pc, we0Pc, rdPc, wrPc, renzPc, wenzPc, npnzPc, pnzPc, rdr1Pc, rdr0Pc,
      last0Pc, last1Pc, last01Pc, dead2Pc, mkRPc, mkWPc, inR, List.any_cons, List.any_nil,
      Nat.reduceLeDiff, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.or_false,
      Bool.or_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.true_or,
      Bool.false_eq_true, true_implies, false_implies]
      at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 m1 m2))

set_option hygiene false in
/-- `LocOK`, `GlobOK` and `MkOK` of the post-state, with `k`'s facts
open. -/
macro "own_close " hp:ident : tactic =>
  `(tactic| (
    refine ⟨?_, ?_, ?_⟩
    · constructor <;>
        simp [execInstr, $hp:ident, re0Pc, we0Pc, rdPc, wrPc, renzPc, wenzPc, npnzPc, pnzPc, rdr1Pc,
          rdr0Pc, last0Pc, last1Pc, last01Pc, dead2Pc, inR, upd_apply, Expr.eval, Cond.eval,
          Store.set_def, *] <;> omega
    · rw [globOK_def]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, *] <;> omega
    · constructor <;>
        simp [execInstr, $hp:ident, mkRPc, mkWPc, inR, upd_apply, Expr.eval, Cond.eval,
          Store.set_def, *] <;> omega))

set_option hygiene false in
macro "k1_close " hp:ident : tactic =>
  `(tactic| (
    refine ⟨?_, ?_⟩
    · simp [view, rEd, wEd, pNd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident, upd_apply,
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
theorem J.s18 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 18) : J (step prog s k v) := by
  k1 hp p18
theorem J.s20 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 20) : J (step prog s k v) := by
  k1 hp p20
theorem J.s21 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 21) : J (step prog s k v) := by
  k1 hp p21
theorem J.s25 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25) : J (step prog s k v) := by
  k1b hp p25 ((s.cpu k).l "re" ≠ 0)
theorem J.s27 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 27) : J (step prog s k v) := by
  k1b hp p27 ((s.cpu k).l "bx" = 0)
theorem J.s28 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 28) : J (step prog s k v) := by
  k1 hp p28
theorem J.s33 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 33) : J (step prog s k v) := by
  k1b hp p33 ((s.cpu k).l "re" = 0)
theorem J.s38 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 38) : J (step prog s k v) := by
  k1b hp p38 ((s.cpu k).l "we" ≠ 0)
theorem J.s40 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 40) : J (step prog s k v) := by
  k1b hp p40 ((s.cpu k).l "bx" = 0)
theorem J.s41 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 41) : J (step prog s k v) := by
  k1 hp p41
theorem J.s46 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 46) : J (step prog s k v) := by
  k1b hp p46 ((s.cpu k).l "we" = 0)
theorem J.s51 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 51) : J (step prog s k v) := by
  k1b hp p51 ((s.cpu k).l "re" ≠ 0)
theorem J.s52 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 52) : J (step prog s k v) := by
  k1 hp p52
theorem J.s117 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 117) : J (step prog s k v) := by
  k1b hp p117 ((s.cpu k).l "we" ≠ 0)
theorem J.s118 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 118) : J (step prog s k v) := by
  k1 hp p118
theorem J.s206 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 206) : J (step prog s k v) := by
  k1b hp p206 ((s.cpu k).l "re" ≠ 0)
theorem J.s207 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 207) : J (step prog s k v) := by
  k1 hp p207
theorem J.s208 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 208) : J (step prog s k v) := by
  k1 hp p208
theorem J.s209 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 209) : J (step prog s k v) := by
  k1 hp p209
theorem J.s219 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 219) : J (step prog s k v) := by
  k1b hp p219 ((s.cpu k).l "rdr" ≠ 0)
theorem J.s220 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 220) : J (step prog s k v) := by
  k1 hp p220
theorem J.s225 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 225) : J (step prog s k v) := by
  k1 hp p225
theorem J.s226 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 226) : J (step prog s k v) := by
  k1 hp p226
theorem J.s227 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 227) : J (step prog s k v) := by
  k1 hp p227
theorem J.s228 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 228) : J (step prog s k v) := by
  k1 hp p228
theorem J.s230 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 230) : J (step prog s k v) := by
  k1 hp p230
theorem J.s231 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 231) : J (step prog s k v) := by
  k1 hp p231
theorem J.s234 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 234) : J (step prog s k v) := by
  k1b hp p234 ((s.cpu k).l "last" = 0)
theorem J.s235 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 235) : J (step prog s k v) := by
  k1b hp p235 ((s.cpu k).l "rdr" ≠ 0)
theorem J.s248 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 248) : J (step prog s k v) := by
  k1 hp p248
theorem J.s250 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 250) : J (step prog s k v) := by
  k1 hp p250
theorem J.s251 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 251) : J (step prog s k v) := by
  k1 hp p251
theorem J.s253 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 253) : J (step prog s k v) := by
  k1 hp p253
theorem J.s254 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 254) : J (step prog s k v) := by
  k1 hp p254
theorem J.s257 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 257) : J (step prog s k v) := by
  k1b hp p257 ((s.cpu k).l "last" ≠ 0)
theorem J.s263 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 263) : J (step prog s k v) := by
  k1b hp p263 ((s.cpu k).l "we" ≠ 0)
theorem J.s264 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 264) : J (step prog s k v) := by
  k1 hp p264
theorem J.s265 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 265) : J (step prog s k v) := by
  k1 hp p265
theorem J.s266 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 266) : J (step prog s k v) := by
  k1 hp p266
theorem J.s276 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 276) : J (step prog s k v) := by
  k1b hp p276 ((s.cpu k).l "rdr" ≠ 0)
theorem J.s280 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 280) : J (step prog s k v) := by
  k1 hp p280
theorem J.s282 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 282) : J (step prog s k v) := by
  k1 hp p282
theorem J.s283 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 283) : J (step prog s k v) := by
  k1 hp p283
theorem J.s284 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 284) : J (step prog s k v) := by
  k1 hp p284
theorem J.s285 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 285) : J (step prog s k v) := by
  k1 hp p285
theorem J.s287 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 287) : J (step prog s k v) := by
  k1 hp p287
theorem J.s288 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 288) : J (step prog s k v) := by
  k1 hp p288
theorem J.s291 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 291) : J (step prog s k v) := by
  k1b hp p291 ((s.cpu k).l "last" = 0)
theorem J.s292 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 292) : J (step prog s k v) := by
  k1b hp p292 ((s.cpu k).l "rdr" ≠ 0)
theorem J.s305 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 305) : J (step prog s k v) := by
  k1 hp p305
theorem J.s307 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 307) : J (step prog s k v) := by
  k1 hp p307
theorem J.s308 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 308) : J (step prog s k v) := by
  k1 hp p308
theorem J.s310 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 310) : J (step prog s k v) := by
  k1 hp p310
theorem J.s311 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 311) : J (step prog s k v) := by
  k1 hp p311
theorem J.s314 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 314) : J (step prog s k v) := by
  k1b hp p314 ((s.cpu k).l "last" ≠ 0)
theorem J.s320 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 320) : J (step prog s k v) := by
  k1b hp p320 ((s.cpu k).l "re" ≠ 0)
theorem J.s321 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 321) : J (step prog s k v) := by
  k1 hp p321
theorem J.s343 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 343) : J (step prog s k v) := by
  k1b hp p343 ((s.cpu k).l "we" ≠ 0)
theorem J.s344 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 344) : J (step prog s k v) := by
  k1 hp p344

/-! ## A step that changes one pipe's roles or counts -/

/-- 1 if `x` is `p`. -/
def ind (x p : Nat) : Nat := if x = p then 1 else 0

theorem ind_congr {a b q : Nat} (h : a = q ↔ b = q) : ind a q = ind b q := by
  unfold ind
  by_cases ha : a = q
  · simp [ha, h.1 ha]
  · have hb : ¬ b = q := fun e => ha (h.2 e)
    simp [ha, hb]

theorem gfacts_words : ∀ t ∈ gfacts, t.w = "readers" ∨ t.w = "writers" ∨ t.w = "pins" := by decide

theorem mk_of_mkR {c : Cpu} (h : mkRPc c.pc = true) : (view c).mkr = c.l "np" := by
  have : c.pc = 13 ∨ c.pc = 14 := by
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
    (hw : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "pins") → i ≠ P →
      g' w i = s.g w i)
    (hctl : ∀ c, c ≠ k → ∀ t ∈ gfacts, inR t.rng (s.cpu c).pc = true → (s.cpu c).l "p" ≠ P)
    (hnomk : ∀ c, c ≠ k → (view (s.cpu c)).mkr ≠ P) :
    ∀ c, c ≠ k → GlobOK g' (s.cpu c) ∧ MkOK g' (s.cpu c) := by
  intro c hck
  refine ⟨fun t ht hrr => ?_, fun hh => ?_, fun hh => ?_⟩
  · have hne := hctl c hck t ht hrr
    rw [hw _ _ (by rcases gfacts_words t ht with e | e | e <;> simp [e]) hne]
    exact h.glob c t ht hrr
  · have hne : (s.cpu c).l "np" ≠ P := fun e => hnomk c hck (by rw [mk_of_mkR hh, e])
    rw [hw _ _ (Or.inr (Or.inl rfl)) hne]; exact (h.mkc c).rd hh
  · have hne : (s.cpu c).l "np" ≠ P := fun e => hnomk c hck (by rw [mk_of_mkW hh, e])
    rw [hw _ _ (Or.inr (Or.inr (Or.inl rfl))) hne]; exact (h.mkc c).wr hh

/-- And a step that changes no count at all. -/
theorem J.others_same (h : J s) (k : Fin n) (g' : Store)
    (hw : ∀ w i, (w = "readers" ∨ w = "writers" ∨ w = "pins") → g' w i = s.g w i) :
    ∀ c, c ≠ k → GlobOK g' (s.cpu c) ∧ MkOK g' (s.cpu c) := by
  intro c _
  refine ⟨fun t ht hrr => ?_, fun hh => ?_, fun hh => ?_⟩
  · rw [hw _ _ (gfacts_words t ht)]; exact h.glob c t ht hrr
  · rw [hw _ _ (Or.inl rfl)]; exact (h.mkc c).rd hh
  · rw [hw _ _ (Or.inr (Or.inl rfl))]; exact (h.mkc c).wr hh

/-- **One pipe's change.** A step of `k` that changes the lifetime's
words and its own roles for the pipe `P` only keeps the invariant if
the invariant's clauses hold of `P` afterwards: every other pipe's
are carried over. -/
theorem J.change (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) (P : Nat)
    (hl : LocOK c') (hg : GlobOK g' c') (hm : MkOK g' c')
    (hw : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "pins") → i ≠ P →
      g' w i = s.g w i)
    (hbr : ∀ q, q ≠ P → q ≠ 0 → (g' "boxr" 0 = q ↔ s.g "boxr" 0 = q))
    (hbw : ∀ q, q ≠ P → q ≠ 0 → (g' "boxw" 0 = q ↔ s.g "boxw" 0 = q))
    (hvq : ∀ q, q ≠ P → q ≠ 0 →
      ((view c').r = q ↔ (view (s.cpu k)).r = q) ∧ ((view c').w = q ↔ (view (s.cpu k)).w = q) ∧
      ((view c').pn = q ↔ (view (s.cpu k)).pn = q) ∧ ((view c').cl = q → (view (s.cpu k)).cl = q) ∧
      ((view c').fr = q ↔ (view (s.cpu k)).fr = q) ∧ ((view c').mkr = q ↔ (view (s.cpu k)).mkr = q))
    (hothers : ∀ c, c ≠ k → GlobOK g' (s.cpu c) ∧ MkOK g' (s.cpu c))
    (hliveP : ((∃ c, (view (upd s.cpu k c' c)).stake P) ∨ g' "boxr" 0 = P ∨ g' "boxw" 0 = P) →
      g' "plive" P = 1)
    (hcntP : g' "plive" P = 1 → (∀ c, (view (upd s.cpu k c' c)).mkr ≠ P) →
      g' "readers" P = cpuSum (upd s.cpu k c') (fun c => if (view c).r = P then 1 else 0) +
        (if g' "boxr" 0 = P then 1 else 0) ∧
      g' "writers" P = cpuSum (upd s.cpu k c') (fun c => if (view c).w = P then 1 else 0) +
        (if g' "boxw" 0 = P then 1 else 0) ∧
      g' "pins" P = cpuSum (upd s.cpu k c') (fun c => if (view c).pn = P then 1 else 0))
    (haloneP : ∀ c, (view (upd s.cpu k c' c)).fr = P ∨ (view (upd s.cpu k c' c)).mkr = P →
      (∀ c'', c'' ≠ c → ¬ (view (upd s.cpu k c' c'')).stake P) ∧ g' "boxr" 0 ≠ P ∧ g' "boxw" 0 ≠ P)
    (hfrzP : ∀ c, (view (upd s.cpu k c' c)).fr = P →
      g' "readers" P = 0 ∧ g' "writers" P = 0 ∧ g' "pins" P = 0) :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  -- a stake in another pipe was a stake before
  have hstq : ∀ c q, q ≠ P → (view (upd s.cpu k c' c)).stake q → (view (s.cpu c)).stake q := by
    intro c q hq
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      rintro ⟨hq0, hs⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvq q hq hq0
      refine ⟨hq0, ?_⟩
      rcases hs with hs | hs | hs | hs | hs | hs
      · exact Or.inl (a1.1 hs)
      · exact Or.inr (Or.inl (a2.1 hs))
      · exact Or.inr (Or.inr (Or.inl (a3.1 hs)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (a4 hs))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (a5.1 hs)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (a6.1 hs)))))
    · simp [upd_ne _ _ _ _ hck]
  have hmkq : ∀ c q, q ≠ P → q ≠ 0 →
      ((view (upd s.cpu k c' c)).mkr = q ↔ (view (s.cpu c)).mkr = q) := by
    intro c q hq hq0
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; exact (hvq q hq hq0).2.2.2.2.2
    · simp [upd_ne _ _ _ _ hck]
  have hfrq : ∀ c q, q ≠ P → q ≠ 0 →
      ((view (upd s.cpu k c' c)).fr = q ↔ (view (s.cpu c)).fr = q) := by
    intro c q hq hq0
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; exact (hvq q hq hq0).2.2.2.2.1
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
    · show g' "pins" p = _
      have hlv' : s.g "plive" p = 1 := by rw [← hw _ _ (Or.inl rfl) hpP]; exact hlv
      have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ p := fun c e => hmm c ((hmkq c p hpP hp).2 e)
      rw [hw _ _ (Or.inr (Or.inr (Or.inr rfl))) hpP, h.cntP p hp hlv' hmm',
        hsumq (fun V => V.pn) p hpP hp (hvq p hpP hp).2.2.1]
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
      show g' "readers" p = 0 ∧ g' "writers" p = 0 ∧ g' "pins" p = 0
      rw [hw _ _ (Or.inr (Or.inl rfl)) hpP, hw _ _ (Or.inr (Or.inr (Or.inl rfl))) hpP,
        hw _ _ (Or.inr (Or.inr (Or.inr rfl))) hpP]
      exact this

/-! ## What the lock and the counts give -/

theorem cl_held {c : Cpu} {P : Nat} (hP : P ≠ 0) (h : (view c).cl = P) :
    heldPc c.pc = true ∧ c.l "p" = P := by
  simp only [view, cLd] at h
  split at h
  · rename_i hr
    refine ⟨?_, h⟩
    simp only [inR, heldPc, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    omega
  · split at h
    · rename_i hr
      simp only [Src.eval] at h
      split at h
      · refine ⟨?_, h⟩
        simp only [inR, heldPc, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        omega
      · exact absurd h.symm hP
    · exact absurd h.symm hP

theorem gfact_held : ∀ t ∈ gfacts, ∀ pc, inR t.rng pc = true → heldPc pc = true := by
  intro t ht pc hr
  simp only [gfacts, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
  rw [(hI.cpu c).lp (Or.inr hc), (hI.cpu k).lp (Or.inr hk), e]

/-- Under `P`'s lock nobody else is a closer under it. -/
theorem cl_excl (hI : Inv s) (k : Fin n) (hk : heldPc (s.cpu k).pc = true)
    (hP : (s.cpu k).l "p" ≠ 0) : ∀ c, c ≠ k → (view (s.cpu c)).cl ≠ (s.cpu k).l "p" := by
  intro c hck e
  obtain ⟨hc, hcp⟩ := cl_held hP e
  refine hck (mutex_l hI c k (Or.inl hc) (Or.inl hk) ?_)
  rw [(hI.cpu c).lp (Or.inr hc), (hI.cpu k).lp (Or.inr hk), hcp]

/-- A CPU with a stake in `P` shares it with no one who frees or makes
`P`. -/
theorem J.no_fm (h : J s) (k : Fin n) {P : Nat} (hst : (view (s.cpu k)).stake P) :
    ∀ c, c ≠ k → (view (s.cpu c)).fr ≠ P ∧ (view (s.cpu c)).mkr ≠ P := by
  intro c hck
  constructor
  · exact fun e => (h.alone c P hst.1 (Or.inl e)).1 k (Ne.symm hck) hst
  · exact fun e => (h.alone c P hst.1 (Or.inr e)).1 k (Ne.symm hck) hst

theorem cpuSum_ind_zero {cpu : Fin n → Cpu} {f : Cpu → Nat} {P : Nat}
    (h : cpuSum cpu (fun c => if f c = P then 1 else 0) = 0) (c : Fin n) : f (cpu c) ≠ P := by
  intro e
  have := cpuSum_zero h c
  simp [e] at this

/-- Counts that are zero: nobody has an end or a pin, and no box. -/
theorem J.zero (h : J s) {P : Nat} (hP : P ≠ 0) (hlv : s.g "plive" P = 1)
    (hnm : ∀ c, (view (s.cpu c)).mkr ≠ P)
    (hz : s.g "readers" P = 0 ∧ s.g "writers" P = 0 ∧ s.g "pins" P = 0) :
    (∀ c, (view (s.cpu c)).r ≠ P ∧ (view (s.cpu c)).w ≠ P ∧ (view (s.cpu c)).pn ≠ P) ∧
    s.g "boxr" 0 ≠ P ∧ s.g "boxw" 0 ≠ P := by
  have hr := h.cntR P hP hlv hnm
  have hw := h.cntW P hP hlv hnm
  have hp := h.cntP P hP hlv hnm
  rw [hz.1] at hr; rw [hz.2.1] at hw; rw [hz.2.2] at hp
  have hr0 : cpuSum s.cpu (fun c => if (view c).r = P then 1 else 0) = 0 := by omega
  have hw0 : cpuSum s.cpu (fun c => if (view c).w = P then 1 else 0) = 0 := by omega
  refine ⟨fun c => ⟨cpuSum_ind_zero (f := fun c => (view c).r) hr0 c,
    cpuSum_ind_zero (f := fun c => (view c).w) hw0 c,
    cpuSum_ind_zero (f := fun c => (view c).pn) hp.symm c⟩, ?_, ?_⟩
  · intro e; simp [e] at hr <;> omega
  · intro e; simp [e] at hw <;> omega

/-! ## The verdict: a closer finds itself last -/

theorem J.verdict (hI : Inv s) (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) (hgg : g' = s.g)
    (hheld : heldPc (s.cpu k).pc = true) (hP : (s.cpu k).l "p" ≠ 0)
    (hcl : (view (s.cpu k)).cl = (s.cpu k).l "p") (hfr : (view (s.cpu k)).fr = 0)
    (hmk0 : (view (s.cpu k)).mkr = 0)
    (hv : view c' = { view (s.cpu k) with cl := 0, fr := (s.cpu k).l "p" })
    (hz : s.g "readers" ((s.cpu k).l "p") = 0 ∧ s.g "writers" ((s.cpu k).l "p") = 0 ∧
      s.g "pins" ((s.cpu k).l "p") = 0)
    (hl : LocOK c') (hg : GlobOK g' c') (hm : MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  subst hgg
  have hst : (view (s.cpu k)).stake ((s.cpu k).l "p") :=
    ⟨hP, Or.inr (Or.inr (Or.inr (Or.inl hcl)))⟩
  have hnofm := h.no_fm k hst
  have hlv := h.live k _ hst
  have hnm : ∀ c, (view (s.cpu c)).mkr ≠ (s.cpu k).l "p" := by
    intro c
    by_cases hck : c = k
    · rw [hck, hmk0]; exact Ne.symm hP
    · exact (hnofm c hck).2
  obtain ⟨hzero, hb1, hb2⟩ := h.zero hP hlv hnm hz
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  have hvkk : view (upd s.cpu k c' k) = view c' := by simp
  have hothers : ∀ c, c ≠ k → ¬ (view (s.cpu c)).stake ((s.cpu k).l "p") := by
    rintro c hck ⟨-, hs⟩
    obtain ⟨z1, z2, z3⟩ := hzero c
    rcases hs with hs | hs | hs | hs | hs | hs
    · exact z1 hs
    · exact z2 hs
    · exact z3 hs
    · exact cl_excl hI k hheld hP c hck hs
    · exact (hnofm c hck).1 hs
    · exact (hnofm c hck).2 hs
  refine h.change k c' s.g ((s.cpu k).l "p") hl hg hm (fun _ _ _ _ => rfl) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (fun q hq hq0 => ?_)
    (h.others_same k s.g (fun _ _ _ => rfl)) (fun _ => hlv) (fun _ _ => ?_) (fun c hf => ?_)
    (fun c hf => ?_)
  · rw [hv]
    refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, fun e => absurd e.symm hq0, ?_, Iff.rfl⟩
    simp only
    rw [hfr]
    exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩
  · have e1 : ∀ (f : View → Nat), f (view c') = f (view (s.cpu k)) →
        cpuSum (upd s.cpu k c') (fun c => if f (view c) = (s.cpu k).l "p" then 1 else 0) =
          cpuSum s.cpu (fun c => if f (view c) = (s.cpu k).l "p" then 1 else 0) := by
      intro f hf
      have := cpuSum_upd s.cpu k c' (fun c => if f (view c) = (s.cpu k).l "p" then 1 else 0)
      simp only [hf] at this
      omega
    rw [e1 (fun V => V.r) (by rw [hv]), e1 (fun V => V.w) (by rw [hv]),
      e1 (fun V => V.pn) (by rw [hv])]
    exact ⟨h.cntR _ hP hlv hnm, h.cntW _ hP hlv hnm, h.cntP _ hP hlv hnm⟩
  · by_cases hck : c = k
    · rw [hck]
      refine ⟨fun c'' hcc hs => ?_, hb1, hb2⟩
      rw [hvk c'' hcc] at hs
      exact hothers c'' hcc hs
    · rw [hvk c hck] at hf
      rcases hf with e | e
      · exact absurd e (hnofm c hck).1
      · exact absurd e (hnofm c hck).2
  · exact hz

theorem J.verdict' (hI : Inv s) (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) (hgg : g' = s.g)
    (hheld : heldPc (s.cpu k).pc = true) (hP : (s.cpu k).l "p" ≠ 0)
    (hcl : (view (s.cpu k)).cl = (s.cpu k).l "p") (hfr : (view (s.cpu k)).fr = 0)
    (hmk0 : (view (s.cpu k)).mkr = 0)
    (hv : view c' = { view (s.cpu k) with cl := 0, fr := (s.cpu k).l "p" })
    (hz : s.g "readers" ((s.cpu k).l "p") = 0 ∧ s.g "writers" ((s.cpu k).l "p") = 0 ∧
      s.g "pins" ((s.cpu k).l "p") = 0)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } :=
  h.verdict hI k c' g' hgg hheld hP hcl hfr hmk0 hv hz hown.1 hown.2.1 hown.2.2

set_option hygiene false in
macro "verdict " hp:ident pn:ident cnd:term : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    by_cases hcnd : $cnd
    · rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
      open_k $hp
      refine J.verdict' hI h k _ _ (by simp [execInstr]) (by simp [$hp:ident, heldPc, inR])
        (by assumption) (by simp [view, cLd, inR, $hp:ident, Src.eval])
        (by simp [view, fRd, inR, $hp:ident, Src.eval])
        (by simp [view, mKd, inR, $hp:ident, Src.eval]) ?_ (by omega) ?_
      · simp [view, rEd, wEd, pNd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident, upd_apply,
          Expr.eval, Cond.eval, *]
      · own_close $hp
    · refine h.k1 k v hinsN (by intro a b e; cases e) (by intro a b e; cases e) (by decide) ?_
      open_k $hp
      k1_close $hp))

theorem J.s229 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 229) :
    J (step prog s k v) := by
  verdict hp p229 (s.g "readers" ((s.cpu k).l "p") = 0 ∧ s.g "writers" ((s.cpu k).l "p") = 0 ∧ s.g "pins" ((s.cpu k).l "p") = 0)
theorem J.s286 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 286) :
    J (step prog s k v) := by
  verdict hp p286 (s.g "readers" ((s.cpu k).l "p") = 0 ∧ s.g "writers" ((s.cpu k).l "p") = 0 ∧ s.g "pins" ((s.cpu k).l "p") = 0)
theorem J.s252 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 252) :
    J (step prog s k v) := by
  verdict hp p252 (s.g "readers" ((s.cpu k).l "p") = 0 ∧ s.g "writers" ((s.cpu k).l "p") = 0 ∧ s.g "pins" ((s.cpu k).l "p") = 0)
theorem J.s309 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 309) :
    J (step prog s k v) := by
  verdict hp p309 (s.g "readers" ((s.cpu k).l "p") = 0 ∧ s.g "writers" ((s.cpu k).l "p") = 0 ∧ s.g "pins" ((s.cpu k).l "p") = 0)

/-! ## A closer's place given up at its release -/

theorem life_frame {ins : Instr} (g : Store) (c : Cpu) (v : Nat)
    (h : (match ins.wref? with | some r => !lifeWord r.name | none => true) = true) :
    ∀ w i, lifeWord w = true → (execInstr g c v ins).1 w i = g w i := by
  intro w i hlw
  refine exec_g_frame ins _ _ v (fun r hr e => ?_)
  rw [hr] at h
  simp only [Bool.not_eq_true'] at h
  rw [← e.1, hlw] at h; cases h

theorem J.drop (h : J s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hv : (view c').r = (view (s.cpu k)).r ∧ (view c').w = (view (s.cpu k)).w ∧
      (view c').pn = (view (s.cpu k)).pn ∧ (view c').cl = 0 ∧
      (view c').fr = (view (s.cpu k)).fr ∧ (view c').mkr = (view (s.cpu k)).mkr)
    (hw : ∀ w i, lifeWord w = true → g' w i = s.g w i)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } :=
  h.same' k c' g' hv.1 hv.2.1 hv.2.2.1 (Or.inr hv.2.2.2.1) hv.2.2.2.2.1 hv.2.2.2.2.2 hw
    hown.1 hown.2.1 hown.2.2

set_option hygiene false in
macro "drop " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    open_k $hp
    refine h.drop k _ _ ?_ (life_frame _ _ v (by decide)) ?_
    · simp [view, rEd, wEd, pNd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident, upd_apply,
        Expr.eval, Cond.eval, *]
    · own_close $hp))

theorem J.s255 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 255) : J (step prog s k v) := by
  drop hp p255
theorem J.s312 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 312) : J (step prog s k v) := by
  drop hp p312

/-! ## A count's store under the lock -/

/-- A role that is as it was, or has moved between `P` and none. -/
def moved (a b P : Nat) : Prop := a = b ∨ (a = 0 ∧ b = P) ∨ (a = P ∧ b = 0)

theorem moved_iff {a b P q : Nat} (h : moved a b P) (hq : q ≠ P) (hq0 : q ≠ 0) : a = q ↔ b = q := by
  unfold moved at h; omega

theorem J.pos (h : J s) (k : Fin n) {P : Nat} (hst : (view (s.cpu k)).stake P)
    (hmk : (view (s.cpu k)).mkr ≠ P) :
    ((view (s.cpu k)).r = P → 1 ≤ s.g "readers" P) ∧ ((view (s.cpu k)).w = P → 1 ≤ s.g "writers" P) ∧
    ((view (s.cpu k)).pn = P → 1 ≤ s.g "pins" P) := by
  have hlv := h.live k P hst
  have hnm : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c => by
    by_cases hck : c = k
    · rw [hck]; exact hmk
    · exact (h.no_fm k hst c hck).2
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := h.cntR P hst.1 hlv hnm
    have := cpuSum_ge s.cpu (fun c => if (view c).r = P then 1 else 0) k
    simp only [e, ite_true] at this
    omega
  · have := h.cntW P hst.1 hlv hnm
    have := cpuSum_ge s.cpu (fun c => if (view c).w = P then 1 else 0) k
    simp only [e, ite_true] at this
    omega
  · have := h.cntP P hst.1 hlv hnm
    have := cpuSum_ge s.cpu (fun c => if (view c).pn = P then 1 else 0) k
    simp only [e, ite_true] at this
    omega

/-- **A count moves with its role.** Under `P`'s lock, a step that
changes `P`'s counts by what its CPU's roles for `P` change by. -/
theorem J.recount (hI : Inv s) (h : J s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hheld : heldPc (s.cpu k).pc = true)
    (hst : (view (s.cpu k)).stake ((s.cpu k).l "p"))
    (hfrP : (view (s.cpu k)).fr = 0) (hmkP : (view (s.cpu k)).mkr = 0)
    (hv : moved (view c').r (view (s.cpu k)).r ((s.cpu k).l "p") ∧
      moved (view c').w (view (s.cpu k)).w ((s.cpu k).l "p") ∧
      moved (view c').pn (view (s.cpu k)).pn ((s.cpu k).l "p") ∧
      ((view c').cl = (view (s.cpu k)).cl ∨ (view c').cl = 0 ∨ (view c').cl = (s.cpu k).l "p") ∧
      (view c').fr = 0 ∧ (view c').mkr = 0)
    (hpl : ∀ i, g' "plive" i = s.g "plive" i)
    (hbxr : g' "boxr" 0 = s.g "boxr" 0) (hbxw : g' "boxw" 0 = s.g "boxw" 0)
    (hwo : ∀ w i, (w = "readers" ∨ w = "writers" ∨ w = "pins") → i ≠ (s.cpu k).l "p" →
      g' w i = s.g w i)
    (hcnt : g' "readers" ((s.cpu k).l "p") + ind (view (s.cpu k)).r ((s.cpu k).l "p") =
        s.g "readers" ((s.cpu k).l "p") + ind (view c').r ((s.cpu k).l "p") ∧
      g' "writers" ((s.cpu k).l "p") + ind (view (s.cpu k)).w ((s.cpu k).l "p") =
        s.g "writers" ((s.cpu k).l "p") + ind (view c').w ((s.cpu k).l "p") ∧
      g' "pins" ((s.cpu k).l "p") + ind (view (s.cpu k)).pn ((s.cpu k).l "p") =
        s.g "pins" ((s.cpu k).l "p") + ind (view c').pn ((s.cpu k).l "p"))
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hP := hst.1
  obtain ⟨hr, hwv, hpn, hcl, hfr', hmk'⟩ := hv
  have hnofm := h.no_fm k hst
  have hlv := h.live k _ hst
  have hnm : ∀ c, (view (s.cpu c)).mkr ≠ (s.cpu k).l "p" := by
    intro c
    by_cases hck : c = k
    · rw [hck, hmkP]; exact Ne.symm hP
    · exact (hnofm c hck).2
  have hvk : ∀ c, c ≠ k → view (upd s.cpu k c' c) = view (s.cpu c) := fun c hck => by
    simp [upd_ne _ _ _ _ hck]
  have hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "pins") →
      i ≠ (s.cpu k).l "p" → g' w i = s.g w i := by
    rintro w i (rfl | hh) hi
    · exact hpl i
    · exact hwo w i hh hi
  refine h.change k c' g' ((s.cpu k).l "p") hown.1 hown.2.1 hown.2.2 hw4
    (fun _ _ _ => by rw [hbxr]) (fun _ _ _ => by rw [hbxw]) (fun q hq hq0 => ?_)
    (h.others_ctl k g' _ hw4 (ctl_of_lock hI k hheld) (fun c hck => (hnofm c hck).2))
    (fun _ => by rw [hpl]; exact hlv) (fun _ _ => ?_) (fun c hf => ?_) (fun c hf => ?_)
  · refine ⟨moved_iff hr hq hq0, moved_iff hwv hq hq0, moved_iff hpn hq hq0, fun e => ?_, ?_, ?_⟩
    · rcases hcl with e' | e' | e'
      · rw [← e']; exact e
      · rw [e'] at e; exact absurd e.symm hq0
      · rw [e'] at e; exact absurd e.symm hq
    · rw [hfr', hfrP]
    · rw [hmk', hmkP]
  · have b1 := h.cntR _ hP hlv hnm
    have b2 := h.cntW _ hP hlv hnm
    have b3 := h.cntP _ hP hlv hnm
    have c1 : cpuSum (upd s.cpu k c') (fun c => if (view c).r = (s.cpu k).l "p" then 1 else 0) +
          ind (view (s.cpu k)).r ((s.cpu k).l "p") =
        cpuSum s.cpu (fun c => if (view c).r = (s.cpu k).l "p" then 1 else 0) +
          ind (view c').r ((s.cpu k).l "p") := cpuSum_upd s.cpu k c' _
    have c2 : cpuSum (upd s.cpu k c') (fun c => if (view c).w = (s.cpu k).l "p" then 1 else 0) +
          ind (view (s.cpu k)).w ((s.cpu k).l "p") =
        cpuSum s.cpu (fun c => if (view c).w = (s.cpu k).l "p" then 1 else 0) +
          ind (view c').w ((s.cpu k).l "p") := cpuSum_upd s.cpu k c' _
    have c3 : cpuSum (upd s.cpu k c') (fun c => if (view c).pn = (s.cpu k).l "p" then 1 else 0) +
          ind (view (s.cpu k)).pn ((s.cpu k).l "p") =
        cpuSum s.cpu (fun c => if (view c).pn = (s.cpu k).l "p" then 1 else 0) +
          ind (view c').pn ((s.cpu k).l "p") := cpuSum_upd s.cpu k c' _
    rw [hbxr, hbxw]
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
      simp [View.stake, view, rEd, wEd, pNd, cLd, fRd, mKd, inR, $hp:ident, Src.eval, *]
    have hpos := h.pos k hst (by
      simp [view, mKd, inR, $hp:ident, Src.eval] <;> omega)
    simp [view, rEd, wEd, pNd, inR, $hp:ident, Src.eval, *] at hpos
    refine J.recount hI h k _ _ (by simp [$hp:ident, heldPc, inR]) hst
      (by simp [view, fRd, inR, $hp:ident, Src.eval]) (by simp [view, mKd, inR, $hp:ident, Src.eval])
      ?_ (by intro i; simp [execInstr, Store.set_def, Expr.eval])
      (by simp [execInstr, Store.set_def, Expr.eval]) (by simp [execInstr, Store.set_def, Expr.eval])
      (by intro w i hw hi; simp [execInstr, Store.set_def, Expr.eval, hi]) ?_ ?_
    · simp [moved, view, rEd, wEd, pNd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
        upd_apply, Expr.eval, *] <;> omega
    · simp [ind, view, rEd, wEd, pNd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
        upd_apply, Expr.eval, Store.set_def, *] <;> omega
    · own_close $hp))

theorem J.s221 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 221) :
    J (step prog s k v) := by
  recount hp p221
theorem J.s281 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 281) :
    J (step prog s k v) := by
  recount hp p281
theorem J.s232 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 232) :
    J (step prog s k v) := by
  recount hp p232
theorem J.s289 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 289) :
    J (step prog s k v) := by
  recount hp p289
theorem J.s249 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 249) :
    J (step prog s k v) := by
  recount hp p249
theorem J.s306 (hI : Inv s) (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 306) :
    J (step prog s k v) := by
  recount hp p306

/-! ## A pipe nobody else has a stake in -/

/-- Whoever has read a pipe's counts under its lock has a stake in it. -/
theorem gfact_stake {c : Cpu} (hl : LocOK c) :
    ∀ t ∈ gfacts, inR t.rng c.pc = true → (view c).stake (c.l "p") := by
  intro t ht hr
  have hpc : c.pc = 221 ∨ (226 ≤ c.pc ∧ c.pc ≤ 232) ∨ (249 ≤ c.pc ∧ c.pc ≤ 252) ∨ c.pc = 281 ∨
      (283 ≤ c.pc ∧ c.pc ≤ 289) ∨ (306 ≤ c.pc ∧ c.pc ≤ 309) := by
    simp only [gfacts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hr
       omega)
  have hpnz : c.l "p" ≠ 0 := hl.pnz (by
    simp only [pnzPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    omega)
  refine ⟨hpnz, ?_⟩
  have hl0 := hl.last0
  have : c.pc = 221 ∨ c.pc = 226 ∨ c.pc = 227 ∨ c.pc = 228 ∨ c.pc = 229 ∨ c.pc = 230 ∨ c.pc = 231 ∨
      c.pc = 232 ∨ c.pc = 249 ∨ c.pc = 250 ∨ c.pc = 251 ∨ c.pc = 252 ∨ c.pc = 281 ∨ c.pc = 283 ∨
      c.pc = 284 ∨ c.pc = 285 ∨ c.pc = 286 ∨ c.pc = 287 ∨ c.pc = 288 ∨ c.pc = 289 ∨ c.pc = 306 ∨
      c.pc = 307 ∨ c.pc = 308 ∨ c.pc = 309 := by omega
  rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e |
      e | e | e | e <;>
    simp [e, last0Pc, inR] at hl0 <;>
    simp [view, rEd, wEd, pNd, cLd, fRd, mKd, inR, e, Src.eval, hl0]

/-- If nobody else has a stake in `P`, nobody else has read its counts
or is making it. -/
theorem J.ctl_of_alone (h : J s) (k : Fin n) {P : Nat} (hP : P ≠ 0)
    (hno : ∀ c, c ≠ k → ¬ (view (s.cpu c)).stake P) :
    (∀ c, c ≠ k → ∀ t ∈ gfacts, inR t.rng (s.cpu c).pc = true → (s.cpu c).l "p" ≠ P) ∧
    (∀ c, c ≠ k → (view (s.cpu c)).mkr ≠ P) := by
  refine ⟨fun c hck t ht hr e => hno c hck ?_, fun c hck e => hno c hck ?_⟩
  · rw [← e]; exact gfact_stake (h.loc c) t ht hr
  · exact ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))⟩

/-! ## The free -/

theorem J.free (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hfr : (view (s.cpu k)).fr = P) (hcl0 : (view (s.cpu k)).cl = 0)
    (hmk0 : (view (s.cpu k)).mkr = 0)
    (hv : view c' = { view (s.cpu k) with fr := 0 })
    (hgg : g' = s.g.set "plive" P 0)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hst : (view (s.cpu k)).stake P := ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfr))))⟩
  obtain ⟨hno, hb1, hb2⟩ := h.alone k P hP (Or.inl hfr)
  have hz := h.frz k P hP hfr
  have hlv := h.live k P hst
  have hnm : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c => by
    by_cases hck : c = k
    · rw [hck, hmk0]; exact Ne.symm hP
    · exact fun e => hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))⟩
  obtain ⟨hzero, -, -⟩ := h.zero hP hlv hnm hz
  obtain ⟨hctl, hnomk⟩ := h.ctl_of_alone k hP hno
  have hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "pins") → i ≠ P →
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
    simp only [hcl0, hmk0] at hs
    rcases hs with hs | hs | hs | hs | hs | hs
    · exact z1 hs
    · exact z2 hs
    · exact z3 hs
    · exact hP hs.symm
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
    refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, id, ?_, Iff.rfl⟩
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
    · exact hnone c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))⟩
    · exact hnone c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))⟩
  · exfalso
    exact hnone c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))⟩

set_option hygiene false in
macro "free " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    open_k $hp
    refine J.free h k _ _ (P := (s.cpu k).l "p") (by assumption)
      (by simp [view, fRd, inR, $hp:ident, Src.eval, *])
      (by simp [view, cLd, inR, $hp:ident, Src.eval])
      (by simp [view, mKd, inR, $hp:ident, Src.eval]) ?_
      (by simp [execInstr, Expr.eval]) ?_
    · simp [view, rEd, wEd, pNd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident, upd_apply,
        Expr.eval, *]
    · own_close $hp))

theorem J.s258 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 258) : J (step prog s k v) := by
  free hp p258
theorem J.s315 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 315) : J (step prog s k v) := by
  free hp p315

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
  have hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "pins") → i ≠ P →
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
    refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, id, Iff.rfl, ?_⟩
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
      · exact hno c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))⟩
      · exact hno c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))⟩
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hv] at hf; simp only at hf
      rw [hfr0] at hf; exact hP hf.symm
    · rw [hvk c hck] at hf
      exact hno c ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))⟩

/-- The maker's stores of the two counts of ends. -/
theorem J.mkstore (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hmk : (view (s.cpu k)).mkr = P) (hfr0 : (view (s.cpu k)).fr = 0)
    (hv : view c' = view (s.cpu k))
    (hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "pins") → i ≠ P →
      g' w i = s.g w i)
    (hpl : g' "plive" P = s.g "plive" P)
    (hbr : g' "boxr" 0 = s.g "boxr" 0) (hbw : g' "boxw" 0 = s.g "boxw" 0)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hst : (view (s.cpu k)).stake P := ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmk))))⟩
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
      · exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))⟩
      · exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))⟩
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hv, hfr0] at hf; exact hP hf.symm
    · rw [hvk c hck] at hf
      exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))⟩

/-- The maker's last store: the pipe has its two ends, in the maker's
hands, and no pin. -/
theorem J.mkdone (h : J s) (k : Fin n) (c' : Cpu) (g' : Store) {P : Nat} (hP : P ≠ 0)
    (hmk : (view (s.cpu k)).mkr = P) (hfr0 : (view (s.cpu k)).fr = 0)
    (hr0 : (view (s.cpu k)).r = 0) (hw0 : (view (s.cpu k)).w = 0) (hpn0 : (view (s.cpu k)).pn = 0)
    (hv : view c' = { view (s.cpu k) with r := P, w := P, mkr := 0 })
    (hgg : g' = s.g.set "pins" P 0)
    (hR1 : s.g "readers" P = 1) (hW1 : s.g "writers" P = 1)
    (hown : LocOK c' ∧ GlobOK g' c' ∧ MkOK g' c') :
    J { s with g := g', cpu := upd s.cpu k c' } := by
  have hst : (view (s.cpu k)).stake P := ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmk))))⟩
  obtain ⟨hno, hb1, hb2⟩ := h.alone k P hP (Or.inr hmk)
  obtain ⟨hctl, hnomk⟩ := h.ctl_of_alone k hP hno
  have hw4 : ∀ w i, (w = "plive" ∨ w = "readers" ∨ w = "writers" ∨ w = "pins") → i ≠ P →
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
  have np' : ∀ c, c ≠ k → (view (s.cpu c)).pn ≠ P := fun c hck e =>
    hno c hck ⟨hP, Or.inr (Or.inr (Or.inl e))⟩
  refine h.change k c' g' P hown.1 hown.2.1 hown.2.2 hw4 (fun _ _ _ => by rw [hbr])
    (fun _ _ _ => by rw [hbw]) (fun q hq hq0 => ?_) (h.others_ctl k g' P hw4 hctl hnomk)
    (fun _ => by rw [hgg]; simpa [Store.set_def] using h.live k P hst) (fun _ _ => ?_)
    (fun c hf => ?_) (fun c hf => ?_)
  · rw [hv]
    simp only
    rw [hr0, hw0, hmk]
    exact ⟨⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩,
      ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩, trivial, id, trivial,
      ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩⟩
  · have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 := cpuSum_upd s.cpu k c' (fun c => if (view c).pn = P then 1 else 0)
    rw [hsum0 (fun V => V.r) hr0 nr] at c1
    rw [hsum0 (fun V => V.w) hw0 nw] at c2
    rw [hsum0 (fun V => V.pn) hpn0 np'] at c3
    rw [hv] at c1 c2 c3
    simp only [hr0, hw0, hpn0, Ne.symm hP, ite_true, ite_false] at c1 c2 c3
    rw [hbr, hbw]
    simp only [hb1, hb2, ite_false]
    rw [hgg]
    simp only [Store.set_def, String.reduceEq, false_and, true_and, ite_true, ite_false, hR1, hW1]
    omega
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hv] at hf; simp only at hf
      rw [hfr0] at hf
      rcases hf with e | e <;> exact hP e.symm
    · rw [hvk c hck] at hf
      rcases hf with e | e
      · exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))⟩
      · exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))⟩
  · exfalso
    by_cases hck : c = k
    · rw [hck] at hf; simp only [upd_same] at hf
      rw [hv] at hf; simp only at hf
      rw [hfr0] at hf; exact hP hf.symm
    · rw [hvk c hck] at hf
      exact hno c hck ⟨hP, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))⟩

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
    (h.others_same k g' (fun w i hw => hgw w i (by rcases hw with e | e | e <;> rw [e] <;> decide)))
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | trivial | exact Iff.rfl | exact id | exact ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩
  · have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c => by
      by_cases hck : c = k
      · rw [hck, hmk0]; exact Ne.symm hP
      · have := hmm c; rwa [hvk c hck] at this
    have hl' : s.g "plive" P = 1 := h.live k P hst
    have e1 := h.cntR P hP hl' hmm'
    have e2 := h.cntW P hP hl' hmm'
    have e3 := h.cntP P hP hl' hmm'
    have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 := cpuSum_upd s.cpu k c' (fun c => if (view c).pn = P then 1 else 0)
    rw [hv] at c1 c2 c3
    simp only [hr, Ne.symm hP, ite_false, ↓reduceIte] at c1 c2 c3
    rw [hgb, hgw "readers" _ (by decide), hgw "writers" _ (by decide), hgw "pins" _ (by decide),
      hgw "boxw" _ (by decide)]
    rw [hb0] at e1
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
    (h.others_same k g' (fun w i hw => hgw w i (by rcases hw with e | e | e <;> rw [e] <;> decide)))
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | trivial | exact Iff.rfl | exact id | exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩
  · have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c e =>
      (h.alone c P hP (Or.inr e)).2.1 hbx
    have e1 := h.cntR P hP hl' hmm'
    have e2 := h.cntW P hP hl' hmm'
    have e3 := h.cntP P hP hl' hmm'
    have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 := cpuSum_upd s.cpu k c' (fun c => if (view c).pn = P then 1 else 0)
    rw [hv] at c1 c2 c3
    simp only [hr0, Ne.symm hP, ite_false, ↓reduceIte] at c1 c2 c3
    rw [hgb, hgw "readers" _ (by decide), hgw "writers" _ (by decide), hgw "pins" _ (by decide),
      hgw "boxw" _ (by decide)]
    rw [hbx] at e1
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
    (h.others_same k g' (fun w i hw => hgw w i (by rcases hw with e | e | e <;> rw [e] <;> decide)))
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | trivial | exact Iff.rfl | exact id | exact ⟨fun e => absurd e.symm hq0, fun e => absurd e.symm hq⟩
  · have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c => by
      by_cases hck : c = k
      · rw [hck, hmk0]; exact Ne.symm hP
      · have := hmm c; rwa [hvk c hck] at this
    have hl' : s.g "plive" P = 1 := h.live k P hst
    have e1 := h.cntR P hP hl' hmm'
    have e2 := h.cntW P hP hl' hmm'
    have e3 := h.cntP P hP hl' hmm'
    have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 := cpuSum_upd s.cpu k c' (fun c => if (view c).pn = P then 1 else 0)
    rw [hv] at c1 c2 c3
    simp only [hr, Ne.symm hP, ite_false, ↓reduceIte] at c1 c2 c3
    rw [hgb, hgw "readers" _ (by decide), hgw "writers" _ (by decide), hgw "pins" _ (by decide),
      hgw "boxr" _ (by decide)]
    rw [hb0] at e2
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
    (h.others_same k g' (fun w i hw => hgw w i (by rcases hw with e | e | e <;> rw [e] <;> decide)))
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | trivial | exact Iff.rfl | exact id | exact ⟨fun e => absurd e.symm hq, fun e => absurd e.symm hq0⟩
  · have hmm' : ∀ c, (view (s.cpu c)).mkr ≠ P := fun c e =>
      (h.alone c P hP (Or.inr e)).2.2 hbx
    have e1 := h.cntR P hP hl' hmm'
    have e2 := h.cntW P hP hl' hmm'
    have e3 := h.cntP P hP hl' hmm'
    have c1 := cpuSum_upd s.cpu k c' (fun c => if (view c).r = P then 1 else 0)
    have c2 := cpuSum_upd s.cpu k c' (fun c => if (view c).w = P then 1 else 0)
    have c3 := cpuSum_upd s.cpu k c' (fun c => if (view c).pn = P then 1 else 0)
    rw [hv] at c1 c2 c3
    simp only [hr0, Ne.symm hP, ite_false, ↓reduceIte] at c1 c2 c3
    rw [hgb, hgw "readers" _ (by decide), hgw "writers" _ (by decide), hgw "pins" _ (by decide),
      hgw "boxr" _ (by decide)]
    rw [hbx] at e2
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

set_option hygiene false in
macro "stepk " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    open_k $hp))

set_option hygiene false in
macro "vw " hp:ident : tactic =>
  `(tactic| (simp [view, rEd, wEd, pNd, cLd, fRd, mKd, inR, Src.eval, execInstr, $hp:ident,
      upd_apply, Expr.eval, *]))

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

theorem J.s12 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 12) : J (step prog s k v) := by
  stepk hp p12
  refine h.mkstore k _ _ (P := (s.cpu k).l "np") (by assumption) (by vw hp) (by vw hp) (by vw hp)
    (by intro w i _ hi; simp [execInstr, Store.set_def, Expr.eval, hi])
    (by simp [execInstr, Store.set_def, Expr.eval]) (by simp [execInstr, Store.set_def, Expr.eval])
    (by simp [execInstr, Store.set_def, Expr.eval]) ?_
  own_close hp

theorem J.s13 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 13) : J (step prog s k v) := by
  stepk hp p13
  refine h.mkstore k _ _ (P := (s.cpu k).l "np") (by assumption) (by vw hp) (by vw hp) (by vw hp)
    (by intro w i _ hi; simp [execInstr, Store.set_def, Expr.eval, hi])
    (by simp [execInstr, Store.set_def, Expr.eval]) (by simp [execInstr, Store.set_def, Expr.eval])
    (by simp [execInstr, Store.set_def, Expr.eval]) ?_
  own_close hp

theorem J.s14 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 14) : J (step prog s k v) := by
  stepk hp p14
  refine h.mkdone k _ _ (P := (s.cpu k).l "np") (by assumption) (by vw hp) (by vw hp) (by vw hp)
    (by vw hp) (by vw hp) ?_ (by simp [execInstr, Expr.eval]) (by assumption) (by assumption) ?_
  · vw hp
  · own_close hp

theorem J.s26 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 26) : J (step prog s k v) := by
  stepk hp p26
  by_cases hb : s.g "boxr" 0 = 0
  · refine h.giveR k _ _ (P := (s.cpu k).l "re") (by assumption) (by vw hp) (by vw hp) (by vw hp) hb
      ?_ (by simp [execInstr, Expr.eval, hb]) ?_
    · vw hp
    · own_close hp
  · refine h.same3 k _ _ ?_ (by intro w i _; simp [execInstr, Expr.eval, hb]) ?_
    · vw hp
    · own_close hp

theorem J.s39 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 39) : J (step prog s k v) := by
  stepk hp p39
  by_cases hb : s.g "boxw" 0 = 0
  · refine h.giveW k _ _ (P := (s.cpu k).l "we") (by assumption) (by vw hp) (by vw hp) (by vw hp) hb
      ?_ (by simp [execInstr, Expr.eval, hb]) ?_
    · vw hp
    · own_close hp
  · refine h.same3 k _ _ ?_ (by intro w i _; simp [execInstr, Expr.eval, hb]) ?_
    · vw hp
    · own_close hp

theorem J.s34 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 34) : J (step prog s k v) := by
  stepk hp p34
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

theorem J.s47 (h : J s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 47) : J (step prog s k v) := by
  stepk hp p47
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

end Files.Pipe
