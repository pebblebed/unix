-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_ring

/-!
# files/pipe_ring_step.lean

The 65 instructions of files/pipe_ring.lean's `special3`, a lemma each
(`RI.s6` ...): files/pipe_bytes.lean puts them together.

* 53 that write no cell of a pipe (`RI.pure`): the assignments and
  tests of a section, with the CPU's facts opened at the pc and each
  fact of the post-state closed by `simp` and `omega` (`rclose`); by
  hand where a fact is a copy's (`RI.s75`, the reader's load of a byte
  of the ring is the history's by the ring's being clean; `RI.s77`,
  `RI.s194`, a loop's step), and the four exchanges with a box.
* 12 that write one (`RI.write`): the maker's stores of head, len and
  rtot (10, 11, 13); a reader's store to its buffer and of head, len
  and rtot (76, 79, 80, 81); a writer's store to its buffer, to the
  ring, to the history, and of len and wtot (124, 192, 193, 196, 197).
  The stores that open a window leave the fact of the ring to come
  (`r13`, `w23`); those that close one leave the pipe clean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The instructions -/

set_option maxRecDepth 100000 in
theorem i6 : prog[6]? = some (.choose "np" (.lit 3)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i10 : prog[10]? = some (.store (Ref.at "head" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i11 : prog[11]? = some (.store (Ref.at "len" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i12 : prog[12]? = some (.load "gt" (Ref.at "wtot" (.var "np"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i13 : prog[13]? = some (.store (Ref.at "rtot" (.var "np")) (.var "gt")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i18 : prog[18]? = some (.assign "np" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i20 : prog[20]? = some (.assign "re" (.var "np")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i21 : prog[21]? = some (.assign "we" (.var "np")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i26 : prog[26]? = some (.cas "bx" (Ref.scalar "boxr") (.lit 0) (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i28 : prog[28]? = some (.assign "re" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i34 : prog[34]? = some (.xchg "re" (Ref.scalar "boxr") (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i39 : prog[39]? = some (.cas "bx" (Ref.scalar "boxw") (.lit 0) (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i41 : prog[41]? = some (.assign "we" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i47 : prog[47]? = some (.xchg "we" (Ref.scalar "boxw") (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i52 : prog[52]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i53 : prog[53]? = some (.choose "n" (.lit 4098)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i65 : prog[65]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i67 : prog[67]? = some (.assign "got" (.var "n")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i68 : prog[68]? = some (.br (.lt (.var "ln") (.var "n")) 71) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i69 : prog[69]? = some (.assign "got" (.var "ln")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i70 : prog[70]? = some (.jmp 71) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i71 : prog[71]? = some (.load "hd" (Ref.at "head" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i72 : prog[72]? = some (.load "gt" (Ref.at "rtot" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i73 : prog[73]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i74 : prog[74]? = some (.br (.lt (.var "i") (.var "got")) 79) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i75 : prog[75]? = some (.load "c" (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.var "hd") (.var "i")) (.sym "PIPE_SIZE" 4096))))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i76 : prog[76]? = some (.store (Ref.at "rbuf" (.add (.mul .cpu (.lit 8192)) (.var "i"))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i77 : prog[77]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i79 : prog[79]? = some (.store (Ref.at "head" (.var "p")) (.mod (.add (.var "hd") (.var "got")) (.sym "PIPE_SIZE" 4096))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i80 : prog[80]? = some (.store (Ref.at "len" (.var "p")) (.sub (.var "ln") (.var "got"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i81 : prog[81]? = some (.store (Ref.at "rtot" (.var "p")) (.add (.var "gt") (.var "got"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i118 : prog[118]? = some (.assign "p" (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i119 : prog[119]? = some (.choose "n" (.lit 4098)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i122 : prog[122]? = some (.br (.lt (.var "i") (.var "n")) 127) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i124 : prog[124]? = some (.store (Ref.at "wbuf" (.add (.mul .cpu (.lit 8192)) (.var "i"))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i127 : prog[127]? = some (.assign "done" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i128 : prog[128]? = some (.br (.lt (.var "done") (.var "n")) 202) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i149 : prog[149]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i150 : prog[150]? = some (.assign "room" (.sub (.sym "PIPE_SIZE" 4096) (.var "ln"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i151 : prog[151]? = some (.assign "need" (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i152 : prog[152]? = some (.br (.lt (.var "n") (.add (.sym "PIPE_BUF" 4096) (.lit 1))) 155) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i153 : prog[153]? = some (.assign "need" (.var "n")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i154 : prog[154]? = some (.jmp 155) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i155 : prog[155]? = some (.br (.lt (.var "room") (.var "need")) 183) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i183 : prog[183]? = some (.assign "k" (.sub (.var "n") (.var "done"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i184 : prog[184]? = some (.br (.lt (.var "room") (.var "k")) 187) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i185 : prog[185]? = some (.assign "k" (.var "room")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i186 : prog[186]? = some (.jmp 187) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i187 : prog[187]? = some (.load "hd" (Ref.at "head" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i188 : prog[188]? = some (.load "gt" (Ref.at "wtot" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i189 : prog[189]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i190 : prog[190]? = some (.br (.lt (.var "i") (.var "k")) 196) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i191 : prog[191]? = some (.load "c" (Ref.at "wbuf" (.add (.mul .cpu (.lit 8192)) (.add (.var "done") (.var "i"))))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i192 : prog[192]? = some (.store (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.add (.var "hd") (.var "ln")) (.var "i")) (.sym "PIPE_SIZE" 4096)))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i193 : prog[193]? = some (.store (Ref.at "hist" (.add (.mul (.add (.var "gt") (.var "i")) (.lit 3)) (.var "p"))) (.var "c")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i194 : prog[194]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i196 : prog[196]? = some (.store (Ref.at "len" (.var "p")) (.add (.var "ln") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i197 : prog[197]? = some (.store (Ref.at "wtot" (.var "p")) (.add (.var "gt") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i198 : prog[198]? = some (.assign "done" (.add (.var "done") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i207 : prog[207]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i208 : prog[208]? = some (.assign "re" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i238 : prog[238]? = some (.assign "p" (.var "we")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i239 : prog[239]? = some (.assign "we" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i269 : prog[269]? = some (.assign "p" (.var "re")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem i292 : prog[292]? = some (.assign "p" (.var "we")) := by rw [prog_eq]; rfl

/-! ## The macros -/

set_option hygiene false in
/-- `k`'s facts at the pc `hp` names, each reduced to what it says
there. -/
macro "ropen " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨b1, b2, b3, b4, m1, m2, m3, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, r16, w25⟩ := h.sec k
    simp only [$hp:ident, inR, List.any_cons, List.any_nil, Nat.reduceLeDiff, decide_true,
      decide_false, Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_and,
      Bool.false_and, Bool.false_or, Bool.true_or, Bool.false_eq_true, true_implies,
      false_implies] at m1 m2 m3 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 r16 w25))

set_option hygiene false in
/-- One fact of the post-state: vacuous, or the fact as it was, or by
`simp` with the CPU's facts and `omega`. -/
macro "rauto " hp:ident : tactic =>
  `(tactic| first
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def]; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def]; assumption)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, *] <;>
        omega))

set_option hygiene false in
macro "rclose " hp:ident : tactic => `(tactic| (constructor <;> rauto $hp))

set_option hygiene false in
/-- An instruction that writes nothing and is in no window. -/
macro "rpure " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    ropen $hp
    refine h.pure k _ _ (by intro w i _; simp [execInstr]) (by simpa [execInstr] using h.box)
      (by intro q hq; simp [dirtyOn, inR, $hp:ident] at hq) ?_))

set_option hygiene false in
/-- A test. -/
macro "rpureb " hp:ident pn:ident cnd:term : tactic =>
  `(tactic| (
    rpure $hp $pn
    by_cases hcnd : $cnd <;>
      (simp only [execInstr, Cond.eval, Expr.eval, hcnd, decide_true, decide_false,
         Bool.false_eq_true, ↓reduceIte, not_true_eq_false, not_false_eq_true, $hp:ident]
       rclose $hp)))

set_option hygiene false in
/-- A step that writes a cell: `RI.write`'s goals. -/
macro "rwrite " hp:ident pn:ident P:term : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    ropen $hp
    refine RI.write hI hJ h k _ _ $P ?hw (by simpa [execInstr, Store.set_def] using h.box) ?hq
      ?hown ?hP))

set_option hygiene false in
/-- Its window on another pipe: none, or on its own only. -/
macro "rdirty " hp:ident : tactic =>
  `(tactic| first
    | (simp [dirtyOn, inR, $hp:ident] at hd; done)
    | (exfalso; simp [dirtyOn, inR, $hp:ident] at hd; exact hqP hd.symm))


/-! ## The cases -/

theorem RI.s6 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 6) :
    RI (step prog s k v) := by
  rpure hp i6
  by_cases hv : v < 3 <;> rclose hp

theorem RI.s10 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 10) :
    RI (step prog s k v) := by
  rwrite hp i10 ((s.cpu k).l "np")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inl ⟨by simp [inR, hp], rfl⟩, Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩))
    · rdirty hp
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inl ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown => rclose hp

theorem RI.s11 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 11) :
    RI (step prog s k v) := by
  rwrite hp i11 ((s.cpu k).l "np")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inl ⟨by simp [inR, hp], rfl⟩, Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩))
    · rdirty hp
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inl ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown => rclose hp

theorem RI.s12 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 12) :
    RI (step prog s k v) := by
  have hinsN := i12
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  ropen hp
  refine h.pure k _ _ (by intro w i _; simp [execInstr]) (by simpa [execInstr] using h.box) ?_ ?_
  · intro q hq
    rcases hq with ⟨e, -⟩ | ⟨-, hr⟩
    · exact Or.inl ⟨by simpa [execInstr, upd_apply] using e, by simp [execInstr, hp, inR]⟩
    · simp [inR, hp] at hr
  · rclose hp

theorem RI.s13 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 13) :
    RI (step prog s k v) := by
  rwrite hp i13 ((s.cpu k).l "np")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inl ⟨by simp [inR, hp], rfl⟩, Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩))
    · rdirty hp
  case hP =>
    intro _ _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, *]
  case hown => rclose hp

theorem RI.s18 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 18) :
    RI (step prog s k v) := by
  rpure hp i18
  rclose hp

theorem RI.s20 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 20) :
    RI (step prog s k v) := by
  rpure hp i20
  rclose hp

theorem RI.s21 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 21) :
    RI (step prog s k v) := by
  rpure hp i21
  rclose hp

theorem RI.s26 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 26) :
    RI (step prog s k v) := by
  have hinsN := i26
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  ropen hp
  have hb := h.box
  refine h.pure k _ _ (fun w i hw8 => exec_g_frame _ _ _ v (fun r hr e => by
      cases hr; rw [e.1] at hw8; exact absurd hw8 (by decide))) ?_
    (by intro q hq; simp [dirtyOn, inR, hp] at hq) ?_
  · by_cases hz : s.g "boxr" 0 = 0 <;> simp [execInstr, Store.set_def, Expr.eval, hz] <;> omega
  · rclose hp

theorem RI.s28 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 28) :
    RI (step prog s k v) := by
  rpure hp i28
  rclose hp

theorem RI.s34 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 34) :
    RI (step prog s k v) := by
  have hinsN := i34
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  ropen hp
  have hb := h.box
  refine h.pure k _ _ (fun w i hw8 => exec_g_frame _ _ _ v (fun r hr e => by
      cases hr; rw [e.1] at hw8; exact absurd hw8 (by decide))) ?_
    (by intro q hq; simp [dirtyOn, inR, hp] at hq) ?_
  · simp [execInstr, Store.set_def, Expr.eval] <;> omega
  · rclose hp

theorem RI.s39 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 39) :
    RI (step prog s k v) := by
  have hinsN := i39
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  ropen hp
  have hb := h.box
  refine h.pure k _ _ (fun w i hw8 => exec_g_frame _ _ _ v (fun r hr e => by
      cases hr; rw [e.1] at hw8; exact absurd hw8 (by decide))) ?_
    (by intro q hq; simp [dirtyOn, inR, hp] at hq) ?_
  · by_cases hz : s.g "boxw" 0 = 0 <;> simp [execInstr, Store.set_def, Expr.eval, hz] <;> omega
  · rclose hp

theorem RI.s41 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 41) :
    RI (step prog s k v) := by
  rpure hp i41
  rclose hp

theorem RI.s47 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 47) :
    RI (step prog s k v) := by
  have hinsN := i47
  rw [← hp] at hinsN
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
  ropen hp
  have hb := h.box
  refine h.pure k _ _ (fun w i hw8 => exec_g_frame _ _ _ v (fun r hr e => by
      cases hr; rw [e.1] at hw8; exact absurd hw8 (by decide))) ?_
    (by intro q hq; simp [dirtyOn, inR, hp] at hq) ?_
  · simp [execInstr, Store.set_def, Expr.eval] <;> omega
  · rclose hp

theorem RI.s52 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 52) :
    RI (step prog s k v) := by
  rpure hp i52
  rclose hp

theorem RI.s53 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 53) :
    RI (step prog s k v) := by
  rpure hp i53
  by_cases hv : v < 4098 <;> rclose hp

theorem RI.s65 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 65) :
    RI (step prog s k v) := by
  rpure hp i65
  rclose hp

theorem RI.s67 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 67) :
    RI (step prog s k v) := by
  rpure hp i67
  rclose hp

theorem RI.s68 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 68) :
    RI (step prog s k v) := by
  rpureb hp i68 ((s.cpu k).l "ln" < (s.cpu k).l "n")

theorem RI.s69 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 69) :
    RI (step prog s k v) := by
  rpure hp i69
  rclose hp

theorem RI.s70 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 70) :
    RI (step prog s k v) := by
  rpure hp i70
  rclose hp

theorem RI.s71 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 71) :
    RI (step prog s k v) := by
  rpure hp i71
  rclose hp

theorem RI.s72 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 72) :
    RI (step prog s k v) := by
  rpure hp i72
  rclose hp

theorem RI.s73 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 73) :
    RI (step prog s k v) := by
  rpure hp i73
  rclose hp

theorem RI.s74 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 74) :
    RI (step prog s k v) := by
  rpureb hp i74 ((s.cpu k).l "i" < (s.cpu k).l "got")

theorem RI.s75 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 75) :
    RI (step prog s k v) := by
  rpure hp i75
  obtain ⟨-, c1, c2, c3, c4⟩ := RI.clean_held hI hJ h k (by simp [secPc, inR, hp])
    (by simp [dirtyOn, inR, hp])
  constructor
  case r11 =>
    intro _
    have := c4 ((s.cpu k).l "i") (by omega)
    simpa [execInstr, upd_apply, Expr.eval, r5, r6] using this
  all_goals rauto hp

theorem RI.s76 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 76) :
    RI (step prog s k v) := by
  rwrite hp i76 0
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inr ⟨Or.inl rfl, by simp [Expr.eval]; omega⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1] at hc
      exact (pcell_not_buf hc (Or.inl rfl)).elim
    · rdirty hp
  case hP => intro h0; exact absurd rfl h0
  case hown =>
    constructor
    case r10 =>
      intro _ j hj
      have hj' : j < (s.cpu k).l "i" := by simpa [execInstr] using hj
      have := r10 j hj'
      simp [execInstr, Store.set_def, Expr.eval]
      split
      · rename_i heq; exfalso; omega
      · exact this
    all_goals rauto hp

theorem RI.s77 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 77) :
    RI (step prog s k v) := by
  rpure hp i77
  constructor
  case r10 =>
    intro _ j hj
    have hj' : j < (s.cpu k).l "i" + 1 := by simpa [execInstr, upd_apply, Expr.eval] using hj
    by_cases e : j = (s.cpu k).l "i"
    · rw [e]; simpa [execInstr, upd_apply, Expr.eval] using r12
    · simpa [execInstr, upd_apply, Expr.eval] using r10 j (by omega)
  all_goals rauto hp

theorem RI.s79 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 79) :
    RI (step prog s k v) := by
  obtain ⟨-, c1, c2, c3, c4⟩ := RI.clean_held hI hJ h k (by simp [secPc, inR, hp])
    (by simp [dirtyOn, inR, hp])
  rwrite hp i79 ((s.cpu k).l "p")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inr ⟨by simp [secPc, inR, hp], rfl⟩, Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inl ⟨Or.inl rfl, by simp [Expr.eval]⟩))
    · rdirty hp
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    constructor
    case r13 =>
      intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [execInstr, Store.set_def, Expr.eval] <;> omega
      · simp [execInstr, Store.set_def, Expr.eval] <;> omega
      · simp [execInstr, Store.set_def, Expr.eval] <;> omega
      · intro j hj
        simp [execInstr, Store.set_def, Expr.eval] at hj ⊢
        have := c4 ((s.cpu k).l "got" + j) (by omega)
        exact (congrArg (s.g "ring") (by omega)).trans
          (this.trans (congrArg (s.g "hist") (by omega)))
    all_goals rauto hp

theorem RI.s80 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 80) :
    RI (step prog s k v) := by
  rwrite hp i80 ((s.cpu k).l "p")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inr ⟨by simp [secPc, inR, hp], rfl⟩, Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩))
    · rdirty hp
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    constructor
    case r13 =>
      intro _
      have := r13
      simpa [execInstr, Store.set_def, Expr.eval, RingOK] using this
    all_goals rauto hp

theorem RI.s81 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81) :
    RI (step prog s k v) := by
  rwrite hp i81 ((s.cpu k).l "p")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inr ⟨by simp [secPc, inR, hp], rfl⟩, Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Expr.eval]⟩))
    · rdirty hp
  case hP =>
    intro _ _ _ _
    have := r13
    simpa [Clean, RingOK, execInstr, Store.set_def, Expr.eval, r14] using this
  case hown =>
    rclose hp

theorem RI.s118 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 118) :
    RI (step prog s k v) := by
  rpure hp i118
  rclose hp

theorem RI.s119 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 119) :
    RI (step prog s k v) := by
  rpure hp i119
  by_cases hv : v < 4098 <;> rclose hp

theorem RI.s122 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 122) :
    RI (step prog s k v) := by
  rpureb hp i122 ((s.cpu k).l "i" < (s.cpu k).l "n")

theorem RI.s124 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 124) :
    RI (step prog s k v) := by
  rwrite hp i124 0
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inr ⟨Or.inr rfl, by simp [Expr.eval]; omega⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1] at hc
      exact (pcell_not_buf hc (Or.inr rfl)).elim
    · rdirty hp
  case hP => intro h0; exact absurd rfl h0
  case hown => rclose hp

theorem RI.s127 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 127) :
    RI (step prog s k v) := by
  rpure hp i127
  rclose hp

theorem RI.s128 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 128) :
    RI (step prog s k v) := by
  rpureb hp i128 ((s.cpu k).l "done" < (s.cpu k).l "n")

theorem RI.s149 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 149) :
    RI (step prog s k v) := by
  rpure hp i149
  obtain ⟨-, c1, c2, c3, c4⟩ := RI.clean_held hI hJ h k (by simp [secPc, inR, hp])
    (by simp [dirtyOn, inR, hp])
  rclose hp

theorem RI.s150 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 150) :
    RI (step prog s k v) := by
  rpure hp i150
  rclose hp

theorem RI.s151 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 151) :
    RI (step prog s k v) := by
  rpure hp i151
  rclose hp

theorem RI.s152 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 152) :
    RI (step prog s k v) := by
  rpureb hp i152 ((s.cpu k).l "n" < 4097)

theorem RI.s153 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 153) :
    RI (step prog s k v) := by
  rpure hp i153
  rclose hp

theorem RI.s154 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 154) :
    RI (step prog s k v) := by
  rpure hp i154
  rclose hp

theorem RI.s155 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 155) :
    RI (step prog s k v) := by
  rpureb hp i155 ((s.cpu k).l "room" < (s.cpu k).l "need")

theorem RI.s183 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 183) :
    RI (step prog s k v) := by
  rpure hp i183
  rclose hp

theorem RI.s184 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 184) :
    RI (step prog s k v) := by
  rpureb hp i184 ((s.cpu k).l "room" < (s.cpu k).l "k")

theorem RI.s185 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 185) :
    RI (step prog s k v) := by
  rpure hp i185
  rclose hp

theorem RI.s186 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 186) :
    RI (step prog s k v) := by
  rpure hp i186
  rclose hp

theorem RI.s187 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 187) :
    RI (step prog s k v) := by
  rpure hp i187
  rclose hp

theorem RI.s188 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 188) :
    RI (step prog s k v) := by
  rpure hp i188
  rclose hp

theorem RI.s189 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 189) :
    RI (step prog s k v) := by
  rpure hp i189
  rclose hp

theorem RI.s190 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 190) :
    RI (step prog s k v) := by
  rpureb hp i190 ((s.cpu k).l "i" < (s.cpu k).l "k")

theorem RI.s191 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 191) :
    RI (step prog s k v) := by
  rpure hp i191
  rclose hp

theorem RI.s192 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 192) :
    RI (step prog s k v) := by
  obtain ⟨-, c1, c2, c3, c4⟩ := RI.clean_held hI hJ h k (by simp [secPc, inR, hp])
    (by simp [dirtyOn, inR, hp])
  rwrite hp i192 ((s.cpu k).l "p")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inr ⟨by simp [secPc, inR, hp], rfl⟩, Or.inr (Or.inl ⟨rfl, by simp [Expr.eval] <;> omega⟩)⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inr (Or.inl ⟨rfl, by simp [Expr.eval] <;> omega⟩)))
    · rdirty hp
  case hP =>
    intro _ _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [execInstr, Store.set_def, Expr.eval] using c1
    · simpa [execInstr, Store.set_def, Expr.eval] using c2
    · simpa [execInstr, Store.set_def, Expr.eval] using c3
    · intro j hj
      simp [execInstr, Store.set_def, Expr.eval] at hj ⊢
      split
      · rename_i heq; exfalso; omega
      · exact c4 j hj
  case hown =>
    constructor
    case w19 =>
      intro _ j hj
      have hj' : j < (s.cpu k).l "i" := by simpa [execInstr] using hj
      have := w19 j hj'
      simp [execInstr, Store.set_def, Expr.eval]
      split
      · rename_i heq; exfalso; omega
      · exact this
    all_goals rauto hp

theorem RI.s193 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 193) :
    RI (step prog s k v) := by
  obtain ⟨-, c1, c2, c3, c4⟩ := RI.clean_held hI hJ h k (by simp [secPc, inR, hp])
    (by simp [dirtyOn, inR, hp])
  rwrite hp i193 ((s.cpu k).l "p")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inr ⟨by simp [secPc, inR, hp], rfl⟩, Or.inr (Or.inr ⟨rfl, by simp [Expr.eval] <;> omega⟩)⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inr (Or.inr ⟨rfl, by simp [Expr.eval] <;> omega⟩)))
    · rdirty hp
  case hP =>
    intro _ _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [execInstr, Store.set_def, Expr.eval] using c1
    · simpa [execInstr, Store.set_def, Expr.eval] using c2
    · simpa [execInstr, Store.set_def, Expr.eval] using c3
    · intro j hj
      simp [execInstr, Store.set_def, Expr.eval] at hj ⊢
      split
      · rename_i heq; exfalso; omega
      · exact c4 j hj
  case hown =>
    constructor
    case w19 =>
      intro _ j hj
      have hj' : j < (s.cpu k).l "i" := by simpa [execInstr] using hj
      have := w19 j hj'
      simp [execInstr, Store.set_def, Expr.eval]
      split
      · rename_i heq; exfalso; omega
      · exact this
    all_goals rauto hp

theorem RI.s194 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 194) :
    RI (step prog s k v) := by
  rpure hp i194
  constructor
  case w19 =>
    intro _ j hj
    have hj' : j < (s.cpu k).l "i" + 1 := by simpa [execInstr, upd_apply, Expr.eval] using hj
    by_cases e : j = (s.cpu k).l "i"
    · rw [e]
      simpa [execInstr, upd_apply, Expr.eval] using
        And.intro (w21.trans w22.symm) (w22.trans w20)
    · simpa [execInstr, upd_apply, Expr.eval] using w19 j (by omega)
  all_goals rauto hp

theorem RI.s196 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 196) :
    RI (step prog s k v) := by
  obtain ⟨-, c1, c2, c3, c4⟩ := RI.clean_held hI hJ h k (by simp [secPc, inR, hp])
    (by simp [dirtyOn, inR, hp])
  rwrite hp i196 ((s.cpu k).l "p")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inr ⟨by simp [secPc, inR, hp], rfl⟩, Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inl ⟨Or.inr (Or.inl rfl), by simp [Expr.eval]⟩))
    · rdirty hp
  case hP =>
    intro _ _ _ hnd
    exact absurd (Or.inr ⟨by simp [execInstr], by simp [execInstr, hp, inR]⟩) hnd
  case hown =>
    constructor
    case w23 =>
      intro _
      refine ⟨by simp [execInstr, Store.set_def, Expr.eval], ?_, ?_, ?_, ?_⟩
      · simpa [execInstr, Store.set_def, Expr.eval] using c1
      · simp [execInstr, Store.set_def, Expr.eval] <;> omega
      · simp [execInstr, Store.set_def, Expr.eval] <;> omega
      · intro j hj
        simp [execInstr, Store.set_def, Expr.eval] at hj ⊢
        by_cases hjl : j < (s.cpu k).l "ln"
        · have := c4 j (by omega)
          exact (congrArg (s.g "ring") (by omega)).trans
            (this.trans (congrArg (s.g "hist") (by omega)))
        · have := (w19 (j - (s.cpu k).l "ln") (by omega)).1
          exact (congrArg (s.g "ring") (by omega)).trans
            (this.trans (congrArg (s.g "hist") (by omega)))
    all_goals rauto hp

theorem RI.s197 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 197) :
    RI (step prog s k v) := by
  rwrite hp i197 ((s.cpu k).l "p")
  case hw =>
    intro w i _ hnf
    refine exec_g_frame _ _ _ v (fun r hr e => hnf ?_)
    cases hr
    rw [e.1, e.2]
    exact Or.inl ⟨_, Or.inr ⟨by simp [secPc, inR, hp], rfl⟩, Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [Expr.eval]⟩⟩
  case hq =>
    intro q hqP
    refine ⟨fun w i hc => exec_g_frame _ _ _ v (fun r hr e => ?_), fun hd => ?_⟩
    · cases hr
      rw [e.1, e.2] at hc
      exact hqP (pcell_inj hc (Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [Expr.eval]⟩))
    · rdirty hp
  case hP =>
    intro _ _ _ _
    obtain ⟨e1, e2⟩ := w23
    simpa [Clean, RingOK, execInstr, Store.set_def, Expr.eval, e1] using e2
  case hown =>
    rclose hp

theorem RI.s198 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 198) :
    RI (step prog s k v) := by
  rpure hp i198
  rclose hp

theorem RI.s207 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 207) :
    RI (step prog s k v) := by
  rpure hp i207
  rclose hp

theorem RI.s208 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 208) :
    RI (step prog s k v) := by
  rpure hp i208
  rclose hp

theorem RI.s238 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 238) :
    RI (step prog s k v) := by
  rpure hp i238
  rclose hp

theorem RI.s239 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 239) :
    RI (step prog s k v) := by
  rpure hp i239
  rclose hp

theorem RI.s269 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 269) :
    RI (step prog s k v) := by
  rpure hp i269
  rclose hp

theorem RI.s292 (hI : Inv s) (hJ : J s) (h : RI s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 292) :
    RI (step prog s k v) := by
  rpure hp i292
  rclose hp

end Files.Pipe
