-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_wake

/-!
# files/pipe_wake_step.lean

The 45 instructions of files/pipe_wake.lean's `special4`, a lemma each
(`WI.s11` ...): files/pipe_wakeup.lean puts them together.

* The loads and tests on which a read, a write and a poll decide, with
  the CPU's facts opened at the pc (`wstd`, `wclose`); the two that
  enter a sleep (`WI.s98`, `WI.s164`: the condition is false under the
  lock the sequence word is read under).
* A CPU in debt of a wake stays in debt until it pays: the closer's
  path from its count's store to its wake (232 to 236, 289 to 295),
  and its verdict (`WI.s229`, `WI.s286`): if it is the one to free the
  pipe, nobody else has a stake in it, so nobody sleeps on it.
* The stores that can make a sleeper's condition true put their CPU in
  debt (80, 196, 221, 281); the maker's stores change no sleeper's
  pipe (11, 14, 15); the four wakes count a sequence word up, after
  which its sleepers' words are no longer what they read (83, 200,
  236, 295).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The instructions -/

set_option maxRecDepth 100000 in
theorem ii11 : prog[11]? = some (.store (Ref.at "len" (.var "np")) (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii14 : prog[14]? = some (.store (Ref.at "readers" (.var "np")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii15 : prog[15]? = some (.store (Ref.at "writers" (.var "np")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii66 : prog[66]? = some (.br (.ne (.var "ln") (.lit 0)) 87) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii80 : prog[80]? = some (.store (Ref.at "len" (.var "p")) (.sub (.var "ln") (.var "got"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii83 : prog[83]? = some (.fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii87 : prog[87]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii88 : prog[88]? = some (.br (.eq (.var "wr") (.lit 0)) 93) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii98 : prog[98]? = some (.load "sq" (Ref.at "rseq" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii138 : prog[138]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii139 : prog[139]? = some (.br (.eq (.var "rd") (.lit 0)) 149) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii155 : prog[155]? = some (.br (.lt (.var "room") (.var "need")) 183) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii164 : prog[164]? = some (.load "sq" (Ref.at "wseq" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii196 : prog[196]? = some (.store (Ref.at "len" (.var "p")) (.add (.var "ln") (.var "k"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii200 : prog[200]? = some (.fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii221 : prog[221]? = some (.store (Ref.at "readers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii229 : prog[229]? = some (.br (.and (.eq (.var "rd") (.lit 0)) (.and (.eq (.var "wr") (.lit 0)) (.eq (.var "pn") (.lit 0)))) 232) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii232 : prog[232]? = some (.store (Ref.at "pins" (.var "p")) (.add (.var "pn") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii234 : prog[234]? = some (.br (.eq (.var "last") (.lit 0)) 257) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii235 : prog[235]? = some (.br (.ne (.var "rdr") (.lit 0)) 238) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii236 : prog[236]? = some (.fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii281 : prog[281]? = some (.store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii286 : prog[286]? = some (.br (.and (.eq (.var "rd") (.lit 0)) (.and (.eq (.var "wr") (.lit 0)) (.eq (.var "pn") (.lit 0)))) 289) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii289 : prog[289]? = some (.store (Ref.at "pins" (.var "p")) (.add (.var "pn") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii291 : prog[291]? = some (.br (.eq (.var "last") (.lit 0)) 314) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii292 : prog[292]? = some (.br (.ne (.var "rdr") (.lit 0)) 295) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii295 : prog[295]? = some (.fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii331 : prog[331]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii332 : prog[332]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii334 : prog[334]? = some (.assign "ev" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii335 : prog[335]? = some (.br (.ne (.var "ln") (.lit 0)) 338) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii336 : prog[336]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLIN" 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii337 : prog[337]? = some (.jmp 338) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii338 : prog[338]? = some (.br (.eq (.var "wr") (.lit 0)) 341) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii339 : prog[339]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLHUP" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii340 : prog[340]? = some (.jmp 341) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii354 : prog[354]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii355 : prog[355]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii357 : prog[357]? = some (.assign "ev" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii358 : prog[358]? = some (.br (.lt (.var "ln") (.sym "PIPE_SIZE" 4096)) 361) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii359 : prog[359]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLOUT" 4))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii360 : prog[360]? = some (.jmp 361) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii361 : prog[361]? = some (.br (.eq (.var "rd") (.lit 0)) 364) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii362 : prog[362]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLERR" 8))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii363 : prog[363]? = some (.jmp 364) := by rw [prog_eq]; rfl

/-! ## A step that writes none of the words -/

theorem WI.pure (h : WI s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ w i, wkWord w = true → g' w i = s.g w i)
    (hown : WkOK g' c')
    (hkR : inR [(99, 108)] c'.pc = true → g' "rseq" (c'.l "p") = c'.l "sq" →
      (g' "len" (c'.l "p") = 0 ∧ g' "writers" (c'.l "p") ≠ 0) ∨
      ∃ x, oweR (upd s.cpu k c' x) (c'.l "p"))
    (hkW : inR [(165, 174)] c'.pc = true → g' "wseq" (c'.l "p") = c'.l "sq" →
      (4096 - g' "len" (c'.l "p") < c'.l "need" ∧ g' "readers" (c'.l "p") ≠ 0) ∨
      ∃ x, oweW (upd s.cpu k c' x) (c'.l "p"))
    (hstR : ∀ c, c ≠ k → inR [(99, 108)] (s.cpu c).pc = true →
      oweR (s.cpu k) ((s.cpu c).l "p") → oweR c' ((s.cpu c).l "p"))
    (hstW : ∀ c, c ≠ k → inR [(165, 174)] (s.cpu c).pc = true →
      oweW (s.cpu k) ((s.cpu c).l "p") → oweW c' ((s.cpu c).l "p")) :
    WI { s with g := g', cpu := upd s.cpu k c' } :=
  h.gen k c' g'
    (fun c _ _ => ⟨hw _ _ (by decide), hw _ _ (by decide), hw _ _ (by decide)⟩)
    (fun P => ⟨Nat.le_of_eq (hw _ _ (by decide)).symm, Nat.le_of_eq (hw _ _ (by decide)).symm⟩)
    hown hkR hkW
    (fun c hck hr _ => ⟨fun hc => Or.inl (by
      rw [hw _ _ (by decide), hw _ _ (by decide)]; exact hc), hstR c hck hr⟩)
    (fun c hck hr _ => ⟨fun hc => Or.inl (by
      rw [hw _ _ (by decide), hw _ _ (by decide)]; exact hc), hstW c hck hr⟩)

/-! ## Who has a stake -/

set_option maxRecDepth 100000 in
theorem stk_tab : ∀ pc, pc < 366 →
    (heldPc pc || inR [(99, 108)] pc || inR [(165, 174)] pc) = true → stkP pc = true := by
  decide +kernel

theorem held_stk {pc : Nat} (h : heldPc pc = true) : stkP pc = true := by
  have hlt : pc < 366 := by sub_held
  exact stk_tab pc hlt (by simp [h])

theorem sleep_stk {pc : Nat} (h : inR [(99, 108)] pc = true ∨ inR [(165, 174)] pc = true) :
    stkP pc = true := by
  have hlt : pc < 366 := by
    rcases h with h | h <;>
      (simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
        decide_eq_true_eq] at h; omega)
  rcases h with h | h <;> exact stk_tab pc hlt (by simp [h])

theorem mk_view16 {c : Cpu} (h : inR [(10, 16)] c.pc = true) :
    (view c).mkr = c.l "np" ∧ npnzPc c.pc = true := by
  have hb : 10 ≤ c.pc ∧ c.pc ≤ 16 := by
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq] at h; omega
  have h9 : c.pc ≠ 9 := by omega
  refine ⟨by simp [view, mKd, h9, h, Src.eval], ?_⟩
  simp only [npnzPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

/-- A maker's pipe is not the pipe of a CPU with a stake by its pc. -/
theorem mk_ne (hJ : J s) {c k : Fin n} (hck : c ≠ k) (hk : inR [(10, 16)] (s.cpu k).pc = true)
    (hc : stkP (s.cpu c).pc = true) : (s.cpu c).l "p" ≠ (s.cpu k).l "np" := by
  intro e
  obtain ⟨hm, hz⟩ := mk_view16 hk
  have hst := stkP_stake (hJ.loc c) hc
  rw [e] at hst
  exact (hJ.alone k _ ((hJ.loc k).npnz hz) (Or.inr hm)).1 c hck hst

/-- Two holders of sections have different pipes. -/
theorem held_ne (hI : Inv s) {c k : Fin n} (hck : c ≠ k) (hc : heldPc (s.cpu c).pc = true)
    (hk : heldPc (s.cpu k).pc = true) : (s.cpu c).l "p" ≠ (s.cpu k).l "p" := fun e =>
  hck (mutex_l hI c k (Or.inl hc) (Or.inl hk)
    (by rw [(hI.cpu c).lp (Or.inr hc), (hI.cpu k).lp (Or.inr hk), e]))

/-! ## The macros -/

set_option hygiene false in
macro "wopen " hp:ident : tactic =>
  `(tactic| (
    obtain ⟨e1, e2, e3, e4, sr, f1, f2, f3, f4, sw, p1, p2, p3, p4, p5, p6, p7, p8, p9, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := h.cpu k
    simp only [$hp:ident, inR, List.any_cons, List.any_nil, Nat.reduceLeDiff, decide_true,
      decide_false, Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_true, Bool.true_and,
      Bool.false_and, Bool.false_or, Bool.true_or, Bool.false_eq_true, true_implies,
      false_implies] at e1 e2 e3 e4 sr f1 f2 f3 f4 sw p1 p2 p3 p4 p5 p6 p7 p8 p9 q1 q2 q3 q4 q5 q6 q7 q8 q9))

set_option hygiene false in
macro "wauto " hp:ident : tactic =>
  `(tactic| first
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def]; done)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def]; assumption)
    | (simp [execInstr, $hp:ident, inR, upd_apply, Expr.eval, Cond.eval, Store.set_def, *] <;>
        omega))

set_option hygiene false in
macro "wclose " hp:ident : tactic => `(tactic| (constructor <;> wauto $hp))

set_option hygiene false in
/-- `WI.pure`'s goals but the CPU's own facts, for an instruction that
lands in no sleep and was in no debt. -/
macro "wstd " hp:ident : tactic =>
  `(tactic| (
    refine h.pure k _ _
      (by first
        | (intro w i _; simp [execInstr]; done)
        | exact fun w i hw => exec_g_frame _ _ _ v (fun r hr e => by
            cases hr; rw [e.1] at hw; exact absurd hw (by decide)))
      ?_
      (by intro hr; simp [execInstr, $hp:ident, inR] at hr)
      (by intro hr; simp [execInstr, $hp:ident, inR] at hr)
      (by intro c _ _ ho; simp [oweR, inR, $hp:ident] at ho)
      (by intro c _ _ ho; simp [oweW, inR, $hp:ident] at ho)))

set_option hygiene false in
macro "wstep " hp:ident pn:ident : tactic =>
  `(tactic| (
    have hinsN := $pn
    rw [← $hp] at hinsN
    rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    wopen $hp))

set_option hygiene false in
/-- A test, its condition decided. -/
macro "wbr " hcnd:ident hp:ident : tactic =>
  `(tactic| simp only [execInstr, Cond.eval, Expr.eval, bne_iff_ne, beq_iff_eq, ne_eq,
      Bool.and_eq_true, decide_eq_true_eq, $hcnd:ident, not_true_eq_false, not_false_eq_true,
      and_true, true_and, and_false, false_and, eq_self, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, $hp:ident])

/-! ## The cases -/

theorem WI.s11 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 11) : WI (step prog s k v) := by
  wstep hp ii11
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
      mk_ne hJ hck (by simp [inR, hp]) (held_stk hh)
    simp [execInstr, Store.set_def, Expr.eval, hne]
  · intro P
    simp [execInstr, Store.set_def, Expr.eval]
  · wclose hp
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
      mk_ne hJ hck (by simp [inR, hp]) (sleep_stk (Or.inl hr))
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, hne] <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
      mk_ne hJ hck (by simp [inR, hp]) (sleep_stk (Or.inr hr))
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, hne] <;> omega

theorem WI.s14 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 14) : WI (step prog s k v) := by
  wstep hp ii14
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
      mk_ne hJ hck (by simp [inR, hp]) (held_stk hh)
    simp [execInstr, Store.set_def, Expr.eval, hne]
  · intro P
    simp [execInstr, Store.set_def, Expr.eval]
  · wclose hp
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
      mk_ne hJ hck (by simp [inR, hp]) (sleep_stk (Or.inl hr))
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, hne] <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
      mk_ne hJ hck (by simp [inR, hp]) (sleep_stk (Or.inr hr))
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, hne] <;> omega

theorem WI.s15 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 15) : WI (step prog s k v) := by
  wstep hp ii15
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
      mk_ne hJ hck (by simp [inR, hp]) (held_stk hh)
    simp [execInstr, Store.set_def, Expr.eval, hne]
  · intro P
    simp [execInstr, Store.set_def, Expr.eval]
  · wclose hp
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
      mk_ne hJ hck (by simp [inR, hp]) (sleep_stk (Or.inl hr))
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, hne] <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "np" :=
      mk_ne hJ hck (by simp [inR, hp]) (sleep_stk (Or.inr hr))
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, hne] <;> omega

theorem WI.s66 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 66) : WI (step prog s k v) := by
  wstep hp ii66
  have hln := (hR.sec k).r1 (by rw [hp]; decide)
  by_cases hcnd : (s.cpu k).l "ln" = 0
  · wbr hcnd hp; wstd hp; rw [hcnd] at hln; wclose hp
  · wbr hcnd hp; wstd hp; wclose hp

theorem WI.s80 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 80) : WI (step prog s k v) := by
  wstep hp ii80
  have r1 := (hR.sec k).r1 (by rw [hp]; decide)
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "p" :=
      held_ne hI hck hh (by simp [heldPc, inR, hp])
    simp [execInstr, Store.set_def, Expr.eval, hne]
  · intro P
    simp [execInstr, Store.set_def, Expr.eval]
  · wclose hp
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    obtain ⟨h1, h2⟩ := hc
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · rw [e] at h1 h2 ⊢
      refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> omega
    · refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e] <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨by simpa [execInstr] using e.symm, Or.inl (by simp [execInstr, hp, inR])⟩
    · obtain ⟨h1, h2⟩ := hc
      refine Or.inl ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e] <;> omega

theorem WI.s83 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 83) : WI (step prog s k v) := by
  wstep hp ii83
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    simp [execInstr, Store.set_def, Expr.eval]
  · intro P
    by_cases e : P = (s.cpu k).l "p"
    · rw [e]; refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval]
    · refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e]
  · wclose hp
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> (try split) <;> omega
  · intro c hck hr hq
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "p" := fun e => by
      simp [execInstr, Store.set_def, Expr.eval, e] at hq
    refine ⟨fun hc => Or.inl ?_, fun ho => absurd ho.1.symm hne⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> omega

theorem WI.s87 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 87) : WI (step prog s k v) := by
  wstep hp ii87
  wstd hp
  wclose hp

theorem WI.s88 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 88) : WI (step prog s k v) := by
  wstep hp ii88
  by_cases hcnd : (s.cpu k).l "wr" = 0 <;> (wbr hcnd hp; wstd hp; wclose hp)

theorem WI.s98 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 98) : WI (step prog s k v) := by
  wstep hp ii98
  refine h.pure k _ _ (by intro w i _; simp [execInstr]) ?_ ?_
    (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro c _ _ ho; simp [oweR, inR, hp] at ho)
    (by intro c _ _ ho; simp [oweW, inR, hp] at ho)
  · wclose hp
  · intro _ _
    refine Or.inl ⟨?_, ?_⟩ <;> simp [execInstr, upd_apply] <;> omega

theorem WI.s138 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 138) : WI (step prog s k v) := by
  wstep hp ii138
  wstd hp
  wclose hp

theorem WI.s139 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 139) : WI (step prog s k v) := by
  wstep hp ii139
  by_cases hcnd : (s.cpu k).l "rd" = 0
  · wbr hcnd hp; wstd hp; rw [hcnd] at f1; wclose hp
  · wbr hcnd hp; wstd hp; wclose hp

theorem WI.s155 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 155) : WI (step prog s k v) := by
  wstep hp ii155
  have h4 := (hR.sec k).w4 (by rw [hp]; decide)
  have h5 := (hR.sec k).w5 (by rw [hp]; decide)
  by_cases hcnd : (s.cpu k).l "room" < (s.cpu k).l "need"
  · wbr hcnd hp; wstd hp; wclose hp
  · wbr hcnd hp; wstd hp; wclose hp

theorem WI.s164 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 164) : WI (step prog s k v) := by
  wstep hp ii164
  refine h.pure k _ _ (by intro w i _; simp [execInstr]) ?_
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_
    (by intro c _ _ ho; simp [oweR, inR, hp] at ho)
    (by intro c _ _ ho; simp [oweW, inR, hp] at ho)
  · wclose hp
  · intro _ _
    refine Or.inl ⟨?_, ?_⟩ <;> simp [execInstr, upd_apply] <;> omega

theorem WI.s196 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 196) : WI (step prog s k v) := by
  wstep hp ii196
  have h4 := (hR.sec k).w4 (by rw [hp]; decide)
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "p" :=
      held_ne hI hck hh (by simp [heldPc, inR, hp])
    simp [execInstr, Store.set_def, Expr.eval, hne]
  · intro P
    simp [execInstr, Store.set_def, Expr.eval]
  · wclose hp
  · intro c hck hr hq
    refine ⟨fun hc => ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨by simpa [execInstr] using e.symm, Or.inl (by simp [execInstr, hp, inR])⟩
    · obtain ⟨h1, h2⟩ := hc
      refine Or.inl ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e] <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    obtain ⟨h1, h2⟩ := hc
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · rw [e] at h1 h2 ⊢
      refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> omega
    · refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e] <;> omega

theorem WI.s200 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 200) : WI (step prog s k v) := by
  wstep hp ii200
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    simp [execInstr, Store.set_def, Expr.eval]
  · intro P
    by_cases e : P = (s.cpu k).l "p"
    · rw [e]; refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval]
    · refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e]
  · wclose hp
  · intro c hck hr hq
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "p" := fun e => by
      simp [execInstr, Store.set_def, Expr.eval, e] at hq
    refine ⟨fun hc => Or.inl ?_, fun ho => absurd ho.1.symm hne⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> (try split) <;> omega

theorem WI.s221 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 221) : WI (step prog s k v) := by
  wstep hp ii221
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "p" :=
      held_ne hI hck hh (by simp [heldPc, inR, hp])
    simp [execInstr, Store.set_def, Expr.eval, hne]
  · intro P
    simp [execInstr, Store.set_def, Expr.eval]
  · wclose hp
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> (try split) <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨by simpa [execInstr] using e.symm, Or.inl (by simp [execInstr, hp, inR])⟩
    · obtain ⟨h1, h2⟩ := hc
      refine Or.inl ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e] <;> omega

theorem WI.s229 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 229) : WI (step prog s k v) := by
  have hinsN := ii229
  rw [← hp] at hinsN
  have hJ' := J_step hI hJ k v
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    at hJ' ⊢
  wopen hp
  have hpz := (hJ.loc k).pnz (by rw [hp]; decide)
  by_cases hcnd : (s.cpu k).l "rd" = 0 ∧ (s.cpu k).l "wr" = 0 ∧ (s.cpu k).l "pn" = 0
  · have hal := hJ'.alone k ((s.cpu k).l "p") hpz (Or.inl (by
      simp [upd_same, view, fRd, inR, execInstr, Cond.eval, Expr.eval, hp, hcnd, Src.eval]))
    wbr hcnd hp
    refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
      (by intro hr; simp [inR] at hr) (by intro c _ _ ho; simp [oweR, inR, hp] at ho) ?_
    · wclose hp
    ·
      rintro c hck hr ⟨e, -⟩
      exfalso
      refine hal.1 c hck ?_
      rw [e]
      simpa [upd_ne _ _ _ _ hck] using stkP_stake (hJ.loc c) (sleep_stk (Or.inr hr))
  · wbr hcnd hp
    refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
      (by intro hr; simp [inR] at hr) (by intro c _ _ ho; simp [oweR, inR, hp] at ho) ?_
    · wclose hp
    ·
      rintro c _ _ ⟨e, -⟩
      exact ⟨e, Or.inl (by simp [inR])⟩

theorem WI.s232 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 232) : WI (step prog s k v) := by
  wstep hp ii232
  have hl0 := (hJ.loc k).last0 (by rw [hp]; decide)
  refine h.pure k _ _
    (fun w i hw => exec_g_frame _ _ _ v (fun r hr e => by
      cases hr; rw [e.1] at hw; exact absurd hw (by decide)))
    ?_ (by intro hr; simp [execInstr, hp, inR] at hr) (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro c _ _ ho; simp [oweR, inR, hp] at ho) ?_
  · wclose hp
  · rintro c _ _ ⟨e, -⟩
    exact ⟨by simpa [execInstr] using e, Or.inr ⟨by simp [execInstr, hp, inR], by
      simpa [execInstr] using hl0⟩⟩

theorem WI.s234 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 234) : WI (step prog s k v) := by
  wstep hp ii234
  by_cases hcnd : (s.cpu k).l "last" = 0
  · wbr hcnd hp
    refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
      (by intro hr; simp [inR] at hr) (by intro c _ _ ho; simp [oweR, inR, hp] at ho) ?_
    · wclose hp
    · rintro c _ _ ⟨e, -⟩
      exact ⟨e, Or.inl (by simp [inR])⟩
  · wbr hcnd hp
    refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
      (by intro hr; simp [inR] at hr) (by intro c _ _ ho; simp [oweR, inR, hp] at ho) ?_
    · wclose hp
    · rintro c _ _ ⟨e, ho⟩
      simp [inR, hp, hcnd] at ho

theorem WI.s235 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 235) : WI (step prog s k v) := by
  wstep hp ii235
  have hcnd : (s.cpu k).l "rdr" = 1 := (hJ.loc k).rdr1 (by rw [hp]; decide)
  wbr hcnd hp
  refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
    (by intro hr; simp [inR] at hr) (by intro c _ _ ho; simp [oweR, inR, hp] at ho) ?_
  · wclose hp
  · rintro c _ _ ⟨e, -⟩
    exact ⟨e, Or.inl (by simp [inR])⟩

theorem WI.s236 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 236) : WI (step prog s k v) := by
  wstep hp ii236
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    simp [execInstr, Store.set_def, Expr.eval]
  · intro P
    by_cases e : P = (s.cpu k).l "p"
    · rw [e]; refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval]
    · refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e]
  · wclose hp
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> (try split) <;> omega
  · intro c hck hr hq
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "p" := fun e => by
      simp [execInstr, Store.set_def, Expr.eval, e] at hq
    refine ⟨fun hc => Or.inl ?_, fun ho => absurd ho.1.symm hne⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> omega

theorem WI.s281 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 281) : WI (step prog s k v) := by
  wstep hp ii281
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "p" :=
      held_ne hI hck hh (by simp [heldPc, inR, hp])
    simp [execInstr, Store.set_def, Expr.eval, hne]
  · intro P
    simp [execInstr, Store.set_def, Expr.eval]
  · wclose hp
  · intro c hck hr hq
    refine ⟨fun hc => ?_, fun ho => by simp [oweR, inR, hp] at ho⟩
    by_cases e : (s.cpu c).l "p" = (s.cpu k).l "p"
    · exact Or.inr ⟨by simpa [execInstr] using e.symm, Or.inl (by simp [execInstr, hp, inR])⟩
    · obtain ⟨h1, h2⟩ := hc
      refine Or.inl ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e] <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> (try split) <;> omega

theorem WI.s286 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 286) : WI (step prog s k v) := by
  have hinsN := ii286
  rw [← hp] at hinsN
  have hJ' := J_step hI hJ k v
  rw [Model.step_exec prog s k v hinsN (by intro a b e; cases e) (by intro a b e; cases e)]
    at hJ' ⊢
  wopen hp
  have hpz := (hJ.loc k).pnz (by rw [hp]; decide)
  by_cases hcnd : (s.cpu k).l "rd" = 0 ∧ (s.cpu k).l "wr" = 0 ∧ (s.cpu k).l "pn" = 0
  · have hal := hJ'.alone k ((s.cpu k).l "p") hpz (Or.inl (by
      simp [upd_same, view, fRd, inR, execInstr, Cond.eval, Expr.eval, hp, hcnd, Src.eval]))
    wbr hcnd hp
    refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
      (by intro hr; simp [inR] at hr) ?_ (by intro c _ _ ho; simp [oweW, inR, hp] at ho)
    · wclose hp
    ·
      rintro c hck hr ⟨e, -⟩
      exfalso
      refine hal.1 c hck ?_
      rw [e]
      simpa [upd_ne _ _ _ _ hck] using stkP_stake (hJ.loc c) (sleep_stk (Or.inl hr))
  · wbr hcnd hp
    refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
      (by intro hr; simp [inR] at hr) ?_ (by intro c _ _ ho; simp [oweW, inR, hp] at ho)
    · wclose hp
    ·
      rintro c _ _ ⟨e, -⟩
      exact ⟨e, Or.inl (by simp [inR])⟩

theorem WI.s289 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 289) : WI (step prog s k v) := by
  wstep hp ii289
  have hl0 := (hJ.loc k).last0 (by rw [hp]; decide)
  refine h.pure k _ _
    (fun w i hw => exec_g_frame _ _ _ v (fun r hr e => by
      cases hr; rw [e.1] at hw; exact absurd hw (by decide)))
    ?_ (by intro hr; simp [execInstr, hp, inR] at hr) (by intro hr; simp [execInstr, hp, inR] at hr)
    ?_ (by intro c _ _ ho; simp [oweW, inR, hp] at ho)
  · wclose hp
  · rintro c _ _ ⟨e, -⟩
    exact ⟨by simpa [execInstr] using e, Or.inr ⟨by simp [execInstr, hp, inR], by
      simpa [execInstr] using hl0⟩⟩

theorem WI.s291 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 291) : WI (step prog s k v) := by
  wstep hp ii291
  by_cases hcnd : (s.cpu k).l "last" = 0
  · wbr hcnd hp
    refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
      (by intro hr; simp [inR] at hr) ?_ (by intro c _ _ ho; simp [oweW, inR, hp] at ho)
    · wclose hp
    · rintro c _ _ ⟨e, -⟩
      exact ⟨e, Or.inl (by simp [inR])⟩
  · wbr hcnd hp
    refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
      (by intro hr; simp [inR] at hr) ?_ (by intro c _ _ ho; simp [oweW, inR, hp] at ho)
    · wclose hp
    · rintro c _ _ ⟨e, ho⟩
      simp [inR, hp, hcnd] at ho

theorem WI.s292 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 292) : WI (step prog s k v) := by
  wstep hp ii292
  have hcnd : (s.cpu k).l "rdr" = 0 := (hJ.loc k).rdr0 (by rw [hp]; decide)
  wbr hcnd hp
  refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
    (by intro hr; simp [inR] at hr) ?_ (by intro c _ _ ho; simp [oweW, inR, hp] at ho)
  · wclose hp
  · rintro c _ _ ⟨e, -⟩
    exact ⟨e, Or.inl (by simp [inR])⟩

theorem WI.s295 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 295) : WI (step prog s k v) := by
  wstep hp ii295
  refine h.gen k _ _ ?_ ?_ ?_ (by intro hr; simp [execInstr, hp, inR] at hr)
    (by intro hr; simp [execInstr, hp, inR] at hr) ?_ ?_
  · intro c hck hh
    simp [execInstr, Store.set_def, Expr.eval]
  · intro P
    by_cases e : P = (s.cpu k).l "p"
    · rw [e]; refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval]
    · refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e]
  · wclose hp
  · intro c hck hr hq
    have hne : (s.cpu c).l "p" ≠ (s.cpu k).l "p" := fun e => by
      simp [execInstr, Store.set_def, Expr.eval, e] at hq
    refine ⟨fun hc => Or.inl ?_, fun ho => absurd ho.1.symm hne⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> (try split) <;> omega

theorem WI.s331 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 331) : WI (step prog s k v) := by
  wstep hp ii331
  wstd hp
  wclose hp

theorem WI.s332 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 332) : WI (step prog s k v) := by
  wstep hp ii332
  wstd hp
  wclose hp

theorem WI.s334 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 334) : WI (step prog s k v) := by
  wstep hp ii334
  wstd hp
  wclose hp

theorem WI.s335 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 335) : WI (step prog s k v) := by
  wstep hp ii335
  by_cases hcnd : (s.cpu k).l "ln" = 0 <;> (wbr hcnd hp; wstd hp; wclose hp)

theorem WI.s336 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 336) : WI (step prog s k v) := by
  wstep hp ii336
  wstd hp
  wclose hp

theorem WI.s337 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 337) : WI (step prog s k v) := by
  wstep hp ii337
  wstd hp
  wclose hp

theorem WI.s338 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 338) : WI (step prog s k v) := by
  wstep hp ii338
  by_cases hcnd : (s.cpu k).l "wr" = 0 <;> (wbr hcnd hp; wstd hp; wclose hp)

theorem WI.s339 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 339) : WI (step prog s k v) := by
  wstep hp ii339
  wstd hp
  wclose hp

theorem WI.s340 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 340) : WI (step prog s k v) := by
  wstep hp ii340
  wstd hp
  constructor
  case p9 =>
    intro _
    have h1 := p8.1
    have h2 := p8.2
    by_cases hl : (s.cpu k).l "ln" = 0 <;> simp [execInstr, h1, h2, hl]
  all_goals wauto hp

theorem WI.s354 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 354) : WI (step prog s k v) := by
  wstep hp ii354
  wstd hp
  wclose hp

theorem WI.s355 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 355) : WI (step prog s k v) := by
  wstep hp ii355
  wstd hp
  wclose hp

theorem WI.s357 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 357) : WI (step prog s k v) := by
  wstep hp ii357
  wstd hp
  wclose hp

theorem WI.s358 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 358) : WI (step prog s k v) := by
  wstep hp ii358
  by_cases hcnd : (s.cpu k).l "ln" < 4096 <;> (wbr hcnd hp; wstd hp; wclose hp)

theorem WI.s359 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 359) : WI (step prog s k v) := by
  wstep hp ii359
  wstd hp
  wclose hp

theorem WI.s360 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 360) : WI (step prog s k v) := by
  wstep hp ii360
  wstd hp
  wclose hp

theorem WI.s361 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 361) : WI (step prog s k v) := by
  wstep hp ii361
  by_cases hcnd : (s.cpu k).l "rd" = 0 <;> (wbr hcnd hp; wstd hp; wclose hp)

theorem WI.s362 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 362) : WI (step prog s k v) := by
  wstep hp ii362
  wstd hp
  wclose hp

theorem WI.s363 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 363) : WI (step prog s k v) := by
  wstep hp ii363
  wstd hp
  constructor
  case q9 =>
    intro _
    have h1 := q8.1
    have h2 := q8.2
    by_cases hl : (s.cpu k).l "ln" < 4096 <;> simp [execInstr, h1, h2, hl]
  all_goals wauto hp

end Files.Pipe
