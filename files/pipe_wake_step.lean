-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_wake

/-!
# files/pipe_wake_step.lean

The 39 instructions of files/pipe_wake.lean's `special4`, a lemma each
(`WI.s11` ...): files/pipe_wakeup.lean puts them together.

* The loads and tests on which a read, a write and a poll decide, with
  the CPU's facts opened at the pc (`wstd`, `wclose`); the two that
  enter a sleep (`WI.s98`, `WI.s164`: the condition is false under the
  lock the sequence word is read under).
* A CPU in debt of a wake stays in debt until it pays: the closer's
  path from its count's store, through its release of the lock, to
  its wake (222 to 227, 256 to 260). Every closer wakes: there is no
  verdict under the lock any more (PLAN.md, p4).
* The stores that can make a sleeper's condition true put their CPU in
  debt (80, 196, 221, 255); the maker's stores change no sleeper's
  pipe (11, 14, 15); the four wakes count a sequence word up, after
  which its sleepers' words are no longer what they read (83, 200,
  227, 260).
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
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
theorem ii226 : prog[226]? = some (.br (.ne (.var "rdr") (.lit 0)) 229) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii227 : prog[227]? = some (.fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii255 : prog[255]? = some (.store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
theorem ii257 : prog[257]? = some (.br (.ne (.var "rdr") (.lit 0)) 260) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii260 : prog[260]? = some (.fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii279 : prog[279]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii280 : prog[280]? = some (.load "wr" (Ref.at "writers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii282 : prog[282]? = some (.assign "ev" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii283 : prog[283]? = some (.br (.ne (.var "ln") (.lit 0)) 286) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii284 : prog[284]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLIN" 1))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii285 : prog[285]? = some (.jmp 286) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii286 : prog[286]? = some (.br (.eq (.var "wr") (.lit 0)) 289) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii287 : prog[287]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLHUP" 16))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii288 : prog[288]? = some (.jmp 289) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii302 : prog[302]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii303 : prog[303]? = some (.load "rd" (Ref.at "readers" (.var "p"))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii305 : prog[305]? = some (.assign "ev" (.lit 0)) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii306 : prog[306]? = some (.br (.lt (.var "ln") (.sym "PIPE_SIZE" 4096)) 309) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii307 : prog[307]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLOUT" 4))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii308 : prog[308]? = some (.jmp 309) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii309 : prog[309]? = some (.br (.eq (.var "rd") (.lit 0)) 312) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii310 : prog[310]? = some (.assign "ev" (.add (.var "ev") (.sym "POLLERR" 8))) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem ii311 : prog[311]? = some (.jmp 312) := by rw [prog_eq]; rfl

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
theorem stk_tab : ∀ pc, pc < 314 →
    (heldPc pc || inR [(99, 108)] pc || inR [(165, 174)] pc) = true → stkP pc = true := by
  decide +kernel

theorem held_stk {pc : Nat} (h : heldPc pc = true) : stkP pc = true := by
  have hlt : pc < 314 := by sub_held
  exact stk_tab pc hlt (by simp [h])

theorem sleep_stk {pc : Nat} (h : inR [(99, 108)] pc = true ∨ inR [(165, 174)] pc = true) :
    stkP pc = true := by
  have hlt : pc < 314 := by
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
    · exact Or.inr ⟨by simpa [execInstr] using e.symm, by simp [execInstr, hp, inR]⟩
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
    · exact Or.inr ⟨by simpa [execInstr] using e.symm, by simp [execInstr, hp, inR]⟩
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
    · exact Or.inr ⟨by simpa [execInstr] using e.symm, by simp [execInstr, hp, inR]⟩
    · obtain ⟨h1, h2⟩ := hc
      refine Or.inl ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e] <;> omega

theorem WI.s226 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 226) : WI (step prog s k v) := by
  wstep hp ii226
  have hcnd : (s.cpu k).l "rdr" = 1 := (hJ.loc k).rdr1 (by rw [hp]; decide)
  wbr hcnd hp
  refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
    (by intro hr; simp [inR] at hr) (by intro c _ _ ho; simp [oweR, inR, hp] at ho) ?_
  · wclose hp
  · rintro c _ _ ⟨e, -⟩
    exact ⟨e, by simp [inR]⟩

theorem WI.s227 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 227) : WI (step prog s k v) := by
  wstep hp ii227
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

theorem WI.s255 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 255) : WI (step prog s k v) := by
  wstep hp ii255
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
    · exact Or.inr ⟨by simpa [execInstr] using e.symm, by simp [execInstr, hp, inR]⟩
    · obtain ⟨h1, h2⟩ := hc
      refine Or.inl ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval, e] <;> omega
  · intro c hck hr hq
    refine ⟨fun hc => Or.inl ?_, fun ho => by simp [oweW, inR, hp] at ho⟩
    obtain ⟨h1, h2⟩ := hc
    refine ⟨?_, ?_⟩ <;> simp [execInstr, Store.set_def, Expr.eval] <;> (try split) <;> omega

theorem WI.s257 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 257) : WI (step prog s k v) := by
  wstep hp ii257
  have hcnd : (s.cpu k).l "rdr" = 0 := (hJ.loc k).rdr0 (by rw [hp]; decide)
  wbr hcnd hp
  refine h.pure k _ _ (by intro w i _; simp) ?_ (by intro hr; simp [inR] at hr)
    (by intro hr; simp [inR] at hr) ?_ (by intro c _ _ ho; simp [oweW, inR, hp] at ho)
  · wclose hp
  · rintro c _ _ ⟨e, -⟩
    exact ⟨e, by simp [inR]⟩

theorem WI.s260 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 260) : WI (step prog s k v) := by
  wstep hp ii260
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

theorem WI.s279 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 279) : WI (step prog s k v) := by
  wstep hp ii279
  wstd hp
  wclose hp

theorem WI.s280 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 280) : WI (step prog s k v) := by
  wstep hp ii280
  wstd hp
  wclose hp

theorem WI.s282 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 282) : WI (step prog s k v) := by
  wstep hp ii282
  wstd hp
  wclose hp

theorem WI.s283 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 283) : WI (step prog s k v) := by
  wstep hp ii283
  by_cases hcnd : (s.cpu k).l "ln" = 0 <;> (wbr hcnd hp; wstd hp; wclose hp)

theorem WI.s284 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 284) : WI (step prog s k v) := by
  wstep hp ii284
  wstd hp
  wclose hp

theorem WI.s285 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 285) : WI (step prog s k v) := by
  wstep hp ii285
  wstd hp
  wclose hp

theorem WI.s286 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 286) : WI (step prog s k v) := by
  wstep hp ii286
  by_cases hcnd : (s.cpu k).l "wr" = 0 <;> (wbr hcnd hp; wstd hp; wclose hp)

theorem WI.s287 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 287) : WI (step prog s k v) := by
  wstep hp ii287
  wstd hp
  wclose hp

theorem WI.s288 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 288) : WI (step prog s k v) := by
  wstep hp ii288
  wstd hp
  constructor
  case p9 =>
    intro _
    have h1 := p8.1
    have h2 := p8.2
    by_cases hl : (s.cpu k).l "ln" = 0 <;> simp [execInstr, h1, h2, hl]
  all_goals wauto hp

theorem WI.s302 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 302) : WI (step prog s k v) := by
  wstep hp ii302
  wstd hp
  wclose hp

theorem WI.s303 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 303) : WI (step prog s k v) := by
  wstep hp ii303
  wstd hp
  wclose hp

theorem WI.s305 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 305) : WI (step prog s k v) := by
  wstep hp ii305
  wstd hp
  wclose hp

theorem WI.s306 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 306) : WI (step prog s k v) := by
  wstep hp ii306
  by_cases hcnd : (s.cpu k).l "ln" < 4096 <;> (wbr hcnd hp; wstd hp; wclose hp)

theorem WI.s307 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 307) : WI (step prog s k v) := by
  wstep hp ii307
  wstd hp
  wclose hp

theorem WI.s308 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 308) : WI (step prog s k v) := by
  wstep hp ii308
  wstd hp
  wclose hp

theorem WI.s309 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 309) : WI (step prog s k v) := by
  wstep hp ii309
  by_cases hcnd : (s.cpu k).l "rd" = 0 <;> (wbr hcnd hp; wstd hp; wclose hp)

theorem WI.s310 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 310) : WI (step prog s k v) := by
  wstep hp ii310
  wstd hp
  wclose hp

theorem WI.s311 (hI : Inv s) (hJ : J s) (hR : RI s) (h : WI s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 311) : WI (step prog s k v) := by
  wstep hp ii311
  wstd hp
  constructor
  case q9 =>
    intro _
    have h1 := q8.1
    have h2 := q8.2
    by_cases hl : (s.cpu k).l "ln" < 4096 <;> simp [execInstr, h1, h2, hl]
  all_goals wauto hp

end Files.Pipe
