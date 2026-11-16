-- Copyright 2026 Pebblebed Management Company, LLC.
import files.alone

/-!
# files/walk_last.lean

`path_component` as vnode.c's walk calls it. The walk passes
`walk_last(wf, want_last)` for the function's `want_last`: the
caller's flag, or a frame open (files/vfs.c: a link's text is read to
its last component whatever the caller asked of the path's). A
model's call shares its caller's locals, so in files/walk.lean's
program the body reads the argument's value where path.c's text reads
its parameter: the two conditions on `want_last == 0` are on
`want_last == 0 && wfd == 0` (`wlC`, `wlS`, `componentW`). No
instruction is added and none moves.

`componentW_run`: files/path_run.lean's theorem of `path_component`
is this body's too, with the argument's value for `want_last`
(`compSpec` at `walk_last`). Not proved again: a step of this body on
a CPU is path.c's step on the same CPU with its `want_last` local the
argument's value (`wm`, `stepW`), by a check of the instructions
(`compW_ok`: two read `want_last`, no other reads it, none assigns it
or `wfd`).
-/

set_option warningAsError true

namespace Files.Path
open Model

/-- `walk_last(wf, want_last) == 0`, where `path_component`'s own text
has `want_last == 0`. -/
def wlC : Cond → Cond
  | .eq (.var "want_last") (.lit 0) => .and (.eq (.var "want_last") (.lit 0)) (.eq (.var "wfd") (.lit 0))
  | .and a b => .and (wlC a) (wlC b)
  | .or a b => .or (wlC a) (wlC b)
  | c => c

def wlI : Instr → Instr
  | .br c t => .br (wlC c) t
  | i => i

/-- A statement with `walk_last(wf, want_last)` for `want_last`. -/
def wlS : Stmt → Stmt
  | .seq a b => .seq (wlS a) (wlS b)
  | .ite c t e => .ite (wlC c) (wlS t) (wlS e)
  | .«while» c b => .«while» (wlC c) (wlS b)
  | .block b => .block (wlS b)
  | s => s

/-- `path_component` as vnode.c's walk calls it: its third argument
is `walk_last(wf, want_last)`. -/
def componentW : List Instr := componentL.map wlI

/-- The CPU `path_component` sees: its `want_last` the argument's
value. -/
def wm (c : Cpu) : Cpu :=
  { c with l := upd c.l "want_last" (if c.l "want_last" = 0 ∧ c.l "wfd" = 0 then 0 else 1) }

def nwE : Expr → Bool
  | .var x => x != "want_last"
  | .add a b | .mul a b | .mod a b | .sub a b => nwE a && nwE b
  | _ => true

def nwC : Cond → Bool
  | .tt => true
  | .eq a b | .ne a b | .lt a b => nwE a && nwE b
  | .and a b | .or a b => nwC a && nwC b

def nwR (r : Ref) : Bool :=
  match r.idx with
  | none => true
  | some e => nwE e

/-- An instruction that reads no `want_last` and assigns neither it
nor `wfd`. -/
def nwI : Instr → Bool
  | .assign x e => x != "want_last" && x != "wfd" && nwE e
  | .load x r => x != "want_last" && x != "wfd" && nwR r
  | .store r e => nwR r && nwE e
  | .br c _ => nwC c
  | .jmp _ => true
  | _ => false

theorem nwE_eval {e : Expr} (h : nwE e = true) (c : Cpu) : e.eval (wm c) = e.eval c := by
  induction e with
  | var x =>
    have : x ≠ "want_last" := by simpa [nwE] using h
    simp [Expr.eval, wm, this]
  | add a b iha ihb | mul a b iha ihb | mod a b iha ihb | sub a b iha ihb =>
    simp only [nwE, Bool.and_eq_true] at h
    simp [Expr.eval, iha h.1, ihb h.2]
  | lit n => rfl
  | cpu => rfl
  | sym n v => rfl

theorem nwC_eval {cd : Cond} (h : nwC cd = true) (c : Cpu) : cd.eval (wm c) = cd.eval c := by
  induction cd with
  | tt => rfl
  | eq a b | ne a b | lt a b =>
    simp only [nwC, Bool.and_eq_true] at h
    simp [Cond.eval, nwE_eval h.1, nwE_eval h.2]
  | and a b iha ihb | or a b iha ihb =>
    simp only [nwC, Bool.and_eq_true] at h
    simp [Cond.eval, iha h.1, ihb h.2]

theorem nwR_eval {r : Ref} (h : nwR r = true) (c : Cpu) : r.eval (wm c) = r.eval c := by
  unfold nwR at h; unfold Ref.eval
  cases hi : r.idx with
  | none => rfl
  | some e => rw [hi] at h; exact nwE_eval h c

theorem wm_upd (c : Cpu) (x : String) (a : Nat) (p : Nat) (h1 : x ≠ "want_last") (h2 : x ≠ "wfd") :
    wm { c with pc := p, l := upd c.l x a } = { wm c with pc := p, l := upd (wm c).l x a } := by
  unfold wm
  have e1 : upd c.l x a "want_last" = c.l "want_last" := upd_ne _ _ _ _ (Ne.symm h1)
  have e2 : upd c.l x a "wfd" = c.l "wfd" := upd_ne _ _ _ _ (Ne.symm h2)
  simp only [e1, e2]
  congr 1
  funext y
  by_cases hy : y = "want_last"
  · subst hy; simp [Ne.symm h1]
  · by_cases hx : y = x
    · subst hx; simp [hy]
    · simp [hy, hx]

/-- Such an instruction does to the CPU `path_component` sees what it
does to the walk's. -/
theorem nwI_exec {ins : Instr} (h : nwI ins = true) (g : Store) (c : Cpu) (v : Nat) :
    execInstr g (wm c) v ins = ((execInstr g c v ins).1, wm (execInstr g c v ins).2) ∧ rd (wm c) ins = rd c ins := by
  cases ins <;> simp only [nwI, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.false_eq_true] at h
  case assign x e =>
    refine ⟨?_, rfl⟩
    simp only [execInstr, nwE_eval h.2]
    rw [wm_upd c x _ _ h.1.1 h.1.2]; rfl
  case load x r =>
    refine ⟨?_, by simp [rd, nwR_eval h.2]⟩
    simp only [execInstr, nwR_eval h.2]
    rw [wm_upd c x _ _ h.1.1 h.1.2]; rfl
  case store r e => exact ⟨by simp only [execInstr, nwR_eval h.1, nwE_eval h.2]; rfl, rfl⟩
  case br cd t => exact ⟨by simp only [execInstr, nwC_eval h]; rfl, rfl⟩
  case jmp t => exact ⟨rfl, rfl⟩

/-- The two instructions that read `want_last`, and the rest. -/
theorem compW_ok : (List.range 48).all (fun q =>
    (componentW[q]? == componentL[q]? && (componentL[q]?.map nwI == some true)) ||
    (q == 3 && componentL[q]? == some (.br (.and (.eq (.var "want_last") (.lit 0)) (.ne (.var "nmout") (.sym "NULL" 0))) 7) &&
      componentW[q]? == some (.br (.and (.and (.eq (.var "want_last") (.lit 0)) (.eq (.var "wfd") (.lit 0)))
        (.ne (.var "nmout") (.sym "NULL" 0))) 7)) ||
    (q == 29 && componentL[q]? == some (.br (.and (.eq (.var "pb") (.lit 0)) (.eq (.var "want_last") (.lit 0))) 40) &&
      componentW[q]? == some (.br (.and (.eq (.var "pb") (.lit 0))
        (.and (.eq (.var "want_last") (.lit 0)) (.eq (.var "wfd") (.lit 0)))) 40))) = true := by decide

theorem compW_len : componentW.length = 48 := by decide

theorem wm_var (c : Cpu) (x : String) (h : x ≠ "want_last") : (wm c).l x = c.l x := by
  simp [wm, h]

theorem wm_wl (c : Cpu) : ((wm c).l "want_last" = 0) ↔ (c.l "want_last" = 0 ∧ c.l "wfd" = 0) := by
  unfold wm; simp only [upd_same]
  by_cases h : c.l "want_last" = 0 ∧ c.l "wfd" = 0 <;> simp [h]

/-- One instruction of the walk's `path_component` is one of
path.c's on the CPU it sees. -/
theorem stepW (s : St) :
    step1 componentL (s.1, wm s.2.1, s.2.2) =
      ((step1 componentW s).1, wm (step1 componentW s).2.1, (step1 componentW s).2.2) := by
  obtain ⟨g, c, t⟩ := s
  by_cases hq : c.pc < 48
  · have hk := List.all_eq_true.1 compW_ok c.pc (List.mem_range.2 hq)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    have hpc : (wm c).pc = c.pc := rfl
    rcases hk with (⟨e1, e2⟩ | ⟨⟨_, e2⟩, e1⟩) | ⟨⟨_, e2⟩, e1⟩
    · cases hL : componentL[c.pc]? with
      | none => rw [hL] at e2; simp at e2
      | some ins =>
        rw [hL] at e1 e2
        have hn : nwI ins = true := by simpa using e2
        obtain ⟨x1, x2⟩ := nwI_exec hn g c 0
        simp only [step1, hpc, hL, e1, x1, x2]
    · simp only [step1, hpc, e1, e2, execInstr, rd]
      have : (Cond.and (.eq (.var "want_last") (.lit 0)) (.ne (.var "nmout") (.sym "NULL" 0))).eval (wm c) =
          (Cond.and (.and (.eq (.var "want_last") (.lit 0)) (.eq (.var "wfd") (.lit 0)))
            (.ne (.var "nmout") (.sym "NULL" 0))).eval c := by
        simp only [Cond.eval, Expr.eval, wm_var c "nmout" (by decide)]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, wm_wl]
      rw [this]; rfl
    · simp only [step1, hpc, e1, e2, execInstr, rd]
      have : (Cond.and (.eq (.var "pb") (.lit 0)) (.eq (.var "want_last") (.lit 0))).eval (wm c) =
          (Cond.and (.eq (.var "pb") (.lit 0))
            (.and (.eq (.var "want_last") (.lit 0)) (.eq (.var "wfd") (.lit 0)))).eval c := by
        simp only [Cond.eval, Expr.eval, wm_var c "pb" (by decide)]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, beq_iff_eq, wm_wl]
      rw [this]; rfl
  · have h1 : componentL[c.pc]? = none := List.getElem?_eq_none (by simp [componentL]; omega)
    have h2 : componentW[c.pc]? = none := List.getElem?_eq_none (by rw [compW_len]; omega)
    have hpc : (wm c).pc = c.pc := rfl
    simp [step1, hpc, h1, h2]

theorem runW : ∀ (n : Nat) (s : St),
    run componentL n (s.1, wm s.2.1, s.2.2) =
      ((run componentW n s).1, wm (run componentW n s).2.1, (run componentW n s).2.2)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [run]
    rw [stepW s]
    exact runW n (step1 componentW s)

theorem componentW_writes : componentW.all (writesIn scratch) = true := by decide

/-- `path_component` as the walk calls it: `compSpec`, with
`walk_last(wf, want_last)` for its `want_last`. -/
theorem componentW_run (g : Store) (c : Cpu) (hpc : c.pc = 0) (k m : Nat)
    (hk : ∀ j, j < k → g "pbyte" (g "ws_p" (c.l "ws") + j) ≠ 0 ∧ g "pbyte" (g "ws_p" (c.l "ws") + j) ≠ 47)
    (hk' : g "pbyte" (g "ws_p" (c.l "ws") + k) = 0 ∨ g "pbyte" (g "ws_p" (c.l "ws") + k) = 47)
    (hm : ∀ j, j < m → g "pbyte" (g "ws_p" (c.l "ws") + k + j) = 47)
    (hm' : g "pbyte" (g "ws_p" (c.l "ws") + k + m) ≠ 47) :
    ∃ g' c' t', run componentW (4 * k + 4 * m + 30) (g, c, []) = (g', c', t') ∧
      c'.pc = 48 ∧
      (g', c'.l "wk") = compSpec g (c.l "ws") (c.l "cur") (if c.l "want_last" = 0 ∧ c.l "wfd" = 0 then 0 else 1)
        (c.l "nmout") (c.l "nlout") k m ∧
      (∀ x, x ∉ scratch → c'.l x = c.l x) := by
  have hws : (wm c).l "ws" = c.l "ws" := wm_var c _ (by decide)
  obtain ⟨g', c', t', hr, h1, _, h3, _, _⟩ := component_run g (wm c) hpc k m (by rw [hws]; exact hk)
    (by rw [hws]; exact hk') (by rw [hws]; exact hm) (by rw [hws]; exact hm')
  rw [componentP_eq] at hr
  have hs := runW (4 * k + 4 * m + 30) (g, c, [])
  have hfr := (run_frame componentW_writes (4 * k + 4 * m + 30) (g, c, [])).2
  rw [hr] at hs
  generalize run componentW (4 * k + 4 * m + 30) (g, c, []) = R at hs hfr
  obtain ⟨g2, c2, t2⟩ := R
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  refine ⟨_, _, _, rfl, h1, ?_, fun x hx => ?_⟩
  · rw [hws, wm_var c "cur" (by decide), wm_var c "nmout" (by decide), wm_var c "nlout" (by decide)] at h3
    rw [wm_var c2 "wk" (by decide)] at h3
    exact h3
  · exact hfr x hx
end Files.Path
