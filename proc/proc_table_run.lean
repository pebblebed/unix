-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Run
import proc.proc_table_inv

/-!
# proc/proc_table_run.lean

The group table's four bodies as statements (model/Run.lean): what
each does to memory and its caller's locals, proved once, for any
program that inlines them. proc/proc_table_inv.lean has the same of
the table's own program by pc; this is the form proc/proc_tree.lean's
proof takes, whose program holds `proc_table_remove` three times.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Table
open Model Model.Run
open VM.KvaRegion (Seg)

/-- Run a straight-line statement by computation. -/
macro "eval_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [evalS, atom, cpuOf, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at,
      upd_apply, Store.set_def, seqs, npidR, allR, pidOf, nallOf, cNULL, $ls,*])

/-- `proc_table_next_id()`: the counter counts up; three instructions. -/
theorem nextId_eval (id : Nat) (g : Store) (l : String → Nat) :
    evalS id 8 nextIdS g l = some
      { g := g.set "npid" 0 (g "npid" 0 + 1),
        l := upd (upd l "id" (g "npid" 0)) "id" (g "npid" 0 + 1), ret := false, n := 3 } := by
  rfl

/-- `proc_table_enter(p)`: seven instructions. -/
theorem enter_eval (id : Nat) (g : Store) (l : String → Nat) :
    ∃ l', evalS id 12 enterS g l = some
      { g := (((g.set "npid" 0 (g "npid" 0 + 1)).set "pid" (l "p") (g "npid" 0 + 1)).set "nall" (l "p")
          (g "all" 0)).set "all" 0 (l "p"),
        l := l', ret := false, n := 7 } ∧ l' "id" = g "npid" 0 + 1 ∧
      ∀ x, x ≠ "id" → x ≠ "h" → l' x = l x := by
  refine ⟨_, rfl, ?_, ?_⟩
  · eval_simp []
  · intro x h1 h2; eval_simp [h1, h2]

/-! ## remove -/

def rmWhile : Stmt :=
  .«while» (.and (.ne (.var "q") cNULL) (.ne (.var "q") (.var "z")))
    (.seq (.assign "prev" (.var "q")) (.load "q" (nallOf (.var "q"))))

def rmTail : Stmt :=
  .ite (.eq (.var "q") cNULL) (.prim "proc_table_bad_remove")
    (.ite (.eq (.var "prev") cNULL)
      (.store allR (.var "zn"))
      (.store (nallOf (.var "prev")) (.var "zn")))

theorem removeS_eq : removeS =
    .seq (.load "zn" (nallOf (.var "z"))) (.seq (.assign "prev" cNULL) (.seq (.load "q" allR)
      (.seq rmWhile rmTail))) := rfl

/-- remove's walk over the records before `Z`: four instructions a
record and one to leave. -/
theorem rmWhile_ev (id : Nat) (g : Store) (Z : Nat) : ∀ (rest : List Nat) (l : String → Nat),
    l "z" = Z → Seg (Nal g) (l "q") rest Z → (∀ a, a ∈ rest → a ≠ Z) →
    ∃ l', Ev id rmWhile g l ⟨g, l', false, 4 * rest.length + 1⟩ ∧ l' "q" = Z ∧
      (∀ x, x ≠ "prev" → x ≠ "q" → l' x = l x) ∧
      (rest = [] → l' "prev" = l "prev") ∧ (∀ A a, rest = A ++ [a] → l' "prev" = a)
  | [], l, hz, hs, _ => by
    have hq : l "q" = Z := seg_nil_inv hs
    refine ⟨l, ?_, hq, fun _ _ _ => rfl, fun _ => rfl, fun A a h => by simp at h⟩
    exact Ev.while_false (by simp [Cond.eval, Expr.eval, cpuOf, cNULL, hq, hz])
  | a :: rest, l, hz, hs, hne => by
    obtain ⟨hq, ha0, h', hr, hs'⟩ := seg_cons_inv hs
    have hr' : g "nall" a = h' := hr
    have haZ : a ≠ Z := hne a (List.mem_cons.2 (Or.inl rfl))
    have hbody : Ev id (.seq (.assign "prev" (.var "q")) (.load "q" (nallOf (.var "q")))) g l
        ⟨g, upd (upd l "prev" a) "q" h', false, 2⟩ :=
      ⟨3, by eval_simp [hq, hr']⟩
    obtain ⟨l', hev, hq', hfr, hnil, hsn⟩ := rmWhile_ev id g Z rest (upd (upd l "prev" a) "q" h')
      (by simp [upd_apply, hz]) (by simpa [upd_apply] using hs')
      (fun b hb => hne b (List.mem_cons.2 (Or.inr hb)))
    refine ⟨l', ?_, hq', fun x h1 h2 => ?_, by simp, fun A b hAb => ?_⟩
    · have := Ev.while_true (c := .and (.ne (.var "q") cNULL) (.ne (.var "q") (.var "z")))
        (by simp [Cond.eval, Expr.eval, cpuOf, cNULL, hq, hz, ha0, haZ]) hbody rfl hev
      have hn : 2 + 2 + (4 * rest.length + 1) = 4 * (a :: rest).length + 1 := by
        simp only [List.length_cons]; omega
      rw [← hn]; exact this
    · rw [hfr x h1 h2]; simp [upd_apply, h1, h2]
    · cases A with
      | nil =>
        simp at hAb
        rw [hnil hAb.2, ← hAb.1]; simp [upd_apply]
      | cons a' A' =>
        simp at hAb
        exact hsn A' b hAb.2

/-- `proc_table_remove(z)`, for a `z` on the table after the records
`A`: the link that named it now names its successor; at most four
instructions a record of `A` and eight around them. -/
theorem remove_ev (id : Nat) (g : Store) (l : String → Nat) (A : List Nat) {Z : Nat}
    (hz : l "z" = Z) (hZ : Z ≠ 0) (hs : Seg (Nal g) (g "all" 0) A Z) (hne : ∀ a, a ∈ A → a ≠ Z)
    (hA0 : ∀ a, a ∈ A → a ≠ 0) :
    ∃ l' n, Ev id removeS g l
        ⟨(match A.getLast? with
          | none => g.set "all" 0 (g "nall" Z)
          | some P => g.set "nall" P (g "nall" Z)), l', false, n⟩ ∧
      n ≤ 4 * A.length + 8 ∧ ∀ x, x ≠ "zn" → x ≠ "prev" → x ≠ "q" → l' x = l x := by
  have hA1 : Ev id (.load "zn" (nallOf (.var "z"))) g l ⟨g, upd l "zn" (g "nall" Z), false, 1⟩ :=
    ⟨1, by eval_simp [hz]⟩
  have hA2 : Ev id (.assign "prev" cNULL) g (upd l "zn" (g "nall" Z))
      ⟨g, upd (upd l "zn" (g "nall" Z)) "prev" 0, false, 1⟩ := ⟨1, by eval_simp []⟩
  have hA3 : Ev id (.load "q" allR) g (upd (upd l "zn" (g "nall" Z)) "prev" 0)
      ⟨g, upd (upd (upd l "zn" (g "nall" Z)) "prev" 0) "q" (g "all" 0), false, 1⟩ :=
    ⟨1, by eval_simp []⟩
  obtain ⟨l4, hw, hq4, hfr4, hnil, hsn⟩ := rmWhile_ev id g Z A
    (upd (upd (upd l "zn" (g "nall" Z)) "prev" 0) "q" (g "all" 0)) (by simp [upd_apply, hz])
    (by simpa [upd_apply] using hs) hne
  have hzn4 : l4 "zn" = g "nall" Z := by
    rw [hfr4 "zn" (by decide) (by decide)]; simp [upd_apply]
  have hqc : Cond.eval (cpuOf id l4) (.eq (.var "q") cNULL) = false := by
    simp [Cond.eval, Expr.eval, cpuOf, cNULL, hq4, hZ]
  -- the tail, by where the walk stopped
  have htail : ∃ m, Ev id rmTail g l4
      ⟨(match A.getLast? with
        | none => g.set "all" 0 (g "nall" Z)
        | some P => g.set "nall" P (g "nall" Z)), l4, false, m⟩ ∧ m ≤ 4 := by
    rcases List.eq_nil_or_concat A with hA | ⟨A', P, hA⟩
    · subst hA
      have hp : l4 "prev" = 0 := by rw [hnil rfl]; simp [upd_apply]
      have hst : Ev id (.store allR (.var "zn")) g l4 ⟨g.set "all" 0 (g "nall" Z), l4, false, 1⟩ :=
        ⟨1, by eval_simp [hzn4]⟩
      have hin := Ev.ite_true (c := .eq (.var "prev") cNULL)
        (e := .store (nallOf (.var "prev")) (.var "zn"))
        (show Cond.eval (cpuOf id l4) (.eq (.var "prev") cNULL) = true by
          simp [Cond.eval, Expr.eval, cpuOf, cNULL, hp]) hst
      exact ⟨4, by simpa [rmTail] using Ev.ite_false (t := .prim "proc_table_bad_remove") hqc hin,
        Nat.le_refl _⟩
    · subst hA
      have hp : l4 "prev" = P := hsn A' P (by simp)
      have hP0 : P ≠ 0 := hA0 P (by simp)
      have hst : Ev id (.store (nallOf (.var "prev")) (.var "zn")) g l4
          ⟨g.set "nall" P (g "nall" Z), l4, false, 1⟩ := ⟨1, by eval_simp [hzn4, hp]⟩
      have hin := Ev.ite_false (c := .eq (.var "prev") cNULL) (t := .store allR (.var "zn"))
        (show Cond.eval (cpuOf id l4) (.eq (.var "prev") cNULL) = false by
          simp [Cond.eval, Expr.eval, cpuOf, cNULL, hp, hP0]) hst
      exact ⟨3, by simpa [rmTail] using Ev.ite_false (t := .prim "proc_table_bad_remove") hqc hin,
        by omega⟩
  obtain ⟨m, ht, hm⟩ := htail
  refine ⟨l4, 1 + (1 + (1 + (4 * A.length + 1 + m))), ?_, by omega, fun x h1 h2 h3' => ?_⟩
  · rw [removeS_eq]
    exact Ev.seq hA1 rfl (Ev.seq hA2 rfl (Ev.seq hA3 rfl (Ev.seq hw rfl ht)))
  · rw [hfr4 x h2 h3']; simp [upd_apply, h1, h2, h3']

/-! ## find -/

def fBody : Stmt :=
  .seq (.load "qp" (pidOf (.var "q")))
    (.seq (.ite (.eq (.var "qp") (.var "want")) .ret .skip) (.load "q" (nallOf (.var "q"))))

def fWhile : Stmt := .«while» (.ne (.var "q") cNULL) fBody

theorem findS_eq : findS = .block (.seq (.load "q" allR) fWhile) := rfl

/-- find's walk from the cursor over the rest of the table: it
returns at the record with the pid, or runs off the end. Five
instructions a record at most, and one. -/
theorem fWhile_ev (id : Nat) (g : Store) (W : Nat) : ∀ (rest : List Nat) (l : String → Nat),
    l "want" = W → Chain (Nal g) (l "q") rest →
    ∃ l' rt n, Ev id fWhile g l ⟨g, l', rt, n⟩ ∧ n ≤ 5 * rest.length + 1 ∧
      (∀ x, x ≠ "q" → x ≠ "qp" → l' x = l x) ∧
      (l' "q" ≠ 0 → l' "q" ∈ rest ∧ g "pid" (l' "q") = W) ∧
      (l' "q" = 0 → ∀ p, p ∈ rest → g "pid" p ≠ W)
  | [], l, _, hc => by
    have hq : l "q" = 0 := hc.nil_inv
    refine ⟨l, false, 1, Ev.while_false (by simp [Cond.eval, Expr.eval, cpuOf, cNULL, hq]), by simp,
      fun _ _ _ => rfl, fun h => absurd hq h, fun _ p hp => by simp at hp⟩
  | a :: rest, l, hw, hc => by
    obtain ⟨hq, ha0, h', hr, hc'⟩ := hc.cons_inv
    have hr' : g "nall" a = h' := hr
    have hcond : Cond.eval (cpuOf id l) (.ne (.var "q") cNULL) = true := by
      simp [Cond.eval, Expr.eval, cpuOf, cNULL, hq, ha0]
    have hL1 : Ev id (.load "qp" (pidOf (.var "q"))) g l ⟨g, upd l "qp" (g "pid" a), false, 1⟩ :=
      ⟨1, by eval_simp [hq]⟩
    by_cases hpid : g "pid" a = W
    · -- found: the body returns
      have hI : Ev id (.ite (.eq (.var "qp") (.var "want")) .ret .skip) g (upd l "qp" (g "pid" a))
          ⟨g, upd l "qp" (g "pid" a), true, 2⟩ := ⟨2, by eval_simp [hw, hpid]⟩
      have hb : Ev id fBody g l ⟨g, upd l "qp" (g "pid" a), true, 1 + 2⟩ :=
        Ev.seq hL1 rfl (Ev.seq_ret hI rfl)
      refine ⟨upd l "qp" (g "pid" a), true, 1 + 2 + 1, Ev.while_ret hcond hb rfl,
        by simp only [List.length_cons]; omega, fun x _ h2 => by simp [upd_apply, h2], fun _ => ?_,
        fun h => ?_⟩
      · simp [upd_apply, hq, hpid]
      · simp [upd_apply, hq] at h; exact absurd h ha0
    · -- not this one: on to the next
      have hI : Ev id (.ite (.eq (.var "qp") (.var "want")) .ret .skip) g (upd l "qp" (g "pid" a))
          ⟨g, upd l "qp" (g "pid" a), false, 1⟩ := ⟨2, by eval_simp [hw, hpid]⟩
      have hL2 : Ev id (.load "q" (nallOf (.var "q"))) g (upd l "qp" (g "pid" a))
          ⟨g, upd (upd l "qp" (g "pid" a)) "q" h', false, 1⟩ := ⟨1, by eval_simp [hq, hr']⟩
      have hb : Ev id fBody g l ⟨g, upd (upd l "qp" (g "pid" a)) "q" h', false, 1 + (1 + 1)⟩ :=
        Ev.seq hL1 rfl (Ev.seq hI rfl hL2)
      obtain ⟨l', rt, n, hev, hn, hfr, hhit, hmiss⟩ := fWhile_ev id g W rest
        (upd (upd l "qp" (g "pid" a)) "q" h') (by simp [upd_apply, hw]) (by simpa [upd_apply] using hc')
      refine ⟨l', rt, 1 + (1 + 1) + 2 + n, Ev.while_true hcond hb rfl hev,
        by simp only [List.length_cons]; omega, fun x h1 h2 => ?_, fun h => ?_, fun h p hp => ?_⟩
      · rw [hfr x h1 h2]; simp [upd_apply, h1, h2]
      · exact ⟨List.mem_cons.2 (Or.inr (hhit h).1), (hhit h).2⟩
      · rcases List.mem_cons.1 hp with e | hp'
        · rw [e]; exact hpid
        · exact hmiss h p hp'

/-- `proc_table_find(want)`: `q` is the record of the table with the
pid, or NULL and none has it; memory is as it was; at most five
instructions a record and two. -/
theorem find_ev (id : Nat) (g : Store) (l : String → Nat) (T : List Nat)
    (hc : Chain (Nal g) (g "all" 0) T) :
    ∃ l' n, Ev id findS g l ⟨g, l', false, n⟩ ∧ n ≤ 5 * T.length + 2 ∧
      (∀ x, x ≠ "q" → x ≠ "qp" → l' x = l x) ∧
      (l' "q" ≠ 0 → l' "q" ∈ T ∧ g "pid" (l' "q") = l "want") ∧
      (l' "q" = 0 → ∀ p, p ∈ T → g "pid" p ≠ l "want") := by
  have hL : Ev id (.load "q" allR) g l ⟨g, upd l "q" (g "all" 0), false, 1⟩ := ⟨1, by eval_simp []⟩
  obtain ⟨l', rt, n, hev, hn, hfr, hhit, hmiss⟩ := fWhile_ev id g (l "want") T (upd l "q" (g "all" 0))
    (by simp [upd_apply]) (by simpa [upd_apply] using hc)
  refine ⟨l', 1 + n, ?_, by omega, fun x h1 h2 => ?_, hhit, hmiss⟩
  · rw [findS_eq]
    exact Ev.block (Ev.seq hL rfl hev)
  · rw [hfr x h1 h2]; simp [upd_apply, h1]

/-! ## In the table's own program

The four bodies are in proc/proc_table.lean's program where its test
inlines them, so each result above is a run of that program's own
instructions (`Ev.run`); the same holds wherever another program
holds them. -/

theorem enter_emb : Emb prog (compileAt enterS 19 19) 19 := Emb.of_eq (by decide +kernel)
theorem remove_emb : Emb prog (compileAt removeS 40 40) 40 := Emb.of_eq (by decide +kernel)
theorem find_emb : Emb prog (compileAt findS 70 70) 70 := Emb.of_eq (by decide +kernel)
theorem nextId_emb : Emb prog (compileAt nextIdS 90 90) 90 := Emb.of_eq (by decide +kernel)

/-- info: 'Proc.Table.remove_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remove_ev

/-- info: 'Proc.Table.find_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms find_ev

end Proc.Table
