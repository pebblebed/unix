-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Run
import proc.proc_table_run
import proc.proc_tree

/-!
# proc/proc_tree_run.lean

The parentage tree's bodies as statements (model/Run.lean), toward
the tree's proof (PLAN.md, proof backlog, "the process invariants").

The table's removal, a child's unlinking from its parent and a
thread's leaving its group are one walk over three link words: `walkS`
is its loop, and `walk_ev` its result, proved once for any link word
and any names of the locals.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model Model.Run
open VM.KvaRegion (Seg)

/-- The successor of a record through the link word `link`. -/
def Lnk (g : Store) (link : String) (a b : Nat) : Prop := g link a = b

/-- The loop of an unlink: walk the cursor `q` to `z`, `prev` one
behind. -/
def walkS (link q prev z : String) (nul : Expr) : Stmt :=
  .«while» (.and (.ne (.var q) nul) (.ne (.var q) (.var z)))
    (.seq (.assign prev (.var q)) (.load q (Ref.at link (.var q))))

/-- The walk over the records before `Z`: four instructions a record
and one to leave, memory untouched, the cursor on `Z` and `prev` on
the record before it. -/
theorem walk_ev (id : Nat) (g : Store) (link q prev z : String) (nul : Expr)
    (hnul : ∀ c, nul.eval c = 0) (hpq : prev ≠ q) (hzq : z ≠ q) (hzp : z ≠ prev) (Z : Nat) :
    ∀ (rest : List Nat) (l : String → Nat), l z = Z → Seg (Lnk g link) (l q) rest Z →
      (∀ a, a ∈ rest → a ≠ Z) →
      ∃ l', Ev id (walkS link q prev z nul) g l ⟨g, l', false, 4 * rest.length + 1⟩ ∧ l' q = Z ∧
        (∀ x, x ≠ prev → x ≠ q → l' x = l x) ∧
        (rest = [] → l' prev = l prev) ∧ (∀ A a, rest = A ++ [a] → l' prev = a)
  | [], l, hz, hs, _ => by
    have hq : l q = Z := Table.seg_nil_inv hs
    refine ⟨l, ?_, hq, fun _ _ _ => rfl, fun _ => rfl, fun A a h => by simp at h⟩
    exact Ev.while_false (by simp [Cond.eval, Expr.eval, cpuOf, hnul, hq, hz])
  | a :: rest, l, hz, hs, hne => by
    obtain ⟨hq, ha0, h', hr, hs'⟩ := Table.seg_cons_inv hs
    have hr' : g link a = h' := hr
    have haZ : a ≠ Z := hne a (List.mem_cons.2 (Or.inl rfl))
    have hqp : q ≠ prev := Ne.symm hpq
    have hbody : Ev id (.seq (.assign prev (.var q)) (.load q (Ref.at link (.var q)))) g l
        ⟨g, upd (upd l prev a) q h', false, 2⟩ :=
      ⟨3, by simp [evalS, atom, cpuOf, execInstr, Expr.eval, Ref.eval, Ref.at, upd_apply, hq, hqp, hr']⟩
    obtain ⟨l', hev, hq', hfr, hnil, hsn⟩ := walk_ev id g link q prev z nul hnul hpq hzq hzp Z rest
      (upd (upd l prev a) q h') (by simp [upd_apply, hz, hzq, hzp])
      (by simpa [upd_apply] using hs') (fun b hb => hne b (List.mem_cons.2 (Or.inr hb)))
    refine ⟨l', ?_, hq', fun x h1 h2 => ?_, by simp, fun A b hAb => ?_⟩
    · have := Ev.while_true (c := .and (.ne (.var q) nul) (.ne (.var q) (.var z)))
        (by simp [Cond.eval, Expr.eval, cpuOf, hnul, hq, hz, ha0, haZ]) hbody rfl hev
      have hn : 2 + 2 + (4 * rest.length + 1) = 4 * (a :: rest).length + 1 := by
        simp only [List.length_cons]; omega
      rw [← hn]; exact this
    · rw [hfr x h1 h2]; simp [upd_apply, h1, h2]
    · cases A with
      | nil =>
        simp at hAb
        rw [hnil hAb.2, ← hAb.1]; simp [upd_apply, hpq]
      | cons a' A' =>
        simp at hAb
        exact hsn A' b hAb.2

/-- The table's walk is this one. -/
theorem rmWhile_walk : Table.rmWhile = walkS "nall" "q" "prev" "z" Table.cNULL := rfl

/-- An unlink: `z` comes off the list from `head` through `link`. -/
def unlinkS (head : Ref) (link z zn prev q : String) (nul : Expr) (bad : String) : Stmt :=
  .seq (.load zn (Ref.at link (.var z))) (.seq (.assign prev nul) (.seq (.load q head)
    (.seq (walkS link q prev z nul)
      (.ite (.eq (.var q) nul) (.prim bad)
        (.ite (.eq (.var prev) nul)
          (.store head (.var zn))
          (.store (Ref.at link (.var prev)) (.var zn)))))))

theorem removeS_unlink :
    Table.removeS = unlinkS Table.allR "nall" "z" "zn" "prev" "q" Table.cNULL "proc_table_bad_remove" := rfl

theorem unlinkChild_unlink :
    unlinkChild = unlinkS (kidsOf (.var "p")) "sib" "z" "zn" "prev" "q" Table.cNULL "proc_tree_bad_child" := rfl

/-- An unlink of a `Z` that is on the list after the records `A`: the
word that named it now names its successor, and nothing else is
written; at most four instructions a record of `A` and eight around
them. `H` is the head word's index, which the unlink's own locals do
not move. -/
theorem unlink_ev (id : Nat) (g : Store) (l : String → Nat) (head : Ref) (link z zn prev q : String)
    (nul : Expr) (bad : String) (hnul : ∀ c, nul.eval c = 0)
    (h1 : z ≠ zn) (h2 : z ≠ prev) (h3 : z ≠ q) (h4 : zn ≠ prev) (h5 : zn ≠ q) (h6 : prev ≠ q)
    {H : Nat} (hH : ∀ l', (∀ x, x ≠ zn → x ≠ prev → x ≠ q → l' x = l x) → head.eval (cpuOf id l') = H)
    (A : List Nat) {Z : Nat} (hz : l z = Z) (hZ : Z ≠ 0)
    (hs : Seg (Lnk g link) (g head.name H) A Z) (hne : ∀ a, a ∈ A → a ≠ Z)
    (hA0 : ∀ a, a ∈ A → a ≠ 0) :
    ∃ l' n, Ev id (unlinkS head link z zn prev q nul bad) g l
        ⟨(match A.getLast? with
          | none => g.set head.name H (g link Z)
          | some P => g.set link P (g link Z)), l', false, n⟩ ∧
      n ≤ 4 * A.length + 8 ∧ ∀ x, x ≠ zn → x ≠ prev → x ≠ q → l' x = l x := by
  have h1' := Ne.symm h1; have h2' := Ne.symm h2; have h3' := Ne.symm h3
  have h4' := Ne.symm h4; have h5' := Ne.symm h5; have h6' := Ne.symm h6
  have e0 : head.eval (cpuOf id (upd (upd l zn (g link Z)) prev 0)) = H :=
    hH _ (fun x a b _ => by simp [upd_apply, a, b])
  have hA1 : Ev id (.load zn (Ref.at link (.var z))) g l ⟨g, upd l zn (g link Z), false, 1⟩ :=
    ⟨1, by simp [evalS, atom, cpuOf, execInstr, Expr.eval, Ref.eval, Ref.at, hz]⟩
  have hA2 : Ev id (.assign prev nul) g (upd l zn (g link Z))
      ⟨g, upd (upd l zn (g link Z)) prev 0, false, 1⟩ :=
    ⟨1, by simp [evalS, atom, cpuOf, execInstr, hnul]⟩
  have hA3 : Ev id (.load q head) g (upd (upd l zn (g link Z)) prev 0)
      ⟨g, upd (upd (upd l zn (g link Z)) prev 0) q (g head.name H), false, 1⟩ :=
    ⟨1, by simp only [evalS, atom, execInstr, e0]; rfl⟩
  obtain ⟨l4, hw, hq4, hfr4, hnil, hsn⟩ := walk_ev id g link q prev z nul hnul h6 h3 h2 Z A
    (upd (upd (upd l zn (g link Z)) prev 0) q (g head.name H))
    (by simp [upd_apply, hz, h1, h2, h3]) (by simpa [upd_apply] using hs) hne
  have hzn4 : l4 zn = g link Z := by
    rw [hfr4 zn h4 h5]; simp [upd_apply, h4, h5]
  have e4 : head.eval (cpuOf id l4) = H :=
    hH _ (fun x a b c => by rw [hfr4 x b c]; simp [upd_apply, a, b, c])
  have hqc : Cond.eval (cpuOf id l4) (.eq (.var q) nul) = false := by
    simp [Cond.eval, Expr.eval, cpuOf, hnul, hq4, hZ]
  have htail : ∃ m, Ev id
      (.ite (.eq (.var q) nul) (.prim bad)
        (.ite (.eq (.var prev) nul) (.store head (.var zn)) (.store (Ref.at link (.var prev)) (.var zn))))
      g l4
      ⟨(match A.getLast? with
        | none => g.set head.name H (g link Z)
        | some P => g.set link P (g link Z)), l4, false, m⟩ ∧ m ≤ 4 := by
    rcases List.eq_nil_or_concat A with hA | ⟨A', P, hA⟩
    · subst hA
      have hp : l4 prev = 0 := by rw [hnil rfl]; simp [upd_apply, h6]
      have hst : Ev id (.store head (.var zn)) g l4 ⟨g.set head.name H (g link Z), l4, false, 1⟩ :=
        ⟨1, by simp [evalS, atom, execInstr, Expr.eval, hzn4, e4]; simp [cpuOf, hzn4]⟩
      have hin := Ev.ite_true (c := .eq (.var prev) nul) (e := .store (Ref.at link (.var prev)) (.var zn))
        (show Cond.eval (cpuOf id l4) (.eq (.var prev) nul) = true by
          simp [Cond.eval, Expr.eval, cpuOf, hnul, hp]) hst
      exact ⟨4, by simpa using Ev.ite_false (t := .prim bad) hqc hin, Nat.le_refl _⟩
    · subst hA
      have hp : l4 prev = P := hsn A' P (by simp)
      have hP0 : P ≠ 0 := hA0 P (by simp)
      have hst : Ev id (.store (Ref.at link (.var prev)) (.var zn)) g l4
          ⟨g.set link P (g link Z), l4, false, 1⟩ :=
        ⟨1, by simp [evalS, atom, cpuOf, execInstr, Expr.eval, Ref.eval, Ref.at, hzn4, hp]⟩
      have hin := Ev.ite_false (c := .eq (.var prev) nul) (t := .store head (.var zn))
        (show Cond.eval (cpuOf id l4) (.eq (.var prev) nul) = false by
          simp [Cond.eval, Expr.eval, cpuOf, hnul, hp, hP0]) hst
      exact ⟨3, by simpa using Ev.ite_false (t := .prim bad) hqc hin, by omega⟩
  obtain ⟨m, ht, hm⟩ := htail
  refine ⟨l4, 1 + (1 + (1 + (4 * A.length + 1 + m))), ?_, by omega, fun x a b c => ?_⟩
  · exact Ev.seq hA1 rfl (Ev.seq hA2 rfl (Ev.seq hA3 rfl (Ev.seq hw rfl ht)))
  · rw [hfr4 x b c]; simp [upd_apply, a, b, c]

/-! ## The tree's unlinks -/

/-- A child `Z` comes off its parent's children: the walk through
`sib` from `kids[p]`. -/
theorem unlinkChild_ev (id : Nat) (g : Store) (l : String → Nat) (A : List Nat) {Z : Nat}
    (hz : l "z" = Z) (hZ : Z ≠ 0) (hs : Seg (Lnk g "sib") (g "kids" (l "p")) A Z)
    (hne : ∀ a, a ∈ A → a ≠ Z) (hA0 : ∀ a, a ∈ A → a ≠ 0) :
    ∃ l' n, Ev id unlinkChild g l
        ⟨(match A.getLast? with
          | none => g.set "kids" (l "p") (g "sib" Z)
          | some P => g.set "sib" P (g "sib" Z)), l', false, n⟩ ∧
      n ≤ 4 * A.length + 8 ∧ ∀ x, x ≠ "zn" → x ≠ "prev" → x ≠ "q" → l' x = l x := by
  rw [unlinkChild_unlink]
  exact unlink_ev id g l (kidsOf (.var "p")) "sib" "z" "zn" "prev" "q" Table.cNULL _ (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (H := l "p") (fun l' h => by
      simpa [kidsOf, Ref.eval, Ref.at, Expr.eval, cpuOf] using h "p" (by decide) (by decide) (by decide))
    A hz hZ hs hne hA0

theorem leaveS_unlink : leaveS =
    .seq (unlinkS (thrOf (.var "p")) "gnext" "tj" "tn" "tprev" "tq" cTNONE "proc_tree_bad_thread")
      (.store (gnextOf (.var "tj")) cTNONE) := rfl

/-- `proc_tree_thread_leave(p, tj)` for a thread `Z` on `p`'s list
after the threads `A`: off the list, its own link cleared. -/
theorem leave_ev (id : Nat) (g : Store) (l : String → Nat) (A : List Nat) {Z : Nat}
    (hz : l "tj" = Z) (hZ : Z ≠ 0) (hs : Seg (Lnk g "gnext") (g "thr" (l "p")) A Z)
    (hne : ∀ a, a ∈ A → a ≠ Z) (hA0 : ∀ a, a ∈ A → a ≠ 0) :
    ∃ l' n, Ev id leaveS g l
        ⟨((match A.getLast? with
          | none => g.set "thr" (l "p") (g "gnext" Z)
          | some P => g.set "gnext" P (g "gnext" Z))).set "gnext" Z 0, l', false, n⟩ ∧
      n ≤ 4 * A.length + 9 ∧ ∀ x, x ≠ "tn" → x ≠ "tprev" → x ≠ "tq" → l' x = l x := by
  obtain ⟨l', n, hev, hn, hfr⟩ := unlink_ev id g l (thrOf (.var "p")) "gnext" "tj" "tn" "tprev" "tq"
    cTNONE "proc_tree_bad_thread" (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (H := l "p") (fun l' h => by
      simpa [thrOf, Ref.eval, Ref.at, Expr.eval, cpuOf] using h "p" (by decide) (by decide) (by decide))
    A hz hZ hs hne hA0
  have htj : l' "tj" = Z := by rw [hfr "tj" (by decide) (by decide) (by decide), hz]
  refine ⟨l', n + 1, ?_, by omega, hfr⟩
  rw [leaveS_unlink]
  have hev' : Ev id (unlinkS (thrOf (.var "p")) "gnext" "tj" "tn" "tprev" "tq" cTNONE
      "proc_tree_bad_thread") g l
      ⟨(match A.getLast? with
        | none => g.set "thr" (l "p") (g "gnext" Z)
        | some P => g.set "gnext" P (g "gnext" Z)), l', false, n⟩ := hev
  clear hev
  generalize (match A.getLast? with
    | none => g.set "thr" (l "p") (g "gnext" Z)
    | some P => g.set "gnext" P (g "gnext" Z)) = G at hev' ⊢
  have hst : Ev id (.store (gnextOf (.var "tj")) cTNONE) G l' ⟨G.set "gnext" Z 0, l', false, 1⟩ :=
    ⟨1, by simp [evalS, atom, cpuOf, execInstr, Expr.eval, Ref.eval, Ref.at, gnextOf, cTNONE, htj]⟩
  exact Ev.seq hev' rfl hst

/-! ## The straight-line bodies -/

/-- `proc_tree_thread_join(p, tj)`: `tj` is the new head of `p`'s
list; three instructions. -/
theorem join_eval (id : Nat) (g : Store) (l : String → Nat) :
    evalS id 8 joinS g l = some
      { g := (g.set "gnext" (l "tj") (g "thr" (l "p"))).set "thr" (l "p") (l "tj"),
        l := upd l "tf" (g "thr" (l "p")), ret := false, n := 3 } := by
  rfl

/-- `proc_tree_thread_out(p)`: the count goes down by one; `nt` is
what is left. Three instructions. -/
theorem threadOut_eval (id : Nat) (g : Store) (l : String → Nat) :
    evalS id 8 threadOutS g l = some
      { g := g.set "nthr" (l "p") (g "nthr" (l "p") - 1),
        l := upd (upd l "nt" (g "nthr" (l "p"))) "nt" (g "nthr" (l "p") - 1), ret := false, n := 3 } := by
  rfl

/-- `proc_tree_thread_in(p)`: the count goes up by one and the
counter with it; `id` is the new thread's. Five instructions. -/
theorem threadIn_eval (id : Nat) (g : Store) (l : String → Nat) :
    ∃ l', evalS id 10 threadInS g l = some
      { g := (g.set "nthr" (l "p") (g "nthr" (l "p") + 1)).set "npid" 0 (g "npid" 0 + 1),
        l := l', ret := false, n := 5 } ∧ l' "id" = g "npid" 0 + 1 ∧
      ∀ x, x ≠ "id" → x ≠ "nt" → l' x = l x := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [atom, cpuOf, execInstr, Expr.eval, Ref.eval, Ref.scalar, Ref.at, upd_apply, Store.set_def,
      Table.npidR, nthrOf]
  · intro x h1 h2
    simp [atom, cpuOf, execInstr, Expr.eval, Ref.eval, Ref.scalar, Ref.at, upd_apply, Store.set_def,
      Table.npidR, nthrOf, h1, h2]

/-- info: 'Proc.Tree.unlink_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unlink_ev

end Proc.Tree
