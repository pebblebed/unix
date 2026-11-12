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

/-! ## enter -/

/-- Memory after `proc_tree_enter(p, parent)` for the record `P` under
`par`: on the table with the next pid, live with one thread to come
and none listed, no children, a child of `par` if there is one, and
init if its pid is 1. -/
def enterMem (g : Store) (P par : Nat) : Store :=
  let g2 := ((((((((g.set "npid" 0 (g "npid" 0 + 1)).set "pid" P (g "npid" 0 + 1)).set "nall" P
    (g "all" 0)).set "all" 0 P).set "st" P 1).set "nthr" P 1).set "thr" P 0).set "kids" P 0).set
    "par" P par
  let g3 := if par ≠ 0 then (g2.set "sib" P (g2 "kids" par)).set "kids" par P else g2.set "sib" P 0
  if g "npid" 0 + 1 = 1 then g3.set "initp" 0 P else g3

/-- `proc_tree_enter(p, parent)`: at most twenty instructions. -/
theorem enter_ev (id : Nat) (g : Store) (l : String → Nat) :
    ∃ l' n, Ev id enterS g l ⟨enterMem g (l "p") (l "parent"), l', false, n⟩ ∧ n ≤ 20 ∧
      l' "id" = g "npid" 0 + 1 ∧ ∀ x, x ≠ "id" → x ≠ "h" → l' x = l x := by
  -- the table's enter and the five stores
  let l1 : String → Nat := upd (upd (upd l "id" (g "npid" 0)) "id" (g "npid" 0 + 1)) "h" (g "all" 0)
  let gT : Store := (((g.set "npid" 0 (g "npid" 0 + 1)).set "pid" (l "p") (g "npid" 0 + 1)).set "nall"
    (l "p") (g "all" 0)).set "all" 0 (l "p")
  have hC : Ev id (.call "id = proc_table_enter(p)" Table.enterS) g l ⟨gT, l1, false, 7⟩ :=
    Ev.call ⟨12, rfl⟩
  have h1 : Ev id (.store (stOf (.var "p")) cLIVE) gT l1 ⟨gT.set "st" (l "p") 1, l1, false, 1⟩ := ⟨1, rfl⟩
  have h2 : Ev id (.store (nthrOf (.var "p")) (.lit 1)) (gT.set "st" (l "p") 1) l1
      ⟨(gT.set "st" (l "p") 1).set "nthr" (l "p") 1, l1, false, 1⟩ := ⟨1, rfl⟩
  have h3 : Ev id (.store (thrOf (.var "p")) cTNONE) ((gT.set "st" (l "p") 1).set "nthr" (l "p") 1) l1
      ⟨((gT.set "st" (l "p") 1).set "nthr" (l "p") 1).set "thr" (l "p") 0, l1, false, 1⟩ := ⟨1, rfl⟩
  have h4 : Ev id (.store (kidsOf (.var "p")) Table.cNULL)
      (((gT.set "st" (l "p") 1).set "nthr" (l "p") 1).set "thr" (l "p") 0) l1
      ⟨(((gT.set "st" (l "p") 1).set "nthr" (l "p") 1).set "thr" (l "p") 0).set "kids" (l "p") 0, l1,
        false, 1⟩ := ⟨1, rfl⟩
  let g2 : Store := ((((gT.set "st" (l "p") 1).set "nthr" (l "p") 1).set "thr" (l "p") 0).set "kids"
    (l "p") 0).set "par" (l "p") (l "parent")
  have h5 : Ev id (.store (parOf (.var "p")) (.var "parent"))
      ((((gT.set "st" (l "p") 1).set "nthr" (l "p") 1).set "thr" (l "p") 0).set "kids" (l "p") 0) l1
      ⟨g2, l1, false, 1⟩ := ⟨1, rfl⟩
  -- the link into the parent's children
  have hI1 : ∃ l2 m, Ev id (.ite (.ne (.var "parent") Table.cNULL)
        (Table.seqs [ .load "h" (kidsOf (.var "parent")), .store (sibOf (.var "p")) (.var "h"),
                .store (kidsOf (.var "parent")) (.var "p") ])
        (.store (sibOf (.var "p")) Table.cNULL)) g2 l1
      ⟨(if l "parent" ≠ 0 then (g2.set "sib" (l "p") (g2 "kids" (l "parent"))).set "kids" (l "parent") (l "p")
        else g2.set "sib" (l "p") 0), l2, false, m⟩ ∧ m ≤ 5 ∧ l2 "id" = g "npid" 0 + 1 ∧
      l2 "p" = l "p" ∧ ∀ x, x ≠ "id" → x ≠ "h" → l2 x = l x := by
    by_cases hp : l "parent" = 0
    · have hst : Ev id (.store (sibOf (.var "p")) Table.cNULL) g2 l1 ⟨g2.set "sib" (l "p") 0, l1, false, 1⟩ :=
        ⟨1, rfl⟩
      have := Ev.ite_false (c := .ne (.var "parent") Table.cNULL)
        (t := Table.seqs [ .load "h" (kidsOf (.var "parent")), .store (sibOf (.var "p")) (.var "h"),
                .store (kidsOf (.var "parent")) (.var "p") ])
        (show Cond.eval (cpuOf id l1) (.ne (.var "parent") Table.cNULL) = false by
          simp [Cond.eval, Expr.eval, cpuOf, Table.cNULL, l1, upd_apply, hp]) hst
      refine ⟨l1, 2, by simpa [hp] using this, by omega, by simp [l1, upd_apply], by simp [l1, upd_apply],
        fun x a b => by simp [l1, upd_apply, a, b]⟩
    · have hb : Ev id (Table.seqs [ .load "h" (kidsOf (.var "parent")), .store (sibOf (.var "p")) (.var "h"),
                .store (kidsOf (.var "parent")) (.var "p") ]) g2 l1
          ⟨(g2.set "sib" (l "p") (g2 "kids" (l "parent"))).set "kids" (l "parent") (l "p"),
            upd l1 "h" (g2 "kids" (l "parent")), false, 3⟩ := ⟨4, rfl⟩
      have := Ev.ite_true (c := .ne (.var "parent") Table.cNULL)
        (e := .store (sibOf (.var "p")) Table.cNULL)
        (show Cond.eval (cpuOf id l1) (.ne (.var "parent") Table.cNULL) = true by
          simp [Cond.eval, Expr.eval, cpuOf, Table.cNULL, l1, upd_apply, hp]) hb
      refine ⟨_, 5, by simpa [hp] using this, by omega, by simp [l1, upd_apply], by simp [l1, upd_apply],
        fun x a b => by simp [l1, upd_apply, a, b]⟩
  obtain ⟨l2, m, hI1, hm, hid2, hp2, hfr2⟩ := hI1
  generalize hg3 : (if l "parent" ≠ 0 then
      (g2.set "sib" (l "p") (g2 "kids" (l "parent"))).set "kids" (l "parent") (l "p")
      else g2.set "sib" (l "p") 0) = g3 at hI1
  -- init's word
  have hI2 : ∃ k, Ev id (.ite (.eq (.var "id") cINIT) (.store initR (.var "p")) .skip) g3 l2
      ⟨(if g "npid" 0 + 1 = 1 then g3.set "initp" 0 (l "p") else g3), l2, false, k⟩ ∧ k ≤ 3 := by
    by_cases hn : g "npid" 0 + 1 = 1
    · have hst : Ev id (.store initR (.var "p")) g3 l2 ⟨g3.set "initp" 0 (l "p"), l2, false, 1⟩ :=
        ⟨1, by simp [evalS, atom, cpuOf, execInstr, Expr.eval, Ref.eval, initR, Ref.scalar, hp2]⟩
      have := Ev.ite_true (c := .eq (.var "id") cINIT) (e := .skip)
        (show Cond.eval (cpuOf id l2) (.eq (.var "id") cINIT) = true by
          simp [Cond.eval, Expr.eval, cpuOf, cINIT, hid2, hn]) hst
      refine ⟨3, ?_, Nat.le_refl _⟩
      simp only [hn, ↓reduceIte]
      exact this
    · have hsk : Ev id .skip g3 l2 ⟨g3, l2, false, 0⟩ := ⟨1, rfl⟩
      have := Ev.ite_false (c := .eq (.var "id") cINIT) (t := .store initR (.var "p"))
        (show Cond.eval (cpuOf id l2) (.eq (.var "id") cINIT) = false by
          simp [Cond.eval, Expr.eval, cpuOf, cINIT, hid2] <;> omega) hsk
      refine ⟨1, ?_, by omega⟩
      simp only [hn, ↓reduceIte]
      exact this
  obtain ⟨k, hI2, hk⟩ := hI2
  refine ⟨l2, 7 + (1 + (1 + (1 + (1 + (1 + (m + k)))))), ?_, by omega, hid2, hfr2⟩
  have hall := Ev.seq hC rfl (Ev.seq h1 rfl (Ev.seq h2 rfl (Ev.seq h3 rfl (Ev.seq h4 rfl (Ev.seq h5 rfl
    (Ev.seq hI1 rfl hI2))))))
  have hmem : enterMem g (l "p") (l "parent") = (if g "npid" 0 + 1 = 1 then g3.set "initp" 0 (l "p") else g3) := by
    rw [← hg3]; rfl
  rw [hmem]
  exact hall

/-! ## The scan and the reap -/

def scanBody : Stmt :=
  .seq (.load "cs" (stOf (.var "c")))
    (.ite (.and (.eq (.var "cs") cZOMBIE) (.or (.eq (.var "w") Table.cNULL) (.eq (.var "c") (.var "w"))))
      (.seq (.assign "z" (.var "c")) (.assign "c" Table.cNULL))
      (.load "c" (sibOf (.var "c"))))

def scanWhile : Stmt := .«while» (.ne (.var "c") Table.cNULL) scanBody

theorem scanS_eq : scanS =
    .seq (.assign "z" Table.cNULL) (.seq (.load "c" (kidsOf (.var "p"))) scanWhile) := rfl

/-- What the scan looks for: a zombie that is any child, or the one
child `w`. -/
def Wanted (g : Store) (w a : Nat) : Prop := g "st" a = 2 ∧ (w = 0 ∨ a = w)

/-- The scan's walk over the children from the cursor: it stops at the
first wanted one. -/
theorem scanWhile_ev (id : Nat) (g : Store) (W : Nat) : ∀ (rest : List Nat) (l : String → Nat),
    l "w" = W → l "z" = 0 → Chain (Lnk g "sib") (l "c") rest →
    ∃ l' n, Ev id scanWhile g l ⟨g, l', false, n⟩ ∧ n ≤ 6 * rest.length + 2 ∧
      (∀ x, x ≠ "z" → x ≠ "c" → x ≠ "cs" → l' x = l x) ∧
      (l' "z" ≠ 0 → l' "z" ∈ rest ∧ Wanted g W (l' "z")) ∧
      (l' "z" = 0 → ∀ a, a ∈ rest → ¬ Wanted g W a)
  | [], l, _, hz, hc => by
    have hq : l "c" = 0 := hc.nil_inv
    exact ⟨l, 1, Ev.while_false (by simp [Cond.eval, Expr.eval, cpuOf, Table.cNULL, hq]), by simp,
      fun _ _ _ _ => rfl, fun h => absurd hz h, fun _ a ha => by simp at ha⟩
  | a :: rest, l, hw, hz, hc => by
    obtain ⟨hq, ha0, h', hr, hc'⟩ := hc.cons_inv
    have hr' : g "sib" a = h' := hr
    have hcond : Cond.eval (cpuOf id l) (.ne (.var "c") Table.cNULL) = true := by
      simp [Cond.eval, Expr.eval, cpuOf, Table.cNULL, hq, ha0]
    have hL : Ev id (.load "cs" (stOf (.var "c"))) g l ⟨g, upd l "cs" (g "st" a), false, 1⟩ :=
      ⟨1, by simp [evalS, atom, cpuOf, execInstr, Expr.eval, Ref.eval, Ref.at, stOf, hq]⟩
    by_cases hm : Wanted g W a
    · -- wanted: z is it, and the cursor is cleared
      have hT : Ev id (.seq (.assign "z" (.var "c")) (.assign "c" Table.cNULL)) g (upd l "cs" (g "st" a))
          ⟨g, upd (upd (upd l "cs" (g "st" a)) "z" a) "c" 0, false, 2⟩ :=
        ⟨3, by simp [evalS, atom, cpuOf, execInstr, Expr.eval, Table.cNULL, upd_apply, hq]⟩
      have hI := Ev.ite_true
        (c := .and (.eq (.var "cs") cZOMBIE) (.or (.eq (.var "w") Table.cNULL) (.eq (.var "c") (.var "w"))))
        (e := .load "c" (sibOf (.var "c")))
        (show Cond.eval (cpuOf id (upd l "cs" (g "st" a))) _ = true by
          rcases hm with ⟨h1, h2 | h2⟩
          · simp [Cond.eval, Expr.eval, cpuOf, cZOMBIE, Table.cNULL, upd_apply, hq, hw, h1, h2]
          · have hcw : l "w" = a := by rw [hw, h2]
            simp [Cond.eval, Expr.eval, cpuOf, cZOMBIE, Table.cNULL, upd_apply, hq, hcw, h1]) hT
      have hb : Ev id scanBody g l ⟨g, upd (upd (upd l "cs" (g "st" a)) "z" a) "c" 0, false, 1 + (2 + 2)⟩ :=
        Ev.seq hL rfl hI
      have hend : Ev id scanWhile g (upd (upd (upd l "cs" (g "st" a)) "z" a) "c" 0)
          ⟨g, upd (upd (upd l "cs" (g "st" a)) "z" a) "c" 0, false, 1⟩ :=
        Ev.while_false (by simp [Cond.eval, Expr.eval, cpuOf, Table.cNULL, upd_apply])
      refine ⟨_, 1 + (2 + 2) + 2 + 1, Ev.while_true hcond hb rfl hend,
        by simp only [List.length_cons]; omega, fun x h1 h2 h3 => by simp [upd_apply, h1, h2, h3],
        fun _ => ?_, fun h => ?_⟩
      · simpa [upd_apply] using hm
      · simp [upd_apply] at h; exact absurd h ha0
    · -- not wanted: on to the next
      have hT : Ev id (.load "c" (sibOf (.var "c"))) g (upd l "cs" (g "st" a))
          ⟨g, upd (upd l "cs" (g "st" a)) "c" h', false, 1⟩ :=
        ⟨1, by simp [evalS, atom, cpuOf, execInstr, Expr.eval, Ref.eval, Ref.at, sibOf, upd_apply, hq, hr']⟩
      have hI := Ev.ite_false
        (c := .and (.eq (.var "cs") cZOMBIE) (.or (.eq (.var "w") Table.cNULL) (.eq (.var "c") (.var "w"))))
        (t := .seq (.assign "z" (.var "c")) (.assign "c" Table.cNULL))
        (show Cond.eval (cpuOf id (upd l "cs" (g "st" a))) _ = false by
          cases hb : Cond.eval (cpuOf id (upd l "cs" (g "st" a)))
              (.and (.eq (.var "cs") cZOMBIE) (.or (.eq (.var "w") Table.cNULL) (.eq (.var "c") (.var "w")))) with
          | false => rfl
          | true =>
            exfalso; apply hm
            simp [Cond.eval, Expr.eval, cpuOf, cZOMBIE, Table.cNULL, upd_apply, hq, hw] at hb
            exact ⟨hb.1, hb.2⟩) hT
      have hb : Ev id scanBody g l ⟨g, upd (upd l "cs" (g "st" a)) "c" h', false, 1 + (1 + 1)⟩ :=
        Ev.seq hL rfl hI
      obtain ⟨l', n, hev, hn, hfr, hhit, hmiss⟩ := scanWhile_ev id g W rest
        (upd (upd l "cs" (g "st" a)) "c" h') (by simp [upd_apply, hw]) (by simp [upd_apply, hz])
        (by simpa [upd_apply] using hc')
      refine ⟨l', 1 + (1 + 1) + 2 + n, Ev.while_true hcond hb rfl hev,
        by simp only [List.length_cons]; omega, fun x h1 h2 h3 => ?_, fun h => ?_, fun h b hb' => ?_⟩
      · rw [hfr x h1 h2 h3]; simp [upd_apply, h2, h3]
      · exact ⟨List.mem_cons.2 (Or.inr (hhit h).1), (hhit h).2⟩
      · rcases List.mem_cons.1 hb' with e | hb''
        · rw [e]; exact hm
        · exact hmiss h b hb''

/-- The scan of `p`'s children `K`: `z` is the first wanted one, or
NULL and none is; memory is as it was. -/
theorem scan_ev (id : Nat) (g : Store) (l : String → Nat) (K : List Nat)
    (hc : Chain (Lnk g "sib") (g "kids" (l "p")) K) :
    ∃ l' n, Ev id scanS g l ⟨g, l', false, n⟩ ∧ n ≤ 6 * K.length + 4 ∧
      (∀ x, x ≠ "z" → x ≠ "c" → x ≠ "cs" → l' x = l x) ∧
      (l' "z" ≠ 0 → l' "z" ∈ K ∧ Wanted g (l "w") (l' "z")) ∧
      (l' "z" = 0 → ∀ a, a ∈ K → ¬ Wanted g (l "w") a) := by
  have h1 : Ev id (.assign "z" Table.cNULL) g l ⟨g, upd l "z" 0, false, 1⟩ := ⟨1, rfl⟩
  have h2 : Ev id (.load "c" (kidsOf (.var "p"))) g (upd l "z" 0)
      ⟨g, upd (upd l "z" 0) "c" (g "kids" (l "p")), false, 1⟩ := ⟨1, rfl⟩
  obtain ⟨l', n, hev, hn, hfr, hhit, hmiss⟩ := scanWhile_ev id g (l "w") K
    (upd (upd l "z" 0) "c" (g "kids" (l "p"))) (by simp [upd_apply]) (by simp [upd_apply])
    (by simpa [upd_apply] using hc)
  refine ⟨l', 1 + (1 + n), ?_, by omega, fun x a b c => ?_, hhit, hmiss⟩
  · rw [scanS_eq]; exact Ev.seq h1 rfl (Ev.seq h2 rfl hev)
  · rw [hfr x a b c]; simp [upd_apply, a, b]

/-- Memory with `Z` off the children of `P`, where it stood after the
records `A`; and with `Z` off the table, after `TA`. -/
def childOff (g : Store) (P Z : Nat) (A : List Nat) : Store :=
  match A.getLast? with
  | none => g.set "kids" P (g "sib" Z)
  | some a => g.set "sib" a (g "sib" Z)

def tableOff (g : Store) (Z : Nat) (TA : List Nat) : Store :=
  match TA.getLast? with
  | none => g.set "all" 0 (g "nall" Z)
  | some a => g.set "nall" a (g "nall" Z)

theorem childOff_other (g : Store) (P Z : Nat) (A : List Nat) (x : String) (i : Nat)
    (h1 : x ≠ "kids") (h2 : x ≠ "sib") : childOff g P Z A x i = g x i := by
  unfold childOff; cases A.getLast? <;> simp [Store.set_def, h1, h2]

theorem reapS_eq : reapS = .seq unlinkChild (.call "proc_table_remove(z)" Table.removeS) := rfl

/-- `proc_tree_reap(p, z)` for a `Z` among `p`'s children after `A`
and on the table after `TA`: off both. -/
theorem reap_ev (id : Nat) (g : Store) (l : String → Nat) (A TA : List Nat) {Z : Nat}
    (hz : l "z" = Z) (hZ : Z ≠ 0)
    (hs : Seg (Lnk g "sib") (g "kids" (l "p")) A Z) (hne : ∀ a, a ∈ A → a ≠ Z)
    (hA0 : ∀ a, a ∈ A → a ≠ 0)
    (ht : Seg (Table.Nal g) (g "all" 0) TA Z) (htne : ∀ a, a ∈ TA → a ≠ Z)
    (htA0 : ∀ a, a ∈ TA → a ≠ 0) :
    ∃ l' n, Ev id reapS g l ⟨tableOff (childOff g (l "p") Z A) Z TA, l', false, n⟩ ∧
      n ≤ 4 * A.length + 4 * TA.length + 16 ∧
      ∀ x, x ≠ "zn" → x ≠ "prev" → x ≠ "q" → l' x = l x := by
  obtain ⟨l1, n1, he1, hn1, hfr1⟩ := unlinkChild_ev id g l A hz hZ hs hne hA0
  have hz1 : l1 "z" = Z := by rw [hfr1 "z" (by decide) (by decide) (by decide), hz]
  have hall : childOff g (l "p") Z A "all" 0 = g "all" 0 :=
    childOff_other g _ _ _ _ _ (by decide) (by decide)
  have ht' : Seg (Table.Nal (childOff g (l "p") Z A)) (childOff g (l "p") Z A "all" 0) TA Z := by
    rw [hall]
    exact Table.seg_frame ht fun a _ => childOff_other g _ _ _ _ _ (by decide) (by decide)
  obtain ⟨l2, n2, he2, hn2, hfr2⟩ := Table.remove_ev id (childOff g (l "p") Z A) l1 TA hz1 hZ ht' htne htA0
  refine ⟨l2, n1 + n2, ?_, by omega, fun x a b c => by rw [hfr2 x a b c, hfr1 x a b c]⟩
  rw [reapS_eq]
  exact Ev.seq he1 rfl (Ev.call he2)

/-- info: 'Proc.Tree.unlink_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unlink_ev

end Proc.Tree
