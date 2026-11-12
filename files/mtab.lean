-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# files/mtab.lean

The two readers of the mount table the path walk asks, and its
writer, emitted as files/mtab.c:

* `mount_rooted_at(dir)`: the mount `dir` is the root of, or NULL.
* `mount_covering(v)`: the first mount in the table that covers `v`,
  or NULL.
* `mount_link(m)`: `m` linked at the table's head (files/vfs.c's
  vfs_mount calls it once mount_make has filled the record). From a
  table that is a list `L` and `m` neither NULL nor in it, the table
  after is `m :: L` (`link_tr`).

The table is a list of mount records from `mounts` through `next`
(`Chain`); a vnode names its mount (`mnt`), a mount its root and the
vnode it covers. Each reader is proved as its statement
(model/Seq.lean) to end with memory as it was and the answer a
function of that memory: `raOf`, `cvOf`. These are the functions
files/walk_inv.lean's theorem takes as `ra` and `cv` (its `Fair`
says the walk's two choices are answered by them; here is that the C
which answers computes them).

Not here: that a record's address is a record (the walk of `next`
reads what the list holds, which is `Chain`'s to say, not an array's
bound), and that vfs_mount's record is not in the table already
(mount_alloc's record is new: vfs.c, trusted).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Mtab
open Model Model.Seq

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0

def B : Bounds := fun _ _ => none

/-- `m = mount_rooted_at(dir)`. -/
def rootedS : Stmt :=
  .seq (.load "m" (Ref.at "vmnt" (v "dir")))
    (.ite (.ne (v "m") NONE)
      (.seq (.load "x" (Ref.at "mroot" (v "m"))) (.ite (.ne (v "x") (v "dir")) (.assign "m" NONE) .skip))
      .skip)

/-- The mount a vnode is the root of. -/
def raOf (g : Store) (d : Nat) : Nat :=
  if g "vmnt" d ≠ 0 ∧ g "mroot" (g "vmnt" d) = d then g "vmnt" d else 0

variable {id : Nat}

theorem rooted_tr (g0 : Store) (l0 : Loc) :
    Tr B id rootedS.size (fun g l => g = g0 ∧ l = l0) rootedS
      (fun g l => g = g0 ∧ l "m" = raOf g0 (l0 "dir")) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    simp only [rootedS, wp, v, NONE, Ref.at, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply, raOf]
    by_cases h1 : g "vmnt" (l "dir") = 0
    · simp [h1]
    · by_cases h2 : g "mroot" (g "vmnt" (l "dir")) = l "dir" <;> simp [h1, h2, upd_apply])

/-- The step of the search. -/
def nextS : Stmt :=
  .seq (.load "m" (Ref.at "mnext" (v "m"))) (.ite (.ne (v "m") NONE) (.load "c" (Ref.at "mcov" (v "m"))) .skip)

def searchW : Stmt := .«while» (.and (.ne (v "m") NONE) (.ne (v "c") (v "v"))) nextS

/-- `m = mount_covering(v)`. -/
def coveringS : Stmt :=
  .seq (.assign "c" NONE)
  (.seq (.load "m" (Ref.scalar "mounts"))
  (.seq (.ite (.ne (v "m") NONE) (.load "c" (Ref.at "mcov" (v "m"))) .skip) searchW))

/-- The records from `m` through `next`, none of them NULL. -/
def Chain (g : Store) : Nat → List Nat → Prop
  | m, [] => m = 0
  | m, x :: L => m = x ∧ x ≠ 0 ∧ Chain g (g "mnext" x) L

/-- The first record of a list that covers `w`. -/
def cvFind (g : Store) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: L, w => if g "mcov" x = w then x else cvFind g L w

/-- The mount that covers a vnode, in a table whose records are `L`. -/
def cvOf (g : Store) (L : List Nat) (w : Nat) : Nat := cvFind g L w

theorem search_exec (g : Store) :
    ∀ (L : List Nat) (l : Loc), Chain g (l "m") L → (l "m" ≠ 0 → l "c" = g "mcov" (l "m")) →
      ∃ l' k, Exec B id searchW g l g l' k ∧ k ≤ 6 * L.length + 1 ∧ l' "m" = cvFind g L (l "v")
  | [], l, hc, _ => by
    have hm : l "m" = 0 := hc
    refine ⟨l, 1, .whileF ?_, by simp, by simp [hm, cvFind]⟩
    simp [Cond.eval, v, NONE, Expr.eval, hm]
  | x :: L, l, hc, hcv => by
    obtain ⟨hm, hx, hn⟩ := hc
    have hcx : l "c" = g "mcov" x := by rw [← hm]; exact hcv (by rw [hm]; exact hx)
    by_cases hw : g "mcov" x = l "v"
    · refine ⟨l, 1, .whileF ?_, by simp, by simp [hm, cvFind, hw]⟩
      simp [Cond.eval, v, NONE, Expr.eval, hcx, hw]
    · have hbody : wp B id nextS (fun g' l' => g' = g ∧ l' "m" = g "mnext" x ∧ l' "v" = l "v" ∧
          (l' "m" ≠ 0 → l' "c" = g "mcov" (l' "m"))) g l := by
        simp only [nextS, wp, v, NONE, Ref.at, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply, hm]
        by_cases h0 : g "mnext" x = 0 <;> simp [h0, upd_apply]
      obtain ⟨g1, l1, m1, e1, hm1, hg1, hq1, hv1, hc1⟩ := wp_sound nextS _ g l hbody
      subst hg1
      obtain ⟨l2, k2, e2, hk2, hr2⟩ := search_exec g1 L l1 (by rw [hq1]; exact hn) hc1
      have hcond : (Cond.and (.ne (v "m") NONE) (.ne (v "c") (v "v"))).eval ⟨0, id, l⟩ = true := by
        simp [Cond.eval, v, NONE, Expr.eval, hm, hx, hcx, hw]
      refine ⟨l2, 1 + m1 + 1 + k2, .whileT hcond e1 e2, ?_, ?_⟩
      · have : m1 ≤ 4 := hm1
        simp only [List.length_cons]; omega
      · rw [hr2, hv1]; simp [cvFind, hw]

/-- `mount_covering`: over a table that is a list, it ends with memory
as it was and the first record that covers `v`, or NULL. -/
theorem covering_tr (g0 : Store) (l0 : Loc) (L : List Nat) (hL : Chain g0 (g0 "mounts" 0) L) :
    Tr B id (6 * L.length + 6) (fun g l => g = g0 ∧ l = l0) coveringS
      (fun g l => g = g0 ∧ l "m" = cvOf g0 L (l0 "v")) := by
  intro g l ⟨hg, hl⟩
  subst hg hl
  have hpre : wp B id
      (.seq (.assign "c" NONE)
        (.seq (.load "m" (Ref.scalar "mounts"))
          (.ite (.ne (v "m") NONE) (.load "c" (Ref.at "mcov" (v "m"))) .skip)))
      (fun g' l' => g' = g ∧ l' "m" = g "mounts" 0 ∧ l' "v" = l "v" ∧
        (l' "m" ≠ 0 → l' "c" = g "mcov" (l' "m"))) g l := by
    simp only [wp, v, NONE, Ref.at, Ref.scalar, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply]
    by_cases h0 : g "mounts" 0 = 0 <;> simp [h0, upd_apply]
  obtain ⟨g1, l1, m1, e1, hm1, hg1, hq1, hv1, hc1⟩ := wp_sound _ _ g l hpre
  subst hg1
  obtain ⟨l2, k2, e2, hk2, hr2⟩ := search_exec (id := id) g1 L l1 (by rw [hq1]; exact hL) hc1
  cases e1 with
  | seq ea eb =>
    cases eb with
    | seq eb1 eb2 =>
      refine ⟨g1, l2, _, .seq ea (.seq eb1 (.seq eb2 e2)), ?_, rfl, by rw [hr2, hv1]; rfl⟩
      have : (Stmt.seq (.assign "c" NONE)
        (.seq (.load "m" (Ref.scalar "mounts"))
          (.ite (.ne (v "m") NONE) (.load "c" (Ref.at "mcov" (v "m"))) .skip))).size = 5 := by decide
      omega

/-- `mount_link(m)`: `m->next = mounts; mounts = m`, the head read
into a local first, as the C reads it. -/
def linkS : Stmt :=
  .seq (.load "h" (Ref.scalar "mounts"))
    (.seq (.store (Ref.at "mnext" (v "m")) (v "h")) (.store (Ref.scalar "mounts") (v "m")))

/-- A chain stands under a store to `mnext` at a record outside it. -/
theorem chain_set {g : Store} {x u : Nat} :
    ∀ {h : Nat} {L : List Nat}, x ∉ L → Chain g h L → Chain (g.set "mnext" x u) h L
  | _, [], _, hc => hc
  | _, y :: _, hx, hc => by
    have hyx : y ≠ x := fun e => hx (e ▸ List.mem_cons.2 (Or.inl rfl))
    refine ⟨hc.1, hc.2.1, ?_⟩
    have e : (g.set "mnext" x u) "mnext" y = g "mnext" y := by simp [Store.set_def, hyx]
    rw [e]; exact chain_set (fun h => hx (List.mem_cons.2 (Or.inr h))) hc.2.2

/-- A chain reads only `mnext`. -/
theorem chain_congr' {g g' : Store} (h : g' "mnext" = g "mnext") :
    ∀ {m : Nat} {L : List Nat}, Chain g m L → Chain g' m L
  | _, [], hc => hc
  | _, _ :: _, hc => ⟨hc.1, hc.2.1, by rw [h]; exact chain_congr' h hc.2.2⟩

/-- `mount_link`: over a table that is a list `L`, a record `m` that
is not NULL and not in `L` is linked at the head: the table after is
`m :: L`. -/
theorem link_tr (g0 : Store) (l0 : Loc) (L : List Nat) (hL : Chain g0 (g0 "mounts" 0) L)
    (hm : l0 "m" ≠ 0) (hn : l0 "m" ∉ L) :
    Tr B id linkS.size (fun g l => g = g0 ∧ l = l0) linkS
      (fun g _ => Chain g (g "mounts" 0) (l0 "m" :: L)) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    simp only [linkS, wp, v, Ref.at, Ref.scalar, Ref.eval, Expr.eval, inB, B, upd_apply,
      String.reduceEq, ite_false, ite_true, true_and]
    refine ⟨by simp [Store.set_def], hm, ?_⟩
    have e1 : ((g.set "mnext" (l "m") (g "mounts" 0)).set "mounts" 0 (l "m")) "mnext" (l "m")
        = g "mounts" 0 := by simp [Store.set_def]
    rw [e1]
    refine chain_congr' (g := g.set "mnext" (l "m") (g "mounts" 0)) ?_ (chain_set hn hL)
    funext i; simp [Store.set_def])

/-- info: 'Files.Mtab.covering_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms covering_tr

/-- info: 'Files.Mtab.link_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms link_tr

end Files.Mtab
