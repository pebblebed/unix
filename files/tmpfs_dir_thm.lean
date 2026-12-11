-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_step

/-!
# files/tmpfs_dir_thm.lean

What the invariant of files/tmpfs_dir.lean's program says of a run
(PLAN.md, w2b and w2d): of every state reached from the initial one,
or from any state the invariant holds of, on any number of CPUs, in
any interleaving; and of x86-TSO runs, the program having no plain
store.

* `name_mutex`: two CPUs inside sections of the name lock are one.
* `dir_list`: at every instant, inside the sections too, each
  directory is a list from its head through `next` to NULL, no record
  twice, every listed record naming a node and not free, no two of
  one name (`LOK`); no record is in two directories' lists, and a
  node that is not a live directory has none (`TOK`).
* `vnode_count`: a vnode's count is the references kept elsewhere,
  the records' `node` words naming it, the parent words naming it,
  and what the CPUs hold. So a name is a reference and a parent word
  is one: `named_live` and `parent_live`, a vnode a record or a
  parent word names is not released.
* `get_live`: the six vnode_gets of the emitted functions are of a
  vnode whose count is not zero: a lookup's and an insert's of the
  node a listed record names, read in the section in which the
  record was found; an insert's for the name, of the caller's own;
  a parent word's (a new directory's, of the directory it is made
  in, which the caller holds; a root's, of itself); a parent's, of
  the node the word names, read in the same section.
* `lookup_sees`, `insert_sees`, `remove_sees`: what each answers is
  the directory as it is at one instant, its release: a lookup's
  answer is the node of the listed record of that name, or NULL with
  no listed record of that name; after an insert the name is listed,
  naming the caller's node in the caller's record (answer NULL, no
  error; with `nw = 0` the node's link count is at least two, so it
  had a link before) or the node answered, in a record that was there,
  or nothing was made (the error: either the directory is no live one
  and lists nothing, or `nw = 0` and the node's link count is zero);
  after a remove that took a record or found none no listed record has
  the name.
* `unlink_file`, `rmdir_empty`: the node whose name an unlink took is
  no directory, and the one whose name an rmdir took is, at the
  remove's release, a dead directory with no record: the test of its
  list and its death are one section, so no create comes between.
* `dead_empty`: at every instant a node that is not a live directory
  lists nothing. So `lookup_dead`, a lookup in a removed directory
  answers NULL, and `create_dead`, an insert into one makes nothing
  and answers the error: while a cwd or an open file still holds the
  directory, as the reference kernel's ENOENT.
* `link_unnamed`: a non-new insert (`nw = 0`, a hard link) of a node
  whose link count is zero makes nothing and answers the error
  (unless a record of the name already existed).
* `parent_tree`: the parent words are a forest: there is a rank that
  every parent word but a root's own descends, so no walk up the
  parent words comes round.
* `file_alone`: a node that is no directory has no parent word and is
  no node's parent.
* `next_listed`: the record tmpfs_dir_next reports is listed.
* `link_count`: a node's link count is the records naming it, one
  more while it is a live directory (its own "."), one for each live
  directory whose parent word names it (their ".."; a root is its
  own), and the windows inside a section; `link_names`, with no CPU
  in a window it is those three. A directory with one name and k live
  subdirectories has 2 + k; a root, with none, 2 + k too.
* `record_once`: a record in a CPU's hand is in no other's, is in no
  list and is not free.
* `freed_unnamed`: at count zero nothing is kept elsewhere, no record
  names the vnode, no parent word names it and no CPU holds it:
  vnode_put's release, which frees a node's frames (files/tmpfs.c),
  runs only when the last name, the last child and the last reference
  are gone. This is the name's half of tmpfs_freed
  (doc/tmpfs-survey.md, section 3), with directories.

Not proved here: the order of the cookies and that tmpfs_dir_next
answers the greatest below `pos`; that a live directory has a parent
word and, unless it is a root, exactly one record, in its parent's
list (files/tmpfs_dir_sim.py checks these on executions); a bound on
a section.
-/

set_option warningAsError true

namespace Files.TmpfsDir
open Model

variable {n : Nat}

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-- From any state the invariant holds of. -/
theorem Inv_reach' {s0 s : Sys n} (h0 : Inv s0) (hr : Reach prog s0 s) : Inv s :=
  Reach.inv h0 (fun s i v h => Inv_step s i v h) hr

variable {s0 s : Sys n}

/-- Two CPUs inside sections of the name lock are one CPU. -/
theorem name_mutex (h0 : Inv s0) (hr : Reach prog s0 s) (c c' : Fin n)
    (hc : heldP (s.cpu c).pc) (hc' : heldP (s.cpu c').pc) : c = c' :=
  mutex (Inv_reach' h0 hr) c c' (Or.inl hc) (Or.inl hc')

/-- Each directory is a list, no record is in two, and a node that
is not a live directory has none: at every instant. -/
theorem dir_list (h0 : Inv s0) (hr : Reach prog s0 s) : ∃ L, TOK s.g L := by
  obtain ⟨L, hL, _⟩ := (Inv_reach' h0 hr).lst
  exact ⟨L, hL⟩

/-- A node that is not a live directory lists nothing. -/
theorem dead_empty (h0 : Inv s0) (hr : Reach prog s0 s) :
    ∃ L, TOK s.g L ∧ ∀ d, s.g "dstate" d ≠ 1 → L d = [] := by
  obtain ⟨L, hL, _⟩ := (Inv_reach' h0 hr).lst
  exact ⟨L, hL, hL.dd⟩

/-- A vnode's count is the references kept elsewhere, the records
naming it, the parent words naming it, and what the CPUs hold. -/
theorem vnode_count (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x = s.g "ext" x + countBelow s.g "enode" x 4 + countBelow s.g "parent" x 4 +
      cpuSum s.cpu (fun c => (heldV c).count x) :=
  (Inv_reach' h0 hr).eq x hx

/-- A vnode a record names is not released. -/
theorem named_live (h0 : Inv s0) (hr : Reach prog s0 s) (a : Nat) (ha : a < 4) (hx : s.g "enode" a ≠ 0) :
    1 ≤ s.g "vcnt" (s.g "enode" a) :=
  (Inv_reach' h0 hr).named_pos (by omega) ha rfl

/-- A vnode a parent word names is not released. -/
theorem parent_live (h0 : Inv s0) (hr : Reach prog s0 s) (a : Nat) (ha : a < 4) (hx : s.g "parent" a ≠ 0) :
    1 ≤ s.g "vcnt" (s.g "parent" a) :=
  (Inv_reach' h0 hr).parent_pos (by omega) ha rfl

/-- The emitted functions' six `vnode_get`s are of a vnode whose
count is not zero. -/
theorem get_live (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) :
    ((s.cpu k).pc = 72 → 1 ≤ s.g "vcnt" ((s.cpu k).l "x")) ∧
    ((s.cpu k).pc = 111 → 1 ≤ s.g "vcnt" ((s.cpu k).l "x2")) ∧
    ((s.cpu k).pc = 124 → 1 ≤ s.g "vcnt" ((s.cpu k).l "x")) ∧
    ((s.cpu k).pc = 136 → 1 ≤ s.g "vcnt" ((s.cpu k).l "d")) ∧
    ((s.cpu k).pc = 311 → 1 ≤ s.g "vcnt" ((s.cpu k).l "x")) ∧
    ((s.cpu k).pc = 333 → 1 ≤ s.g "vcnt" ((s.cpu k).l "p")) := by
  have h := Inv_reach' h0 hr
  obtain ⟨L, hT, hC⟩ := h.lst
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨hm, _, he, hz⟩ := (hC k).lkF (Or.inl hp)
    have hb := (hT.lok _).rng _ hm
    exact h.named_pos (by omega) (by omega) he
  · obtain ⟨hm, _, he, hz⟩ := (hC k).inF (Or.inl hp)
    have hb := (hT.lok _).rng _ hm
    exact h.named_pos (by omega) (by omega) he
  · have e := (h.cpu k).xv (by omega)
    have nz := (h.cpu k).hvnz (by omega)
    refine h.held_pos k (by omega) (count_pos_of_mem ?_)
    rw [e]; simp [heldV]
  · have e := (h.cpu k).dh (by omega)
    have lv := (h.cpu k).inLv (by omega)
    have nz : (s.cpu k).l "d" ≠ 0 := fun z => by rw [z, h.dz] at lv; omega
    refine h.held_pos k (by omega) (count_pos_of_mem ?_)
    rw [e]; simp [heldV, hp]
  · have e := (h.cpu k).xv (by omega)
    have nz := (h.cpu k).xb (by omega)
    refine h.held_pos k (by omega) (count_pos_of_mem ?_)
    rw [e]; simp [heldV]
  · have e := (h.cpu k).paP (by omega)
    have nz := (h.cpu k).ppz (by omega)
    have xb := (h.cpu k).xb (by omega)
    exact h.parent_pos (by omega) (by omega) e.symm

/-- `tmpfs_dir_lookup`, at its release: its answer is the node of the
listed record of the name, or NULL and no listed record has the
name. -/
theorem lookup_sees (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 76) :
    ∃ L, TOK s.g L ∧
      (Found s.g (L ((s.cpu k).l "d")) ((s.cpu k).l "cur") ((s.cpu k).l "nm") ((s.cpu k).l "x") ∨
       ((s.cpu k).l "x" = 0 ∧ Free s.g (L ((s.cpu k).l "d")) ((s.cpu k).l "nm"))) := by
  obtain ⟨L, hL, hC⟩ := (Inv_reach' h0 hr).lst
  exact ⟨L, hL, (hC k).lkR hp⟩

/-- A lookup in a node that is not a live directory (a removed one,
which a cwd or an open file may still hold) answers NULL. -/
theorem lookup_dead (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 76)
    (hd : s.g "dstate" ((s.cpu k).l "d") ≠ 1) : (s.cpu k).l "x" = 0 := by
  obtain ⟨L, hL, hC⟩ := (Inv_reach' h0 hr).lst
  rcases (hC k).lkR hp with hf | hz
  · have := hf.1; rw [hL.dd _ hd] at this; exact absurd this List.not_mem_nil
  · exact hz.1

/-- `tmpfs_dir_insert`, at its release: with the answer NULL and no
error the caller's record is listed under the name, naming the
caller's node (and with `nw = 0` its link count is at least two); with
another answer a listed record has the name and names the node
answered; with the error either the directory is no live one (and
lists nothing) or `nw = 0` and the node's link count is zero, the name
is free, and the caller's record is in no list. -/
theorem insert_sees (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 147) :
    ∃ L, TOK s.g L ∧
      ((s.cpu k).l "x2" = 0 → (s.cpu k).l "er" = 0 → (s.cpu k).l "e" ∈ L ((s.cpu k).l "d") ∧
        s.g "ename" ((s.cpu k).l "e") = (s.cpu k).l "nm" ∧ s.g "enode" ((s.cpu k).l "e") = (s.cpu k).l "x" ∧
        ((s.cpu k).l "nw" = 0 → 2 ≤ s.g "nlink" ((s.cpu k).l "x"))) ∧
      ((s.cpu k).l "x2" ≠ 0 →
        Found s.g (L ((s.cpu k).l "d")) ((s.cpu k).l "cur") ((s.cpu k).l "nm") ((s.cpu k).l "x2")) ∧
      ((s.cpu k).l "x2" = 0 → (s.cpu k).l "er" ≠ 0 →
        ((s.g "dstate" ((s.cpu k).l "d") ≠ 1 ∧ L ((s.cpu k).l "d") = []) ∨
          ((s.cpu k).l "nw" = 0 ∧ s.g "nlink" ((s.cpu k).l "x") = 0)) ∧
        Free s.g (L ((s.cpu k).l "d")) ((s.cpu k).l "nm") ∧ ∀ d, (s.cpu k).l "e" ∉ L d) := by
  have h := Inv_reach' h0 hr
  obtain ⟨L, hL, hC⟩ := h.lst
  refine ⟨L, hL, fun hz he => ?_, (hC k).inB hp, fun hz he => ?_⟩
  · obtain ⟨hm, hn, hx⟩ := (hC k).inD (Or.inr (Or.inr (Or.inr hp))) hz he
    exact ⟨hm, hn, hx, (h.cpu k).inGe2 (Or.inr ⟨Or.inr (Or.inr hp), hz, he⟩)⟩
  · have hrf := (h.cpu k).inRf (Or.inr (Or.inr hp)) hz he
    have hh : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp, he]
    have he1 := (h.cpu k).eb (by omega)
    refine ⟨?_, (hC k).inG (Or.inr (Or.inr hp)) hz he, by rw [← hh]; exact (hC k).hasL (by rw [hh]; omega)⟩
    rcases hrf with hd | hu
    · exact Or.inl ⟨hd, hL.dd _ hd⟩
    · exact Or.inr hu

/-- An insert into a node that is not a live directory makes nothing
and answers the error. -/
theorem create_dead (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 147)
    (hd : s.g "dstate" ((s.cpu k).l "d") ≠ 1) : (s.cpu k).l "x2" = 0 ∧ (s.cpu k).l "er" ≠ 0 := by
  obtain ⟨L, hL, hC⟩ := (Inv_reach' h0 hr).lst
  have hnil := hL.dd _ hd
  have hx2 : (s.cpu k).l "x2" = 0 := Classical.byContradiction (fun hne => by
    have := ((hC k).inB hp hne).1; rw [hnil] at this; exact absurd this List.not_mem_nil)
  refine ⟨hx2, fun he => ?_⟩
  have := ((hC k).inD (Or.inr (Or.inr (Or.inr hp))) hx2 he).1
  rw [hnil] at this; exact absurd this List.not_mem_nil

/-- A non-new insert (`nw = 0`, a hard link) of a node whose link count
is zero makes nothing and answers the error (when no record of the
name already existed). -/
theorem link_unnamed (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 147)
    (hnw : (s.cpu k).l "nw" = 0) (hx2 : (s.cpu k).l "x2" = 0) (hnl : s.g "nlink" ((s.cpu k).l "x") = 0) :
    (s.cpu k).l "er" ≠ 0 ∧ ∃ L, TOK s.g L ∧ Free s.g (L ((s.cpu k).l "d")) ((s.cpu k).l "nm") ∧
      ∀ d, (s.cpu k).l "e" ∉ L d := by
  have h := Inv_reach' h0 hr
  obtain ⟨L, hL, hC⟩ := h.lst
  have her : (s.cpu k).l "er" ≠ 0 := fun he => by
    have hge := (h.cpu k).inGe2 (Or.inr ⟨Or.inr (Or.inr hp), hx2, he⟩) hnw
    omega
  have hh : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp, her]
  have he1 := (h.cpu k).eb (by omega)
  exact ⟨her, L, hL, (hC k).inG (Or.inr (Or.inr hp)) hx2 her,
    by rw [← hh]; exact (hC k).hasL (by rw [hh]; omega)⟩

/-- `tmpfs_dir_remove`, at its release: where it took a record, or
found none and no error, no listed record has the name. -/
theorem remove_sees (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 228)
    (hok : (s.cpu k).l "nd" ≠ 0 ∨ (s.cpu k).l "er" = 0) :
    ∃ L, TOK s.g L ∧ Free s.g (L ((s.cpu k).l "d")) ((s.cpu k).l "nm") := by
  obtain ⟨L, hL, hC⟩ := (Inv_reach' h0 hr).lst
  refine ⟨L, hL, (hC k).rmG ?_⟩
  rcases hok with hn | he
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr hp)), hn⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hp, he⟩))

/-- The node whose name an unlink took is no directory. -/
theorem unlink_file (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 228)
    (hn : (s.cpu k).l "nd" ≠ 0) (hw : (s.cpu k).l "wd" = 0) : s.g "dstate" ((s.cpu k).l "nd") = 0 :=
  ((Inv_reach' h0 hr).cpu k).rmQ (by omega) hn hw

/-- The node whose name an rmdir took is, at the remove's release, a
dead directory that lists nothing: it was a live one with no record
when its name was taken, in the same section. -/
theorem rmdir_empty (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 228)
    (hn : (s.cpu k).l "nd" ≠ 0) (hw : (s.cpu k).l "wd" ≠ 0) :
    s.g "dstate" ((s.cpu k).l "nd") = 2 ∧ ∃ L, TOK s.g L ∧ L ((s.cpu k).l "nd") = [] := by
  have h := Inv_reach' h0 hr
  have hd := (h.cpu k).rmR (by omega) hn hw
  obtain ⟨L, hL, _⟩ := h.lst
  exact ⟨hd, L, hL, hL.dd _ (by rw [hd]; decide)⟩

/-- The parent words are a forest. -/
theorem parent_tree (h0 : Inv s0) (hr : Reach prog s0 s) :
    ∃ r : Nat → Nat, ∀ c, c < 4 → s.g "parent" c ≠ 0 → s.g "parent" c ≠ c → r (s.g "parent" c) < r c :=
  (Inv_reach' h0 hr).rk

/-- A node that is no directory has no parent word and is no node's
parent. -/
theorem file_alone (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x) (hd : s.g "dstate" x = 0) :
    s.g "parent" x = 0 ∧ ∀ y, y < 4 → s.g "parent" y ≠ x :=
  (Inv_reach' h0 hr).k0 x hx hd

/-- The record `tmpfs_dir_next` reports is listed. -/
theorem next_listed (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 269) :
    ∃ L, TOK s.g L ∧ (s.cpu k).l "best" ∈ L ((s.cpu k).l "d") := by
  obtain ⟨L, hL, hC⟩ := (Inv_reach' h0 hr).lst
  exact ⟨L, hL, (hC k).nxU hp⟩

/-- A node's link count is the records naming it, its own link while
it is a live directory, its live children's, and the windows. -/
theorem link_count (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x) :
    s.g "nlink" x = countBelow s.g "enode" x 4 + live s.g x + subs s.g x 4 +
      cpuSum s.cpu (fun c => (heldN c).count x) :=
  (Inv_reach' h0 hr).nl x hx

/-- With no CPU between a link's count and its word, a node's link
count is the records naming it, one more while it is a live
directory, and its live children. -/
theorem link_names (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x)
    (hq : ∀ c, (s.cpu c).pc ≠ 126 ∧ (s.cpu c).pc ≠ 135 ∧ (s.cpu c).pc ≠ 139 ∧ (s.cpu c).pc ≠ 310 ∧
      (s.cpu c).pc ≠ 314 ∧ ¬ (211 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 220)) :
    s.g "nlink" x = countBelow s.g "enode" x 4 + live s.g x + subs s.g x 4 := by
  have e := link_count h0 hr x hx
  have z : cpuSum s.cpu (fun c => (heldN c).count x) = 0 :=
    cpuSum_eq_zero (fun c => by
      obtain ⟨a, b, d, e, f, g⟩ := hq c
      have g1 : ¬ ((s.cpu c).pc = 211 ∨ (s.cpu c).pc = 212 ∨ (s.cpu c).pc = 216 ∨ (s.cpu c).pc = 217) := by omega
      have g2 : ¬ (216 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 220) := by omega
      simp [heldN, a, b, d, e, f, g1, g2])
  omega

/-- At `tmpfs_dir_insert`'s release, no CPU is in a link-count window
(the releasing CPU holds the lock and is past every window), so every
node's link count equals its names, live-directory bit and live
children unconditionally. -/
theorem link_names_at_release (h0 : Inv s0) (hr : Reach prog s0 s) (k : Fin n) (hp : (s.cpu k).pc = 147)
    (x : Nat) (hx : 1 ≤ x) :
    s.g "nlink" x = countBelow s.g "enode" x 4 + live s.g x + subs s.g x 4 := by
  have h := Inv_reach' h0 hr
  refine link_names h0 hr x hx (fun c => ?_)
  by_cases hck : c = k
  · subst hck; omega
  · have hnh := h.not_held (Or.inl (by unfold heldP; omega)) hck
    unfold heldP at hnh
    omega

/-- A record in a CPU's hand is in no other's, is in no list and is
not free. -/
theorem record_once (h0 : Inv s0) (hr : Reach prog s0 s) (c : Fin n) (hc : has (s.cpu c) ≠ 0) :
    s.g "estate" (has (s.cpu c)) ≠ 0 ∧ (∀ c', c' ≠ c → has (s.cpu c') ≠ has (s.cpu c)) ∧
      ∃ L, TOK s.g L ∧ ∀ d, has (s.cpu c) ∉ L d := by
  have h := Inv_reach' h0 hr
  obtain ⟨L, hL, hC⟩ := h.lst
  exact ⟨((h.cpu c).hasS hc).1, fun c' hne e => h.ox c c' (Ne.symm hne) hc e.symm, L, hL, (hC c).hasL hc⟩

/-- At count zero nothing names the vnode: no reference is kept
elsewhere, no record names it, no parent word names it and no CPU
holds it. -/
theorem freed_unnamed (h0 : Inv s0) (hr : Reach prog s0 s) (x : Nat) (hx : 1 ≤ x) (hz : s.g "vcnt" x = 0) :
    s.g "ext" x = 0 ∧ (∀ a, a < 4 → s.g "enode" a ≠ x) ∧ (∀ y, y < 4 → s.g "parent" y ≠ x) ∧
      ∀ c, x ∉ heldV (s.cpu c) := by
  have e := vnode_count h0 hr x hx
  refine ⟨by omega, fun a ha he => ?_, (Inv_reach' h0 hr).zero_childless hx hz, fun c hm => ?_⟩
  · have := countBelow_pos s.g "enode" x 4 a ha he
    omega
  · have e2 := cpuSum_ge s.cpu (fun c => (heldV c).count x) c
    have e3 := count_pos_of_mem hm
    omega

/-! ## x86-TSO -/

set_option maxRecDepth 8000 in
/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem tmpfs_dir_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem Inv_tso {T : SysT n} (h : ReachT prog (initT n) T) : Inv T.toSC :=
  Inv_reach (tmpfs_dir_tso h).1

theorem name_mutex_tso {T : SysT n} (h : ReachT prog (initT n) T) (c c' : Fin n)
    (hc : heldP (T.cpu c).pc) (hc' : heldP (T.cpu c').pc) : c = c' :=
  name_mutex Inv_init (tmpfs_dir_tso h).1 c c' hc hc'

theorem get_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) :
    ((T.cpu k).pc = 72 → 1 ≤ T.g "vcnt" ((T.cpu k).l "x")) ∧
    ((T.cpu k).pc = 111 → 1 ≤ T.g "vcnt" ((T.cpu k).l "x2")) ∧
    ((T.cpu k).pc = 124 → 1 ≤ T.g "vcnt" ((T.cpu k).l "x")) ∧
    ((T.cpu k).pc = 136 → 1 ≤ T.g "vcnt" ((T.cpu k).l "d")) ∧
    ((T.cpu k).pc = 311 → 1 ≤ T.g "vcnt" ((T.cpu k).l "x")) ∧
    ((T.cpu k).pc = 333 → 1 ≤ T.g "vcnt" ((T.cpu k).l "p")) :=
  get_live Inv_init (tmpfs_dir_tso h).1 k

theorem named_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (a : Nat) (ha : a < 4)
    (hx : T.g "enode" a ≠ 0) : 1 ≤ T.g "vcnt" (T.g "enode" a) :=
  named_live Inv_init (tmpfs_dir_tso h).1 a ha hx

theorem parent_live_tso {T : SysT n} (h : ReachT prog (initT n) T) (a : Nat) (ha : a < 4)
    (hx : T.g "parent" a ≠ 0) : 1 ≤ T.g "vcnt" (T.g "parent" a) :=
  parent_live Inv_init (tmpfs_dir_tso h).1 a ha hx

theorem freed_unnamed_tso {T : SysT n} (h : ReachT prog (initT n) T) (x : Nat) (hx : 1 ≤ x)
    (hz : T.g "vcnt" x = 0) :
    T.g "ext" x = 0 ∧ (∀ a, a < 4 → T.g "enode" a ≠ x) ∧ (∀ y, y < 4 → T.g "parent" y ≠ x) ∧
      ∀ c, x ∉ heldV (T.cpu c) :=
  freed_unnamed Inv_init (tmpfs_dir_tso h).1 x hx hz

theorem lookup_sees_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 76) :
    ∃ L, TOK T.g L ∧
      (Found T.g (L ((T.cpu k).l "d")) ((T.cpu k).l "cur") ((T.cpu k).l "nm") ((T.cpu k).l "x") ∨
       ((T.cpu k).l "x" = 0 ∧ Free T.g (L ((T.cpu k).l "d")) ((T.cpu k).l "nm"))) :=
  lookup_sees Inv_init (tmpfs_dir_tso h).1 k hp

theorem link_unnamed_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 147)
    (hnw : (T.cpu k).l "nw" = 0) (hx2 : (T.cpu k).l "x2" = 0) (hnl : T.g "nlink" ((T.cpu k).l "x") = 0) :
    (T.cpu k).l "er" ≠ 0 ∧ ∃ L, TOK T.g L ∧ Free T.g (L ((T.cpu k).l "d")) ((T.cpu k).l "nm") ∧
      ∀ d, (T.cpu k).l "e" ∉ L d :=
  link_unnamed Inv_init (tmpfs_dir_tso h).1 k hp hnw hx2 hnl

theorem rmdir_empty_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) (hp : (T.cpu k).pc = 228)
    (hn : (T.cpu k).l "nd" ≠ 0) (hw : (T.cpu k).l "wd" ≠ 0) :
    T.g "dstate" ((T.cpu k).l "nd") = 2 ∧ ∃ L, TOK T.g L ∧ L ((T.cpu k).l "nd") = [] :=
  rmdir_empty Inv_init (tmpfs_dir_tso h).1 k hp hn hw

theorem parent_tree_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    ∃ r : Nat → Nat, ∀ c, c < 4 → T.g "parent" c ≠ 0 → T.g "parent" c ≠ c → r (T.g "parent" c) < r c :=
  parent_tree Inv_init (tmpfs_dir_tso h).1

/-- info: 'Files.TmpfsDir.Inv_reach'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach'
/-- info: 'Files.TmpfsDir.get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live
/-- info: 'Files.TmpfsDir.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.TmpfsDir.rmdir_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rmdir_empty
/-- info: 'Files.TmpfsDir.parent_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parent_tree
/-- info: 'Files.TmpfsDir.link_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms link_unnamed
/-- info: 'Files.TmpfsDir.tmpfs_dir_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tmpfs_dir_tso

end Files.TmpfsDir
