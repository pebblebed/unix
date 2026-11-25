-- Copyright 2026 Pebblebed Management Company, LLC.
import files.parent_inv
import files.tmpfs_dir_thm

/-!
# files/tmpfs_path.lean

A create and an unlink by path on the tmpfs (PLAN.md, w2b), a mkdir
and an rmdir (w2d), and a hard link (w2f), joined to the walk to the
parent.

A call that acts on a name (files/calls.c: open_resolve for O_CREAT,
sys_mkdirat, sys_unlinkat with and without AT_REMOVEDIR) makes two
steps. It walks to the path's parent
(vfs_lookup_parent), which hands out the directory and the path's
last component; then it asks the directory's filesystem to act on
that name (the tmpfs: files/tmpfs_dir.lean's insert and remove, each
one section of the name lock). What the second step does is
files/tmpfs_dir_thm.lean's `insert_sees` and `remove_sees`. What the
first answers is `Files.Walk.ParentArrives` (files/parent.lean), which
files/parent_inv.lean proves of files/walk.lean's program
(`parent_arrives`; PLAN.md, g6). This grain was stated against
`ParentArrives` as a hypothesis while that proof was owed; the two
theorems here now cite the theorem, so nothing a path call on the
tmpfs is promised rests on a hypothesis about the walk:

* `create_names`: when the walk to the parent has ended and an
  insert has run to its release with the name the walk handed out,
  the walk's answer is the directory the reference kernel's rules
  name for the path (`ParentOf`) with the path's last component
  (`ParentArrived`), and at that release the directory lists that
  component: in the caller's record naming the caller's node (the
  file or the directory was made), or in a record that was there
  (the name was taken: the node answered is its node); or the
  directory the walk arrived at was removed meanwhile, lists nothing
  and nothing was made (the insert's error). A mkdir is the insert
  that makes its node a directory in the same section.
* `link_names` (w2f): a hard link is the insert handed the node the
  old path names, so `create_names` is of it as of a create; and at
  the insert's release, with no CPU between a link's count and its
  word, the node's link count is the records naming it
  (files/tmpfs_dir_thm.lean's `link_names`). A symbolic link is the
  insert of a new node: `create_names` as it stands.
* `unlink_names`: likewise for a remove that took a record or found
  none: at its release no listed record has the path's last
  component; and where it was an rmdir's, the node whose name it
  took is a dead directory that lists nothing.

Their hypotheses are `parent_arrives`'s, of the walk's run, and the
directory theorems', of the directory's.

A name is bytes to the walk (`lastName text`) and a number to the
directory's model (`nm`); `enc` is any map from the one to the
other, and the theorems hold of each. That the C's comparison of two
names is the equality of their bytes, so that `enc` is one to one, is
files/tmpfs.c's tmpfs_name_eq and tmpfs_ent_name, trusted
(files/tmpfs_prims.h).

Read, not proved: that files/calls.c hands the directory and the
name the walk stored to the filesystem's operation and to no other;
that the two runs are of one machine (the two programs are not one
program in any theorem, as the walk's and the mount table's are
not); and what calls.c decides before it asks the filesystem (an
empty last name, "." and "..", a slash after the name).
-/

set_option warningAsError true

namespace Files.TmpfsPath
open Model Files.Naming Files.Mtab Files.Walk

/-- A create by path: the walk's answer is the path's parent and last
component, and at the insert's release the directory lists that
component, in the caller's record or in one that was there. -/
theorem create_names (enc : List Nat → Nat)
    {n : Nat} (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat)
    (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hrun : IsRunE S)
    (hist : Mtabd.Hist (fun t m => (S t).g "mcov" m))
    (hch : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc0 : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" = 0)
    (hnm0 : ((S 0).cpu k).l "nmout" ≠ 0)
    (hstr : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hws : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (hout : ∀ j, j ≠ k → ((S 0).cpu j).l "nmout" ≠ ((S 0).cpu k).l "nmout" ∧
      ((S 0).cpu j).l "nlout" ≠ ((S 0).cpu k).l "nlout")
    (hsib : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hboot : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492)
    {m : Nat} {s0 s : Sys m} (h0 : TmpfsDir.Inv s0) (hr : Reach TmpfsDir.prog s0 s) (j : Fin m)
    (hpc : (s.cpu j).pc = 143) (hnm : (s.cpu j).l "nm" = enc (lastName text)) :
    (∃ A, ParentOf (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") text A ∧
      ParentArrived A text (S T).g ((S T).cpu k).l) ∧
    ∃ L, TmpfsDir.TOK s.g L ∧
      ((s.cpu j).l "x2" = 0 → (s.cpu j).l "er" = 0 → (s.cpu j).l "e" ∈ L ((s.cpu j).l "d") ∧
        s.g "ename" ((s.cpu j).l "e") = enc (lastName text) ∧
        s.g "enode" ((s.cpu j).l "e") = (s.cpu j).l "x") ∧
      ((s.cpu j).l "x2" ≠ 0 →
        TmpfsDir.Found s.g (L ((s.cpu j).l "d")) ((s.cpu j).l "cur") (enc (lastName text))
          ((s.cpu j).l "x2")) ∧
      ((s.cpu j).l "x2" = 0 → (s.cpu j).l "er" ≠ 0 →
        s.g "dstate" ((s.cpu j).l "d") ≠ 1 ∧ L ((s.cpu j).l "d") = [] ∧ ∀ d, (s.cpu j).l "e" ∉ L d) := by
  refine ⟨parent_arrives kids tab lt ra cv g0 S k text T hrun hist hch hg0 hpc0 hwl hnm0 hstr hl0 hlt hws hout hsib
    hboot hag hend, ?_⟩
  have h := TmpfsDir.insert_sees h0 hr j hpc
  rw [hnm] at h
  exact h

/-- An unlink or an rmdir by path: the walk's answer is the path's
parent and last component, and at the release of a remove that took
a record or found none no listed record has that component; the node
whose name an rmdir took is then a dead directory that lists
nothing. -/
theorem unlink_names (enc : List Nat → Nat)
    {n : Nat} (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat)
    (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hrun : IsRunE S)
    (hist : Mtabd.Hist (fun t m => (S t).g "mcov" m))
    (hch : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc0 : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" = 0)
    (hnm0 : ((S 0).cpu k).l "nmout" ≠ 0)
    (hstr : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hws : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (hout : ∀ j, j ≠ k → ((S 0).cpu j).l "nmout" ≠ ((S 0).cpu k).l "nmout" ∧
      ((S 0).cpu j).l "nlout" ≠ ((S 0).cpu k).l "nlout")
    (hsib : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hboot : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492)
    {m : Nat} {s0 s : Sys m} (h0 : TmpfsDir.Inv s0) (hr : Reach TmpfsDir.prog s0 s) (j : Fin m)
    (hpc : (s.cpu j).pc = 224) (hnm : (s.cpu j).l "nm" = enc (lastName text))
    (hok : (s.cpu j).l "nd" ≠ 0 ∨ (s.cpu j).l "er" = 0) :
    (∃ A, ParentOf (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") text A ∧
      ParentArrived A text (S T).g ((S T).cpu k).l) ∧
    (∃ L, TmpfsDir.TOK s.g L ∧ TmpfsDir.Free s.g (L ((s.cpu j).l "d")) (enc (lastName text))) ∧
    ((s.cpu j).l "nd" ≠ 0 → (s.cpu j).l "wd" ≠ 0 →
      s.g "dstate" ((s.cpu j).l "nd") = 2 ∧ ∃ L, TmpfsDir.TOK s.g L ∧ L ((s.cpu j).l "nd") = []) := by
  refine ⟨parent_arrives kids tab lt ra cv g0 S k text T hrun hist hch hg0 hpc0 hwl hnm0 hstr hl0 hlt hws hout hsib
    hboot hag hend, ?_⟩
  have h := TmpfsDir.remove_sees h0 hr j hpc hok
  rw [hnm] at h
  exact ⟨h, fun hn hw => TmpfsDir.rmdir_empty h0 hr j hpc hn hw⟩

/-- A hard link by path (PLAN.md, w2f). files/calls.c's sys_linkat
hands the insert the walk's answer for the new path and the node the
old path names, and the insert names that node, whatever names it has
already, in the caller's record: `create_names` is of any node handed
to the insert. At that release, with no CPU between a link's count
and its word, the node's link count is the records naming it (with a
live directory's own and its live children's, which a file has none
of): the new name is counted with the old ones, so a file's st_nlink
is its names, two after a link and one after an unlink of one of two.
A symbolic link is the same insert of a new node whose text calls.c
and files/tmpfs.c wrote before it (`create_names` as it stands). -/
theorem link_names (enc : List Nat → Nat)
    {n : Nat} (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat)
    (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat)
    (hrun : IsRunE S)
    (hist : Mtabd.Hist (fun t m => (S t).g "mcov" m))
    (hch : Chain (S 0).g ((S 0).g "mounts" 0) tab)
    (hg0 : ∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w)
    (hpc0 : ((S 0).cpu k).pc = 0)
    (hwl : ((S 0).cpu k).l "want_last" = 0)
    (hnm0 : ((S 0).cpu k).l "nmout" ≠ 0)
    (hstr : Str (S 0).g (((S 0).cpu k).l "path") text)
    (hl0 : (S 0).g "islnk" 0 = 0)
    (hlt : ∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v))
    (hws : ∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws")
    (hout : ∀ j, j ≠ k → ((S 0).cpu j).l "nmout" ≠ ((S 0).cpu k).l "nmout" ∧
      ((S 0).cpu j).l "nlout" ≠ ((S 0).cpu k).l "nlout")
    (hsib : ∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d))
    (hboot : Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root"))
    (hag : ∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r)
    (hend : ((S T).cpu k).pc = 492)
    {m : Nat} {s0 s : Sys m} (h0 : TmpfsDir.Inv s0) (hr : Reach TmpfsDir.prog s0 s) (j : Fin m)
    (hpc : (s.cpu j).pc = 143) (hnm : (s.cpu j).l "nm" = enc (lastName text))
    (hx : 1 ≤ (s.cpu j).l "x")
    (hq : ∀ c, (s.cpu c).pc ≠ 124 ∧ (s.cpu c).pc ≠ 133 ∧ (s.cpu c).pc ≠ 137 ∧ (s.cpu c).pc ≠ 306 ∧
      (s.cpu c).pc ≠ 310 ∧ ¬ (207 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 216)) :
    (∃ A, ParentOf (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") text A ∧
      ParentArrived A text (S T).g ((S T).cpu k).l) ∧
    (∃ L, TmpfsDir.TOK s.g L ∧
      ((s.cpu j).l "x2" = 0 → (s.cpu j).l "er" = 0 → (s.cpu j).l "e" ∈ L ((s.cpu j).l "d") ∧
        s.g "ename" ((s.cpu j).l "e") = enc (lastName text) ∧
        s.g "enode" ((s.cpu j).l "e") = (s.cpu j).l "x") ∧
      ((s.cpu j).l "x2" ≠ 0 →
        TmpfsDir.Found s.g (L ((s.cpu j).l "d")) ((s.cpu j).l "cur") (enc (lastName text))
          ((s.cpu j).l "x2")) ∧
      ((s.cpu j).l "x2" = 0 → (s.cpu j).l "er" ≠ 0 →
        s.g "dstate" ((s.cpu j).l "d") ≠ 1 ∧ L ((s.cpu j).l "d") = [] ∧ ∀ d, (s.cpu j).l "e" ∉ L d)) ∧
    s.g "nlink" ((s.cpu j).l "x") = countBelow s.g "enode" ((s.cpu j).l "x") 4 +
      TmpfsDir.live s.g ((s.cpu j).l "x") + TmpfsDir.subs s.g ((s.cpu j).l "x") 4 :=
  ⟨(create_names enc kids tab lt ra cv g0 S k text T hrun hist hch hg0 hpc0 hwl hnm0 hstr hl0 hlt hws hout hsib
      hboot hag hend h0 hr j hpc hnm).1,
   (create_names enc kids tab lt ra cv g0 S k text T hrun hist hch hg0 hpc0 hwl hnm0 hstr hl0 hlt hws hout hsib
      hboot hag hend h0 hr j hpc hnm).2,
   TmpfsDir.link_names h0 hr _ hx hq⟩

/-- info: 'Files.TmpfsPath.create_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms create_names
/-- info: 'Files.TmpfsPath.unlink_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unlink_names
/-- info: 'Files.TmpfsPath.link_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms link_names

end Files.TmpfsPath
