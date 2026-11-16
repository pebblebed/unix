-- Copyright 2026 Pebblebed Management Company, LLC.
import files.parent_inv
import files.tmpfs_dir_thm

/-!
# files/tmpfs_path.lean

A create and an unlink by path on the tmpfs (PLAN.md, w2b), joined
to the walk to the parent.

A call that acts on a name (files/calls.c: open_resolve for O_CREAT,
sys_unlinkat) makes two steps. It walks to the path's parent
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
  file was made), or in a record that was there (the name was
  taken: the node answered is its node).
* `unlink_names`: likewise for a remove: at its release no listed
  record has the path's last component.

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
    (hpc : (s.cpu j).pc = 125) (hnm : (s.cpu j).l "nm" = enc (lastName text)) :
    (∃ A, ParentOf (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") text A ∧
      ParentArrived A text (S T).g ((S T).cpu k).l) ∧
    ∃ L, TmpfsDir.LOK s.g L ∧
      ((s.cpu j).l "x2" = 0 → (s.cpu j).l "e" ∈ L ∧
        s.g "ename" ((s.cpu j).l "e") = enc (lastName text) ∧
        s.g "enode" ((s.cpu j).l "e") = (s.cpu j).l "x") ∧
      ((s.cpu j).l "x2" ≠ 0 →
        TmpfsDir.Found s.g L ((s.cpu j).l "cur") (enc (lastName text)) ((s.cpu j).l "x2")) := by
  refine ⟨parent_arrives kids tab lt ra cv g0 S k text T hrun hist hch hg0 hpc0 hwl hnm0 hstr hl0 hlt hws hout hsib
    hboot hag hend, ?_⟩
  have h := TmpfsDir.insert_sees h0 hr j hpc
  rw [hnm] at h
  exact h

/-- An unlink by path: the walk's answer is the path's parent and last
component, and at the remove's release no listed record has that
component. -/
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
    (hpc : (s.cpu j).pc = 175) (hnm : (s.cpu j).l "nm" = enc (lastName text)) :
    (∃ A, ParentOf (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") text A ∧
      ParentArrived A text (S T).g ((S T).cpu k).l) ∧
    ∃ L, TmpfsDir.LOK s.g L ∧ TmpfsDir.Free s.g L (enc (lastName text)) := by
  refine ⟨parent_arrives kids tab lt ra cv g0 S k text T hrun hist hch hg0 hpc0 hwl hnm0 hstr hl0 hlt hws hout hsib
    hboot hag hend, ?_⟩
  have h := TmpfsDir.remove_sees h0 hr j hpc
  rw [hnm] at h
  exact h

/-- info: 'Files.TmpfsPath.create_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms create_names
/-- info: 'Files.TmpfsPath.unlink_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unlink_names

end Files.TmpfsPath
