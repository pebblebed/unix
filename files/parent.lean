-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk_inst

/-!
# files/parent.lean

The walk to the parent: what `vfs_lookup_parent` answers, stated.
This file is the statement and nothing else. A caller that creates,
removes or renames (the tmpfs) states its own theorems against
`ParentArrives` as a named hypothesis; the proof that files/walk.lean's
program has it is files/parent_inv.lean's (`parent_arrives`,
`parent_arrives_tab`; PLAN.md, g6, the walk's). The rule and the text
(`ParentOf`, `lastTail`, `lastName`) are files/naming.lean's.

A walk with `want_last` zero does not look the path's last component
up. It answers the directory the component would be looked up in and
hands the component out as a name, for the caller to act on.

* `lastTail`, `lastName`: the text. `lastTail s` is `s` from its last
  component on: the component and the slashes after it; nothing when
  the path has no component (it is empty, or all slashes).
  `lastName s` is the component. The walk stores, through `name`, an
  address at which `lastTail s` stands (the theorem says what text
  is there; in the C it is a pointer into the caller's own buffer,
  never into a link's text: the name is handed out only with no
  frame open), and through `namelen` the length of `lastName s`. So
  the caller reads the name's bytes there, and the byte after them
  is a '/' exactly when the path ended in slashes after its last
  component, and the NUL otherwise.
* `ParentOf`: the directory, by the reference kernel's rules
  (fs/namei.c, filename_parentat: link_path_walk over all but the
  last component, each followed if it is a symbolic link, each a
  directory). It is what the components before the last name by
  files/naming.lean's `Resolve`, every link among them followed and
  the arrival a directory (`f` and `d` both true): ENOTDIR if not, and
  the errors of the way there (ENOENT, ELOOP at the forty-first link,
  ENAMETOOLONG, ENOTDIR). The last component is not looked up, not
  followed if it is a link, and need not exist; "." and ".." there are
  names like any other, handed out. Its length is the walk's to check:
  over NAME_MAX is ENAMETOOLONG (the reference kernel answers the same
  from the filesystem's lookup). A path with no component answers
  where it starts, the caller's root for "/" and `start` for "", with
  an empty name: the caller's to refuse.
* `ParentArrived`: the end of the walk in the program's terms: `r` and
  `w` (the C's `*out`), and the two words stored through `nmout` and
  `nlout` (the C's `*name` and `*namelen`), written only when `r` is 0.
* `ParentArrives`: the theorem, in the form of
  files/walk_inst.lean's `walk_arrives_mounts`: beside an environment
  that mounts and unmounts, for every world that satisfies `Boot` and
  agrees with the table at each of the walk's readings.
  `ParentArrivesTab`: the same over a table that does not change, in
  the form of files/mtab_boot.lean's `walk_arrives_tab`.

What the hypotheses add to `walk_arrives_mounts`'s: `want_last` is
zero; `nmout` is not NULL (vnode.c stores through it unasked when the
path has a component); and no other CPU's `nmout` or `nlout` is this
one's (each is a local of its caller: a fact of the stack, as `ws`
is).
-/

set_option warningAsError true

namespace Files.Walk
open Model Files.Naming Files.Mtab

variable {n : Nat}

/-- The parent walk's result: `r`, and for 0 the directory in `w`, the
address of the last component's text in the word `nmout` points at
and the name's length in the word `nlout` points at. -/
def ParentArrived (A : Res) (text : List Nat) (g : Store) (l : L) : Prop :=
  match A with
  | .ok d => l "r" = 0 ∧ l "w" = d ∧ Str g (g "nmout" (l "nmout")) (lastTail (skip text)) ∧
      g "nlout" (l "nlout") = (lastName text).length
  | .error e => l "r" = code e

/-- vnode.c's walk to the parent, beside mounts and unmounts
(`walk_arrives_mounts`'s form and hypotheses, `want_last` zero): in
every world that satisfies `Boot` and agrees with the table at each
of the walk's readings, when the walk has ended at `T` its answer is
the directory the reference kernel's rules name there and the path's
last component. -/
def ParentArrives : Prop :=
  ∀ {n : Nat} (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (ra cv : Nat → Nat)
    (g0 : Store) (S : Nat → Sys n) (k : Fin n) (text : List Nat) (T : Nat),
    IsRunE S →
    Mtabd.Hist (fun t m => (S t).g "mcov" m) →
    Chain (S 0).g ((S 0).g "mounts" 0) tab →
    (∀ w, w ≠ "mcov" → w ≠ "mroot" → g0 w = (S 0).g w) →
    ((S 0).cpu k).pc = 0 →
    ((S 0).cpu k).l "want_last" = 0 →
    ((S 0).cpu k).l "nmout" ≠ 0 →
    Str (S 0).g (((S 0).cpu k).l "path") text →
    (S 0).g "islnk" 0 = 0 →
    (∀ v, (S 0).g "islnk" v ≠ 0 → Str (S 0).g ((S 0).g "vlink" v) (lt v)) →
    (∀ j, j ≠ k → ((S 0).cpu j).l "ws" ≠ ((S 0).cpu k).l "ws") →
    (∀ j, j ≠ k → ((S 0).cpu j).l "nmout" ≠ ((S 0).cpu k).l "nmout" ∧
      ((S 0).cpu j).l "nlout" ≠ ((S 0).cpu k).l "nlout") →
    (∀ d, Ifs.Sib (S 0).g ((S 0).g "ichild" d) (kids d)) →
    Boot (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") →
    (∀ t, t < T → ∀ r, reading (S t) (S (t + 1)) k = some r → ∀ t', At S k tab t t' r →
      (envW g0 kids lt ra cv).Agrees (S t').g tab r) →
    ((S T).cpu k).pc = 492 →
    ∃ A, ParentOf (envW g0 kids lt ra cv).W (((S 0).cpu k).l "root") (((S 0).cpu k).l "start") text A ∧
      ParentArrived A text (S T).g ((S T).cpu k).l

/-- The same over a table that does not change during the walk
(`walk_arrives_tab`'s form and hypotheses). -/
def ParentArrivesTab : Prop :=
  ∀ {n : Nat} (kids : Nat → List Nat) (tab : List Nat) (lt : Nat → List Nat) (s0 : Sys n) (k : Fin n)
    (text : List Nat),
    (s0.cpu k).pc = 0 →
    (s0.cpu k).l "want_last" = 0 →
    (s0.cpu k).l "nmout" ≠ 0 →
    Str s0.g ((s0.cpu k).l "path") text →
    s0.g "islnk" 0 = 0 →
    (∀ v, s0.g "islnk" v ≠ 0 → Str s0.g (s0.g "vlink" v) (lt v)) →
    (∀ j, j ≠ k → (s0.cpu j).l "ws" ≠ (s0.cpu k).l "ws") →
    (∀ j, j ≠ k → (s0.cpu j).l "nmout" ≠ (s0.cpu k).l "nmout" ∧ (s0.cpu j).l "nlout" ≠ (s0.cpu k).l "nlout") →
    (∀ d, Ifs.Sib s0.g (s0.g "ichild" d) (kids d)) →
    Chain s0.g (s0.g "mounts" 0) tab → Mtabd.Tab s0.g →
    (∀ m, s0.g "mcov" m ≠ 0 → m ∈ tab) → s0.g "vmnt" 0 = 0 →
    (∀ m, s0.g "mcov" m ≠ (s0.cpu k).l "root") →
    (∀ m, s0.g "mroot" m ≠ 0 → s0.g "iparent" (s0.g "mroot" m) = 0) →
    ∀ {s : Sys n}, Reach prog s0 s → (s.cpu k).pc = 492 →
    ∃ A, ParentOf (envOf s0.g kids tab lt).W ((s0.cpu k).l "root") ((s0.cpu k).l "start") text A ∧
      ParentArrived A text s.g (s.cpu k).l

end Files.Walk
