-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Count
import model.Tactics

/-!
# files/vnode.lean

The references to vnodes and to open files (files/INVARIANTS.md,
"References"; PLAN.md, decision 16): the program, emitted as
files/vnode.c by vnode_gen.lean, and the invariant; the step theorem
is vnode_step.lean's closers over vnode_w1..7.lean's windows, and
vnode_inv.lean states the theorems, under SC and under x86-TSO.

A vnode's count has three kinds of holder: the filesystem contexts'
root and current-directory words, open files, and mounts.
files/fscontext.lean proves the contexts' share, over "the references
callers hold"; this module is such a caller, and proves the rest: an
open file's hold on its vnode, from the open to the last put of the
file, and a mount's hold on its root and on the vnode it covers, for
good. Here the contexts' words are in their turn references kept
elsewhere, counted in the test's word `ext` with whatever else the
rest of the kernel keeps in memory (a filesystem's own reference to a
node of its tree); the two theorems meet at vfs.c's vnode_get and
vnode_put, which this module emits and that one calls with the same
bodies (an increment; a compare-and-swap decrement).

The model's words: `vcnt` per vnode (`v->refs`); `frefs` and `fv` per
file (`f->refs`, `f->v`) and `flive` (the allocator's view: not zero
while allocated); `mroot`, `mcov` and `mlive` per mount; and the
test's `ext` and `fext`, the references to a vnode and to a file kept
where this module does not look (for a file: the descriptor tables,
files/fd.lean). Vnodes are 1..NV, files 1..NF and mounts 1..NM in the
test; 0 is NULL.

What is emitted: `vnode_get`, `vnode_put` (the release at zero is
vnode_prims.h's call through the vnode's table), `file_get`,
`file_put` (its teardown: the file's release, its vnode word
exchanged for NULL and that reference put, the free),
`file_open_vnode` (a file for the vnode from vfs.c's
`file_for_vnode`, the reference taken and stored, the file's `open`,
the file put if it refuses), `file_vnode_get` (a reference to the
vnode of a file the caller holds), `mount_make` (the reference to the
covered vnode, the filesystem's mount, the two words stored only once
it succeeded), `mount_root_get` and `mount_covered_get`; and the
path walk, `vfs_step` (one component down from a directory, mounts
crossed both ways) and `vfs_walk` (a path from a vnode to a vnode),
with every reference they take and drop. The calls
the module makes but does not emit are files/vnode_prims.h's, each
with its contract there: the allocators hand out an object no one
names with its words zero (a file's count one); a filesystem's
mount returns a root with one reference or fails with none, and its
lookup returns a child with a reference the caller owns or fails
with none; what a path's text says (which kind of component comes
next, whether a name is "." or "..") and which mount a vnode is the
root of or is covered by are vfs.c's to read, and the model takes
any answer.

No lock is taken anywhere here, and every write is a
read-modify-write: a count by an increment or a compare-and-swap, a
file's vnode word and a mount's two by exchanges, so the program has
no plain store and its theorems hold under x86-TSO as stated
(vnode_inv.lean, `prog_storeFree`). What makes the unlocked words
safe is who can reach them: a file's vnode word is written by its
opener before any other CPU can hold the file, and by its closer after
the last reference went (`fstake`: at most one CPU has a stake in a
file, `Inv.fexcl`, and no other holds it, `Inv.stake_alone`); a
mount's words are written once, by the CPU filling it, and never
again, so a reader that finds a vnode there finds one the mount holds
for the kernel's life.

The test runs every operation on any number of CPUs. A CPU has a
vnode reference in its hand (`hv`) and a file reference (`hf`), each
possibly none. It takes a new vnode from a filesystem, hands another
reference to its vnode to the rest of the kernel or takes one back,
drops its hand; opens the vnode in its hand, makes a file over no
vnode (a pipe's end), hands another reference to its file to a
descriptor or takes one back, puts its file, takes the vnode of its
file; mounts a filesystem over the vnode in its hand or over nothing;
takes a mount's root or covered vnode; looks a path up as vfs.c
does (`lkHead`: vfs_lookup, the root from the caller's context and
the walk from the vnode in its hand or, with none, from the
context's working directory; or vfs_lookup_root, both from the root
mount's root; the walk; the root put), then puts the start it handed
in and takes the result into its hand; and asks the path of the
vnode in its hand as vfs.c does (`pathOf`: vfs_path_of, the root
from the caller's context, a reference of its own to the vnode, and
up its loop one more to where it stands, handed to `vfs_step` for
the step to the parent, each put on every way out). So a vnode is
named by any
number of files and mounts and held by any number of CPUs, walks
among them, and is released by whichever put is last.

The lookups and vfs_path_of are vfs.c's, hand-written and trusted:
`lkHead` and `pathOf` are their text by its references, read against
the C, and are not emitted (of the path's text, `name_in` and
`path_prepend`, the model has that they answer yes or no). What
`lkHead` takes of files/fscontext.c is that module's contract:
fscontext_root and fscontext_cwd answer a vnode with a reference for
the caller (there: taken under the context's lock, of the vnode the
word names; here: any vnode, its count incremented, as a
filesystem's lookup hands one out). vfs_lookup_parent is vfs_lookup's
text but for the walk's `want_last`, which this model does not read.

The invariant (`Inv`): each CPU's facts about its locals (`LocOK`)
and about the shared words it has a stake in or has read (`GlobOK`),
at most one stake per file and per mount, the two counts (a vnode's
is the references kept elsewhere, the file words and the mount words
naming it, and what the CPUs hold, `heldV`; a file's is the
descriptors' and what the CPUs hold, `heldF`), and that a file or a
mount not allocated names no vnode.

What is assumed beyond the model: no wrap of a count (proved the
other way: no count is decremented from zero, `put_live`); that the
vnode handed to `file_open_vnode` or `mount_make` is one the caller
holds a reference to, and the file handed to `file_get`, `file_put`
or `file_vnode_get` likewise (the test hands in what is in its hand);
that the start a lookup is handed is one its caller holds (the test
hands in its hand); that the vnode vfs_path_of is asked about is one
its caller holds (the test hands in its hand; of `vfs_step`'s two
callers and of `vfs_walk`'s nothing is assumed any more: they are
the test's own operations, and vnode_inv.lean's `walk_start_held`,
`walk_root_held` and `path_step_held` are theorems);
that a mount record reaches its readers only after `mount_make`
returns it (vfs.c links it into the mount table then; the model is
weaker and lets any CPU read any mount's words at any time); `choose`
models the callers, the filesystems and the allocators, trusted.

Two differences from the C this replaces: the last put of a file
exchanges its vnode word for NULL where vfs.c read it, so a freed
file's word names nothing; and vfs_mount stored the covered vnode
before it asked the filesystem to mount and unwound on a refusal,
where `mount_make` stores both words after the filesystem has
answered, so a mount's word is written once and never taken back.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Vn
open Model

/-! ## Constants and words -/

/-- Vnodes are 1..NV in the test, files 1..NF, mounts 1..NM. -/
def NV : Nat := 3
def NF : Nat := 3
def NM : Nat := 2

def NONE : Expr := .sym "NULL" 0

/-- A vnode's count of references (`v->refs`). -/
def vcntOf (x : Expr) : Ref := Ref.at "vcnt" x
/-- A file's count of references (`f->refs`). -/
def frefsOf (f : Expr) : Ref := Ref.at "frefs" f
/-- A file's vnode word (`f->v`). -/
def fvOf (f : Expr) : Ref := Ref.at "fv" f
/-- The allocator's view of a file: 1 while it is allocated. -/
def fliveOf (f : Expr) : Ref := Ref.at "flive" f
/-- A mount's root and covered vnode words, and the allocator's view. -/
def mrootOf (m : Expr) : Ref := Ref.at "mroot" m
def mcovOf (m : Expr) : Ref := Ref.at "mcov" m
def mliveOf (m : Expr) : Ref := Ref.at "mlive" m
/-- The test's count of the references to a vnode the rest of the
kernel holds in memory: the contexts' words, a filesystem's own. -/
def extOf (x : Expr) : Ref := Ref.at "ext" x
/-- The test's count of the references to a file the descriptor
tables hold. -/
def fextOf (f : Expr) : Ref := Ref.at "fext" f

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def v (x : String) : Expr := .var x

/-! ## The program -/

/-- An atomic decrement, as a compare-and-swap loop (the language has
no fetch-and-subtract): `ov` is the value the successful exchange
replaced. -/
def decr (r : Ref) : Stmt := seqs [
  .load "ov" r,
  .cas "sn" r (v "ov") (.sub (v "ov") (.lit 1)),
  .«while» (.ne (v "sn") (v "ov"))
    (.seq (.assign "ov" (v "sn")) (.cas "sn" r (v "ov") (.sub (v "ov") (.lit 1))))]

/-- `vnode_get(x)`: one more reference. -/
def vnodeGetS (x : String) : Stmt := .fetchAdd "_" (vcntOf (v x)) (.lit 1)
def vnodeGet (x : String) : Stmt := .call s!"vnode_get({x})" (vnodeGetS x)

/-- `vnode_put(x)`: one fewer; the put that takes the count from one
to zero calls the filesystem's release, with no lock held. -/
def vnodePutS (x : String) : Stmt := seqs [
  decr (vcntOf (v x)),
  .ite (.eq (v "ov") (.lit 1)) (.prim s!"vnode_release({x})") .skip]
def vnodePut (x : String) : Stmt := .call s!"vnode_put({x})" (vnodePutS x)

/-- `file_get(f)`: one more reference to an open file. -/
def fileGetS (f : String) : Stmt := .fetchAdd "_" (frefsOf (v f)) (.lit 1)
def fileGet (f : String) : Stmt := .call s!"file_get({f})" (fileGetS f)

/-- `file_put(f)`: one fewer; the last runs the file's release, takes
the file's vnode out of its word and puts it, and frees the file
(the allocator's free, an exchange: `kfree` takes the slab's lock). -/
def filePutS (f : String) : Stmt := .block (seqs [
  decr (frefsOf (v f)),
  .ite (.ne (v "ov") (.lit 1)) .ret .skip,
  .prim s!"file_release({f})",
  .xchg "x" (fvOf (v f)) NONE,
  .ite (.ne (v "x") NONE) (vnodePut "x") .skip,
  .call s!"file_free({f})" (.xchg "_" (fliveOf (v f)) (.lit 0))])
def filePut (f : String) : Stmt := .call s!"file_put({f})" (filePutS f)

/-- The trusted file allocator (vfs.c's `file_new`, and
`file_for_vnode` over it): a file not allocated, its count and vnode
word zero, made live with one reference; or none. -/
def allocF : Stmt := seqs [
  .choose "nf" (.lit (NF + 1)),
  .ite (.ne (v "nf") (.lit 0))
    (seqs [.cas "ok" (fliveOf (v "nf")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0))
             (.xchg "_" (frefsOf (v "nf")) (.lit 1))
             (.assign "nf" (.lit 0))])
    .skip]

/-- `file_open_vnode(v, flags, out)`: a new file over `v`, with a
reference to `v` of its own (the caller keeps its). The file's `open`
runs after the vnode word is set and may refuse, and then the file is
put: its teardown drops the reference. -/
def openS : Stmt := .block (seqs [
  .call "nf = file_for_vnode(v, flags, &r)" allocF,
  .ite (.eq (v "nf") NONE) .ret .skip,
  vnodeGet "v",
  .xchg "_" (fvOf (v "nf")) (v "v"),
  .call "r = file_ops_open(nf)" (.choose "r" (.lit 2)),
  .ite (.ne (v "r") (.lit 0)) (.seq (filePut "nf") .ret) .skip,
  .call "*out = nf" .skip])

/-- `x = file_vnode_get(f)`: the vnode of a file the caller holds,
with a reference for the caller; NULL for a file over none. -/
def fvGetS : Stmt := seqs [
  .load "x" (fvOf (v "f")),
  .ite (.ne (v "x") NONE) (vnodeGet "x") .skip]

/-- The trusted mount allocator (vfs.c's `mount_alloc`): a mount not
allocated, its two words zero, made live; or none. -/
def allocM : Stmt := seqs [
  .choose "nm" (.lit (NM + 1)),
  .ite (.ne (v "nm") (.lit 0))
    (seqs [.cas "ok" (mliveOf (v "nm")) (.lit 0) (.lit 1),
           .ite (.ne (v "ok") (.lit 0)) (.assign "nm" (.lit 0)) .skip])
    .skip]

/-- A filesystem's mount (vnode_prims.h's `mount_fs`, the fs_ops
contract): a root vnode it has made, with one reference, or a refusal
and no vnode. -/
def fsMount : Stmt := seqs [
  .choose "root" (.lit (NV + 1)),
  .ite (.ne (v "root") (.lit 0))
    (seqs [.cas "ok" (vcntOf (v "root")) (.lit 0) (.lit 1),
           .ite (.ne (v "ok") (.lit 0)) (.assign "root" (.lit 0)) .skip])
    .skip,
  .ite (.eq (v "root") (.lit 0)) (.assign "r" (.lit 1)) (.assign "r" (.lit 0))]

/-- `nm = mount_make(fs, source, source_len, at, err)`: a mount of
`fs` over `at` (NULL for the root mount), holding a reference to `at`
and the filesystem's reference to its root. Both words are stored
after the filesystem has answered; a refusal puts the reference to
`at` and frees the record. -/
def mountS : Stmt := .block (seqs [
  .call "nm = mount_alloc(fs, err)" allocM,
  .ite (.eq (v "nm") NONE) .ret .skip,
  .ite (.ne (v "at") NONE) (vnodeGet "at") .skip,
  .call "r = mount_fs(nm, source, source_len, &root)" fsMount,
  .call "*err = r" .skip,
  .ite (.ne (v "r") (.lit 0))
    (seqs [.ite (.ne (v "at") NONE) (vnodePut "at") .skip,
           .call "mount_free(nm)" (.xchg "_" (mliveOf (v "nm")) (.lit 0)),
           .assign "nm" NONE,
           .ret])
    .skip,
  .xchg "_" (mcovOf (v "nm")) (v "at"),
  .xchg "_" (mrootOf (v "nm")) (v "root")])

/-- `x = mount_root_get(m)`, `x = mount_covered_get(m)`: the vnode the
word names, with a reference for the caller, with no lock: the word
is written once. -/
def mrootGetS : Stmt := seqs [
  .load "x" (mrootOf (v "m")),
  .ite (.ne (v "x") NONE) (vnodeGet "x") .skip]
def mcovGetS : Stmt := seqs [
  .load "x" (mcovOf (v "m")),
  .ite (.ne (v "x") NONE) (vnodeGet "x") .skip]

/-- The errors the walk answers, as the C spells them; the model sees
a value that is not zero. -/
def ENOTDIR : Expr := .sym "ERR(ENOTDIR)" 1
def ENAMETOOLONG : Expr := .sym "ERR(ENAMETOOLONG)" 1

/-- vnode_ops.lookup, through vnode_prims.h's `vnode_lookup`: the
child with a reference the caller owns, or an error and no vnode. The
reference is the filesystem's to give: its get is of a vnode it knows
to be its own, whatever the count. -/
def fsLookup : Stmt := seqs [
  .choose "w" (.lit (NV + 1)),
  .ite (.ne (v "w") (.lit 0))
    (.seq (.fetchAdd "_" (vcntOf (v "w")) (.lit 1)) (.assign "r" (.lit 0)))
    (.assign "r" (.lit 1))]

/-- `r = vfs_step(dir, name, len, root, out)`: one component down from
`dir`, with mounts crossed: ".." at a mount's root goes up through
the vnode the mount covers, and a vnode a mount covers is replaced by
that mount's root. `dir`'s reference is consumed; the result carries
one. What a name is (`step_kind`), which mount a vnode is the root of
or is covered by (`mount_rooted_at`, `mount_covering`) are vfs.c's,
read from words that are written once. -/
def stepS : Stmt := .block (seqs [
  .call "sk = step_kind(dir, name, len, root)" (.choose "sk" (.lit 4)),
  .ite (.eq (v "sk") (.sym "STEP_NOTDIR" 0))
    (seqs [vnodePut "dir", .assign "r" ENOTDIR, .ret]) .skip,
  .ite (.eq (v "sk") (.sym "STEP_SELF" 1))
    (seqs [.call "*out = dir" (.assign "w" (v "dir")), .assign "r" (.lit 0), .ret]) .skip,
  .ite (.eq (v "sk") (.sym "STEP_UP" 2))
    (seqs [.call "m = mount_rooted_at(dir)" (.choose "m" (.lit (NM + 1))),
           .«while» (.ne (v "m") NONE) (seqs [
             .call "c = mount_covered_get(m)" (.seq mcovGetS (.assign "c" (v "x"))),
             .ite (.ne (v "c") NONE)
               (seqs [vnodePut "dir", .assign "dir" (v "c"),
                      .call "m = mount_rooted_at(dir)" (.choose "m" (.lit (NM + 1)))])
               (.assign "m" NONE)])])
    .skip,
  .call "r = vnode_lookup(dir, name, len, &w)" fsLookup,
  vnodePut "dir",
  .ite (.ne (v "r") (.lit 0)) .ret .skip,
  .call "m = mount_covering(w)" (.choose "m" (.lit (NM + 1))),
  .ite (.ne (v "m") NONE)
    (seqs [.call "c = mount_root_get(m)" (.seq mrootGetS (.assign "c" (v "x"))),
           .ite (.ne (v "c") NONE) (seqs [vnodePut "w", .assign "w" (v "c")]) .skip])
    .skip,
  .call "*out = w" .skip])

/-- `r = vfs_walk(start, root, path, want_last, out, name, namelen)`:
resolve `path` from `start`, whose reference is consumed, to a vnode
with one reference, or to an error with none; `root` is the caller's,
borrowed. The path's text is vfs.c's (`path_begin`, `path_component`,
`path_wants_dir`): the model sees what kind of component comes next. -/
def walkS : Stmt := .block (seqs [
  .assign "cur" (v "start"),
  .call "wk = path_begin(&ws, path)" (.choose "wk" (.lit 2)),
  .ite (.ne (v "wk") (.lit 0))
    (seqs [vnodePut "cur", vnodeGet "root", .assign "cur" (v "root")]) .skip,
  .«while» .tt (seqs [
    .call "wk = path_component(&ws, cur, want_last, name, namelen)" (.choose "wk" (.lit 5)),
    .ite (.eq (v "wk") (.sym "PATH_END" 0))
      (seqs [.call "*out = cur" (.assign "w" (v "cur")), .assign "r" (.lit 0), .ret]) .skip,
    .ite (.eq (v "wk") (.sym "PATH_TOOLONG" 1))
      (seqs [vnodePut "cur", .assign "r" ENAMETOOLONG, .ret]) .skip,
    .ite (.eq (v "wk") (.sym "PATH_NOTDIR" 2))
      (seqs [vnodePut "cur", .assign "r" ENOTDIR, .ret]) .skip,
    .call "r = vfs_step(cur, ws.comp, ws.len, root, &w)" (.seq (.assign "dir" (v "cur")) stepS),
    .ite (.ne (v "r") (.lit 0)) .ret .skip,
    .ite (.eq (v "wk") (.sym "PATH_LAST" 3))
      (seqs [.call "nd = path_wants_dir(&ws, w)" (.choose "nd" (.lit 2)),
             .ite (.ne (v "nd") (.lit 0))
               (seqs [vnodePut "w", .assign "r" ENOTDIR, .ret])
               (seqs [.call "*out = w" .skip, .ret])])
      .skip,
    .assign "cur" (v "w")])])

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

/-- The error with no group or no context, as the C spells it; the
model sees a value that is not zero. -/
def EPERM : Expr := .sym "ERR(EPERM)" 1

/-- A context's vnode with a reference for the caller, or none where
the caller has no context: fscontext.c's `fscontext_root`, by its
contract. The reference is the context's to give (files/
fscontext.lean: its get is under the context's lock, of the vnode its
word names), as a filesystem's lookup gives one: any vnode, its count
incremented. -/
def ctxGet0 (x : String) : Stmt := seqs [
  .choose x (.lit (NV + 1)),
  .ite (.ne (v x) (.lit 0)) (.fetchAdd "_" (vcntOf (v x)) (.lit 1)) .skip]

/-- The same of a context that is there: `fscontext_cwd`, never NULL
(files/fscontext.lean, `never_null`). -/
def ctxGet1 (x : String) : Stmt := seqs [
  .choose x (.lit NV), .assign x (.add (v x) (.lit 1)), .fetchAdd "_" (vcntOf (v x)) (.lit 1)]

/-- vfs.c's two lookups, by their references, to the root's put.
`pick` says which (`lk`): the test chooses, a caller's text knows.

`vfs_lookup(ls, path, out)` (`lk` 0, or a start in hand): the root
from the caller's context, with a reference, or no context and EPERM
with nothing taken; the walk's start, a reference of its own to the
start the caller holds (`ls`) or, with none, the context's working
directory; the walk, which consumes the start and borrows the root;
the root put.

`vfs_lookup_root(path, out)` (`lk` not 0 and no start): the root is
the root mount's (`vfs_root`, mount_root_get of it: a mount that is
not filled answers none and nothing is walked, where the C panics),
the walk's start a second reference to it; the walk; the root put. -/
def lkHead (pick : Stmt) : Stmt := seqs [
  .assign "ls" (v "hv"),
  pick,
  .ite (.or (.eq (v "lk") (.lit 0)) (.ne (v "ls") NONE))
    (seqs [.call "root = fscontext_root(pr->fs)" (ctxGet0 "root"),
           .ite (.ne (v "root") NONE)
             (.ite (.ne (v "ls") NONE)
               (.call "start = vnode_get(ls)" (.seq (.assign "start" (v "ls")) (vnodeGetS "start")))
               (.call "start = fscontext_cwd(pr->fs)" (ctxGet1 "start")))
             .skip])
    (seqs [.call "root = vfs_root()"
             (seqs [.choose "m" (.lit (NM + 1)), mrootGetS, .assign "root" (v "x")]),
           .ite (.ne (v "root") NONE)
             (.call "start = vnode_get(root)" (.seq (.assign "start" (v "root")) (vnodeGetS "start")))
             .skip]),
  .ite (.ne (v "root") NONE)
    (seqs [.call "r = vfs_walk(start, root, path, want_last, &w, name, namelen)" walkS,
           vnodePut "root"])
    (.assign "r" EPERM)]

/-- The hand's vnode put: `vnode_put` of what the caller holds. -/
def dropHand : Stmt := seqs [.assign "v" (v "hv"), .assign "hv" (.lit 0), vnodePutS "v"]

/-- What the caller of a lookup does with its start: the one it
handed in is put (files/resolve.lean's `vnode_put(start)`). -/
def lkDrop : Stmt := .ite (.ne (v "ls") NONE) (.call "vnode_put(start)" dropHand) .skip

/-- And with the result: into its hand, where the answer is zero. -/
def lkRes : Stmt := .ite (.eq (v "r") (.lit 0)) (.assign "hv" (v "w")) .skip

/-- The test's thirteenth operation: a lookup as vfs.c makes one,
from the hand's vnode or with an empty hand, the start put and the
result taken into the hand. -/
def lookupOp : Stmt := seqs [lkHead (.choose "lk" (.lit 2)), lkDrop, lkRes]

/-- The error of a path that does not fit, as the C spells it; the
model sees a value that is not zero. -/
def ERANGE : Expr := .sym "ERR(ERANGE)" 1

/-- vfs.c's `vfs_path_of(v, buf, n)`, by its references: the root from
the caller's context, with a reference, or no context and EPERM with
nothing taken; `cur`, a reference of its own to the vnode it is asked
about, which its caller holds; then, until `cur` is the root, a step
up: one more reference to `cur`, which `vfs_step` consumes, the
parent with a reference or an error; the parent put where `cur`'s
name is not found in it (`name_in`) or the path no longer fits
(`path_prepend`), else `cur` put and the parent stood on; after the
loop, by its test or by a `break` (a `ret` of the block here), `cur`
put and the root put. What the path's text is, is vfs.c's. -/
def pathOf : Stmt := seqs [
  .call "root = fscontext_root(pr->fs)" (ctxGet0 "root"),
  .ite (.ne (v "root") NONE)
    (seqs [
      .call "cur = vnode_get(v)" (.seq (.assign "cur" (v "v")) (vnodeGetS "cur")),
      .assign "r" (.lit 0),
      .block (.«while» (.ne (v "cur") (v "root")) (seqs [
        .call "dir = vnode_get(cur)" (.seq (.assign "dir" (v "cur")) (vnodeGetS "dir")),
        .call "r = vfs_step(dir, dotdot, 2, root, &w)" stepS,
        .ite (.ne (v "r") (.lit 0)) .ret .skip,
        .call "r = name_in(w, cur, &de)" (.choose "r" (.lit 2)),
        .ite (.ne (v "r") (.lit 0)) (seqs [vnodePut "w", .ret]) .skip,
        .call "nd = path_prepend(tmp, end, de.name, de.namelen)" (.choose "nd" (.lit 2)),
        .ite (.ne (v "nd") (.lit 0)) (seqs [vnodePut "w", .assign "r" ERANGE, .ret]) .skip,
        vnodePut "cur",
        .assign "cur" (v "w")])),
      vnodePut "cur",
      vnodePut "root"])
    (.assign "r" EPERM)]

/-- The test's operations (the header has them in words). -/
def ops : List Stmt := [
  -- 0: a filesystem makes a vnode, into the hand
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.choose "mv" (.lit NV),
           .assign "mv" (.add (v "mv") (.lit 1)),
           .cas "ok" (vcntOf (v "mv")) (.lit 0) (.lit 1),
           .ite (.eq (v "ok") (.lit 0)) (.assign "hv" (v "mv")) .skip])
    .skip,
  -- 1: another reference to the hand's vnode, kept elsewhere
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.assign "v" (v "hv"), vnodeGet "v", .fetchAdd "_" (extOf (v "v")) (.lit 1)])
    .skip,
  -- 2: a reference kept elsewhere, into the hand
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.choose "mv" (.lit NV),
           .assign "mv" (.add (v "mv") (.lit 1)),
           .load "e" (extOf (v "mv")),
           .ite (.ne (v "e") (.lit 0))
             (seqs [.cas "ok" (extOf (v "mv")) (v "e") (.sub (v "e") (.lit 1)),
                    .ite (.eq (v "ok") (v "e")) (.assign "hv" (v "mv")) .skip])
             .skip])
    .skip,
  -- 3: drop the hand
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.assign "v" (v "hv"), .assign "hv" (.lit 0), vnodePut "v"])
    .skip,
  -- 4: open the hand's vnode
  .ite (.and (.ne (v "hv") (.lit 0)) (.eq (v "hf") (.lit 0)))
    (seqs [.assign "v" (v "hv"),
           .call "r = file_open_vnode(v, flags, &nf)" openS,
           .ite (.and (.ne (v "nf") (.lit 0)) (.eq (v "r") (.lit 0))) (.assign "hf" (v "nf")) .skip])
    .skip,
  -- 5: a file over no vnode (a pipe's end)
  .ite (.eq (v "hf") (.lit 0))
    (seqs [.call "nf = file_new(ops, flags, priv)" allocF, .assign "hf" (v "nf")])
    .skip,
  -- 6: another reference to the hand's file, kept in a descriptor
  .ite (.ne (v "hf") (.lit 0))
    (seqs [.assign "f" (v "hf"), fileGet "f", .fetchAdd "_" (fextOf (v "f")) (.lit 1)])
    .skip,
  -- 7: a descriptor's reference, into the hand
  .ite (.eq (v "hf") (.lit 0))
    (seqs [.choose "mf" (.lit NF),
           .assign "mf" (.add (v "mf") (.lit 1)),
           .load "e" (fextOf (v "mf")),
           .ite (.ne (v "e") (.lit 0))
             (seqs [.cas "ok" (fextOf (v "mf")) (v "e") (.sub (v "e") (.lit 1)),
                    .ite (.eq (v "ok") (v "e")) (.assign "hf" (v "mf")) .skip])
             .skip])
    .skip,
  -- 8: put the hand's file
  .ite (.ne (v "hf") (.lit 0))
    (seqs [.assign "f" (v "hf"), .assign "hf" (.lit 0), filePut "f"])
    .skip,
  -- 9: the vnode of the hand's file, into the hand
  .ite (.and (.ne (v "hf") (.lit 0)) (.eq (v "hv") (.lit 0)))
    (seqs [.assign "f" (v "hf"), .call "x = file_vnode_get(f)" fvGetS, .assign "hv" (v "x")])
    .skip,
  -- 10: mount, over the hand's vnode or over nothing
  .seq (.assign "at" (v "hv")) (.call "nm = mount_make(fs, source, source_len, at, err)" mountS),
  -- 11: a mount's root, into the hand
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.choose "m" (.lit (NM + 1)), .call "x = mount_root_get(m)" mrootGetS, .assign "hv" (v "x")])
    .skip,
  -- 12: the vnode a mount covers, into the hand
  .ite (.eq (v "hv") (.lit 0))
    (seqs [.choose "m" (.lit (NM + 1)), .call "x = mount_covered_get(m)" mcovGetS, .assign "hv" (v "x")])
    .skip,
  -- 13: a lookup, as vfs_lookup or vfs_lookup_root
  lookupOp,
  -- 14: the path of the hand's vnode, as vfs_path_of does it
  .ite (.ne (v "hv") (.lit 0))
    (seqs [.assign "v" (v "hv"), .call "r = vfs_path_of(v, buf, n)" pathOf])
    .skip]

/-- What every CPU in the proof runs, forever. -/
def test : Stmt := .«while» .tt (seqs [.choose "op" (.lit 15), opChain 0 ops])

def prog : List Instr := compile test 0

variable {n : Nat}

set_option maxRecDepth 16000 in
/-- The program as a literal. -/
def progL : List Instr :=
    [
      .br .tt 598,   -- 0
      .choose "op" (.lit 15),   -- 1
      .br (.eq (.var "op") (.lit 0)) 12,   -- 2
      .br (.eq (.var "hv") (.lit 0)) 11,   -- 3
      .choose "mv" (.lit 3),   -- 4
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 5
      .cas "ok" (Ref.at "vcnt" (.var "mv")) (.lit 0) (.lit 1),   -- 6
      .br (.eq (.var "ok") (.lit 0)) 10,   -- 7
      .assign "hv" (.var "mv"),   -- 8
      .jmp 10,   -- 9
      .jmp 11,   -- 10
      .jmp 597,   -- 11
      .br (.eq (.var "op") (.lit 1)) 19,   -- 12
      .br (.ne (.var "hv") (.lit 0)) 18,   -- 13
      .assign "v" (.var "hv"),   -- 14
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 15
      .fetchAdd "_" (Ref.at "ext" (.var "v")) (.lit 1),   -- 16
      .jmp 18,   -- 17
      .jmp 597,   -- 18
      .br (.eq (.var "op") (.lit 2)) 32,   -- 19
      .br (.eq (.var "hv") (.lit 0)) 31,   -- 20
      .choose "mv" (.lit 3),   -- 21
      .assign "mv" (.add (.var "mv") (.lit 1)),   -- 22
      .load "e" (Ref.at "ext" (.var "mv")),   -- 23
      .br (.ne (.var "e") (.lit 0)) 30,   -- 24
      .cas "ok" (Ref.at "ext" (.var "mv")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 25
      .br (.eq (.var "ok") (.var "e")) 29,   -- 26
      .assign "hv" (.var "mv"),   -- 27
      .jmp 29,   -- 28
      .jmp 30,   -- 29
      .jmp 31,   -- 30
      .jmp 597,   -- 31
      .br (.eq (.var "op") (.lit 3)) 47,   -- 32
      .br (.ne (.var "hv") (.lit 0)) 46,   -- 33
      .assign "v" (.var "hv"),   -- 34
      .assign "hv" (.lit 0),   -- 35
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 36
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 37
      .br (.ne (.var "sn") (.var "ov")) 42,   -- 38
      .assign "ov" (.var "sn"),   -- 39
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 40
      .jmp 38,   -- 41
      .br (.eq (.var "ov") (.lit 1)) 45,   -- 42
      .prim "vnode_release(v)",   -- 43
      .jmp 45,   -- 44
      .jmp 46,   -- 45
      .jmp 597,   -- 46
      .br (.eq (.var "op") (.lit 4)) 95,   -- 47
      .br (.and (.ne (.var "hv") (.lit 0)) (.eq (.var "hf") (.lit 0))) 94,   -- 48
      .assign "v" (.var "hv"),   -- 49
      .choose "nf" (.lit 4),   -- 50
      .br (.ne (.var "nf") (.lit 0)) 58,   -- 51
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 52
      .br (.eq (.var "ok") (.lit 0)) 56,   -- 53
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 54
      .jmp 57,   -- 55
      .assign "nf" (.lit 0),   -- 56
      .jmp 58,   -- 57
      .br (.eq (.var "nf") (.sym "NULL" 0)) 61,   -- 58
      .jmp 90,   -- 59
      .jmp 61,   -- 60
      .fetchAdd "_" (Ref.at "vcnt" (.var "v")) (.lit 1),   -- 61
      .xchg "_" (Ref.at "fv" (.var "nf")) (.var "v"),   -- 62
      .choose "r" (.lit 2),   -- 63
      .br (.ne (.var "r") (.lit 0)) 90,   -- 64
      .load "ov" (Ref.at "frefs" (.var "nf")),   -- 65
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 66
      .br (.ne (.var "sn") (.var "ov")) 71,   -- 67
      .assign "ov" (.var "sn"),   -- 68
      .cas "sn" (Ref.at "frefs" (.var "nf")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 69
      .jmp 67,   -- 70
      .br (.ne (.var "ov") (.lit 1)) 74,   -- 71
      .jmp 88,   -- 72
      .jmp 74,   -- 73
      .prim "file_release(nf)",   -- 74
      .xchg "x" (Ref.at "fv" (.var "nf")) (.sym "NULL" 0),   -- 75
      .br (.ne (.var "x") (.sym "NULL" 0)) 87,   -- 76
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 77
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 78
      .br (.ne (.var "sn") (.var "ov")) 83,   -- 79
      .assign "ov" (.var "sn"),   -- 80
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 81
      .jmp 79,   -- 82
      .br (.eq (.var "ov") (.lit 1)) 86,   -- 83
      .prim "vnode_release(x)",   -- 84
      .jmp 86,   -- 85
      .jmp 87,   -- 86
      .xchg "_" (Ref.at "flive" (.var "nf")) (.lit 0),   -- 87
      .jmp 90,   -- 88
      .jmp 90,   -- 89
      .br (.and (.ne (.var "nf") (.lit 0)) (.eq (.var "r") (.lit 0))) 93,   -- 90
      .assign "hf" (.var "nf"),   -- 91
      .jmp 93,   -- 92
      .jmp 94,   -- 93
      .jmp 597,   -- 94
      .br (.eq (.var "op") (.lit 5)) 108,   -- 95
      .br (.eq (.var "hf") (.lit 0)) 107,   -- 96
      .choose "nf" (.lit 4),   -- 97
      .br (.ne (.var "nf") (.lit 0)) 105,   -- 98
      .cas "ok" (Ref.at "flive" (.var "nf")) (.lit 0) (.lit 1),   -- 99
      .br (.eq (.var "ok") (.lit 0)) 103,   -- 100
      .xchg "_" (Ref.at "frefs" (.var "nf")) (.lit 1),   -- 101
      .jmp 104,   -- 102
      .assign "nf" (.lit 0),   -- 103
      .jmp 105,   -- 104
      .assign "hf" (.var "nf"),   -- 105
      .jmp 107,   -- 106
      .jmp 597,   -- 107
      .br (.eq (.var "op") (.lit 6)) 115,   -- 108
      .br (.ne (.var "hf") (.lit 0)) 114,   -- 109
      .assign "f" (.var "hf"),   -- 110
      .fetchAdd "_" (Ref.at "frefs" (.var "f")) (.lit 1),   -- 111
      .fetchAdd "_" (Ref.at "fext" (.var "f")) (.lit 1),   -- 112
      .jmp 114,   -- 113
      .jmp 597,   -- 114
      .br (.eq (.var "op") (.lit 7)) 128,   -- 115
      .br (.eq (.var "hf") (.lit 0)) 127,   -- 116
      .choose "mf" (.lit 3),   -- 117
      .assign "mf" (.add (.var "mf") (.lit 1)),   -- 118
      .load "e" (Ref.at "fext" (.var "mf")),   -- 119
      .br (.ne (.var "e") (.lit 0)) 126,   -- 120
      .cas "ok" (Ref.at "fext" (.var "mf")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 121
      .br (.eq (.var "ok") (.var "e")) 125,   -- 122
      .assign "hf" (.var "mf"),   -- 123
      .jmp 125,   -- 124
      .jmp 126,   -- 125
      .jmp 127,   -- 126
      .jmp 597,   -- 127
      .br (.eq (.var "op") (.lit 8)) 157,   -- 128
      .br (.ne (.var "hf") (.lit 0)) 156,   -- 129
      .assign "f" (.var "hf"),   -- 130
      .assign "hf" (.lit 0),   -- 131
      .load "ov" (Ref.at "frefs" (.var "f")),   -- 132
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 133
      .br (.ne (.var "sn") (.var "ov")) 138,   -- 134
      .assign "ov" (.var "sn"),   -- 135
      .cas "sn" (Ref.at "frefs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 136
      .jmp 134,   -- 137
      .br (.ne (.var "ov") (.lit 1)) 141,   -- 138
      .jmp 155,   -- 139
      .jmp 141,   -- 140
      .prim "file_release(f)",   -- 141
      .xchg "x" (Ref.at "fv" (.var "f")) (.sym "NULL" 0),   -- 142
      .br (.ne (.var "x") (.sym "NULL" 0)) 154,   -- 143
      .load "ov" (Ref.at "vcnt" (.var "x")),   -- 144
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 145
      .br (.ne (.var "sn") (.var "ov")) 150,   -- 146
      .assign "ov" (.var "sn"),   -- 147
      .cas "sn" (Ref.at "vcnt" (.var "x")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 148
      .jmp 146,   -- 149
      .br (.eq (.var "ov") (.lit 1)) 153,   -- 150
      .prim "vnode_release(x)",   -- 151
      .jmp 153,   -- 152
      .jmp 154,   -- 153
      .xchg "_" (Ref.at "flive" (.var "f")) (.lit 0),   -- 154
      .jmp 156,   -- 155
      .jmp 597,   -- 156
      .br (.eq (.var "op") (.lit 9)) 167,   -- 157
      .br (.and (.ne (.var "hf") (.lit 0)) (.eq (.var "hv") (.lit 0))) 166,   -- 158
      .assign "f" (.var "hf"),   -- 159
      .load "x" (Ref.at "fv" (.var "f")),   -- 160
      .br (.ne (.var "x") (.sym "NULL" 0)) 164,   -- 161
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 162
      .jmp 164,   -- 163
      .assign "hv" (.var "x"),   -- 164
      .jmp 166,   -- 165
      .jmp 597,   -- 166
      .br (.eq (.var "op") (.lit 10)) 212,   -- 167
      .assign "at" (.var "hv"),   -- 168
      .choose "nm" (.lit 3),   -- 169
      .br (.ne (.var "nm") (.lit 0)) 176,   -- 170
      .cas "ok" (Ref.at "mlive" (.var "nm")) (.lit 0) (.lit 1),   -- 171
      .br (.ne (.var "ok") (.lit 0)) 175,   -- 172
      .assign "nm" (.lit 0),   -- 173
      .jmp 175,   -- 174
      .jmp 176,   -- 175
      .br (.eq (.var "nm") (.sym "NULL" 0)) 179,   -- 176
      .jmp 211,   -- 177
      .jmp 179,   -- 178
      .br (.ne (.var "at") (.sym "NULL" 0)) 182,   -- 179
      .fetchAdd "_" (Ref.at "vcnt" (.var "at")) (.lit 1),   -- 180
      .jmp 182,   -- 181
      .choose "root" (.lit 4),   -- 182
      .br (.ne (.var "root") (.lit 0)) 189,   -- 183
      .cas "ok" (Ref.at "vcnt" (.var "root")) (.lit 0) (.lit 1),   -- 184
      .br (.ne (.var "ok") (.lit 0)) 188,   -- 185
      .assign "root" (.lit 0),   -- 186
      .jmp 188,   -- 187
      .jmp 189,   -- 188
      .br (.eq (.var "root") (.lit 0)) 192,   -- 189
      .assign "r" (.lit 1),   -- 190
      .jmp 193,   -- 191
      .assign "r" (.lit 0),   -- 192
      .br (.ne (.var "r") (.lit 0)) 209,   -- 193
      .br (.ne (.var "at") (.sym "NULL" 0)) 205,   -- 194
      .load "ov" (Ref.at "vcnt" (.var "at")),   -- 195
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 196
      .br (.ne (.var "sn") (.var "ov")) 201,   -- 197
      .assign "ov" (.var "sn"),   -- 198
      .cas "sn" (Ref.at "vcnt" (.var "at")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 199
      .jmp 197,   -- 200
      .br (.eq (.var "ov") (.lit 1)) 204,   -- 201
      .prim "vnode_release(at)",   -- 202
      .jmp 204,   -- 203
      .jmp 205,   -- 204
      .xchg "_" (Ref.at "mlive" (.var "nm")) (.lit 0),   -- 205
      .assign "nm" (.sym "NULL" 0),   -- 206
      .jmp 211,   -- 207
      .jmp 209,   -- 208
      .xchg "_" (Ref.at "mcov" (.var "nm")) (.var "at"),   -- 209
      .xchg "_" (Ref.at "mroot" (.var "nm")) (.var "root"),   -- 210
      .jmp 597,   -- 211
      .br (.eq (.var "op") (.lit 11)) 222,   -- 212
      .br (.eq (.var "hv") (.lit 0)) 221,   -- 213
      .choose "m" (.lit 3),   -- 214
      .load "x" (Ref.at "mroot" (.var "m")),   -- 215
      .br (.ne (.var "x") (.sym "NULL" 0)) 219,   -- 216
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 217
      .jmp 219,   -- 218
      .assign "hv" (.var "x"),   -- 219
      .jmp 221,   -- 220
      .jmp 597,   -- 221
      .br (.eq (.var "op") (.lit 12)) 232,   -- 222
      .br (.eq (.var "hv") (.lit 0)) 231,   -- 223
      .choose "m" (.lit 3),   -- 224
      .load "x" (Ref.at "mcov" (.var "m")),   -- 225
      .br (.ne (.var "x") (.sym "NULL" 0)) 229,   -- 226
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 227
      .jmp 229,   -- 228
      .assign "hv" (.var "x"),   -- 229
      .jmp 231,   -- 230
      .jmp 597,   -- 231
      .br (.eq (.var "op") (.lit 13)) 441,   -- 232
      .assign "ls" (.var "hv"),   -- 233
      .choose "lk" (.lit 2),   -- 234
      .br (.or (.eq (.var "lk") (.lit 0)) (.ne (.var "ls") (.sym "NULL" 0))) 250,   -- 235
      .choose "root" (.lit 4),   -- 236
      .br (.ne (.var "root") (.lit 0)) 240,   -- 237
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 238
      .jmp 240,   -- 239
      .br (.ne (.var "root") (.sym "NULL" 0)) 249,   -- 240
      .br (.ne (.var "ls") (.sym "NULL" 0)) 245,   -- 241
      .assign "start" (.var "ls"),   -- 242
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 243
      .jmp 248,   -- 244
      .choose "start" (.lit 3),   -- 245
      .assign "start" (.add (.var "start") (.lit 1)),   -- 246
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 247
      .jmp 249,   -- 248
      .jmp 260,   -- 249
      .choose "m" (.lit 3),   -- 250
      .load "x" (Ref.at "mroot" (.var "m")),   -- 251
      .br (.ne (.var "x") (.sym "NULL" 0)) 255,   -- 252
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 253
      .jmp 255,   -- 254
      .assign "root" (.var "x"),   -- 255
      .br (.ne (.var "root") (.sym "NULL" 0)) 260,   -- 256
      .assign "start" (.var "root"),   -- 257
      .fetchAdd "_" (Ref.at "vcnt" (.var "start")) (.lit 1),   -- 258
      .jmp 260,   -- 259
      .br (.ne (.var "root") (.sym "NULL" 0)) 423,   -- 260
      .assign "cur" (.var "start"),   -- 261
      .choose "wk" (.lit 2),   -- 262
      .br (.ne (.var "wk") (.lit 0)) 276,   -- 263
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 264
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 265
      .br (.ne (.var "sn") (.var "ov")) 270,   -- 266
      .assign "ov" (.var "sn"),   -- 267
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 268
      .jmp 266,   -- 269
      .br (.eq (.var "ov") (.lit 1)) 273,   -- 270
      .prim "vnode_release(cur)",   -- 271
      .jmp 273,   -- 272
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 273
      .assign "cur" (.var "root"),   -- 274
      .jmp 276,   -- 275
      .br .tt 413,   -- 276
      .choose "wk" (.lit 5),   -- 277
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 283,   -- 278
      .assign "w" (.var "cur"),   -- 279
      .assign "r" (.lit 0),   -- 280
      .jmp 413,   -- 281
      .jmp 283,   -- 282
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 296,   -- 283
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 284
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 285
      .br (.ne (.var "sn") (.var "ov")) 290,   -- 286
      .assign "ov" (.var "sn"),   -- 287
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 288
      .jmp 286,   -- 289
      .br (.eq (.var "ov") (.lit 1)) 293,   -- 290
      .prim "vnode_release(cur)",   -- 291
      .jmp 293,   -- 292
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 1),   -- 293
      .jmp 413,   -- 294
      .jmp 296,   -- 295
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 309,   -- 296
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 297
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 298
      .br (.ne (.var "sn") (.var "ov")) 303,   -- 299
      .assign "ov" (.var "sn"),   -- 300
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 301
      .jmp 299,   -- 302
      .br (.eq (.var "ov") (.lit 1)) 306,   -- 303
      .prim "vnode_release(cur)",   -- 304
      .jmp 306,   -- 305
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 306
      .jmp 413,   -- 307
      .jmp 309,   -- 308
      .assign "dir" (.var "cur"),   -- 309
      .choose "sk" (.lit 4),   -- 310
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 324,   -- 311
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 312
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 313
      .br (.ne (.var "sn") (.var "ov")) 318,   -- 314
      .assign "ov" (.var "sn"),   -- 315
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 316
      .jmp 314,   -- 317
      .br (.eq (.var "ov") (.lit 1)) 321,   -- 318
      .prim "vnode_release(dir)",   -- 319
      .jmp 321,   -- 320
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 321
      .jmp 391,   -- 322
      .jmp 324,   -- 323
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 329,   -- 324
      .assign "w" (.var "dir"),   -- 325
      .assign "r" (.lit 0),   -- 326
      .jmp 391,   -- 327
      .jmp 329,   -- 328
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 353,   -- 329
      .choose "m" (.lit 3),   -- 330
      .br (.ne (.var "m") (.sym "NULL" 0)) 352,   -- 331
      .load "x" (Ref.at "mcov" (.var "m")),   -- 332
      .br (.ne (.var "x") (.sym "NULL" 0)) 336,   -- 333
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 334
      .jmp 336,   -- 335
      .assign "c" (.var "x"),   -- 336
      .br (.ne (.var "c") (.sym "NULL" 0)) 350,   -- 337
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 338
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 339
      .br (.ne (.var "sn") (.var "ov")) 344,   -- 340
      .assign "ov" (.var "sn"),   -- 341
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 342
      .jmp 340,   -- 343
      .br (.eq (.var "ov") (.lit 1)) 347,   -- 344
      .prim "vnode_release(dir)",   -- 345
      .jmp 347,   -- 346
      .assign "dir" (.var "c"),   -- 347
      .choose "m" (.lit 3),   -- 348
      .jmp 351,   -- 349
      .assign "m" (.sym "NULL" 0),   -- 350
      .jmp 331,   -- 351
      .jmp 353,   -- 352
      .choose "w" (.lit 4),   -- 353
      .br (.ne (.var "w") (.lit 0)) 358,   -- 354
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 355
      .assign "r" (.lit 0),   -- 356
      .jmp 359,   -- 357
      .assign "r" (.lit 1),   -- 358
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 359
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 360
      .br (.ne (.var "sn") (.var "ov")) 365,   -- 361
      .assign "ov" (.var "sn"),   -- 362
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 363
      .jmp 361,   -- 364
      .br (.eq (.var "ov") (.lit 1)) 368,   -- 365
      .prim "vnode_release(dir)",   -- 366
      .jmp 368,   -- 367
      .br (.ne (.var "r") (.lit 0)) 371,   -- 368
      .jmp 391,   -- 369
      .jmp 371,   -- 370
      .choose "m" (.lit 3),   -- 371
      .br (.ne (.var "m") (.sym "NULL" 0)) 391,   -- 372
      .load "x" (Ref.at "mroot" (.var "m")),   -- 373
      .br (.ne (.var "x") (.sym "NULL" 0)) 377,   -- 374
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 375
      .jmp 377,   -- 376
      .assign "c" (.var "x"),   -- 377
      .br (.ne (.var "c") (.sym "NULL" 0)) 390,   -- 378
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 379
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 380
      .br (.ne (.var "sn") (.var "ov")) 385,   -- 381
      .assign "ov" (.var "sn"),   -- 382
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 383
      .jmp 381,   -- 384
      .br (.eq (.var "ov") (.lit 1)) 388,   -- 385
      .prim "vnode_release(w)",   -- 386
      .jmp 388,   -- 387
      .assign "w" (.var "c"),   -- 388
      .jmp 390,   -- 389
      .jmp 391,   -- 390
      .br (.ne (.var "r") (.lit 0)) 394,   -- 391
      .jmp 413,   -- 392
      .jmp 394,   -- 393
      .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 411,   -- 394
      .choose "nd" (.lit 2),   -- 395
      .br (.ne (.var "nd") (.lit 0)) 409,   -- 396
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 397
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 398
      .br (.ne (.var "sn") (.var "ov")) 403,   -- 399
      .assign "ov" (.var "sn"),   -- 400
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 401
      .jmp 399,   -- 402
      .br (.eq (.var "ov") (.lit 1)) 406,   -- 403
      .prim "vnode_release(w)",   -- 404
      .jmp 406,   -- 405
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 406
      .jmp 413,   -- 407
      .jmp 410,   -- 408
      .jmp 413,   -- 409
      .jmp 411,   -- 410
      .assign "cur" (.var "w"),   -- 411
      .jmp 276,   -- 412
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 413
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 414
      .br (.ne (.var "sn") (.var "ov")) 419,   -- 415
      .assign "ov" (.var "sn"),   -- 416
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 417
      .jmp 415,   -- 418
      .br (.eq (.var "ov") (.lit 1)) 422,   -- 419
      .prim "vnode_release(root)",   -- 420
      .jmp 422,   -- 421
      .jmp 424,   -- 422
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 423
      .br (.ne (.var "ls") (.sym "NULL" 0)) 437,   -- 424
      .assign "v" (.var "hv"),   -- 425
      .assign "hv" (.lit 0),   -- 426
      .load "ov" (Ref.at "vcnt" (.var "v")),   -- 427
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 428
      .br (.ne (.var "sn") (.var "ov")) 433,   -- 429
      .assign "ov" (.var "sn"),   -- 430
      .cas "sn" (Ref.at "vcnt" (.var "v")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 431
      .jmp 429,   -- 432
      .br (.eq (.var "ov") (.lit 1)) 436,   -- 433
      .prim "vnode_release(v)",   -- 434
      .jmp 436,   -- 435
      .jmp 437,   -- 436
      .br (.eq (.var "r") (.lit 0)) 440,   -- 437
      .assign "hv" (.var "w"),   -- 438
      .jmp 440,   -- 439
      .jmp 597,   -- 440
      .br (.ne (.var "hv") (.lit 0)) 597,   -- 441
      .assign "v" (.var "hv"),   -- 442
      .choose "root" (.lit 4),   -- 443
      .br (.ne (.var "root") (.lit 0)) 447,   -- 444
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 445
      .jmp 447,   -- 446
      .br (.ne (.var "root") (.sym "NULL" 0)) 595,   -- 447
      .assign "cur" (.var "v"),   -- 448
      .fetchAdd "_" (Ref.at "vcnt" (.var "cur")) (.lit 1),   -- 449
      .assign "r" (.lit 0),   -- 450
      .br (.ne (.var "cur") (.var "root")) 576,   -- 451
      .assign "dir" (.var "cur"),   -- 452
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 453
      .choose "sk" (.lit 4),   -- 454
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 468,   -- 455
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 456
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 457
      .br (.ne (.var "sn") (.var "ov")) 462,   -- 458
      .assign "ov" (.var "sn"),   -- 459
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 460
      .jmp 458,   -- 461
      .br (.eq (.var "ov") (.lit 1)) 465,   -- 462
      .prim "vnode_release(dir)",   -- 463
      .jmp 465,   -- 464
      .assign "r" (.sym "ERR(ENOTDIR)" 1),   -- 465
      .jmp 535,   -- 466
      .jmp 468,   -- 467
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 473,   -- 468
      .assign "w" (.var "dir"),   -- 469
      .assign "r" (.lit 0),   -- 470
      .jmp 535,   -- 471
      .jmp 473,   -- 472
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 497,   -- 473
      .choose "m" (.lit 3),   -- 474
      .br (.ne (.var "m") (.sym "NULL" 0)) 496,   -- 475
      .load "x" (Ref.at "mcov" (.var "m")),   -- 476
      .br (.ne (.var "x") (.sym "NULL" 0)) 480,   -- 477
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 478
      .jmp 480,   -- 479
      .assign "c" (.var "x"),   -- 480
      .br (.ne (.var "c") (.sym "NULL" 0)) 494,   -- 481
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 482
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 483
      .br (.ne (.var "sn") (.var "ov")) 488,   -- 484
      .assign "ov" (.var "sn"),   -- 485
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 486
      .jmp 484,   -- 487
      .br (.eq (.var "ov") (.lit 1)) 491,   -- 488
      .prim "vnode_release(dir)",   -- 489
      .jmp 491,   -- 490
      .assign "dir" (.var "c"),   -- 491
      .choose "m" (.lit 3),   -- 492
      .jmp 495,   -- 493
      .assign "m" (.sym "NULL" 0),   -- 494
      .jmp 475,   -- 495
      .jmp 497,   -- 496
      .choose "w" (.lit 4),   -- 497
      .br (.ne (.var "w") (.lit 0)) 502,   -- 498
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 499
      .assign "r" (.lit 0),   -- 500
      .jmp 503,   -- 501
      .assign "r" (.lit 1),   -- 502
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 503
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 504
      .br (.ne (.var "sn") (.var "ov")) 509,   -- 505
      .assign "ov" (.var "sn"),   -- 506
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 507
      .jmp 505,   -- 508
      .br (.eq (.var "ov") (.lit 1)) 512,   -- 509
      .prim "vnode_release(dir)",   -- 510
      .jmp 512,   -- 511
      .br (.ne (.var "r") (.lit 0)) 515,   -- 512
      .jmp 535,   -- 513
      .jmp 515,   -- 514
      .choose "m" (.lit 3),   -- 515
      .br (.ne (.var "m") (.sym "NULL" 0)) 535,   -- 516
      .load "x" (Ref.at "mroot" (.var "m")),   -- 517
      .br (.ne (.var "x") (.sym "NULL" 0)) 521,   -- 518
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 519
      .jmp 521,   -- 520
      .assign "c" (.var "x"),   -- 521
      .br (.ne (.var "c") (.sym "NULL" 0)) 534,   -- 522
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 523
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 524
      .br (.ne (.var "sn") (.var "ov")) 529,   -- 525
      .assign "ov" (.var "sn"),   -- 526
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 527
      .jmp 525,   -- 528
      .br (.eq (.var "ov") (.lit 1)) 532,   -- 529
      .prim "vnode_release(w)",   -- 530
      .jmp 532,   -- 531
      .assign "w" (.var "c"),   -- 532
      .jmp 534,   -- 533
      .jmp 535,   -- 534
      .br (.ne (.var "r") (.lit 0)) 538,   -- 535
      .jmp 576,   -- 536
      .jmp 538,   -- 537
      .choose "r" (.lit 2),   -- 538
      .br (.ne (.var "r") (.lit 0)) 551,   -- 539
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 540
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 541
      .br (.ne (.var "sn") (.var "ov")) 546,   -- 542
      .assign "ov" (.var "sn"),   -- 543
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 544
      .jmp 542,   -- 545
      .br (.eq (.var "ov") (.lit 1)) 549,   -- 546
      .prim "vnode_release(w)",   -- 547
      .jmp 549,   -- 548
      .jmp 576,   -- 549
      .jmp 551,   -- 550
      .choose "nd" (.lit 2),   -- 551
      .br (.ne (.var "nd") (.lit 0)) 565,   -- 552
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 553
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 554
      .br (.ne (.var "sn") (.var "ov")) 559,   -- 555
      .assign "ov" (.var "sn"),   -- 556
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 557
      .jmp 555,   -- 558
      .br (.eq (.var "ov") (.lit 1)) 562,   -- 559
      .prim "vnode_release(w)",   -- 560
      .jmp 562,   -- 561
      .assign "r" (.sym "ERR(ERANGE)" 1),   -- 562
      .jmp 576,   -- 563
      .jmp 565,   -- 564
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 565
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 566
      .br (.ne (.var "sn") (.var "ov")) 571,   -- 567
      .assign "ov" (.var "sn"),   -- 568
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 569
      .jmp 567,   -- 570
      .br (.eq (.var "ov") (.lit 1)) 574,   -- 571
      .prim "vnode_release(cur)",   -- 572
      .jmp 574,   -- 573
      .assign "cur" (.var "w"),   -- 574
      .jmp 451,   -- 575
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 576
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 577
      .br (.ne (.var "sn") (.var "ov")) 582,   -- 578
      .assign "ov" (.var "sn"),   -- 579
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 580
      .jmp 578,   -- 581
      .br (.eq (.var "ov") (.lit 1)) 585,   -- 582
      .prim "vnode_release(cur)",   -- 583
      .jmp 585,   -- 584
      .load "ov" (Ref.at "vcnt" (.var "root")),   -- 585
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 586
      .br (.ne (.var "sn") (.var "ov")) 591,   -- 587
      .assign "ov" (.var "sn"),   -- 588
      .cas "sn" (Ref.at "vcnt" (.var "root")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 589
      .jmp 587,   -- 590
      .br (.eq (.var "ov") (.lit 1)) 594,   -- 591
      .prim "vnode_release(root)",   -- 592
      .jmp 594,   -- 593
      .jmp 596,   -- 594
      .assign "r" (.sym "ERR(EPERM)" 1),   -- 595
      .jmp 597,   -- 596
      .jmp 0   -- 597
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by
  decide

/-! ## Roles by pc -/

/-- The allocator has claimed the file `nf`, its count not yet set. -/
def allocWin (c : Cpu) : Prop := ((c.pc = 53 ∨ c.pc = 100) ∧ c.l "ok" = 0) ∨ c.pc = 54 ∨ c.pc = 101
/-- The new file `nf` is its opener's alone, its vnode word not yet
set. -/
def fillLive (c : Cpu) : Prop := (c.pc = 55 ∨ c.pc = 57 ∨ c.pc = 58 ∨ c.pc = 61 ∨ c.pc = 62) ∧ c.l "nf" ≠ 0
/-- The last reference to a file is gone and this CPU is closing it:
from the exchange that took the count to zero to the free. In the
open that its device refused the file is `nf`; in file_put it is `f`. -/
def tearA (c : Cpu) : Prop :=
  ((c.pc = 67 ∨ c.pc = 70) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 71 ∧ c.l "ov" = 1) ∨
  (74 ≤ c.pc ∧ c.pc ≤ 87)
def tearB (c : Cpu) : Prop :=
  ((c.pc = 134 ∨ c.pc = 137) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 138 ∧ c.l "ov" = 1) ∨
  (141 ≤ c.pc ∧ c.pc ≤ 154)

/-- The files whose words this CPU may write, or whose words its
clauses read: the one it is allocating, filling or closing. At most
one CPU has a stake in a file (`Inv.fexcl`), and no other CPU holds a
reference to it (`Inv.stake_alone`). -/
def fstake (c : Cpu) (t : Nat) : Prop :=
  (allocWin c ∧ c.l "nf" = t) ∨ (fillLive c ∧ c.l "nf" = t) ∨ (tearA c ∧ c.l "nf" = t) ∨
  (tearB c ∧ c.l "f" = t)

/-- The mount `nm` is this CPU's to fill: from the allocator's claim
to the store of its root, or to its free when the filesystem refuses. -/
def mfill (c : Cpu) : Prop :=
  (c.pc = 172 ∧ c.l "ok" = 0) ∨
  ((c.pc = 175 ∨ c.pc = 176 ∨ (179 ≤ c.pc ∧ c.pc ≤ 205) ∨ c.pc = 209 ∨ c.pc = 210) ∧ c.l "nm" ≠ 0)

/-- A CPU that has read a mount's root word, or its covered word, and
not yet taken its reference: mount_root_get's and mount_covered_get's
load and test, in the test's own calls and in the walk's. -/
def rdRoot (c : Cpu) : Prop := c.pc = 216 ∨ c.pc = 217 ∨ c.pc = 252 ∨ c.pc = 253 ∨ c.pc = 374 ∨ c.pc = 375 ∨ c.pc = 518 ∨ c.pc = 519
def rdCov (c : Cpu) : Prop := c.pc = 226 ∨ c.pc = 227 ∨ c.pc = 333 ∨ c.pc = 334 ∨ c.pc = 477 ∨ c.pc = 478

/-- A put at the compare-and-swap loop at `b` still holds its
reference: until the exchange succeeds. -/
def putHeld (c : Cpu) (b : Nat) : Prop :=
  c.pc = b ∨ c.pc = b + 1 ∨ c.pc = b + 3 ∨ c.pc = b + 4 ∨
  ((c.pc = b + 2 ∨ c.pc = b + 5) ∧ c.l "sn" ≠ c.l "ov")

instance (c : Cpu) (b : Nat) : Decidable (putHeld c b) := by unfold putHeld; infer_instance

/-! ## What a CPU holds

The vnode references a CPU holds, as the list of what it names: the
one in its hand, a vnode made, one taken to keep elsewhere and not yet
counted there, one taken back, one being put, one taken for a file's
word or a mount's and not yet stored, one a file's word no longer
names and not yet put, one read from a file or a mount. A value 0
names nothing and counts toward no vnode. -/

/-- What a lookup holds beside the walk: the root it took, from the
get to its put, across the walk, which borrows it; the reference the
walk is to start with, from its get to the walk's first instruction;
the root mount's root, read and not yet named `root`. -/
def heldL (c : Cpu) : List Nat :=
  (if (239 ≤ c.pc ∧ c.pc ≤ 249) ∨ (256 ≤ c.pc ∧ c.pc ≤ 412) ∨ putHeld c 413 then [c.l "root"] else []) ++
  (if c.pc = 244 ∨ c.pc = 248 ∨ c.pc = 259 ∨ c.pc = 261 ∨ ((c.pc = 249 ∨ c.pc = 260) ∧ c.l "root" ≠ 0) then [c.l "start"] else []) ++
  (if c.pc = 254 ∨ c.pc = 255 then [c.l "x"] else [])

/-- What the walk holds: the reference it took to the root for an
absolute path, the vnode it stands on (`cur`, and `dir` inside a
step). -/
def heldW1 (c : Cpu) : List Nat :=
  (if c.pc = 274 then [c.l "root"] else []) ++
  (if c.pc = 262 ∨ c.pc = 263 ∨ putHeld c 264 ∨ (275 ≤ c.pc ∧ c.pc ≤ 279) ∨ c.pc = 283 ∨ putHeld c 284 ∨ c.pc = 296 ∨ putHeld c 297 ∨ c.pc = 309 ∨ c.pc = 412 then [c.l "cur"] else []) ++
  (if c.pc = 310 ∨ c.pc = 311 ∨ putHeld c 312 ∨ c.pc = 324 ∨ c.pc = 325 ∨ (329 ≤ c.pc ∧ c.pc ≤ 337) ∨ putHeld c 338 ∨ (348 ≤ c.pc ∧ c.pc ≤ 358) ∨ putHeld c 359 then [c.l "dir"] else [])

/-- What vfs_path_of holds: the root it took from the context, to its
put; the vnode it stands on (`cur`: first a reference of its own to
the one it was asked about, then each parent), to its put in the loop
or after it; and the step up: the directory's reference handed to
vfs_step and what that step holds (its copy's pcs, as `heldW1` and
`heldW2` have the walk's), then the parent it answered, to its put
where its name is not found or does not fit, or to where it becomes
`cur`. -/
def heldP (c : Cpu) : List Nat :=
  (if (446 ≤ c.pc ∧ c.pc ≤ 584) ∨ putHeld c 585 then [c.l "root"] else []) ++
  (if (450 ≤ c.pc ∧ c.pc ≤ 564) ∨ putHeld c 565 ∨ c.pc = 575 ∨ putHeld c 576 then [c.l "cur"] else []) ++
  (if c.pc = 454 ∨ c.pc = 455 ∨ putHeld c 456 ∨ c.pc = 468 ∨ c.pc = 469 ∨ (473 ≤ c.pc ∧ c.pc ≤ 481) ∨ putHeld c 482 ∨ (492 ≤ c.pc ∧ c.pc ≤ 502) ∨ putHeld c 503 then [c.l "dir"] else []) ++
  (if c.pc = 479 ∨ c.pc = 480 ∨ c.pc = 520 ∨ c.pc = 521 then [c.l "x"] else []) ++
  (if (481 ≤ c.pc ∧ c.pc ≤ 491) ∨ (522 ≤ c.pc ∧ c.pc ≤ 532) then [c.l "c"] else []) ++
  (if c.pc = 470 ∨ c.pc = 471 ∨ (500 ≤ c.pc ∧ c.pc ≤ 512) ∨ (515 ≤ c.pc ∧ c.pc ≤ 522) ∨ putHeld c 523 ∨ c.pc = 533 ∨ c.pc = 534 ∨ (c.pc = 535 ∧ c.l "r" = 0) then [c.l "w"] else []) ++
  (if c.pc = 538 ∨ c.pc = 539 ∨ putHeld c 540 ∨ c.pc = 551 ∨ c.pc = 552 ∨ putHeld c 553 ∨ (565 ≤ c.pc ∧ c.pc ≤ 574) then [c.l "w"] else [])

/-- And: a vnode read from a mount's word, the vnode a step has found
(`w`, the walk's result where its answer is zero, to the lookup's
end, where it goes into the hand), the lookup's start being put. -/
def heldW2 (c : Cpu) : List Nat :=
  (if c.pc = 335 ∨ c.pc = 336 ∨ c.pc = 376 ∨ c.pc = 377 then [c.l "x"] else []) ++
  (if (337 ≤ c.pc ∧ c.pc ≤ 347) ∨ (378 ≤ c.pc ∧ c.pc ≤ 388) then [c.l "c"] else []) ++
  (if c.pc = 280 ∨ c.pc = 281 ∨ c.pc = 326 ∨ c.pc = 327 ∨ (356 ≤ c.pc ∧ c.pc ≤ 368) ∨ (371 ≤ c.pc ∧ c.pc ≤ 378) ∨ putHeld c 379 ∨ c.pc = 389 ∨ c.pc = 390 ∨ (c.pc = 391 ∧ c.l "r" = 0) ∨ (((413 ≤ c.pc ∧ c.pc ≤ 422) ∨ (424 ≤ c.pc ∧ c.pc ≤ 438)) ∧ c.l "r" = 0) ∨ (394 ≤ c.pc ∧ c.pc ≤ 396) ∨ putHeld c 397 ∨ c.pc = 409 ∨ c.pc = 411 then [c.l "w"] else []) ++
  (if putHeld c 427 then [c.l "v"] else [])

def heldV (c : Cpu) : List Nat :=
  [c.l "hv"] ++
  (if (c.pc = 7 ∧ c.l "ok" = 0) ∨ c.pc = 8 then [c.l "mv"] else []) ++
  (if c.pc = 16 then [c.l "v"] else []) ++
  (if (c.pc = 26 ∧ c.l "ok" = c.l "e") ∨ c.pc = 27 then [c.l "mv"] else []) ++
  (if putHeld c 36 then [c.l "v"] else []) ++
  (if c.pc = 62 then [c.l "v"] else []) ++
  (if c.pc = 76 ∨ putHeld c 77 then [c.l "x"] else []) ++
  (if c.pc = 143 ∨ putHeld c 144 then [c.l "x"] else []) ++
  (if c.pc = 163 ∨ c.pc = 164 then [c.l "x"] else []) ++
  (if (181 ≤ c.pc ∧ c.pc ≤ 194) ∨ putHeld c 195 ∨ c.pc = 209 then [c.l "at"] else []) ++
  (if (c.pc = 185 ∧ c.l "ok" = 0) ∨ (188 ≤ c.pc ∧ c.pc ≤ 193) ∨ c.pc = 209 ∨ c.pc = 210 then [c.l "root"] else []) ++
  (if c.pc = 218 ∨ c.pc = 219 then [c.l "x"] else []) ++
  (if c.pc = 228 ∨ c.pc = 229 then [c.l "x"] else []) ++
  heldL c ++ heldW1 c ++ heldW2 c ++ heldP c

/-- The file references a CPU holds: the one in its hand, a file it
has made, one taken to keep in a descriptor and not yet counted there,
one taken back, one being put. -/
def heldF (c : Cpu) : List Nat :=
  [c.l "hf"] ++
  (if c.pc = 55 ∨ c.pc = 57 ∨ c.pc = 58 ∨ (61 ≤ c.pc ∧ c.pc ≤ 64) ∨ putHeld c 65 then [c.l "nf"] else []) ++
  (if (c.pc = 90 ∧ c.l "r" = 0) ∨ c.pc = 91 then [c.l "nf"] else []) ++
  (if c.pc = 102 ∨ c.pc = 104 ∨ c.pc = 105 then [c.l "nf"] else []) ++
  (if c.pc = 112 then [c.l "f"] else []) ++
  (if (c.pc = 122 ∧ c.l "ok" = c.l "e") ∨ c.pc = 123 then [c.l "mf"] else []) ++
  (if putHeld c 132 then [c.l "f"] else [])

/-! ## The invariant -/

/-- File words are counted below `FB`, mount words below `MB`. -/
def FB : Nat := NF + 1
def MB : Nat := NM + 1

/-- The per-CPU facts about its own locals, by pc. -/
structure LocOK (c : Cpu) : Prop where
  pcMax : c.pc ≤ 597
  dead : c.pc ≠ 60 ∧ c.pc ≠ 73 ∧ c.pc ≠ 89 ∧ c.pc ≠ 140 ∧ c.pc ≠ 178 ∧ c.pc ≠ 208 ∧ c.pc ≠ 282 ∧ c.pc ≠ 295 ∧ c.pc ≠ 308 ∧ c.pc ≠ 323 ∧ c.pc ≠ 328 ∧ c.pc ≠ 370 ∧ c.pc ≠ 393 ∧ c.pc ≠ 408 ∧ c.pc ≠ 410 ∧ c.pc ≠ 467 ∧ c.pc ≠ 472 ∧ c.pc ≠ 514 ∧ c.pc ≠ 537 ∧ c.pc ≠ 550 ∧ c.pc ≠ 564
  bNf : c.l "nf" ≤ NF
  bF : c.l "f" ≤ NF
  bHf : c.l "hf" ≤ NF
  bNm : c.l "nm" ≤ NM
  bM : c.l "m" ≤ NM
  mfB : (119 ≤ c.pc ∧ c.pc ≤ 123) → c.l "mf" ≤ NF
  mfC : c.pc = 118 → c.l "mf" < NF
  hvZ : ((4 ≤ c.pc ∧ c.pc ≤ 8) ∨ (21 ≤ c.pc ∧ c.pc ≤ 27) ∨ (159 ≤ c.pc ∧ c.pc ≤ 164) ∨ (214 ≤ c.pc ∧ c.pc ≤ 219) ∨ (224 ≤ c.pc ∧ c.pc ≤ 229) ∨ (427 ≤ c.pc ∧ c.pc ≤ 438)) → c.l "hv" = 0
  hvNZ : ((14 ≤ c.pc ∧ c.pc ≤ 15) ∨ (34 ≤ c.pc ∧ c.pc ≤ 35) ∨ (49 ≤ c.pc ∧ c.pc ≤ 61) ∨ (442 ≤ c.pc ∧ c.pc ≤ 596)) → c.l "hv" ≠ 0
  vHv : (c.pc = 15 ∨ c.pc = 35 ∨ (50 ≤ c.pc ∧ c.pc ≤ 61) ∨ c.pc = 426 ∨ (443 ≤ c.pc ∧ c.pc ≤ 594)) → c.l "v" = c.l "hv"
  vNZ : ((36 ≤ c.pc ∧ c.pc ≤ 41) ∨ (426 ≤ c.pc ∧ c.pc ≤ 432) ∨ (443 ≤ c.pc ∧ c.pc ≤ 448)) → c.l "v" ≠ 0
  eNZ : (c.pc = 25 ∨ c.pc = 121) → c.l "e" ≠ 0
  hfZ : ((49 ≤ c.pc ∧ c.pc ≤ 91) ∨ (97 ≤ c.pc ∧ c.pc ≤ 105) ∨ (117 ≤ c.pc ∧ c.pc ≤ 123)) → c.l "hf" = 0
  hfNZ : ((110 ≤ c.pc ∧ c.pc ≤ 111) ∨ (130 ≤ c.pc ∧ c.pc ≤ 131) ∨ (159 ≤ c.pc ∧ c.pc ≤ 162)) → c.l "hf" ≠ 0
  fHf : (c.pc = 111 ∨ c.pc = 131 ∨ (160 ≤ c.pc ∧ c.pc ≤ 162)) → c.l "f" = c.l "hf"
  fNZ : (132 ≤ c.pc ∧ c.pc ≤ 154) → c.l "f" ≠ 0
  ntNZ : ((52 ≤ c.pc ∧ c.pc ≤ 55) ∨ (61 ≤ c.pc ∧ c.pc ≤ 88) ∨ (99 ≤ c.pc ∧ c.pc ≤ 102)) → c.l "nf" ≠ 0
  ntZ : c.pc = 59 → c.l "nf" = 0
  rNZ : (65 ≤ c.pc ∧ c.pc ≤ 88) → c.l "r" ≠ 0
  xNZ : ((77 ≤ c.pc ∧ c.pc ≤ 82) ∨ (144 ≤ c.pc ∧ c.pc ≤ 149) ∨ c.pc = 162 ∨ c.pc = 217 ∨ c.pc = 227 ∨ c.pc = 253 ∨ c.pc = 334 ∨ c.pc = 375 ∨ c.pc = 478 ∨ c.pc = 519) → c.l "x" ≠ 0
  atHv : (169 ≤ c.pc ∧ c.pc ≤ 180) → c.l "at" = c.l "hv"
  atNZ : (c.pc = 180 ∨ (195 ≤ c.pc ∧ c.pc ≤ 200)) → c.l "at" ≠ 0
  nmNZ : ((171 ≤ c.pc ∧ c.pc ≤ 173) ∨ (179 ≤ c.pc ∧ c.pc ≤ 205) ∨ (209 ≤ c.pc ∧ c.pc ≤ 210)) → c.l "nm" ≠ 0
  nmZ : (c.pc = 174 ∨ c.pc = 177) → c.l "nm" = 0
  rootZ : (c.pc = 187 ∨ c.pc = 190 ∨ c.pc = 191) → c.l "root" = 0
  rRoot : c.pc = 193 → c.l "r" ≠ 0 → c.l "root" = 0
  /-- The lookup: its start is the hand's vnode, held to the lookup's
  end; the root it took is a vnode, and so is the walk's start; what
  the walk holds is a vnode; its answer is zero exactly where it holds
  a result. -/
  lsHv : (234 ≤ c.pc ∧ c.pc ≤ 426) → c.l "ls" = c.l "hv"
  lsNZ : ((242 ≤ c.pc ∧ c.pc ≤ 244) ∨ (425 ≤ c.pc ∧ c.pc ≤ 436)) → c.l "ls" ≠ 0
  rootNZ : ((241 ≤ c.pc ∧ c.pc ≤ 248) ∨ (257 ≤ c.pc ∧ c.pc ≤ 259) ∨ (261 ≤ c.pc ∧ c.pc ≤ 422) ∨ (448 ≤ c.pc ∧ c.pc ≤ 594)) → c.l "root" ≠ 0
  startNZ : ((243 ≤ c.pc ∧ c.pc ≤ 244) ∨ (247 ≤ c.pc ∧ c.pc ≤ 248) ∨ (258 ≤ c.pc ∧ c.pc ≤ 259) ∨ c.pc = 261) → c.l "start" ≠ 0
  startNZ2 : (c.pc = 249 ∨ c.pc = 260) → c.l "root" ≠ 0 → c.l "start" ≠ 0
  startLs : c.pc = 243 → c.l "start" = c.l "ls"
  startRt : c.pc = 258 → c.l "start" = c.l "root"
  curNZ : ((262 ≤ c.pc ∧ c.pc ≤ 269) ∨ (275 ≤ c.pc ∧ c.pc ≤ 279) ∨ (283 ≤ c.pc ∧ c.pc ≤ 289) ∨ (296 ≤ c.pc ∧ c.pc ≤ 302) ∨ c.pc = 309 ∨ c.pc = 412 ∨ (449 ≤ c.pc ∧ c.pc ≤ 584)) → c.l "cur" ≠ 0
  dirNZ : ((310 ≤ c.pc ∧ c.pc ≤ 317) ∨ (324 ≤ c.pc ∧ c.pc ≤ 325) ∨ (329 ≤ c.pc ∧ c.pc ≤ 343) ∨ (348 ≤ c.pc ∧ c.pc ≤ 364) ∨ (453 ≤ c.pc ∧ c.pc ≤ 461) ∨ (468 ≤ c.pc ∧ c.pc ≤ 469) ∨ (473 ≤ c.pc ∧ c.pc ≤ 487) ∨ (492 ≤ c.pc ∧ c.pc ≤ 508)) → c.l "dir" ≠ 0
  cNZ : ((338 ≤ c.pc ∧ c.pc ≤ 347) ∨ (379 ≤ c.pc ∧ c.pc ≤ 388) ∨ (482 ≤ c.pc ∧ c.pc ≤ 491) ∨ (523 ≤ c.pc ∧ c.pc ≤ 532)) → c.l "c" ≠ 0
  wNZ : ((280 ≤ c.pc ∧ c.pc ≤ 281) ∨ (326 ≤ c.pc ∧ c.pc ≤ 327) ∨ (355 ≤ c.pc ∧ c.pc ≤ 357) ∨ (371 ≤ c.pc ∧ c.pc ≤ 384) ∨ (389 ≤ c.pc ∧ c.pc ≤ 390) ∨ (394 ≤ c.pc ∧ c.pc ≤ 402) ∨ c.pc = 409 ∨ c.pc = 411 ∨ (470 ≤ c.pc ∧ c.pc ≤ 471) ∨ (499 ≤ c.pc ∧ c.pc ≤ 501) ∨ (515 ≤ c.pc ∧ c.pc ≤ 528) ∨ (533 ≤ c.pc ∧ c.pc ≤ 534) ∨ (538 ≤ c.pc ∧ c.pc ≤ 574)) → c.l "w" ≠ 0
  wZ : (c.pc = 358 ∨ c.pc = 502) → c.l "w" = 0
  rW : ((357 ≤ c.pc ∧ c.pc ≤ 368) ∨ (501 ≤ c.pc ∧ c.pc ≤ 512)) → c.l "r" ≠ 0 → c.l "w" = 0
  wR : ((359 ≤ c.pc ∧ c.pc ≤ 368) ∨ c.pc = 391 ∨ (413 ≤ c.pc ∧ c.pc ≤ 422) ∨ c.pc = 424 ∨ (503 ≤ c.pc ∧ c.pc ≤ 512) ∨ c.pc = 535) → c.l "r" = 0 → c.l "w" ≠ 0
  rNZ2 : (c.pc = 294 ∨ c.pc = 307 ∨ c.pc = 322 ∨ c.pc = 369 ∨ c.pc = 392 ∨ c.pc = 407 ∨ c.pc = 466 ∨ c.pc = 513) → c.l "r" ≠ 0
  rZ : (c.pc = 281 ∨ c.pc = 327 ∨ (371 ≤ c.pc ∧ c.pc ≤ 390) ∨ (394 ≤ c.pc ∧ c.pc ≤ 405) ∨ c.pc = 409 ∨ c.pc = 438 ∨ c.pc = 471 ∨ (515 ≤ c.pc ∧ c.pc ≤ 534)) → c.l "r" = 0
  /-- vfs_path_of: the vnode it stands on is first its caller's, and
  the step's directory is a second reference to it. -/
  curV : c.pc = 449 → c.l "cur" = c.l "v"
  dirCur : c.pc = 453 → c.l "dir" = c.l "cur"

/-- The per-CPU facts about shared words: what a CPU with a stake in
a file or a mount knows of it, and what a reader has read. -/
structure GlobOK (g : Store) (c : Cpu) : Prop where
  alT : allocWin c → g "flive" (c.l "nf") ≠ 0 ∧ g "frefs" (c.l "nf") = 0 ∧ g "fv" (c.l "nf") = 0
  flRefs : fillLive c → g "frefs" (c.l "nf") = 1
  fr0 : fillLive c → g "fv" (c.l "nf") = 0
  tdTopA : tearA c → g "frefs" (c.l "nf") = 0 ∧ g "flive" (c.l "nf") ≠ 0
  tdZA : (76 ≤ c.pc ∧ c.pc ≤ 87) → g "fv" (c.l "nf") = 0
  tdTopB : tearB c → g "frefs" (c.l "f") = 0 ∧ g "flive" (c.l "f") ≠ 0
  tdZB : (143 ≤ c.pc ∧ c.pc ≤ 154) → g "fv" (c.l "f") = 0
  rdF : (c.pc = 161 ∨ c.pc = 162) → g "fv" (c.l "f") = c.l "x"
  mT : mfill c → g "mlive" (c.l "nm") ≠ 0
  mC0 : mfill c → c.pc ≠ 210 → g "mcov" (c.l "nm") = 0
  mR0 : mfill c → g "mroot" (c.l "nm") = 0
  rdR : rdRoot c → c.l "x" ≠ 0 → g "mroot" (c.l "m") = c.l "x"
  rdC : rdCov c → c.l "x" ≠ 0 → g "mcov" (c.l "m") = c.l "x"

/-- The shared words a CPU's `GlobOK` reads. -/
def readsAt (c : Cpu) (w : String) (i : Nat) : Prop :=
  ((w = "flive" ∨ w = "frefs" ∨ w = "fv") ∧ fstake c i) ∨
  (w = "fv" ∧ (c.pc = 161 ∨ c.pc = 162) ∧ i = c.l "f") ∨
  ((w = "mlive" ∨ w = "mcov" ∨ w = "mroot") ∧ mfill c ∧ i = c.l "nm") ∨
  (w = "mroot" ∧ rdRoot c ∧ c.l "x" ≠ 0 ∧ i = c.l "m") ∨
  (w = "mcov" ∧ rdCov c ∧ c.l "x" ≠ 0 ∧ i = c.l "m")

structure Inv (s : Sys n) : Prop where
  loc : ∀ c, LocOK (s.cpu c)
  glob : ∀ c, GlobOK s.g (s.cpu c)
  /-- At most one CPU has a stake in a file, and in a mount. -/
  fexcl : ∀ c c' t, c ≠ c' → fstake (s.cpu c) t → fstake (s.cpu c') t → False
  mexcl : ∀ c c', c ≠ c' → mfill (s.cpu c) → mfill (s.cpu c') → (s.cpu c).l "nm" = (s.cpu c').l "nm" → False
  /-- The vnode count: a vnode's count is the references kept
  elsewhere, the files' words and the mounts' words naming it, and the
  references the CPUs hold. -/
  vcount : ∀ x, 1 ≤ x → s.g "vcnt" x =
    s.g "ext" x + countBelow s.g "fv" x FB + countBelow s.g "mroot" x MB + countBelow s.g "mcov" x MB +
    cpuSum s.cpu (fun c => (heldV c).count x)
  /-- A file's count is the references the descriptors keep and the
  CPUs hold. -/
  fcount : ∀ t, 1 ≤ t → s.g "frefs" t = s.g "fext" t + cpuSum s.cpu (fun c => (heldF c).count t)
  /-- A file not allocated has no reference and names no vnode; a
  mount not allocated names none. -/
  fdead : ∀ t, 1 ≤ t → s.g "flive" t = 0 → s.g "frefs" t = 0 ∧ s.g "fv" t = 0
  mdead : ∀ m, 1 ≤ m → s.g "mlive" m = 0 → s.g "mroot" m = 0 ∧ s.g "mcov" m = 0

/-! ## The initial state -/

theorem countBelow_zero (w : String) (m x : Nat) (hx : 1 ≤ x) : countBelow (fun _ _ => 0) w x m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [countBelow, ih]; have : (0 = x) = False := by simp; omega
                 simp [this]

theorem cpuSum_init_V (x : Nat) (hx : 1 ≤ x) : cpuSum (init n).cpu (fun c => (heldV c).count x) = 0 :=
  cpuSum_eq_zero fun c => by
    have h0 : (0 == x) = false := by simp; omega
    simp [heldV, heldL, heldW1, heldW2, heldP, init, putHeld, List.count_cons, h0]

theorem cpuSum_init_F (t : Nat) (ht : 1 ≤ t) : cpuSum (init n).cpu (fun c => (heldF c).count t) = 0 :=
  cpuSum_eq_zero fun c => by
    have h0 : (0 == t) = false := by simp; omega
    simp [heldF, init, putHeld, List.count_cons, h0]

theorem inv_init : Inv (init n) where
  loc := fun c => by constructor <;> simp [init]
  glob := fun c => by constructor <;> simp [init, allocWin, fillLive, tearA, tearB, mfill]
  fexcl := fun c c' t _ h _ => by simp [fstake, init, allocWin, fillLive, tearA, tearB] at h
  mexcl := fun c c' _ h _ _ => by simp [mfill, init] at h
  vcount := fun x hx => by
    simp only [init]; rw [countBelow_zero _ _ _ hx, countBelow_zero _ _ _ hx, countBelow_zero _ _ _ hx]
    have := cpuSum_init_V (n := n) x hx; simp only [init] at this; rw [this]
  fcount := fun t ht => by
    simp only [init]
    have := cpuSum_init_F (n := n) t ht; simp only [init] at this; rw [this]
  fdead := fun _ _ _ => by simp [init]
  mdead := fun _ _ _ => by simp [init]

/-! ## The frame: what another CPU's step leaves alone -/

theorem rd_flive {c : Cpu} {t : Nat} (hs : fstake c t) : readsAt c "flive" t := Or.inl ⟨Or.inl rfl, hs⟩
theorem rd_frefs {c : Cpu} {t : Nat} (hs : fstake c t) : readsAt c "frefs" t := Or.inl ⟨Or.inr (Or.inl rfl), hs⟩
theorem rd_fv {c : Cpu} {t : Nat} (hs : fstake c t) : readsAt c "fv" t := Or.inl ⟨Or.inr (Or.inr rfl), hs⟩
theorem rd_mlive {c : Cpu} (hm : mfill c) : readsAt c "mlive" (c.l "nm") :=
  Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hm, rfl⟩))
theorem rd_mcov {c : Cpu} (hm : mfill c) : readsAt c "mcov" (c.l "nm") :=
  Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), hm, rfl⟩))
theorem rd_mroot {c : Cpu} (hm : mfill c) : readsAt c "mroot" (c.l "nm") :=
  Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), hm, rfl⟩))

theorem stake_alloc {c : Cpu} (hc : allocWin c) : fstake c (c.l "nf") := Or.inl ⟨hc, rfl⟩
theorem stake_fill {c : Cpu} (hc : fillLive c) : fstake c (c.l "nf") := Or.inr (Or.inl ⟨hc, rfl⟩)
theorem stake_tearA {c : Cpu} (hc : tearA c) : fstake c (c.l "nf") := Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩))
theorem stake_tearB {c : Cpu} (hc : tearB c) : fstake c (c.l "f") := Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩))

/-- `GlobOK` reads only the words `readsAt` names. -/
theorem GlobOK.frame {g g' : Store} {c : Cpu} (h : GlobOK g c)
    (hg : ∀ w i, readsAt c w i → g' w i = g w i) : GlobOK g' c where
  alT := fun ha => by
    have st := stake_alloc ha
    rw [hg _ _ (rd_flive st), hg _ _ (rd_frefs st), hg _ _ (rd_fv st)]; exact h.alT ha
  flRefs := fun hc => by rw [hg _ _ (rd_frefs (stake_fill hc))]; exact h.flRefs hc
  fr0 := fun hc => by rw [hg _ _ (rd_fv (stake_fill hc))]; exact h.fr0 hc
  tdTopA := fun ht => by
    have st := stake_tearA ht
    rw [hg _ _ (rd_flive st), hg _ _ (rd_frefs st)]; exact h.tdTopA ht
  tdZA := fun hp => by
    rw [hg _ _ (rd_fv (stake_tearA (Or.inr (Or.inr ⟨by omega, hp.2⟩))))]; exact h.tdZA hp
  tdTopB := fun ht => by
    have st := stake_tearB ht
    rw [hg _ _ (rd_flive st), hg _ _ (rd_frefs st)]; exact h.tdTopB ht
  tdZB := fun hp => by
    rw [hg _ _ (rd_fv (stake_tearB (Or.inr (Or.inr ⟨by omega, hp.2⟩))))]; exact h.tdZB hp
  rdF := fun hp => by rw [hg "fv" _ (Or.inr (Or.inl ⟨rfl, hp, rfl⟩))]; exact h.rdF hp
  mT := fun hm => by rw [hg _ _ (rd_mlive hm)]; exact h.mT hm
  mC0 := fun hm hp => by rw [hg _ _ (rd_mcov hm)]; exact h.mC0 hm hp
  mR0 := fun hm => by rw [hg _ _ (rd_mroot hm)]; exact h.mR0 hm
  rdR := fun hp hx => by
    rw [hg "mroot" _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hp, hx, rfl⟩))))]; exact h.rdR hp hx
  rdC := fun hp hx => by
    rw [hg "mcov" _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hp, hx, rfl⟩))))]; exact h.rdC hp hx

/-! ## A step, assembled -/

/-- A step of CPU `k` to the record `c'` and the store `g'` keeps the
invariant when `k`'s own clauses hold after it, no other CPU's reads
moved, `k` took no stake another CPU has, the counts balance and the
dead files and mounts stay empty. -/
theorem Inv.step_gen {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hloc : LocOK c') (hglob : GlobOK g' c')
    (hframe : ∀ c, c ≠ k → ∀ w i, readsAt (s.cpu c) w i → g' w i = s.g w i)
    (hfx : ∀ c t, c ≠ k → fstake c' t → fstake (s.cpu c) t → False)
    (hmx : ∀ c, c ≠ k → mfill c' → mfill (s.cpu c) → c'.l "nm" = (s.cpu c).l "nm" → False)
    (hV : ∀ x, 1 ≤ x →
      g' "vcnt" x + (heldV (s.cpu k)).count x + s.g "ext" x + countBelow s.g "fv" x FB +
        countBelow s.g "mroot" x MB + countBelow s.g "mcov" x MB =
      s.g "vcnt" x + (heldV c').count x + g' "ext" x + countBelow g' "fv" x FB +
        countBelow g' "mroot" x MB + countBelow g' "mcov" x MB)
    (hF : ∀ t, 1 ≤ t → g' "frefs" t + (heldF (s.cpu k)).count t + s.g "fext" t =
                        s.g "frefs" t + (heldF c').count t + g' "fext" t)
    (hfd : ∀ t, 1 ≤ t → g' "flive" t = 0 → g' "frefs" t = 0 ∧ g' "fv" t = 0)
    (hmd : ∀ m, 1 ≤ m → g' "mlive" m = 0 → g' "mroot" m = 0 ∧ g' "mcov" m = 0) :
    Inv { s with g := g', cpu := upd s.cpu k c' } where
  loc := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hloc
    · simpa [upd_ne _ _ _ _ hck] using h.loc c
  glob := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hglob
    · simp only [upd_ne _ _ _ _ hck]; exact (h.glob c).frame (hframe c hck)
  fexcl := fun c c₂ t hcc h1 h2 => by
    by_cases hc : c = k
    · subst hc; simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hcc)] at h1 h2
      exact hfx c₂ t (Ne.symm hcc) h1 h2
    · by_cases hc2 : c₂ = k
      · subst hc2; simp only [upd_same, upd_ne _ _ _ _ hcc] at h1 h2
        exact hfx c t hcc h2 h1
      · simp only [upd_ne _ _ _ _ hc, upd_ne _ _ _ _ hc2] at h1 h2
        exact h.fexcl c c₂ t hcc h1 h2
  mexcl := fun c c₂ hcc h1 h2 e => by
    by_cases hc : c = k
    · subst hc; simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hcc)] at h1 h2 e
      exact hmx c₂ (Ne.symm hcc) h1 h2 e
    · by_cases hc2 : c₂ = k
      · subst hc2; simp only [upd_same, upd_ne _ _ _ _ hcc] at h1 h2 e
        exact hmx c hcc h2 h1 e.symm
      · simp only [upd_ne _ _ _ _ hc, upd_ne _ _ _ _ hc2] at h1 h2 e
        exact h.mexcl c c₂ hcc h1 h2 e
  vcount := fun x hx => by
    have e1 := h.vcount x hx
    have e2 := hV x hx
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldV c).count x)
    simp only at e3 ⊢
    omega
  fcount := fun t ht => by
    have e1 := h.fcount t ht
    have e2 := hF t ht
    have e3 := cpuSum_upd s.cpu k c' (fun c => (heldF c).count t)
    simp only at e3 ⊢
    omega
  fdead := hfd
  mdead := hmd

/-- No other CPU's stake moves when `k`'s only shrink. -/
theorem Inv.fexcl_mono {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t) :
    ∀ c t, c ≠ k → fstake c' t → fstake (s.cpu c) t → False :=
  fun c t hck h1 h2 => h.fexcl k c t (Ne.symm hck) (hfs t h1) h2

theorem Inv.mexcl_mono {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm") :
    ∀ c, c ≠ k → mfill c' → mfill (s.cpu c) → c'.l "nm" = (s.cpu c).l "nm" → False :=
  fun c hck h1 h2 e => h.mexcl k c (Ne.symm hck) (hms h1).1 h2 ((hms h1).2 ▸ e)

/-- A step that writes no shared word. -/
theorem Inv.step_local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hloc : LocOK c') (hglob : GlobOK s.g c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g, cpu := upd s.cpu k c' } :=
  h.step_gen k c' s.g hloc hglob (fun _ _ _ _ _ => rfl) (h.fexcl_mono k c' hfs) (h.mexcl_mono k c' hms)
    (fun x hx => by rw [hV x hx]) (fun t ht => by rw [hF t ht]) h.fdead h.mdead

/-! ## References and stakes -/

theorem count_pos_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : 1 ≤ L.count a :=
  List.count_pos_iff.2 h

/-- A CPU holds the file in its hand. -/
theorem count_hf (c : Cpu) : 1 ≤ (heldF c).count (c.l "hf") :=
  count_pos_of_mem (by simp [heldF])

/-- A new file is a reference of its opener. -/
theorem count_fill {c : Cpu} (hc : fillLive c) : 1 ≤ (heldF c).count (c.l "nf") := by
  apply count_pos_of_mem
  have h4 : c.pc = 55 ∨ c.pc = 57 ∨ c.pc = 58 ∨ (61 ≤ c.pc ∧ c.pc ≤ 64) ∨ putHeld c 65 := by
    unfold fillLive at hc; omega
  simp [heldF, h4]

theorem Inv.refs_ge {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) (k : Fin n) :
    (heldF (s.cpu k)).count t ≤ s.g "frefs" t := by
  have e := h.fcount t ht
  have := cpuSum_ge s.cpu (fun c => (heldF c).count t) k
  omega

theorem Inv.refs_ge2 {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) {j k : Fin n} (hjk : j ≠ k) :
    (heldF (s.cpu j)).count t + (heldF (s.cpu k)).count t ≤ s.g "frefs" t := by
  have e := h.fcount t ht
  have := cpuSum_ge2 s.cpu (fun c => (heldF c).count t) hjk
  omega

theorem Inv.vnodes_ge {s : Sys n} (h : Inv s) {x : Nat} (hx : 1 ≤ x) (k : Fin n) :
    (heldV (s.cpu k)).count x ≤ s.g "vcnt" x := by
  have e := h.vcount x hx
  have := cpuSum_ge s.cpu (fun c => (heldV c).count x) k
  omega

/-- A file with a reference is allocated. -/
theorem Inv.live_of_share {s : Sys n} (h : Inv s) {t : Nat} (ht : 1 ≤ t) (k : Fin n)
    (hk : 1 ≤ (heldF (s.cpu k)).count t) : s.g "flive" t ≠ 0 := by
  intro e
  have := h.refs_ge ht k
  have := (h.fdead t ht e).1; omega

/-- A file a CPU has a stake in is one. -/
theorem stake_pos {c : Cpu} (hl : LocOK c) {t : Nat} (hs : fstake c t) : 1 ≤ t := by
  rcases hs with ⟨ha, e⟩ | ⟨hc, e⟩ | ⟨ht, e⟩ | ⟨ht, e⟩
  · have := hl.ntNZ (by unfold allocWin at ha; omega); omega
  · have := hc.2; omega
  · have := hl.ntNZ (by unfold tearA at ht; omega); omega
  · have := hl.fNZ (by unfold tearB at ht; omega); omega

/-- A file a CPU has a stake in is referenced by no other CPU: its
count is zero (allocating, closing), or one and the reference is the
opener's. -/
theorem Inv.stake_alone {s : Sys n} (h : Inv s) {k c : Fin n} (hck : c ≠ k) {t : Nat}
    (hs : fstake (s.cpu k) t) : (heldF (s.cpu c)).count t = 0 := by
  have ht := stake_pos (h.loc k) hs
  have e := h.fcount t ht
  rcases hs with ⟨ha, e1⟩ | ⟨hc, e1⟩ | ⟨ht', e1⟩ | ⟨ht', e1⟩
  · have r0 := ((h.glob k).alT ha).2.1; rw [e1] at r0
    exact cpuSum_zero (h := fun c => (heldF c).count t) (by omega) c
  · have r1 := (h.glob k).flRefs hc; rw [e1] at r1
    have r2 := count_fill hc; rw [e1] at r2
    exact cpuSum_only (h := fun c => (heldF c).count t) hck (by omega)
  · have r0 := ((h.glob k).tdTopA ht').1; rw [e1] at r0
    exact cpuSum_zero (h := fun c => (heldF c).count t) (by omega) c
  · have r0 := ((h.glob k).tdTopB ht').1; rw [e1] at r0
    exact cpuSum_zero (h := fun c => (heldF c).count t) (by omega) c

/-- A file a CPU has a stake in is allocated. -/
theorem Inv.stake_live {s : Sys n} (h : Inv s) (k : Fin n) {t : Nat} (hs : fstake (s.cpu k) t) :
    s.g "flive" t ≠ 0 := by
  rcases hs with ⟨ha, e⟩ | ⟨hc, e⟩ | ⟨ht, e⟩ | ⟨ht, e⟩
  · rw [← e]; exact ((h.glob k).alT ha).1
  · rw [← e]; exact h.live_of_share (by have := hc.2; omega) k (count_fill hc)
  · rw [← e]; exact ((h.glob k).tdTopA ht).2
  · rw [← e]; exact ((h.glob k).tdTopB ht).2

/-- A file one CPU holds a reference to is in no other CPU's stake. -/
theorem Inv.no_stake_of_share {s : Sys n} (h : Inv s) {k : Fin n} {t : Nat}
    (hk : 1 ≤ (heldF (s.cpu k)).count t) : ∀ c, c ≠ k → ¬ fstake (s.cpu c) t := by
  intro c hck hs
  have := h.stake_alone (Ne.symm hck) hs; omega

/-- The reader of a file's vnode word holds the file. -/
theorem reader_share {c : Cpu} (hl : LocOK c) (hp : c.pc = 161 ∨ c.pc = 162) :
    1 ≤ (heldF c).count (c.l "f") := by
  rw [hl.fHf (by omega)]; exact count_hf c

/-- No other CPU's clauses read the vnode word of a file a CPU has
its stake in. -/
theorem Inv.fv_unread {s : Sys n} (h : Inv s) {k : Fin n} {t : Nat} (hs : fstake (s.cpu k) t) :
    ∀ c, c ≠ k → ¬ readsAt (s.cpu c) "fv" t := by
  intro c hck hr
  rcases hr with ⟨-, hs'⟩ | ⟨-, hp, e⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩
  · exact h.fexcl k c t (Ne.symm hck) hs hs'
  · have h1 := reader_share (h.loc c) hp
    rw [← e] at h1
    have := h.stake_alone hck hs; omega
  · simp at he
  · simp at he
  · simp at he

theorem rd_fl {c : Cpu} {w : String} {i : Nat} (hw : w = "flive" ∨ w = "frefs") (hr : readsAt c w i) :
    fstake c i := by
  rcases hr with ⟨-, hs⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩
  · exact hs
  all_goals (rcases hw with rfl | rfl <;> simp at he)

theorem rd_ml {c : Cpu} {i : Nat} (hr : readsAt c "mlive" i) : mfill c ∧ i = c.l "nm" := by
  rcases hr with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, hm, e⟩ | ⟨he, -⟩ | ⟨he, -⟩
  · simp at he
  · simp at he
  · exact ⟨hm, e⟩
  · simp at he
  · simp at he

/-- A store no other CPU's clauses read leaves their clauses. -/
theorem frame_set {s : Sys n} {k : Fin n} {w : String} {i v : Nat} (hfr : ∀ c, c ≠ k → ¬ readsAt (s.cpu c) w i) :
    ∀ c, c ≠ k → ∀ w' i', readsAt (s.cpu c) w' i' → (s.g.set w i v) w' i' = s.g w' i' := by
  intro c hck w' i' hr
  simp only [Store.set_def]
  split
  · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact absurd hr (hfr c hck)
  · rfl

theorem set_ne (g : Store) (w : String) (i v : Nat) (w' : String) (i' : Nat) (hne : w' ≠ w) :
    (g.set w i v) w' i' = g w' i' := by simp [Store.set_def, hne]

/-! ## Steps by the word they write -/

/-- A store to a vnode's count: the count moves as the CPU's
references do. -/
theorem Inv.step_vcnt {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y v : Nat)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "vcnt" y v) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (if x = y then v else s.g "vcnt" x) + (heldV (s.cpu k)).count x =
                        s.g "vcnt" x + (heldV c').count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "vcnt" y v, cpu := upd s.cpu k c' } := by
  have hset := set_ne s.g "vcnt" y v
  refine h.step_gen k c' _ hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.fexcl_mono k c' hfs) (h.mexcl_mono k c' hms) (fun x hx => ?_) (fun t ht => ?_) (fun t ht e => ?_)
    (fun m hm e => ?_)
  · have e := hV x hx
    rw [hset "ext" _ (by decide), countBelow_set_other s.g "fv" "vcnt" (by decide),
      countBelow_set_other s.g "mroot" "vcnt" (by decide), countBelow_set_other s.g "mcov" "vcnt" (by decide)]
    simp only [Store.set_def, true_and]
    omega
  · rw [hset "frefs" _ (by decide), hset "fext" _ (by decide), hF t ht]
  · rw [hset "flive" _ (by decide)] at e
    rw [hset "frefs" _ (by decide), hset "fv" _ (by decide)]; exact h.fdead t ht e
  · rw [hset "mlive" _ (by decide)] at e
    rw [hset "mroot" _ (by decide), hset "mcov" _ (by decide)]; exact h.mdead m hm e

/-- vnode_get: one more reference, which the CPU now holds. -/
theorem Inv.step_vget {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "vcnt" y (s.g "vcnt" y + 1)) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hD : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x + (if y = x then 1 else 0))
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "vcnt" y (s.g "vcnt" y + 1), cpu := upd s.cpu k c' } :=
  h.step_vcnt k c' y _ hloc hglob hfs hms (fun x hx => by
    rw [hD x hx]
    by_cases e : x = y
    · subst e; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [e, e', ite_false]; omega) hF

/-- vnode_put's exchange that succeeds: one fewer, a reference the CPU
held. -/
theorem Inv.step_vput {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y ov : Nat)
    (e : s.g "vcnt" y = ov)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "vcnt" y (ov - 1)) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hD : ∀ x, 1 ≤ x → (heldV c').count x + (if y = x then 1 else 0) = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "vcnt" y (ov - 1), cpu := upd s.cpu k c' } :=
  h.step_vcnt k c' y _ hloc hglob hfs hms (fun x hx => by
    have d := hD x hx
    by_cases ex : x = y
    · subst ex
      have := h.vnodes_ge hx k
      simp only [ite_true] at d ⊢; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false] at d ⊢; omega) hF

/-- A vnode made: one with no references gets one, the CPU's. -/
theorem Inv.step_vmake {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (e : s.g "vcnt" y = 0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "vcnt" y 1) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hD : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x + (if y = x then 1 else 0))
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "vcnt" y 1, cpu := upd s.cpu k c' } :=
  h.step_vcnt k c' y _ hloc hglob hfs hms (fun x hx => by
    rw [hD x hx]
    by_cases ex : x = y
    · subst ex; simp only [ite_true]; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false]; omega) hF

/-- A store to the count of a vnode's references kept elsewhere: a
reference passes between the CPU and the rest of the kernel. -/
theorem Inv.step_ext {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y v : Nat)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "ext" y v) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x + (if x = y then v else s.g "ext" x) =
                        (heldV (s.cpu k)).count x + s.g "ext" x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "ext" y v, cpu := upd s.cpu k c' } := by
  have hset := set_ne s.g "ext" y v
  refine h.step_gen k c' _ hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.fexcl_mono k c' hfs) (h.mexcl_mono k c' hms) (fun x hx => ?_) (fun t ht => ?_) (fun t ht e => ?_)
    (fun m hm e => ?_)
  · have e := hV x hx
    rw [hset "vcnt" _ (by decide), countBelow_set_other s.g "fv" "ext" (by decide),
      countBelow_set_other s.g "mroot" "ext" (by decide), countBelow_set_other s.g "mcov" "ext" (by decide)]
    simp only [Store.set_def, true_and]
    omega
  · rw [hset "frefs" _ (by decide), hset "fext" _ (by decide), hF t ht]
  · rw [hset "flive" _ (by decide)] at e
    rw [hset "frefs" _ (by decide), hset "fv" _ (by decide)]; exact h.fdead t ht e
  · rw [hset "mlive" _ (by decide)] at e
    rw [hset "mroot" _ (by decide), hset "mcov" _ (by decide)]; exact h.mdead m hm e

/-- The same for a file's references kept in descriptors. -/
theorem Inv.step_fext {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y v : Nat)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "fext" y v) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t + (if t = y then v else s.g "fext" t) =
                        (heldF (s.cpu k)).count t + s.g "fext" t) :
    Inv { s with g := s.g.set "fext" y v, cpu := upd s.cpu k c' } := by
  have hset := set_ne s.g "fext" y v
  refine h.step_gen k c' _ hloc hglob (frame_set (fun c _ hr => by simp [readsAt] at hr))
    (h.fexcl_mono k c' hfs) (h.mexcl_mono k c' hms) (fun x hx => ?_) (fun t ht => ?_) (fun t ht e => ?_)
    (fun m hm e => ?_)
  · rw [hset "vcnt" _ (by decide), hset "ext" _ (by decide), countBelow_set_other s.g "fv" "fext" (by decide),
      countBelow_set_other s.g "mroot" "fext" (by decide), countBelow_set_other s.g "mcov" "fext" (by decide),
      hV x hx]
  · have e := hF t ht
    rw [hset "frefs" _ (by decide)]
    simp only [Store.set_def, true_and]
    omega
  · rw [hset "flive" _ (by decide)] at e
    rw [hset "frefs" _ (by decide), hset "fv" _ (by decide)]; exact h.fdead t ht e
  · rw [hset "mlive" _ (by decide)] at e
    rw [hset "mroot" _ (by decide), hset "mcov" _ (by decide)]; exact h.mdead m hm e

/-- A reference handed to the rest of the kernel. -/
theorem Inv.step_extadd {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "ext" y (s.g "ext" y + 1)) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hD : ∀ x, 1 ≤ x → (heldV c').count x + (if y = x then 1 else 0) = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "ext" y (s.g "ext" y + 1), cpu := upd s.cpu k c' } :=
  h.step_ext k c' y _ hloc hglob hfs hms (fun x hx => by
    have d := hD x hx
    by_cases ex : x = y
    · subst ex; simp only [ite_true] at d ⊢; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false] at d ⊢; omega) hF

/-- A reference taken back from the rest of the kernel, which had
one. -/
theorem Inv.step_extsub {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y e : Nat)
    (he : s.g "ext" y = e) (hpos : e ≠ 0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "ext" y (e - 1)) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hD : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x + (if y = x then 1 else 0))
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "ext" y (e - 1), cpu := upd s.cpu k c' } :=
  h.step_ext k c' y _ hloc hglob hfs hms (fun x hx => by
    have d := hD x hx
    by_cases ex : x = y
    · subst ex; simp only [ite_true] at d ⊢; omega
    · have e' : (y = x) = False := by simp; omega
      simp only [ex, e', ite_false] at d ⊢; omega) hF

/-- A file reference handed to a descriptor, and one taken back. -/
theorem Inv.step_fextadd {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y : Nat)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "fext" y (s.g "fext" y + 1)) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hD : ∀ t, 1 ≤ t → (heldF c').count t + (if y = t then 1 else 0) = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "fext" y (s.g "fext" y + 1), cpu := upd s.cpu k c' } :=
  h.step_fext k c' y _ hloc hglob hfs hms hV (fun t ht => by
    have d := hD t ht
    by_cases ex : t = y
    · subst ex; simp only [ite_true] at d ⊢; omega
    · have e' : (y = t) = False := by simp; omega
      simp only [ex, e', ite_false] at d ⊢; omega)

theorem Inv.step_fextsub {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (y e : Nat)
    (he : s.g "fext" y = e) (hpos : e ≠ 0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "fext" y (e - 1)) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hD : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t + (if y = t then 1 else 0)) :
    Inv { s with g := s.g.set "fext" y (e - 1), cpu := upd s.cpu k c' } :=
  h.step_fext k c' y _ hloc hglob hfs hms hV (fun t ht => by
    have d := hD t ht
    by_cases ex : t = y
    · subst ex; simp only [ite_true] at d ⊢; omega
    · have e' : (y = t) = False := by simp; omega
      simp only [ex, e', ite_false] at d ⊢; omega)

/-- A store to a file's count, of a file no other CPU has a stake in. -/
theorem Inv.step_frefs {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 v : Nat)
    (hfr : ∀ c, c ≠ k → ¬ fstake (s.cpu c) t0)
    (hlv : s.g "flive" t0 ≠ 0 ∨ v = 0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "frefs" t0 v) c')
    (hfx : ∀ c t, c ≠ k → fstake c' t → fstake (s.cpu c) t → False)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (if t = t0 then v else s.g "frefs" t) + (heldF (s.cpu k)).count t =
                        s.g "frefs" t + (heldF c').count t) :
    Inv { s with g := s.g.set "frefs" t0 v, cpu := upd s.cpu k c' } := by
  have hset := set_ne s.g "frefs" t0 v
  refine h.step_gen k c' _ hloc hglob (frame_set (fun c hck hr => hfr c hck (rd_fl (Or.inr rfl) hr)))
    hfx (h.mexcl_mono k c' hms) (fun x hx => ?_) (fun t ht => ?_) (fun t ht e => ?_)
    (fun m hm e => ?_)
  · rw [hset "vcnt" _ (by decide), hset "ext" _ (by decide), countBelow_set_other s.g "fv" "frefs" (by decide),
      countBelow_set_other s.g "mroot" "frefs" (by decide), countBelow_set_other s.g "mcov" "frefs" (by decide),
      hV x hx]
  · have e := hF t ht
    rw [hset "fext" _ (by decide)]
    simp only [Store.set_def, true_and]
    omega
  · rw [hset "flive" _ (by decide)] at e
    obtain ⟨e1, e2⟩ := h.fdead t ht e
    refine ⟨?_, by rw [hset "fv" _ (by decide)]; exact e2⟩
    simp only [Store.set_def, true_and]
    split
    · rename_i et; subst et
      rcases hlv with hlv | hlv
      · exact absurd e hlv
      · exact hlv
    · exact e1
  · rw [hset "mlive" _ (by decide)] at e
    rw [hset "mroot" _ (by decide), hset "mcov" _ (by decide)]; exact h.mdead m hm e

/-- file_get: one more reference to a file the CPU holds. -/
theorem Inv.step_fget {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat) (h1 : 1 ≤ t0)
    (hsh : 1 ≤ (heldF (s.cpu k)).count t0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "frefs" t0 (s.g "frefs" t0 + 1)) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hD : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t + (if t0 = t then 1 else 0)) :
    Inv { s with g := s.g.set "frefs" t0 (s.g "frefs" t0 + 1), cpu := upd s.cpu k c' } :=
  h.step_frefs k c' t0 _ (h.no_stake_of_share hsh) (Or.inl (h.live_of_share h1 k hsh)) hloc hglob
    (h.fexcl_mono k c' hfs) hms hV (fun t ht => by
      rw [hD t ht]
      by_cases e : t = t0
      · subst e; simp only [ite_true]; omega
      · have e' : (t0 = t) = False := by simp; omega
        simp only [e, e', ite_false]; omega)

/-- file_put's exchange that succeeds: one reference fewer; the last
makes the CPU the file's closer. -/
theorem Inv.step_fput {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 ov : Nat)
    (e : s.g "frefs" t0 = ov) (h1 : 1 ≤ t0) (hsh : 1 ≤ (heldF (s.cpu k)).count t0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "frefs" t0 (ov - 1)) c')
    (hnew : ∀ t, fstake c' t → fstake (s.cpu k) t ∨ t = t0)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hD : ∀ t, 1 ≤ t → (heldF c').count t + (if t0 = t then 1 else 0) = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "frefs" t0 (ov - 1), cpu := upd s.cpu k c' } :=
  h.step_frefs k c' t0 _ (h.no_stake_of_share hsh) (Or.inl (h.live_of_share h1 k hsh)) hloc hglob
    (fun c t hck h2 h3 => by
      rcases hnew t h2 with h4 | rfl
      · exact h.fexcl k c t (Ne.symm hck) h4 h3
      · exact h.no_stake_of_share hsh c hck h3) hms hV (fun t ht => by
      have d := hD t ht
      by_cases ex : t = t0
      · subst ex
        have := h.refs_ge ht k
        simp only [ite_true] at d ⊢; omega
      · have e' : (t0 = t) = False := by simp; omega
        simp only [ex, e', ite_false] at d ⊢; omega)

/-- The allocator's count store: the claimed file gets its reference. -/
theorem Inv.step_frefs1 {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (ha : allocWin (s.cpu k)) (et : (s.cpu k).l "nf" = t0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "frefs" t0 1) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hD : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t + (if t0 = t then 1 else 0)) :
    Inv { s with g := s.g.set "frefs" t0 1, cpu := upd s.cpu k c' } := by
  have hst : fstake (s.cpu k) t0 := et ▸ stake_alloc ha
  obtain ⟨a1, a2, -⟩ := (h.glob k).alT ha
  rw [et] at a1 a2
  exact h.step_frefs k c' t0 _ (fun c hck hs => h.fexcl k c t0 (Ne.symm hck) hst hs) (Or.inl a1) hloc hglob
    (h.fexcl_mono k c' hfs) hms hV (fun t ht => by
      rw [hD t ht]
      by_cases ex : t = t0
      · subst ex; simp only [ite_true]; omega
      · have e' : (t0 = t) = False := by simp; omega
        simp only [ex, e', ite_false]; omega)

/-- A store to the allocator's view of a file no other CPU has a
stake in. -/
theorem Inv.step_flive {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 v : Nat)
    (hfr : ∀ c, c ≠ k → ¬ fstake (s.cpu c) t0)
    (hz : v = 0 → s.g "frefs" t0 = 0 ∧ s.g "fv" t0 = 0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "flive" t0 v) c')
    (hfx : ∀ c t, c ≠ k → fstake c' t → fstake (s.cpu c) t → False)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "flive" t0 v, cpu := upd s.cpu k c' } := by
  have hset := set_ne s.g "flive" t0 v
  refine h.step_gen k c' _ hloc hglob (frame_set (fun c hck hr => hfr c hck (rd_fl (Or.inl rfl) hr)))
    hfx (h.mexcl_mono k c' hms) (fun x hx => ?_) (fun t ht => ?_) (fun t ht e => ?_)
    (fun m hm e => ?_)
  · rw [hset "vcnt" _ (by decide), hset "ext" _ (by decide), countBelow_set_other s.g "fv" "flive" (by decide),
      countBelow_set_other s.g "mroot" "flive" (by decide), countBelow_set_other s.g "mcov" "flive" (by decide),
      hV x hx]
  · rw [hset "frefs" _ (by decide), hset "fext" _ (by decide), hF t ht]
  · rw [hset "frefs" _ (by decide), hset "fv" _ (by decide)]
    simp only [Store.set_def, true_and] at e
    split at e
    · rename_i et; subst et; exact hz e
    · exact h.fdead t ht e
  · rw [hset "mlive" _ (by decide)] at e
    rw [hset "mroot" _ (by decide), hset "mcov" _ (by decide)]; exact h.mdead m hm e

/-- The allocator's claim of a file not allocated. -/
theorem Inv.step_fclaim {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (e : s.g "flive" t0 = 0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "flive" t0 1) c')
    (hnew : ∀ t, fstake c' t → fstake (s.cpu k) t ∨ t = t0)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "flive" t0 1, cpu := upd s.cpu k c' } :=
  h.step_flive k c' t0 1 (fun c _ hs => h.stake_live c hs e) (fun e1 => by omega) hloc hglob
    (fun c t hck h2 h3 => by
      rcases hnew t h2 with h4 | rfl
      · exact h.fexcl k c t (Ne.symm hck) h4 h3
      · exact h.stake_live c h3 e) hms hV hF

/-- The free of a file its closer has emptied. -/
theorem Inv.step_ffree {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 : Nat)
    (hst : fstake (s.cpu k) t0) (hz : s.g "frefs" t0 = 0 ∧ s.g "fv" t0 = 0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "flive" t0 0) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "flive" t0 0, cpu := upd s.cpu k c' } :=
  h.step_flive k c' t0 0 (fun c hck hs => h.fexcl k c t0 (Ne.symm hck) hst hs) (fun _ => hz) hloc hglob
    (h.fexcl_mono k c' hfs) hms hV hF

/-- A store to the vnode word of a file the CPU has its stake in: the
vnode count's share moves by the old and the new vnode, against the
CPU's references. -/
theorem Inv.step_fv {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (t0 v : Nat)
    (hst : fstake (s.cpu k) t0) (hb : t0 ≤ NF)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "fv" t0 v) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x + (if v = x then 1 else 0) =
                        (heldV (s.cpu k)).count x + (if s.g "fv" t0 = x then 1 else 0))
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "fv" t0 v, cpu := upd s.cpu k c' } := by
  have hset := set_ne s.g "fv" t0 v
  have hlive := h.stake_live k hst
  refine h.step_gen k c' _ hloc hglob (frame_set (h.fv_unread hst))
    (h.fexcl_mono k c' hfs) (h.mexcl_mono k c' hms) (fun x hx => ?_) (fun t ht => ?_) (fun t ht e => ?_)
    (fun m hm e => ?_)
  · have e := hV x hx
    have e2 := countBelow_set s.g "fv" x t0 v FB (by unfold FB; omega)
    rw [hset "vcnt" _ (by decide), hset "ext" _ (by decide),
      countBelow_set_other s.g "mroot" "fv" (by decide), countBelow_set_other s.g "mcov" "fv" (by decide)]
    omega
  · rw [hset "frefs" _ (by decide), hset "fext" _ (by decide), hF t ht]
  · rw [hset "flive" _ (by decide)] at e
    obtain ⟨e1, e2⟩ := h.fdead t ht e
    refine ⟨by rw [hset "frefs" _ (by decide)]; exact e1, ?_⟩
    have hne : t ≠ t0 := fun et => by subst et; exact hlive e
    simp only [Store.set_def, true_and, hne, ite_false]; exact e2
  · rw [hset "mlive" _ (by decide)] at e
    rw [hset "mroot" _ (by decide), hset "mcov" _ (by decide)]; exact h.mdead m hm e

/-- A store to the allocator's view of a mount no other CPU is
filling. -/
theorem Inv.step_mlive {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (m0 v : Nat)
    (hfr : ∀ c, c ≠ k → mfill (s.cpu c) → (s.cpu c).l "nm" ≠ m0)
    (hz : v = 0 → s.g "mroot" m0 = 0 ∧ s.g "mcov" m0 = 0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "mlive" m0 v) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hmx : ∀ c, c ≠ k → mfill c' → mfill (s.cpu c) → c'.l "nm" = (s.cpu c).l "nm" → False)
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "mlive" m0 v, cpu := upd s.cpu k c' } := by
  have hset := set_ne s.g "mlive" m0 v
  refine h.step_gen k c' _ hloc hglob
    (frame_set (fun c hck hr => by obtain ⟨hm, e⟩ := rd_ml hr; exact hfr c hck hm e.symm))
    (h.fexcl_mono k c' hfs) hmx (fun x hx => ?_) (fun t ht => ?_) (fun t ht e => ?_)
    (fun m hm e => ?_)
  · rw [hset "vcnt" _ (by decide), hset "ext" _ (by decide), countBelow_set_other s.g "fv" "mlive" (by decide),
      countBelow_set_other s.g "mroot" "mlive" (by decide), countBelow_set_other s.g "mcov" "mlive" (by decide),
      hV x hx]
  · rw [hset "frefs" _ (by decide), hset "fext" _ (by decide), hF t ht]
  · rw [hset "flive" _ (by decide)] at e
    rw [hset "frefs" _ (by decide), hset "fv" _ (by decide)]; exact h.fdead t ht e
  · rw [hset "mroot" _ (by decide), hset "mcov" _ (by decide)]
    simp only [Store.set_def, true_and] at e
    split at e
    · rename_i et; subst et; exact hz e
    · exact h.mdead m hm e

/-- The allocator's claim of a mount not allocated. -/
theorem Inv.step_mclaim {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (m0 : Nat)
    (e : s.g "mlive" m0 = 0) (enm : mfill c' → c'.l "nm" = m0)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "mlive" m0 1) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "mlive" m0 1, cpu := upd s.cpu k c' } :=
  h.step_mlive k c' m0 1 (fun c _ hm e1 => (h.glob c).mT hm (e1 ▸ e)) (fun e1 => by omega) hloc hglob hfs
    (fun c _ h1 h2 e1 => (h.glob c).mT h2 (by rw [← e1, enm h1]; exact e)) hV hF

/-- The free of a mount its filesystem refused. -/
theorem Inv.step_mfree {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (m0 : Nat)
    (hm : mfill (s.cpu k)) (em : (s.cpu k).l "nm" = m0) (hp : (s.cpu k).pc ≠ 210)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "mlive" m0 0) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "mlive" m0 0, cpu := upd s.cpu k c' } :=
  h.step_mlive k c' m0 0 (fun c hck hc e1 => h.mexcl k c (Ne.symm hck) hm hc (em.trans e1.symm))
    (fun _ => ⟨em ▸ (h.glob k).mR0 hm, em ▸ (h.glob k).mC0 hm hp⟩) hloc hglob hfs (h.mexcl_mono k c' hms) hV hF

/-- A mount's word no other CPU's clauses read when it is empty and a
CPU is filling the mount: another filler's mount is another, and a
reader that read a vnode there read it of a word that is set. -/
theorem Inv.mroot_unread {s : Sys n} (h : Inv s) {k : Fin n} (hm : mfill (s.cpu k)) :
    ∀ c, c ≠ k → ¬ readsAt (s.cpu c) "mroot" ((s.cpu k).l "nm") := by
  intro c hck hr
  have z := (h.glob k).mR0 hm
  rcases hr with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, hc, e⟩ | ⟨-, hp, hx, e⟩ | ⟨he, -⟩
  · simp at he
  · simp at he
  · exact h.mexcl k c (Ne.symm hck) hm hc e
  · have := (h.glob c).rdR hp hx; rw [← e, z] at this; exact hx this.symm
  · simp at he

theorem Inv.mcov_unread {s : Sys n} (h : Inv s) {k : Fin n} (hm : mfill (s.cpu k)) (hp : (s.cpu k).pc ≠ 210) :
    ∀ c, c ≠ k → ¬ readsAt (s.cpu c) "mcov" ((s.cpu k).l "nm") := by
  intro c hck hr
  have z := (h.glob k).mC0 hm hp
  rcases hr with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, hc, e⟩ | ⟨he, -⟩ | ⟨-, hp, hx, e⟩
  · simp at he
  · simp at he
  · exact h.mexcl k c (Ne.symm hck) hm hc e
  · simp at he
  · have := (h.glob c).rdC hp hx; rw [← e, z] at this; exact hx this.symm

/-- The store of a mount's covered vnode by its filler: the word was
empty, and the reference the CPU took for it is now the word's. -/
theorem Inv.step_mcov {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (m0 v : Nat)
    (hm : mfill (s.cpu k)) (em : (s.cpu k).l "nm" = m0) (hp : (s.cpu k).pc ≠ 210) (hb : m0 ≤ NM)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "mcov" m0 v) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x + (if v = x then 1 else 0) = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "mcov" m0 v, cpu := upd s.cpu k c' } := by
  have hset := set_ne s.g "mcov" m0 v
  have z := (h.glob k).mC0 hm hp
  have lv := (h.glob k).mT hm
  rw [em] at z lv
  refine h.step_gen k c' _ hloc hglob (frame_set (em ▸ h.mcov_unread hm hp))
    (h.fexcl_mono k c' hfs) (h.mexcl_mono k c' hms) (fun x hx => ?_) (fun t ht => ?_) (fun t ht e => ?_)
    (fun m hm' e => ?_)
  · have e := hV x hx
    have e2 := countBelow_set s.g "mcov" x m0 v MB (by unfold MB; omega)
    have z0 : (s.g "mcov" m0 = x) = False := by rw [z]; simp; omega
    simp only [z0, ite_false, Nat.add_zero] at e2
    rw [hset "vcnt" _ (by decide), hset "ext" _ (by decide),
      countBelow_set_other s.g "fv" "mcov" (by decide), countBelow_set_other s.g "mroot" "mcov" (by decide)]
    omega
  · rw [hset "frefs" _ (by decide), hset "fext" _ (by decide), hF t ht]
  · rw [hset "flive" _ (by decide)] at e
    rw [hset "frefs" _ (by decide), hset "fv" _ (by decide)]; exact h.fdead t ht e
  · rw [hset "mlive" _ (by decide)] at e
    obtain ⟨e1, e2⟩ := h.mdead m hm' e
    refine ⟨by rw [hset "mroot" _ (by decide)]; exact e1, ?_⟩
    have hne : m ≠ m0 := fun et => by subst et; exact lv e
    simp only [Store.set_def, true_and, hne, ite_false]; exact e2

/-- The store of a mount's root by its filler: the filesystem's gift
is now the word's. -/
theorem Inv.step_mroot {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (m0 v : Nat)
    (hm : mfill (s.cpu k)) (em : (s.cpu k).l "nm" = m0) (hb : m0 ≤ NM)
    (hloc : LocOK c') (hglob : GlobOK (s.g.set "mroot" m0 v) c')
    (hfs : ∀ t, fstake c' t → fstake (s.cpu k) t)
    (hms : mfill c' → mfill (s.cpu k) ∧ c'.l "nm" = (s.cpu k).l "nm")
    (hV : ∀ x, 1 ≤ x → (heldV c').count x + (if v = x then 1 else 0) = (heldV (s.cpu k)).count x)
    (hF : ∀ t, 1 ≤ t → (heldF c').count t = (heldF (s.cpu k)).count t) :
    Inv { s with g := s.g.set "mroot" m0 v, cpu := upd s.cpu k c' } := by
  have hset := set_ne s.g "mroot" m0 v
  have z := (h.glob k).mR0 hm
  have lv := (h.glob k).mT hm
  rw [em] at z lv
  refine h.step_gen k c' _ hloc hglob (frame_set (em ▸ h.mroot_unread hm))
    (h.fexcl_mono k c' hfs) (h.mexcl_mono k c' hms) (fun x hx => ?_) (fun t ht => ?_) (fun t ht e => ?_)
    (fun m hm' e => ?_)
  · have e := hV x hx
    have e2 := countBelow_set s.g "mroot" x m0 v MB (by unfold MB; omega)
    have z0 : (s.g "mroot" m0 = x) = False := by rw [z]; simp; omega
    simp only [z0, ite_false, Nat.add_zero] at e2
    rw [hset "vcnt" _ (by decide), hset "ext" _ (by decide),
      countBelow_set_other s.g "fv" "mroot" (by decide), countBelow_set_other s.g "mcov" "mroot" (by decide)]
    omega
  · rw [hset "frefs" _ (by decide), hset "fext" _ (by decide), hF t ht]
  · rw [hset "flive" _ (by decide)] at e
    rw [hset "frefs" _ (by decide), hset "fv" _ (by decide)]; exact h.fdead t ht e
  · rw [hset "mlive" _ (by decide)] at e
    obtain ⟨e1, e2⟩ := h.mdead m hm' e
    refine ⟨?_, by rw [hset "mcov" _ (by decide)]; exact e2⟩
    have hne : m ≠ m0 := fun et => by subst et; exact lv e
    simp only [Store.set_def, true_and, hne, ite_false]; exact e1

end Files.Vn
