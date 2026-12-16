-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Seq

/-!
# files/resolve.lean

The path calls' get: files/calls.c's `start_dir` and `resolve`
(PLAN.md, F1b's g9, grain c9, by imitation of files/vncall.lean and
files/fdcall.lean), emitted as files/resolve.c by resolve_gen.lean in
place of the hand-written two, with the same names, signatures and
paths:

    uint64_t start_dir(uint64_t dirfd, struct vnode **start)
        *start = NULL;
        if (dirfd == AT_FDCWD) {
            r = 0;                       -- the cwd: vfs_lookup reads it
        } else {
            f = fd_file(dirfd);          -- get: the file, a reference
            if (f == NULL) {
                r = ERR(EBADF);
            } else {
                r = 0;
                v = file_vnode_get(f);   -- get: its vnode, a reference
                if (v == NULL) {
                    r = ERR(ENOTDIR);
                } else {
                    d = cwd_is_dir(v);
                    if (d == 0) {
                        vnode_put(v);    -- not a directory: put
                        r = ERR(ENOTDIR);
                    } else {
                        *start = v;      -- a directory: handed out
                    }
                }
                file_put(f);             -- the file's one put
            }
        }
        return r;

    uint64_t resolve(uint64_t dirfd, uint64_t atflags, struct vnode **out)
        e = resolve_path_empty();
        if (e != 0) {                    -- the empty path
            a = resolve_at_empty(atflags);
            if (a == 0) {
                r = ERR(ENOENT);         -- before dirfd is looked at
            } else if (dirfd == AT_FDCWD) {
                r = vfs_lookup(NULL, resolve_path(), fl, out);    -- the cwd
            } else {
                f = fd_file(dirfd);      -- get: the file, a reference
                if (f == NULL) {
                    r = ERR(EBADF);
                } else {
                    v = file_vnode_get(f);   -- get: its vnode, any type
                    if (v == NULL) {
                        r = ERR(ENOTDIR);    -- no vnode (a pipe): owed
                    } else {
                        r = 0;
                        *out = v;        -- handed out
                    }
                    file_put(f);         -- the file's one put
                }
            }
        } else {
            b = resolve_path_absolute();
            if (b != 0) {                -- absolute: dirfd not looked at
                r = vfs_lookup(NULL, resolve_path(), fl, out);
            } else {                     -- the lookup, then the start put
                r = start_dir(dirfd, &start);
                if (r == 0) {
                    r = vfs_lookup(start, resolve_path(), fl, out);
                    if (start != NULL) { vnode_put(start); }
                }
            }
        }
        return r;

where `fl` is `resolve_follows(atflags)`, written in each lookup's
call: whether a symbolic link that is the path's last component is
followed, which is AT_SYMLINK_NOFOLLOW's absence (grain F4f, PLAN.md;
resolve_prims.h). The callers say which they want through atflags:
stat and faccessat pass theirs (lstat and newfstatat's
AT_SYMLINK_NOFOLLOW come from the dispatcher), readlinkat passes
AT_SYMLINK_NOFOLLOW, and openat passes it for O_NOFOLLOW or an
exclusive create (files/opencall.lean). The model's lookup answers
anything for either flag. The choice of flag is program text,
pinned by `calls_eq`, not a fact about the answer; that the walk
follows as the flag says is files/vnode.lean's walk (F4d), trusted
in vfs.c's lookups.

The hand-written C returned early where this one branches; the paths
and their errnos were the same until grain c14 (PLAN.md, F1b's g9),
which makes resolve match Linux 6.12 where c9 saw it differ, one
difference at a time: an empty path without AT_EMPTY_PATH is ENOENT
before dirfd is looked at, as Linux's getname refuses it (the
hand-written C answered EBADF or ENOTDIR for a bad dirfd first); an
empty path with AT_EMPTY_PATH and AT_FDCWD names the working
directory, as vfs_lookup's walk of the empty path from no start does
(ENOENT before); an empty path with AT_EMPTY_PATH on a descriptor
names that descriptor's own vnode whatever its type (start_dir
refused a non-directory with ENOTDIR), so that branch gets the file
and its vnode itself and start_dir is not called. A descriptor with no
vnode (a pipe) stays ENOTDIR, where Linux names the pipe: resolve
answers a vnode, and its callers stat a vnode, not a file (files/
calls.c's stat_of has the arm, for fstat); that is owed to a caller
that takes a file. An absolute path does not look at dirfd (Linux's
path_init starts at the root without it): the lookup from no start,
whose walk restarts at the root at the leading '/' (EBADF or ENOTDIR
for a bad dirfd before).
readlinkat, which passes no AT_EMPTY_PATH, is the one caller this
does not fit: Linux looks at its dirfd first (EBADF for a bad one) and
answers ENOENT after; resolve cannot tell it from openat, so that is
the caller's (syscall/ABI.md). The hand-written C's `IS_ERR(r)` after
start_dir is `r != 0` here: start_dir answers 0 or ERR(EBADF) or ERR(ENOTDIR)
(`start_dir_tr`'s `r`), and resolve's own proof runs start_dir's text
inlined, so that is a theorem, not a reading. `*start = ...` and
`*out = start` are printed as call texts whose model bodies assign the
local that names what the pointer receives (`start`, `rout`), as
files/vnode.lean's walk prints `*out = cur`; in resolve the local
`start` is the one whose address it passes, so the model's one
namespace is the C's aliasing.

## The model

Each primitive is a `call` whose text is printed and whose body the
proof runs (model/Seq.lean). A body reads its answer from a word of
its own that the program never writes, and the theorems are stated
for every memory, so they hold whatever each primitive answers:

* `fd_file(dirfd)`: the word `afile` at `dirfd`, the file (NULL or
  not); a file comes with one reference, the ghost `fgets`.
* `file_vnode_get(f)`: `afv` at the file, the vnode (NULL or not); a
  vnode comes with one reference, the ghost `vgets`.
* `cwd_is_dir(v)` (files/cwdcall_prims.h's, reused): `adir` at the vnode.
* `resolve_path_empty()`: the scalar `apempty` (its word 0);
  `resolve_path_absolute()`: the scalar `apabs`;
  `resolve_at_empty(atflags)`: `aflag` at `atflags`.
* `vfs_lookup(start, resolve_path(), fl, out)`: `alkr` at the start,
  the error or 0, and on 0 `alkv` at the start, the vnode stored to
  `*out` with one reference for the caller (the ghost `lgets`); on an
  error `*out` is left as it was (vfs_walk stores it only on 0).
* `file_put(f)`: `fputs` and `putf`; `vnode_put(x)`: `vputs` and
  `putv`. Handing out: `*start = v` counts `sout`, `*out = start`
  counts `hand`.

## What is proved

`start_dir_tr`: from every memory, with the ghosts at zero, start_dir
runs to (`SDPost`) its result and start errno for errno (`sdR`,
`sdV`: 0 and no start for AT_FDCWD; EBADF with no file; ENOTDIR with a
file that has no vnode or whose vnode is not a directory; else 0 and
the directory), the file got put exactly once (and that file), the
vnode got handed out through `*start` or put, exactly one of the two
(`vputs + sout = vgets`, the put of that vnode), memory as it was.

`resolve_tr`: from every memory, with the ghosts at zero, resolve
runs to (`RPost`) its result errno for errno (`resR`: for the empty
path, ENOENT without AT_EMPTY_PATH, else for AT_FDCWD the lookup's
answer (the cwd's), else EBADF with no file, ENOTDIR with no vnode,
and 0 with the descriptor's vnode; for an absolute path the lookup's
answer from no start; for any other, start_dir's error, else the
lookup's answer from the start), the file got (start_dir's or the
empty path's) put exactly once when the call asks for the dirfd at
all (`asks`), the vnode got, when there is one, handed out through
`*out` or put, exactly one of the two (`vputs + hand = vgets`), and
the result a vnode with a reference (the descriptor's or the
lookup's, one of the two, in `*out`) when it is 0, an error with no vnode and `*out`
untouched when it is not. `calls_eq`: the calls the two texts make,
in order, and no other.

As c1's and c5's, the reference theorems are the balance on the
program's own runs; the link to files/fdg.lean's and files/vnode.lean's
invariants is the larger model's (grain c10's kind) and is not
claimed. vfs_lookup's own references are grains g7 and g8's.

What is assumed beyond the model: the primitives' contracts
(resolve_prims.h; calls.c, trusted: fd_file, cwd_is_dir, the path
buffer's tests and the buffer; vfs.c, trusted: vfs_lookup);
file_vnode_get, file_put and vnode_put are files/vnode.c's (emitted).
The arguments are uint64_t in C and naturals here; no arithmetic is
done on them.
-/

set_option warningAsError true
/- The two triples close every branch with one simp set that names
each branch's case hypotheses, unused in the branches that do not
split on them (HACKING.md, "Rules that follow": the generic closer's
exception). -/
set_option linter.unusedSimpArgs false

namespace Files.Resolve
open Model Model.Seq

def v (x : String) : Expr := .var x
def NONE : Expr := .sym "NULL" 0
def one (x : String) : Stmt := .ghost (.assign x (.add (v x) (.lit 1)))

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def B : Bounds := fun _ _ => none

def atFdcwd : Nat := 2 ^ 64 - 100
def eBADF : Nat := 2 ^ 64 - 9
def eNOTDIR : Nat := 2 ^ 64 - 20
def eNOENT : Nat := 2 ^ 64 - 2

/-! ## The primitives' bodies, as the proof runs them -/

def fileGetBody : Stmt :=
  .seq (.load "f" (Ref.at "afile" (v "dirfd"))) (.ite (.ne (v "f") NONE) (one "fgets") .skip)
def vnGetBody : Stmt :=
  .seq (.load "v" (Ref.at "afv" (v "f"))) (.ite (.ne (v "v") NONE) (one "vgets") .skip)
def dirBody : Stmt := .load "d" (Ref.at "adir" (v "v"))
def filePutBody : Stmt := .seq (one "fputs") (.ghost (.assign "putf" (v "f")))
def putBody (x : String) : Stmt := .seq (one "vputs") (.ghost (.assign "putv" (v x)))
def lookupBody : Stmt :=
  .seq (.load "r" (Ref.at "alkr" (v "start")))
    (.ite (.eq (v "r") (.lit 0)) (.seq (.load "rout" (Ref.at "alkv" (v "start"))) (one "lgets"))
      .skip)

/-! ## The two programs -/

def startDirS : Stmt :=
  seqs [
    .call "*start = NULL" (.assign "start" NONE),
    .ite (.eq (v "dirfd") (.sym "AT_FDCWD" atFdcwd)) (.assign "r" (.lit 0))
      (seqs [
        .call "f = fd_file(dirfd)" fileGetBody,
        .ite (.eq (v "f") NONE) (.assign "r" (.sym "ERR(EBADF)" eBADF))
          (seqs [
            .assign "r" (.lit 0),
            .call "v = file_vnode_get(f)" vnGetBody,
            .ite (.eq (v "v") NONE) (.assign "r" (.sym "ERR(ENOTDIR)" eNOTDIR))
              (seqs [
                .call "d = cwd_is_dir(v)" dirBody,
                .ite (.eq (v "d") (.lit 0))
                  (seqs [.call "vnode_put(v)" (putBody "v"),
                         .assign "r" (.sym "ERR(ENOTDIR)" eNOTDIR)])
                  (.call "*start = v" (.seq (.assign "start" (v "v")) (one "sout")))]),
            .call "file_put(f)" filePutBody])])]

def putStart : Stmt :=
  .ite (.ne (v "start") NONE) (.call "vnode_put(start)" (putBody "start")) .skip

/-- The lookups' texts. The follow flag is `resolve_follows(atflags)`:
whether a symbolic link that is the last component is followed. -/
def lookCall : String := "r = vfs_lookup(start, resolve_path(), resolve_follows(atflags), out)"
def lookNullCall : String := "r = vfs_lookup(NULL, resolve_path(), resolve_follows(atflags), out)"

def lookup : Stmt := .call lookCall lookupBody

/-- The lookup from no start: the empty path from it is the cwd. -/
def lookupNull : Stmt :=
  .call lookNullCall
    (.seq (.load "r" (Ref.at "alkr" NONE))
      (.ite (.eq (v "r") (.lit 0)) (.seq (.load "rout" (Ref.at "alkv" NONE)) (one "lgets")) .skip))

/-- The empty path with AT_EMPTY_PATH on a descriptor: the descriptor's
own vnode, whatever its type, handed out through `*out`. A file with
no vnode (a pipe) is ENOTDIR still: resolve answers a vnode, and the
stat of such a file is stat_of's other arm, which wants the file. -/
def ownS : Stmt :=
  seqs [
    .call "f = fd_file(dirfd)" fileGetBody,
    .ite (.eq (v "f") NONE) (.assign "r" (.sym "ERR(EBADF)" eBADF))
      (seqs [
        .call "v = file_vnode_get(f)" vnGetBody,
        .ite (.eq (v "v") NONE) (.assign "r" (.sym "ERR(ENOTDIR)" eNOTDIR))
          (seqs [.assign "r" (.lit 0),
                 .call "*out = v" (.seq (.assign "rout" (v "v")) (one "hand"))]),
        .call "file_put(f)" filePutBody])]

def resolveS : Stmt :=
  seqs [
    .call "e = resolve_path_empty()" (.load "e" (Ref.scalar "apempty")),
    .ite (.ne (v "e") (.lit 0))
      (seqs [
        .call "a = resolve_at_empty(atflags)" (.load "a" (Ref.at "aflag" (v "atflags"))),
        .ite (.eq (v "a") (.lit 0)) (.assign "r" (.sym "ERR(ENOENT)" eNOENT))
          (.ite (.eq (v "dirfd") (.sym "AT_FDCWD" atFdcwd)) lookupNull ownS)])
      (seqs [
        .call "b = resolve_path_absolute()" (.load "b" (Ref.scalar "apabs")),
        .ite (.ne (v "b") (.lit 0)) lookupNull
          (seqs [
            .call "r = start_dir(dirfd, &start)" startDirS,
            .ite (.eq (v "r") (.lit 0)) (seqs [lookup, putStart]) .skip])])]

/-! ## What a run ends in -/

/-- The ghosts at zero, at entry. -/
def Start (l : Loc) : Prop :=
  l "fgets" = 0 ∧ l "fputs" = 0 ∧ l "vgets" = 0 ∧ l "vputs" = 0 ∧ l "sout" = 0 ∧
    l "hand" = 0 ∧ l "lgets" = 0

/-- The file the dirfd names, and that file's vnode, as answered. -/
def fileOf (g : Store) (l : Loc) : Nat := g "afile" (l "dirfd")
def vnOf (g : Store) (l : Loc) : Nat := g "afv" (fileOf g l)

/-- start_dir's result, errno for errno. -/
def sdR (g : Store) (l : Loc) : Nat :=
  if l "dirfd" = atFdcwd then 0
  else if fileOf g l = 0 then eBADF
  else if vnOf g l = 0 then eNOTDIR
  else if g "adir" (vnOf g l) = 0 then eNOTDIR
  else 0

/-- The start it hands out: none for AT_FDCWD or on an error, else the
directory. -/
def sdV (g : Store) (l : Loc) : Nat :=
  if l "dirfd" = atFdcwd then 0
  else if fileOf g l = 0 then 0
  else if vnOf g l = 0 then 0
  else if g "adir" (vnOf g l) = 0 then 0
  else vnOf g l

/-- Whether a file was got, and whether a vnode was. -/
abbrev gotFile (g : Store) (l : Loc) : Prop := l "dirfd" ≠ atFdcwd ∧ fileOf g l ≠ 0
abbrev gotVn (g : Store) (l : Loc) : Prop := gotFile g l ∧ vnOf g l ≠ 0

structure SDPost (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  r : l "r" = sdR g0 l0
  start : l "start" = sdV g0 l0
  /-- One file reference got exactly when a file was answered. -/
  fgets : l "fgets" = if gotFile g0 l0 then 1 else 0
  /-- Put exactly as often as got, and the put is of that file. -/
  fputs : l "fputs" = l "fgets"
  putf : l "fgets" ≠ 0 → l "putf" = fileOf g0 l0
  /-- One vnode reference got exactly when the file had a vnode. -/
  vgets : l "vgets" = if gotVn g0 l0 then 1 else 0
  /-- The vnode got is handed out or put, exactly one of the two. -/
  vbal : l "vputs" + l "sout" = l "vgets"
  sout : l "sout" = if sdV g0 l0 ≠ 0 then 1 else 0
  putv : l "vputs" ≠ 0 → l "putv" = vnOf g0 l0

variable {id : Nat}

theorem start_dir_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id startDirS.size (fun g l => g = g0 ∧ l = l0) startDirS (SDPost g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hfg, hfp, hvg, hvp, hso, -, -⟩ := h0
    simp only [startDirS, seqs, fileGetBody, vnGetBody, dirBody, filePutBody, putBody, one, wp,
      v, NONE, Ref.at, Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq,
      ite_true, ite_false, true_and]
    by_cases hc : l "dirfd" = atFdcwd <;>
    by_cases hf : g "afile" (l "dirfd") = 0 <;>
    by_cases hv : g "afv" (g "afile" (l "dirfd")) = 0 <;>
    by_cases hd : g "adir" (g "afv" (g "afile" (l "dirfd"))) = 0 <;>
    simp [hc, hf, hv, hd, hfg, hfp, hvg, hvp, hso] <;>
    constructor <;>
    simp [sdR, sdV, gotFile, gotVn, fileOf, vnOf, hc, hf, hv, hd, hfg, hfp, hvg, hvp, hso])

/-- Whether the call asks for the dirfd at all: not for an empty path
without AT_EMPTY_PATH. -/
abbrev asks (g : Store) (l : Loc) : Prop :=
  if g "apempty" 0 = 0 then g "apabs" 0 = 0 else g "aflag" (l "atflags") ≠ 0

/-- The start the lookup walks from: none for an absolute path. -/
def lkStart (g : Store) (l : Loc) : Nat :=
  if g "apempty" 0 = 0 ∧ g "apabs" 0 ≠ 0 then 0 else sdV g l

/-- resolve's result, errno for errno. -/
def resR (g : Store) (l : Loc) : Nat :=
  if g "apempty" 0 ≠ 0 then
    (if g "aflag" (l "atflags") = 0 then eNOENT
     else if l "dirfd" = atFdcwd then g "alkr" 0
     else if fileOf g l = 0 then eBADF
     else if vnOf g l = 0 then eNOTDIR else 0)
  else if g "apabs" 0 ≠ 0 then g "alkr" 0
  else if sdR g l ≠ 0 then sdR g l
  else g "alkr" (sdV g l)

structure RPost (g0 : Store) (l0 : Loc) (g : Store) (l : Loc) : Prop where
  mem : g = g0
  r : l "r" = resR g0 l0
  /-- The file got (start_dir's, or the empty path's), put exactly once. -/
  fgets : l "fgets" = if gotFile g0 l0 ∧ asks g0 l0 then 1 else 0
  fputs : l "fputs" = l "fgets"
  /-- The vnode got, when there is one, handed out through `*out` or
  put, exactly one of the two, and the put is of it. -/
  vgets : l "vgets" = if gotVn g0 l0 ∧ asks g0 l0 then 1 else 0
  vbal : l "vputs" + l "hand" = l "vgets"
  putv : l "vputs" ≠ 0 → l "putv" = vnOf g0 l0
  /-- A result of 0: a vnode with a reference in `*out`, the
  descriptor's or the lookup's, one of the two. -/
  ok : l "r" = 0 → l "hand" + l "lgets" = 1
  handOut : l "hand" ≠ 0 → l "rout" = vnOf g0 l0 ∧ vnOf g0 l0 ≠ 0
  lookOut : l "lgets" ≠ 0 → l "rout" = g0 "alkv" (lkStart g0 l0)
  /-- An error: no vnode, and `*out` as it was. -/
  err : l "r" ≠ 0 → l "hand" = 0 ∧ l "lgets" = 0 ∧ l "rout" = l0 "rout"

private theorem errs_ne :
    eBADF ≠ 0 ∧ eNOTDIR ≠ 0 ∧ eNOENT ≠ 0 := by decide

theorem resolve_tr (g0 : Store) (l0 : Loc) (h0 : Start l0) :
    Tr B id resolveS.size (fun g l => g = g0 ∧ l = l0) resolveS (RPost g0 l0) :=
  Tr.wp (fun g l ⟨hg, hl⟩ => by
    subst hg hl
    obtain ⟨hfg, hfp, hvg, hvp, hso, hha, hlg⟩ := h0
    obtain ⟨hb, hn, he⟩ := errs_ne
    simp only [resolveS, startDirS, putStart, lookup, lookupNull, ownS, seqs, fileGetBody,
      vnGetBody, dirBody, filePutBody, putBody, lookupBody, one, wp, v, NONE, Ref.at, Ref.scalar,
      Ref.eval, Expr.eval, Cond.eval, inB, B, upd_apply, String.reduceEq, ite_true, ite_false,
      true_and]
    -- split only where the run branches, so the leaves stay few
    by_cases hp : g "apempty" 0 = 0
    · -- an absolute path: the lookup from no start, dirfd not looked at
      by_cases hab : g "apabs" 0 ≠ 0
      · by_cases hk0 : g "alkr" 0 = 0 <;>
        simp [hp, hab, hk0, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg] <;> constructor <;>
          simp [resR, sdR, sdV, asks, lkStart, gotFile, gotVn, fileOf, vnOf, hp, hab, hk0, hb, hn,
            he, hfg, hfp, hvg, hvp, hso, hha, hlg]
      simp only [ne_eq, Decidable.not_not] at hab
      by_cases hc : l "dirfd" = atFdcwd
      · by_cases hk0 : g "alkr" 0 = 0 <;>
        simp [hp, hab, hc, hk0, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg] <;> constructor <;>
          simp [resR, sdR, sdV, asks, lkStart, gotFile, gotVn, fileOf, vnOf, hp, hab, hc, hk0, hb,
            hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg]
      by_cases hf : g "afile" (l "dirfd") = 0
      · simp [hp, hab, hc, hf, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg] <;> constructor <;>
          simp [resR, sdR, sdV, asks, lkStart, gotFile, gotVn, fileOf, vnOf, hp, hab, hc, hf, hb,
            hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg]
      by_cases hv : g "afv" (g "afile" (l "dirfd")) = 0
      · simp [hp, hab, hc, hf, hv, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg] <;>
          constructor <;>
          simp [resR, sdR, sdV, asks, lkStart, gotFile, gotVn, fileOf, vnOf, hp, hab, hc, hf, hv,
            hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg]
      by_cases hd : g "adir" (g "afv" (g "afile" (l "dirfd"))) = 0
      · simp [hp, hab, hc, hf, hv, hd, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg] <;>
          constructor <;>
          simp [resR, sdR, sdV, asks, lkStart, gotFile, gotVn, fileOf, vnOf, hp, hab, hc, hf, hv,
            hd, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg]
      by_cases hk : g "alkr" (g "afv" (g "afile" (l "dirfd"))) = 0 <;>
      simp [hp, hab, hc, hf, hv, hd, hk, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg] <;>
        constructor <;>
        simp [resR, sdR, sdV, asks, lkStart, gotFile, gotVn, fileOf, vnOf, hp, hab, hc, hf, hv, hd,
          hk, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg]
    by_cases ha : g "aflag" (l "atflags") = 0
    · simp [hp, ha, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg] <;> constructor <;>
        simp [resR, sdR, sdV, asks, lkStart, gotFile, gotVn, fileOf, vnOf, hp, ha, hb, hn, he, hfg,
          hfp, hvg, hvp, hso, hha, hlg]
    by_cases hc : l "dirfd" = atFdcwd
    · by_cases hk0 : g "alkr" 0 = 0 <;>
      simp [hp, ha, hc, hk0, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg] <;> constructor <;>
        simp [resR, sdR, sdV, asks, lkStart, gotFile, gotVn, fileOf, vnOf, hp, ha, hc, hk0, hb, hn,
          he, hfg, hfp, hvg, hvp, hso, hha, hlg]
    -- the descriptor's own vnode: start_dir is not run, so no directory test
    by_cases hf : g "afile" (l "dirfd") = 0 <;>
    by_cases hv : g "afv" (g "afile" (l "dirfd")) = 0 <;>
    simp [hp, ha, hc, hf, hv, hb, hn, he, hfg, hfp, hvg, hvp, hso, hha, hlg] <;>
      constructor <;>
      simp [resR, sdR, sdV, asks, lkStart, gotFile, gotVn, fileOf, vnOf, hp, ha, hc, hf, hv, hb, hn,
        he, hfg, hfp, hvg, hvp, hso, hha, hlg])

/-- The calls a statement's text makes, in order (a call's body is
the model of its callee and is not the caller's text). -/
def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

/-- The calls of the two, as the C has them: start_dir's one get of a
file and its one put, the vnode's get and its put or hand-out; resolve's
start_dir, the two tests, the hand-out, the lookup and the start's put. -/
theorem calls_eq :
    callTexts startDirS = ["*start = NULL", "f = fd_file(dirfd)", "v = file_vnode_get(f)",
      "d = cwd_is_dir(v)", "vnode_put(v)", "*start = v", "file_put(f)"] ∧
    callTexts resolveS = ["e = resolve_path_empty()", "a = resolve_at_empty(atflags)",
      "r = vfs_lookup(NULL, resolve_path(), resolve_follows(atflags), out)",
      "f = fd_file(dirfd)", "v = file_vnode_get(f)", "*out = v", "file_put(f)",
      "b = resolve_path_absolute()",
      "r = vfs_lookup(NULL, resolve_path(), resolve_follows(atflags), out)",
      "r = start_dir(dirfd, &start)",
      "r = vfs_lookup(start, resolve_path(), resolve_follows(atflags), out)",
      "vnode_put(start)"] := by
  decide

/-- info: 'Files.Resolve.resolve_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resolve_tr

/-- info: 'Files.Resolve.calls_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms calls_eq

end Files.Resolve
