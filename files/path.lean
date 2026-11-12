-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem

/-!
# files/path.lean

What the path walk reads of a path's text (files/INVARIANTS.md, "Path
walk"): the four readers files/vnode.lean's `vfs_step` and `vfs_walk`
call and, until now, took any answer from. `path_begin` says whether a
path is absolute and skips its leading slashes; `path_component` finds
the next component and says what the walk does with it;
`path_wants_dir` says whether the last component ended in a slash and
named something that is no directory; `step_kind` tells "." and ".."
from a name to look up, and a directory from what is not one. They
were files/vfs.c's, trusted; they parse a string a user program wrote,
and are emitted from here as files/path.c by path_gen.lean.

The model's words: `pbyte` at an address is the byte there (the
path's text, in the calling thread's path buffer, NUL-terminated by
the copy that filled it, syscall/ucopy.lean); `ws_p`, `ws_comp`,
`ws_len` and `ws_end` at `ws` are the walk's cursor (`struct
path_walk`, on vfs_walk's stack); `isdir` at a vnode is whether its
mode says directory (written when the filesystem makes the vnode and
never again); `nmout` and `nlout` are the caller's two results for
the name of a last component whose parent was asked for. An address
is a number; the C has pointers, and an address plus one is the next
byte in both.

The readers take no lock and write nothing shared: every word they
read is the calling thread's own or is written once before any walk.
So their theorems are of one CPU running one of them from its first
instruction to its last (files/path_run.lean): what is read lies
inside the string, and the answer is the one the text determines.
-/

set_option warningAsError true

namespace Files.Path
open Model

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def v (x : String) : Expr := .var x

/-! ## Constants and words -/

def NONE : Expr := .sym "NULL" 0
def SLASH : Expr := .sym "'/'" 47
def DOT : Expr := .sym "'.'" 46
def NUL : Expr := .lit 0
/-- The longest name a directory entry has. -/
def NAME_MAX : Expr := .sym "NAME_MAX" 255

def STEP_NOTDIR : Expr := .sym "STEP_NOTDIR" 0
def STEP_SELF : Expr := .sym "STEP_SELF" 1
def STEP_UP : Expr := .sym "STEP_UP" 2
def STEP_DOWN : Expr := .sym "STEP_DOWN" 3

def PATH_END : Expr := .sym "PATH_END" 0
def PATH_TOOLONG : Expr := .sym "PATH_TOOLONG" 1
def PATH_NOTDIR : Expr := .sym "PATH_NOTDIR" 2
def PATH_LAST : Expr := .sym "PATH_LAST" 3
def PATH_STEP : Expr := .sym "PATH_STEP" 4

/-- The byte at an address. -/
def byteAt (a : Expr) : Ref := Ref.at "pbyte" a
/-- Whether a vnode is a directory. -/
def isdirOf (x : Expr) : Ref := Ref.at "isdir" x
/-- The walk's cursor: where the next component starts; the component
a step looks up, its length, and the address after it. -/
def wsP : Ref := Ref.at "ws_p" (v "ws")
def wsComp : Ref := Ref.at "ws_comp" (v "ws")
def wsLen : Ref := Ref.at "ws_len" (v "ws")
def wsEnd : Ref := Ref.at "ws_end" (v "ws")
/-- The caller's results for a last component's name. -/
def nmOut : Ref := Ref.at "nmout" (v "nmout")
def nlOut : Ref := Ref.at "nlout" (v "nlout")

/-! ## The readers -/

/-- `sk = step_kind(dir, name, len, root)`: what a step from `dir` by
the name of `len` bytes at `name` is: not one (no directory), the
directory itself ("."; ".." at the caller's root), up (".."), or a
name for the filesystem to look up. -/
def stepKindS : Stmt := .block (seqs [
  .load "pd" (isdirOf (v "dir")),
  .ite (.eq (v "pd") (.lit 0)) (seqs [.assign "sk" STEP_NOTDIR, .ret]) .skip,
  .ite (.eq (v "len") (.lit 1))
    (seqs [.load "pb" (byteAt (v "name")),
           .ite (.eq (v "pb") DOT) (seqs [.assign "sk" STEP_SELF, .ret]) .skip])
    .skip,
  .ite (.eq (v "len") (.lit 2))
    (seqs [.load "pb" (byteAt (v "name")),
           .ite (.eq (v "pb") DOT)
             (seqs [.load "pb" (byteAt (.add (v "name") (.lit 1))),
                    .ite (.eq (v "pb") DOT)
                      (seqs [.ite (.eq (v "dir") (v "root")) (.assign "sk" STEP_SELF) (.assign "sk" STEP_UP),
                             .ret])
                      .skip])
             .skip])
    .skip,
  .assign "sk" STEP_DOWN])

/-- `wk = path_begin(ws, path)`: the cursor at the path's first
component, and whether the path is absolute. -/
def pathBeginS : Stmt := .block (seqs [
  .store wsComp (v "path"),
  .store wsLen (.lit 0),
  .store wsEnd (v "path"),
  .assign "pq" (v "path"),
  .load "pb" (byteAt (v "pq")),
  .ite (.ne (v "pb") SLASH) (seqs [.store wsP (v "pq"), .assign "wk" (.lit 0), .ret]) .skip,
  .«while» (.eq (v "pb") SLASH)
    (seqs [.assign "pq" (.add (v "pq") (.lit 1)), .load "pb" (byteAt (v "pq"))]),
  .store wsP (v "pq"),
  .assign "wk" (.lit 1)])

/-- `wk = path_component(ws, cur, want_last, nmout, nlout)`: the next
component. The path is at its end; or what is left is the last
component and the caller wants its parent, `cur`, which must be a
directory (the name goes out through `nmout` and `nlout`); or the
component is longer than a name can be (in a directory; under
anything else there is no name to be too long); or it is a step, the
last or not, and the cursor moves past it and the slashes after it. -/
def pathComponentS : Stmt := .block (seqs [
  .load "pp" wsP,
  .load "pb" (byteAt (v "pp")),
  .ite (.eq (v "pb") NUL)
    (seqs [.ite (.and (.eq (v "want_last") (.lit 0)) (.ne (v "nmout") NONE))
             (seqs [.store nmOut (v "pp"), .store nlOut (.lit 0)]) .skip,
           .assign "wk" PATH_END, .ret])
    .skip,
  .assign "pq" (v "pp"),
  .«while» (.and (.ne (v "pb") NUL) (.ne (v "pb") SLASH))
    (seqs [.assign "pq" (.add (v "pq") (.lit 1)), .load "pb" (byteAt (v "pq"))]),
  .assign "plen" (.sub (v "pq") (v "pp")),
  .ite (.lt NAME_MAX (v "plen"))
    (seqs [.load "pd" (isdirOf (v "cur")),
           .ite (.ne (v "pd") (.lit 0)) (.assign "wk" PATH_TOOLONG) (.assign "wk" PATH_NOTDIR),
           .ret])
    .skip,
  .assign "pn" (v "pq"),
  .«while» (.eq (v "pb") SLASH)
    (seqs [.assign "pn" (.add (v "pn") (.lit 1)), .load "pb" (byteAt (v "pn"))]),
  .ite (.and (.eq (v "pb") NUL) (.eq (v "want_last") (.lit 0)))
    (seqs [.load "pd" (isdirOf (v "cur")),
           .ite (.eq (v "pd") (.lit 0)) (seqs [.assign "wk" PATH_NOTDIR, .ret]) .skip,
           .store nmOut (v "pp"), .store nlOut (v "plen"),
           .assign "wk" PATH_END, .ret])
    .skip,
  .store wsComp (v "pp"),
  .store wsLen (v "plen"),
  .store wsEnd (v "pq"),
  .store wsP (v "pn"),
  .ite (.eq (v "pb") NUL) (.assign "wk" PATH_LAST) (.assign "wk" PATH_STEP)])

/-- `nd = path_wants_dir(ws, w)`: the last component ended in a slash
and what it named is no directory. -/
def pathWantsDirS : Stmt := seqs [
  .load "pq" wsEnd,
  .load "pb" (byteAt (v "pq")),
  .load "pd" (isdirOf (v "w")),
  .ite (.and (.eq (v "pb") SLASH) (.eq (v "pd") (.lit 0))) (.assign "nd" (.lit 1)) (.assign "nd" (.lit 0))]

end Files.Path
