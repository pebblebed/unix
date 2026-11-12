-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode
import files.naming
import files.alone
import files.mtab

/-!
# files/walk.lean

vnode.c's walk with the bodies it calls: the program whose result
files/walk_inv.lean proves is what the path names.

`walkW` is files/vnode.lean's `walkS`, the statement `vfs_walk` and
`vfs_step` are printed from, with changes that the printer does not
see (walk_inv.lean, `same_text`): each call of a reader of the path's
text has files/path.lean's statement for its body, and each call of a
reader of the mount table files/mtab.lean's, where vnode.lean's model
takes any answer; the call of `vfs_step` loads its two arguments
`ws.comp` and `ws.len` into the callee's `name` and `len`, and the
call of `mount_covering(w)` its argument into the callee's `v`; and
the two errors the walk itself answers have their values
(vnode.lean's proof needs only that they are not zero). The
filesystem's lookup stays a choice: that it answers as a function is
the hypothesis of the theorem (walk_inv.lean, `Fair`).

`test` is a CPU walking forever. `start`, `root`, `path`,
`want_last`, `nmout`, `nlout` and `ws` are assigned by nothing: they
are whatever the CPU began with, so a theorem of this program is a
theorem of every call.
-/

set_option warningAsError true

namespace Files.Walk
open Model

def ENOTDIR : Nat := 20
def ENAMETOOLONG : Nat := 36

def syE : Expr → Expr
  | .sym n v => if n = "ERR(ENOTDIR)" then .sym n ENOTDIR
                else if n = "ERR(ENAMETOOLONG)" then .sym n ENAMETOOLONG else .sym n v
  | e => e

/-- The reader a call's text names. -/
def readerOf (txt : String) : Option Stmt :=
  if txt.startsWith "wk = path_begin(" then some Path.pathBeginS
  else if txt.startsWith "wk = path_component(" then some Path.pathComponentS
  else if txt.startsWith "nd = path_wants_dir(" then some Path.pathWantsDirS
  else if txt.startsWith "sk = step_kind(" then some Path.stepKindS
  else if txt.startsWith "m = mount_rooted_at(" then some Mtab.rootedS
  else if txt.startsWith "m = mount_covering(" then some (.seq (.assign "v" (.var "w")) Mtab.coveringS)
  else none

def relink : Stmt → Stmt
  | .seq a b => .seq (relink a) (relink b)
  | .assign x e => .assign x (syE e)
  | .ite c t e => .ite c (relink t) (relink e)
  | .«while» c b => .«while» c (relink b)
  | .call txt b =>
    match readerOf txt with
    | some s => .call txt s
    | none =>
      if txt.startsWith "r = vfs_step(" then
        .call txt (.seq (.load "name" Path.wsComp) (.seq (.load "len" Path.wsLen) (relink b)))
      else .call txt (relink b)
  | .ghost b => .ghost (relink b)
  | .block b => .block (relink b)
  | s => s

def walkW : Stmt := relink Vn.walkS

def test : Stmt :=
  .«while» .tt (.call "r = vfs_walk(start, root, path, want_last, &w, name, namelen)" walkW)

def prog : List Instr := compile test 0

/-- The program, as a list (the form the proofs open). -/
def progL : List Instr :=
  [ .br (.tt) 272,
    .assign "cur" (.var "start"),
    .store { name := "ws_comp", idx := some (.var "ws") } (.var "path"),
    .store { name := "ws_len", idx := some (.var "ws") } (.lit 0),
    .store { name := "ws_end", idx := some (.var "ws") } (.var "path"),
    .assign "pq" (.var "path"),
    .load "pb" { name := "pbyte", idx := some (.var "pq") },
    .br (.ne (.var "pb") (.sym "'/'" 47)) 12,
    .store { name := "ws_p", idx := some (.var "ws") } (.var "pq"),
    .assign "wk" (.lit 0),
    .jmp 18,
    .jmp 12,
    .br (.eq (.var "pb") (.sym "'/'" 47)) 16,
    .assign "pq" (.add (.var "pq") (.lit 1)),
    .load "pb" { name := "pbyte", idx := some (.var "pq") },
    .jmp 12,
    .store { name := "ws_p", idx := some (.var "ws") } (.var "pq"),
    .assign "wk" (.lit 1),
    .br (.ne (.var "wk") (.lit 0)) 31,
    .load "ov" { name := "vcnt", idx := some (.var "cur") },
    .cas "sn" { name := "vcnt", idx := some (.var "cur") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 25,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "cur") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 21,
    .br (.eq (.var "ov") (.lit 1)) 28,
    .prim "vnode_release(cur)",
    .jmp 28,
    .fetchAdd "_" { name := "vcnt", idx := some (.var "root") } (.lit 1),
    .assign "cur" (.var "root"),
    .jmp 31,
    .br (.tt) 271,
    .load "pp" { name := "ws_p", idx := some (.var "ws") },
    .load "pb" { name := "pbyte", idx := some (.var "pp") },
    .br (.eq (.var "pb") (.lit 0)) 42,
    .br (.and (.eq (.var "want_last") (.lit 0)) (.ne (.var "nmout") (.sym "NULL" 0))) 39,
    .store { name := "nmout", idx := some (.var "nmout") } (.var "pp"),
    .store { name := "nlout", idx := some (.var "nlout") } (.lit 0),
    .jmp 39,
    .assign "wk" (.sym "PATH_END" 0),
    .jmp 80,
    .jmp 42,
    .assign "pq" (.var "pp"),
    .br (.and (.ne (.var "pb") (.lit 0)) (.ne (.var "pb") (.sym "'/'" 47))) 47,
    .assign "pq" (.add (.var "pq") (.lit 1)),
    .load "pb" { name := "pbyte", idx := some (.var "pq") },
    .jmp 43,
    .assign "plen" (.sub (.var "pq") (.var "pp")),
    .br (.lt (.sym "NAME_MAX" 255) (.var "plen")) 56,
    .load "pd" { name := "isdir", idx := some (.var "cur") },
    .br (.ne (.var "pd") (.lit 0)) 53,
    .assign "wk" (.sym "PATH_TOOLONG" 1),
    .jmp 54,
    .assign "wk" (.sym "PATH_NOTDIR" 2),
    .jmp 80,
    .jmp 56,
    .assign "pn" (.var "pq"),
    .br (.eq (.var "pb") (.sym "'/'" 47)) 61,
    .assign "pn" (.add (.var "pn") (.lit 1)),
    .load "pb" { name := "pbyte", idx := some (.var "pn") },
    .jmp 57,
    .br (.and (.eq (.var "pb") (.lit 0)) (.eq (.var "want_last") (.lit 0))) 72,
    .load "pd" { name := "isdir", idx := some (.var "cur") },
    .br (.eq (.var "pd") (.lit 0)) 67,
    .assign "wk" (.sym "PATH_NOTDIR" 2),
    .jmp 80,
    .jmp 67,
    .store { name := "nmout", idx := some (.var "nmout") } (.var "pp"),
    .store { name := "nlout", idx := some (.var "nlout") } (.var "plen"),
    .assign "wk" (.sym "PATH_END" 0),
    .jmp 80,
    .jmp 72,
    .store { name := "ws_comp", idx := some (.var "ws") } (.var "pp"),
    .store { name := "ws_len", idx := some (.var "ws") } (.var "plen"),
    .store { name := "ws_end", idx := some (.var "ws") } (.var "pq"),
    .store { name := "ws_p", idx := some (.var "ws") } (.var "pn"),
    .br (.eq (.var "pb") (.lit 0)) 79,
    .assign "wk" (.sym "PATH_LAST" 3),
    .jmp 80,
    .assign "wk" (.sym "PATH_STEP" 4),
    .br (.eq (.var "wk") (.sym "PATH_END" 0)) 85,
    .assign "w" (.var "cur"),
    .assign "r" (.lit 0),
    .jmp 271,
    .jmp 85,
    .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 98,
    .load "ov" { name := "vcnt", idx := some (.var "cur") },
    .cas "sn" { name := "vcnt", idx := some (.var "cur") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 92,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "cur") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 88,
    .br (.eq (.var "ov") (.lit 1)) 95,
    .prim "vnode_release(cur)",
    .jmp 95,
    .assign "r" (.sym "ERR(ENAMETOOLONG)" 36),
    .jmp 271,
    .jmp 98,
    .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 111,
    .load "ov" { name := "vcnt", idx := some (.var "cur") },
    .cas "sn" { name := "vcnt", idx := some (.var "cur") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 105,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "cur") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 101,
    .br (.eq (.var "ov") (.lit 1)) 108,
    .prim "vnode_release(cur)",
    .jmp 108,
    .assign "r" (.sym "ERR(ENOTDIR)" 20),
    .jmp 271,
    .jmp 111,
    .load "name" { name := "ws_comp", idx := some (.var "ws") },
    .load "len" { name := "ws_len", idx := some (.var "ws") },
    .assign "dir" (.var "cur"),
    .load "pd" { name := "isdir", idx := some (.var "dir") },
    .br (.eq (.var "pd") (.lit 0)) 119,
    .assign "sk" (.sym "STEP_NOTDIR" 0),
    .jmp 140,
    .jmp 119,
    .br (.eq (.var "len") (.lit 1)) 126,
    .load "pb" { name := "pbyte", idx := some (.var "name") },
    .br (.eq (.var "pb") (.sym "'.'" 46)) 125,
    .assign "sk" (.sym "STEP_SELF" 1),
    .jmp 140,
    .jmp 125,
    .jmp 126,
    .br (.eq (.var "len") (.lit 2)) 139,
    .load "pb" { name := "pbyte", idx := some (.var "name") },
    .br (.eq (.var "pb") (.sym "'.'" 46)) 138,
    .load "pb" { name := "pbyte", idx := some (.add (.var "name") (.lit 1)) },
    .br (.eq (.var "pb") (.sym "'.'" 46)) 137,
    .br (.eq (.var "dir") (.var "root")) 134,
    .assign "sk" (.sym "STEP_SELF" 1),
    .jmp 135,
    .assign "sk" (.sym "STEP_UP" 2),
    .jmp 140,
    .jmp 137,
    .jmp 138,
    .jmp 139,
    .assign "sk" (.sym "STEP_DOWN" 3),
    .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 153,
    .load "ov" { name := "vcnt", idx := some (.var "dir") },
    .cas "sn" { name := "vcnt", idx := some (.var "dir") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 147,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "dir") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 143,
    .br (.eq (.var "ov") (.lit 1)) 150,
    .prim "vnode_release(dir)",
    .jmp 150,
    .assign "r" (.sym "ERR(ENOTDIR)" 20),
    .jmp 243,
    .jmp 153,
    .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 158,
    .assign "w" (.var "dir"),
    .assign "r" (.lit 0),
    .jmp 243,
    .jmp 158,
    .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 194,
    .load "m" { name := "vmnt", idx := some (.var "dir") },
    .br (.ne (.var "m") (.sym "NULL" 0)) 166,
    .load "x" { name := "mroot", idx := some (.var "m") },
    .br (.ne (.var "x") (.var "dir")) 165,
    .assign "m" (.sym "NULL" 0),
    .jmp 165,
    .jmp 166,
    .br (.ne (.var "m") (.sym "NULL" 0)) 193,
    .load "x" { name := "mcov", idx := some (.var "m") },
    .br (.ne (.var "x") (.sym "NULL" 0)) 171,
    .fetchAdd "_" { name := "vcnt", idx := some (.var "x") } (.lit 1),
    .jmp 171,
    .assign "c" (.var "x"),
    .br (.ne (.var "c") (.sym "NULL" 0)) 191,
    .load "ov" { name := "vcnt", idx := some (.var "dir") },
    .cas "sn" { name := "vcnt", idx := some (.var "dir") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 179,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "dir") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 175,
    .br (.eq (.var "ov") (.lit 1)) 182,
    .prim "vnode_release(dir)",
    .jmp 182,
    .assign "dir" (.var "c"),
    .load "m" { name := "vmnt", idx := some (.var "dir") },
    .br (.ne (.var "m") (.sym "NULL" 0)) 190,
    .load "x" { name := "mroot", idx := some (.var "m") },
    .br (.ne (.var "x") (.var "dir")) 189,
    .assign "m" (.sym "NULL" 0),
    .jmp 189,
    .jmp 190,
    .jmp 192,
    .assign "m" (.sym "NULL" 0),
    .jmp 166,
    .jmp 194,
    .choose "w" (.lit 4),
    .br (.ne (.var "w") (.lit 0)) 199,
    .fetchAdd "_" { name := "vcnt", idx := some (.var "w") } (.lit 1),
    .assign "r" (.lit 0),
    .jmp 200,
    .assign "r" (.lit 1),
    .load "ov" { name := "vcnt", idx := some (.var "dir") },
    .cas "sn" { name := "vcnt", idx := some (.var "dir") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 206,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "dir") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 202,
    .br (.eq (.var "ov") (.lit 1)) 209,
    .prim "vnode_release(dir)",
    .jmp 209,
    .br (.ne (.var "r") (.lit 0)) 212,
    .jmp 243,
    .jmp 212,
    .assign "v" (.var "w"),
    .assign "c" (.sym "NULL" 0),
    .load "m" { name := "mounts", idx := none },
    .br (.ne (.var "m") (.sym "NULL" 0)) 218,
    .load "c" { name := "mcov", idx := some (.var "m") },
    .jmp 218,
    .br (.and (.ne (.var "m") (.sym "NULL" 0)) (.ne (.var "c") (.var "v"))) 224,
    .load "m" { name := "mnext", idx := some (.var "m") },
    .br (.ne (.var "m") (.sym "NULL" 0)) 223,
    .load "c" { name := "mcov", idx := some (.var "m") },
    .jmp 223,
    .jmp 218,
    .br (.ne (.var "m") (.sym "NULL" 0)) 243,
    .load "x" { name := "mroot", idx := some (.var "m") },
    .br (.ne (.var "x") (.sym "NULL" 0)) 229,
    .fetchAdd "_" { name := "vcnt", idx := some (.var "x") } (.lit 1),
    .jmp 229,
    .assign "c" (.var "x"),
    .br (.ne (.var "c") (.sym "NULL" 0)) 242,
    .load "ov" { name := "vcnt", idx := some (.var "w") },
    .cas "sn" { name := "vcnt", idx := some (.var "w") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 237,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "w") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 233,
    .br (.eq (.var "ov") (.lit 1)) 240,
    .prim "vnode_release(w)",
    .jmp 240,
    .assign "w" (.var "c"),
    .jmp 242,
    .jmp 243,
    .br (.ne (.var "r") (.lit 0)) 246,
    .jmp 271,
    .jmp 246,
    .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 269,
    .load "pq" { name := "ws_end", idx := some (.var "ws") },
    .load "pb" { name := "pbyte", idx := some (.var "pq") },
    .load "pd" { name := "isdir", idx := some (.var "w") },
    .br (.and (.eq (.var "pb") (.sym "'/'" 47)) (.eq (.var "pd") (.lit 0))) 253,
    .assign "nd" (.lit 1),
    .jmp 254,
    .assign "nd" (.lit 0),
    .br (.ne (.var "nd") (.lit 0)) 267,
    .load "ov" { name := "vcnt", idx := some (.var "w") },
    .cas "sn" { name := "vcnt", idx := some (.var "w") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 261,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "w") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 257,
    .br (.eq (.var "ov") (.lit 1)) 264,
    .prim "vnode_release(w)",
    .jmp 264,
    .assign "r" (.sym "ERR(ENOTDIR)" 20),
    .jmp 271,
    .jmp 268,
    .jmp 271,
    .jmp 269,
    .assign "cur" (.var "w"),
    .jmp 31,
    .jmp 0  ]
set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

end Files.Walk
