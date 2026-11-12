-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode
import files.naming
import files.alone
import files.mtab
import files.ifs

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
(vnode.lean's proof needs only that they are not zero). The call of
the filesystem's lookup has the initramfs's (files/ifs.lean's
`ifs_find`, then the reference and the answer as files/initramfs.c's
`ifs_lookup` makes them): the one filesystem this kernel has. No
choice is left in the program.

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
def ENOENT : Nat := 2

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
      if txt.startsWith "r = vnode_lookup(" then
        .call txt (.seq Ifs.ifsFindS
          (.ite (.ne (.var "w") (.lit 0))
            (.seq (.fetchAdd "_" (Vn.vcntOf (.var "w")) (.lit 1)) (.assign "r" (.lit 0)))
            (.assign "r" (.sym "ERR(ENOENT)" ENOENT))))
      else if txt.startsWith "r = vfs_step(" then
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
  [ .br (.tt) 304,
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
    .br (.tt) 303,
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
    .jmp 303,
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
    .jmp 303,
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
    .jmp 303,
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
    .jmp 275,
    .jmp 153,
    .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 158,
    .assign "w" (.var "dir"),
    .assign "r" (.lit 0),
    .jmp 275,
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
    .assign "ok" (.lit 0),
    .br (.eq (.var "len") (.lit 2)) 202,
    .load "a" { name := "pbyte", idx := some (.var "name") },
    .load "b" { name := "pbyte", idx := some (.add (.var "name") (.lit 1)) },
    .br (.and (.eq (.var "a") (.sym "'.'" 46)) (.eq (.var "b") (.sym "'.'" 46))) 201,
    .assign "ok" (.lit 1),
    .jmp 201,
    .jmp 202,
    .br (.ne (.var "ok") (.lit 0)) 208,
    .load "w" { name := "iparent", idx := some (.var "dir") },
    .br (.eq (.var "w") (.sym "NULL" 0)) 207,
    .assign "w" (.var "dir"),
    .jmp 207,
    .jmp 227,
    .load "w" { name := "ichild", idx := some (.var "dir") },
    .br (.and (.ne (.var "w") (.sym "NULL" 0)) (.eq (.var "ok") (.lit 0))) 227,
    .load "nl" { name := "inlen", idx := some (.var "w") },
    .br (.eq (.var "nl") (.var "len")) 223,
    .assign "i" (.lit 0),
    .assign "ok" (.lit 1),
    .br (.and (.lt (.var "i") (.var "len")) (.ne (.var "ok") (.lit 0))) 222,
    .load "a" { name := "iname", idx := some (.add (.mul (.var "w") (.lit 256)) (.var "i")) },
    .load "b" { name := "pbyte", idx := some (.add (.var "name") (.var "i")) },
    .br (.ne (.var "a") (.var "b")) 220,
    .assign "ok" (.lit 0),
    .jmp 221,
    .assign "i" (.add (.var "i") (.lit 1)),
    .jmp 214,
    .jmp 223,
    .br (.eq (.var "ok") (.lit 0)) 226,
    .load "w" { name := "inext", idx := some (.var "w") },
    .jmp 226,
    .jmp 209,
    .br (.ne (.var "w") (.lit 0)) 231,
    .fetchAdd "_" { name := "vcnt", idx := some (.var "w") } (.lit 1),
    .assign "r" (.lit 0),
    .jmp 232,
    .assign "r" (.sym "ERR(ENOENT)" 2),
    .load "ov" { name := "vcnt", idx := some (.var "dir") },
    .cas "sn" { name := "vcnt", idx := some (.var "dir") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 238,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "dir") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 234,
    .br (.eq (.var "ov") (.lit 1)) 241,
    .prim "vnode_release(dir)",
    .jmp 241,
    .br (.ne (.var "r") (.lit 0)) 244,
    .jmp 275,
    .jmp 244,
    .assign "v" (.var "w"),
    .assign "c" (.sym "NULL" 0),
    .load "m" { name := "mounts", idx := none },
    .br (.ne (.var "m") (.sym "NULL" 0)) 250,
    .load "c" { name := "mcov", idx := some (.var "m") },
    .jmp 250,
    .br (.and (.ne (.var "m") (.sym "NULL" 0)) (.ne (.var "c") (.var "v"))) 256,
    .load "m" { name := "mnext", idx := some (.var "m") },
    .br (.ne (.var "m") (.sym "NULL" 0)) 255,
    .load "c" { name := "mcov", idx := some (.var "m") },
    .jmp 255,
    .jmp 250,
    .br (.ne (.var "m") (.sym "NULL" 0)) 275,
    .load "x" { name := "mroot", idx := some (.var "m") },
    .br (.ne (.var "x") (.sym "NULL" 0)) 261,
    .fetchAdd "_" { name := "vcnt", idx := some (.var "x") } (.lit 1),
    .jmp 261,
    .assign "c" (.var "x"),
    .br (.ne (.var "c") (.sym "NULL" 0)) 274,
    .load "ov" { name := "vcnt", idx := some (.var "w") },
    .cas "sn" { name := "vcnt", idx := some (.var "w") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 269,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "w") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 265,
    .br (.eq (.var "ov") (.lit 1)) 272,
    .prim "vnode_release(w)",
    .jmp 272,
    .assign "w" (.var "c"),
    .jmp 274,
    .jmp 275,
    .br (.ne (.var "r") (.lit 0)) 278,
    .jmp 303,
    .jmp 278,
    .br (.eq (.var "wk") (.sym "PATH_LAST" 3)) 301,
    .load "pq" { name := "ws_end", idx := some (.var "ws") },
    .load "pb" { name := "pbyte", idx := some (.var "pq") },
    .load "pd" { name := "isdir", idx := some (.var "w") },
    .br (.and (.eq (.var "pb") (.sym "'/'" 47)) (.eq (.var "pd") (.lit 0))) 285,
    .assign "nd" (.lit 1),
    .jmp 286,
    .assign "nd" (.lit 0),
    .br (.ne (.var "nd") (.lit 0)) 299,
    .load "ov" { name := "vcnt", idx := some (.var "w") },
    .cas "sn" { name := "vcnt", idx := some (.var "w") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .br (.ne (.var "sn") (.var "ov")) 293,
    .assign "ov" (.var "sn"),
    .cas "sn" { name := "vcnt", idx := some (.var "w") } (.var "ov") (.sub (.var "ov") (.lit 1)),
    .jmp 289,
    .br (.eq (.var "ov") (.lit 1)) 296,
    .prim "vnode_release(w)",
    .jmp 296,
    .assign "r" (.sym "ERR(ENOTDIR)" 20),
    .jmp 303,
    .jmp 300,
    .jmp 303,
    .jmp 301,
    .assign "cur" (.var "w"),
    .jmp 31,
    .jmp 0  ]
set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

end Files.Walk
