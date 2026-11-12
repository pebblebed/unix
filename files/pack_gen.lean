-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.pack

/-! The generator for files/pack.c: the printer's context and the
six functions of files/pack.lean. -/

namespace Files.Pack
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "cb" ∨ g = "ob" then s!"((uint8_t *)buf)[{i}]"
    else if g = "nm" then s!"((const uint8_t *)name)[{i}]"
    else if g = "tb" then s!"((uint8_t *)tmp)[{i}]"
    else if g = "d_ino" then s!"((struct linux_dirent64 *)((uint8_t *)buf + {i}))->ino"
    else if g = "d_off" then s!"((struct linux_dirent64 *)((uint8_t *)buf + {i}))->off"
    else if g = "d_reclen" then s!"((struct linux_dirent64 *)((uint8_t *)buf + {i}))->reclen"
    else if g = "d_type" then s!"((struct linux_dirent64 *)((uint8_t *)buf + {i}))->type"
    else s!"{g}[{i}]"
  prim    := fun p => p
  plain   := fun _ => true
  wordType := fun w =>
    if w = "d_ino" then "uint64_t" else if w = "d_off" then "int64_t" else if w = "d_reclen" then "uint16_t"
    else "uint8_t"

def direntPackFn : Fn :=
  { name := "dirent_pack",
    params := "void *buf, uint64_t done, uint64_t n, uint64_t ino, uint64_t off, uint64_t type, const char *name, uint64_t namelen",
    paramNames := ["done", "n", "ino", "off", "type", "namelen"], body := direntPackS,
    retType := "uint64_t", retVal := some (.var "rl") }
def pathPrependFn : Fn :=
  { name := "path_prepend", params := "char *tmp, uint64_t end, const char *name, uint64_t namelen",
    paramNames := ["end", "namelen"], body := pathPrependS, retType := "uint64_t", retVal := some (.var "ne") }
def pathRootFn : Fn :=
  { name := "path_root", params := "char *tmp, uint64_t end", paramNames := ["end"], body := pathRootS,
    retType := "uint64_t", retVal := some (.var "ne") }
def pathOutFn : Fn :=
  { name := "path_out", params := "void *buf, uint64_t n, char *tmp, uint64_t end", paramNames := ["n", "end"],
    body := pathOutS, retType := "uint64_t", retVal := some (.var "len") }

def spanLenFn : Fn :=
  { name := "span_len", params := "uint64_t size, uint64_t off, uint64_t n", paramNames := ["size", "off", "n"],
    body := spanLenS, retType := "uint64_t", retVal := some (.var "k") }

def clampLenFn : Fn :=
  { name := "clamp_len", params := "uint64_t n, uint64_t lim", paramNames := ["n", "lim"], body := clampLenS,
    retType := "uint64_t", retVal := some (.var "k") }

def seekPosFn : Fn :=
  { name := "seek_pos", params := "uint64_t base, uint64_t off", paramNames := ["base", "off"], body := seekPosS,
    retType := "uint64_t", retVal := some (.var "np") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pack.lean by `lake build pack_gen`. Do not
 * edit. The Lean file holds the four places where the file layer's
 * core writes kernel memory at an offset it computes: a directory
 * record into a caller's chunk, and a path built from the end of a
 * buffer and handed out; the proofs that every index is inside its
 * array; how much of an object a read may take, a size cut to a
 * bound, and a file position moved by a signed offset; and the
 * printer that produced this text. Their callers are files/vfs.c's
 * dir_readdir, vfs_path_of and regfile_lseek, files/initramfs.c's
 * ifs_read and files/calls.c's sys_getcwd.
 */
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/pack_prims.h\"
"

end Files.Pack

def main : IO Unit :=
  IO.print (Model.emit Files.Pack.ctx Files.Pack.header
    [Files.Pack.direntPackFn, Files.Pack.pathPrependFn, Files.Pack.pathRootFn, Files.Pack.pathOutFn,
     Files.Pack.spanLenFn, Files.Pack.clampLenFn, Files.Pack.seekPosFn])
