-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.ifs

/-! The generator for files/ifs.c: the printer's context and
files/ifs.lean's lookup and its entry by index. -/

namespace Files.Ifs
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "pbyte" then s!"*(const uint8_t *)({i})"
    else if g = "iparent" then s!"((struct vnode *)((struct inode *){i})->parent)"
    else if g = "ichild" then s!"((struct vnode *)((struct inode *){i})->children)"
    else if g = "inext" then s!"((struct vnode *)((struct inode *){i})->next)"
    else if g = "inlen" then s!"((struct inode *){i})->namelen"
    else s!"{g}[{i}]"
  -- a name's byte: a word per inode and offset in the model, the
  -- inode's array in the C (a name is at most NAME_MAX bytes, below
  -- the model's stride of 256)
  indexedE := fun g e =>
    match g, e with
    | "iname", .add (.mul (.var c) (.lit 256)) (.var i) => some s!"(uint8_t)((struct inode *){c})->name[{i}]"
    | _, _ => none
  prim    := fun p => p
  plain   := fun _ => true
  localType := fun x =>
    if x = "w" ∨ x = "dir" then "struct vnode *" else if x = "name" then "const char *" else "uint64_t"
  wordType := fun w => if w = "iparent" ∨ w = "ichild" ∨ w = "inext" then "struct vnode *" else "uint64_t"
  indexType := fun w => if w = "pbyte" then "const char *" else "struct vnode *"

def ifsFindFn : Fn :=
  { name := "ifs_find", params := "struct vnode *dir, const char *name, uint64_t len",
    paramNames := ["dir", "name", "len"], body := ifsFindS, retType := "struct vnode *",
    retVal := some (.var "w") }

def childAtFn : Fn :=
  { name := "ifs_child_at", params := "struct vnode *dir, uint64_t i",
    paramNames := ["dir", "i"], body := childAtS, retType := "struct vnode *",
    retVal := some (.var "w") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/ifs.lean by `lake build ifs_gen`. Do not
 * edit. The Lean file holds the initramfs's lookup of a name in a
 * directory: its parent for \"..\", or the first child of that name;
 * its entry by index, the directory's (i - 2)th child or NULL; the
 * proofs that each answers a function of the tree; and the printer
 * that produced this text. files/initramfs.c's ifs_lookup and
 * ifs_readdir call them.
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/ifs_prims.h\"
"

end Files.Ifs

def main : IO Unit :=
  IO.print (Model.emit Files.Ifs.ctx Files.Ifs.header [Files.Ifs.ifsFindFn, Files.Ifs.childAtFn])
