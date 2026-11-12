-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.mtab

/-! The generator for files/mtab.c: the printer's context, the two
readers of files/mtab.lean and its writer. -/

namespace Files.Mtab
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "vmnt" then s!"{i}->mnt"
    else if g = "mroot" then s!"{i}->root"
    else if g = "mcov" then s!"{i}->covered"
    else if g = "mnext" then s!"{i}->next"
    else s!"{g}[{i}]"
  prim    := fun p => p
  -- a mount's root and covered words are written by an exchange
  -- (files/vnode.c's mount_make): read as they are written
  plain   := fun w => w ≠ "mroot" ∧ w ≠ "mcov"
  localType := fun x => if x = "m" ∨ x = "h" then "struct mount *" else "struct vnode *"
  wordType := fun w => if w = "mroot" ∨ w = "mcov" then "struct vnode *" else "struct mount *"
  indexType := fun w => if w = "vmnt" then "struct vnode *" else "struct mount *"

def rootedFn : Fn :=
  { name := "mount_rooted_at", params := "struct vnode *dir", paramNames := ["dir"], body := rootedS,
    retType := "struct mount *", retVal := some (.var "m") }
def coveringFn : Fn :=
  { name := "mount_covering", params := "struct vnode *v", paramNames := ["v"], body := coveringS,
    retType := "struct mount *", retVal := some (.var "m") }
def linkFn : Fn :=
  { name := "mount_link", params := "struct mount *m", paramNames := ["m"], body := linkS }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/mtab.lean by `lake build mtab_gen`. Do not
 * edit. The Lean file holds the two readers of the mount table the
 * path walk asks: which mount a vnode is the root of, and which
 * covers it; the proofs that each answers a function of the table;
 * the table's writer, mount_link, which files/vfs.c's vfs_mount calls,
 * and the proof that it links a record at the head of the list; and
 * the printer that produced this text.
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/vnode_prims.h\"
#include \"files/mtab_prims.h\"
"

end Files.Mtab

def main : IO Unit :=
  IO.print (Model.emit Files.Mtab.ctx Files.Mtab.header [Files.Mtab.rootedFn, Files.Mtab.coveringFn, Files.Mtab.linkFn])
