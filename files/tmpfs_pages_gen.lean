-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.page_cache
import files.tmpfs_pages_thm

/-! The printer's entry point for files/tmpfs_pages.c, kept apart
from the proof modules (HACKING.md, "Build times"). It imports
files/tmpfs_pages_thm.lean, and so the invariant and its step
theorem: no C is emitted from a failed proof.

What is emitted is files/tmpfs_pages.lean's seven operations, omitting its
`test`: the node's data lock is taken by their caller (files/tmpfs.c,
trusted), as the test takes it. Resize runs outside the node lock. A frame is `f` in the model, a
number, and `struct frame *` in the C; a node `struct tmpfs_node *`.
Slot `i` of frame `f` is the model's word `slot[f * TMPFS_SLOTS + i]`
and the C's `tmpfs_slots(f)[i]`, the frame's memory as an array of
TMPFS_SLOTS frame pointers (files/tmpfs_prims.h; TMPFS_SLOTS exceeds
every slot index, by the two tests the operations make). The ghost
kinds are not printed. -/

namespace Files.TmpfsPages
open Model

/-- `slot[f * TMPFS_SLOTS + i]` as the frame's own array. -/
def slotC (cx : Ctx) : Expr → Option String
  | .add (.mul f _) i => some s!"tmpfs_slots({f.toCAs cx "struct frame *"})[{i.toCAs cx "uint64_t"}]"
  | _ => none

def ctx0 : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "proot" then s!"{i}->root"
    else if g = "used" then s!"{i}->used"
    else if g = "room" then s!"{i}->room"
    else if g = "limit" then s!"{i}->limit"
    else s!"{g}[{i}]"
  prim    := fun p => p
  localType := fun x =>
    if x = "n" then "struct tmpfs_node *"
    else if x = "tf" then "struct tmpfs *"
    else if x = "rt" ∨ x = "lf" ∨ x = "f" ∨ x = "w" then "struct frame *"
    else "uint64_t"
  wordType := fun w => if w = "proot" ∨ w = "slot" then "struct frame *" else "uint64_t"
  indexType := fun w =>
    if w = "proot" then "struct tmpfs_node *"
    else if w = "used" ∨ w = "room" ∨ w = "limit" then "struct tmpfs *"
    else "uint64_t"

def ctx : Ctx := { ctx0 with indexedE := fun g e => if g = "slot" then slotC ctx0 e else none }

def findFn : Fn :=
  { name := "tmpfs_page_find", params := "struct tmpfs_node *n, uint64_t hi, uint64_t lo",
    paramNames := ["n", "hi", "lo"], body := findS,
    retType := "struct frame *", retVal := some (.var "f") }
def makeFn : Fn :=
  { name := "tmpfs_page_make", params := "struct tmpfs *tf, struct tmpfs_node *n, uint64_t hi, uint64_t lo",
    paramNames := ["tf", "n", "hi", "lo"], body := makeS,
    retType := "uint64_t", retVal := some (.var "r") }
def detachFn : Fn :=
  { name := "tmpfs_index_detach", params := "struct tmpfs_node *n", paramNames := ["n"], body := detachS,
    retType := "struct frame *", retVal := some (.var "rt") }
def treeFreeFn : Fn :=
  { name := "tmpfs_tree_free", params := "struct tmpfs *tf, struct frame *rt", paramNames := ["tf", "rt"],
    body := treeFreeS }

def zeroFn : Fn :=
  { name := "tmpfs_page_zero", params := "struct tmpfs_node *n, uint64_t hi, uint64_t lo, uint64_t z",
    paramNames := ["n", "hi", "lo", "z"], body := zeroS }
def cutFn : Fn :=
  { name := "tmpfs_index_cut", params := "struct tmpfs *tf, struct tmpfs_node *n, uint64_t hi, uint64_t lo",
    paramNames := ["tf", "n", "hi", "lo"], body := cutS,
    retType := "struct frame *", retVal := some (.var "w") }

def resizeFn : Fn :=
  { name := "tmpfs_resize", params := "struct tmpfs *tf, uint64_t goal",
    paramNames := ["tf", "goal"], body := resizeS,
    retType := "uint64_t", retVal := some (.var "r") }

def cache_actionFn : Fn :=
  { name := "cache_action", params := "uint64_t hit, uint64_t shared",
    paramNames := ["hit", "shared"], body := Decision.cache_action.body,
    retType := "uint64_t", retVal := some (.var "r") }

def cache_publishFn : Fn :=
  { name := "cache_publish", params := "uint64_t saved, uint64_t epoch, uint64_t busy",
    paramNames := ["saved", "epoch", "busy"], body := Decision.cache_publish.body,
    retType := "uint64_t", retVal := some (.var "r") }

def cache_detachFn : Fn :=
  { name := "cache_detach", params := "uint64_t first, uint64_t index",
    paramNames := ["first", "index"], body := Decision.cache_detach.body,
    retType := "uint64_t", retVal := some (.var "r") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/tmpfs_pages.lean by `lake build
 * tmpfs_pages_gen`. Do not edit. The Lean files hold a tmpfs file's
 * index of frames, two levels of TMPFS_SLOTS slots: a page found; a
 * page made, with the root and the leaf on the way, the mount
 * charged for the page below its limit and the charge given back
 * where no frame is to be had; the whole index taken out of a node;
 * a detached index freed, each slot cleared before the frame it
 * named is freed; a page's tail zeroed; every page at or past one
 * cut out of the index, in a section as long as the index's shape;
 * the mount's limit changed by reserving or returning room. See
 * the proofs (tmpfs_pages_inv, tmpfs_pages_step, tmpfs_pages_thm:
 * node_mutex, frame_once, slot_frame_once, index_kinds, charge_is,
 * capacity, charge_le, find_in_index, detach_empty, free_clean, zero_past,
 * cut_clean, and tmpfs_pages_tso, the same under x86-TSO: the
 * program has no plain store) and the printer that produced this
 * text. The caller holds the node's data lock around all but the
 * free and resize (files/tmpfs.c, trusted); the frames are tmpfs_frame_new's
 * and tmpfs_frame_free's, the zeroing tmpfs_frame_zero's
 * (files/tmpfs_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/tmpfs.h\"
#include \"files/tmpfs_prims.h\"
"

end Files.TmpfsPages

def main : IO Unit :=
  IO.print (Model.emit Files.TmpfsPages.ctx Files.TmpfsPages.header
    [Files.TmpfsPages.findFn, Files.TmpfsPages.makeFn, Files.TmpfsPages.detachFn, Files.TmpfsPages.treeFreeFn,
     Files.TmpfsPages.zeroFn, Files.TmpfsPages.cutFn, Files.TmpfsPages.resizeFn, Files.TmpfsPages.cache_actionFn, Files.TmpfsPages.cache_detachFn,
     Files.TmpfsPages.cache_publishFn])
