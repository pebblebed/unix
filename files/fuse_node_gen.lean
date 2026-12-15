-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.fuse_node_thm

/-! The printer's entry point for files/fuse_node.c, kept apart from
the proof modules (HACKING.md, "Build times"). It imports
files/fuse_node_thm.lean, and so the invariant and its step theorem:
no C is emitted from a failed proof.

What is emitted is files/fuse_node.lean's two operations with the
adaptive lock's calls as their text, a call's body never printed
(the proofs are of the lock's specification,
concurrency/adaptive_spec.lean, and so are the bodies passed here:
this module imports nothing of the real lock), not its `test`. A vnode is a number in the model and `struct vnode *` in the
C; a slot is reached by `fnode_slot(t, i)`, a
vnode's count `x->refs`; `owed` is a ghost and has no C. Every word
is loaded by an atomic load and written by an exchange or an
increment. -/

namespace Files.FuseNode
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "vcnt" then s!"{i}->refs"
    else if g = "o_nodeid" then s!"{i}->nodeid"
    else if g = "o_count" then s!"{i}->count"
    else s!"fnode_slot(t, {i})->{g}"
  prim    := fun p => p
  localType := fun x =>
    if x = "r" ∨ x = "nv" ∨ x = "x" ∨ x = "q" then "struct vnode *"
    else if x = "o" then "struct fuse_evicted *"
    else "uint64_t"
  wordType := fun w => if w = "nvn" then "struct vnode *" else "uint64_t"
  indexType := fun w =>
    if w = "vcnt" then "struct vnode *"
    else if w = "o_nodeid" ∨ w = "o_count" then "struct fuse_evicted *"
    else "uint64_t"

def getFn : Fn :=
  { name := "fnode_get", params := "struct fuse_nodes *t, uint64_t nodeid, struct vnode *nv",
    paramNames := ["t", "nodeid", "nv"],
    body := getS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "struct vnode *", retVal := some (.var "r") }
def evictFn : Fn :=
  { name := "fnode_evict", params := "struct fuse_nodes *t, struct fuse_evicted *o",
    paramNames := ["t", "o"],
    body := evictS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "struct vnode *", retVal := some (.var "r") }

def header : String :=
s!"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fuse_node.lean by `lake build fuse_node_gen`.
 * Do not edit. The Lean files hold a FUSE mount's node table: a
 * LOOKUP answer's vnode found or put in, and a vnode nothing holds
 * taken out for its FORGET; the proofs (fuse_node_inv,
 * fuse_node_step, fuse_node_thm: node_mutex, a node id and a vnode
 * each in at most one slot at every instant, vnode_count,
 * table_live, held_live, get_live, count_owed, evict_count,
 * evict_idle, and fuse_node_tso, the same under x86-TSO: the program
 * has no plain store) and the printer that produced this text. The
 * lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); vnode_get is files/vnode.c's.
 */
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/fuse_fs.h\"

_Static_assert(FUSE_NODES_MAX == {NT}, \"fuse_node.lean: NT\");
"

end Files.FuseNode

def main : IO Unit :=
  IO.print (Model.emit Files.FuseNode.ctx Files.FuseNode.header
    [Files.FuseNode.getFn, Files.FuseNode.evictFn])
