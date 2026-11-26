-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.tmpfs_held_thm

/-! The printer's entry point for files/tmpfs_held.c, from
files/tmpfs_held.lean, kept apart from the proof modules so that an
edit to model/Print.lean rebuilds the generators alone (HACKING.md,
"Build times"). It imports files/tmpfs_held_thm.lean, which imports
the step theorem's six windows, so no C is emitted from a failed
proof.

What is emitted is tmpfs_held.lean's three functions (`handOut`,
`heldRelease`, `heldBusy`), not its `test`, which is the callers
(files/tmpfs.c's operations, mount and teardown, files/vfs.c and the
emitted files/vnode.c and files/mtabd.c: read against the test;
files/INVARIANTS.md). The lock's index `l` emits nothing. The calls
print their text: the name lock (adaptive_acquire and
adaptive_release on `&tf->lock`; a call's body is never printed,
and the bodies passed here are the lock's specification's), and
files/vnode.c's `vnode_put` of the storage node's record
(`&n->own`), whose release at zero is files/tmpfs.c's tmpfs_release,
trusted. A node is a number in the model and `struct tmpfs_node *`
in the C; its vnode's count is `n->v.refs`, the storage node's
`n->own.refs`, the mount's count `tf->held`, and the root
`tf->rootn`. Every one is written only by a read-modify-write (the
counts by compare-and-swap and fetch-and-add, a count's first 1 by
an exchange), which is what makes the program store-free
(`prog_storeFree`). -/

namespace Files.TmpfsHeld
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => if g = "held" then "tf->held" else g
  indexed := fun g i =>
    if g = "vcnt" then s!"{i}->v.refs" else if g = "ocnt" then s!"{i}->own.refs" else s!"{g}[{i}]"
  prim    := fun p => s!"{p}()"
  localType := fun x => if x = "n" then "struct tmpfs_node *" else "uint64_t"
  wordType := fun _ => "uint64_t"
  indexType := fun x => if x = "vcnt" ∨ x = "ocnt" then "struct tmpfs_node *" else "uint64_t"

def handOutFn : Fn :=
  { name := "tmpfs_hand_out", params := "struct tmpfs *tf, struct tmpfs_node *n", paramNames := ["tf", "n"],
    body := handOut absAcquire absRelease }
def heldReleaseFn : Fn :=
  { name := "tmpfs_held_release", params := "struct tmpfs *tf, struct tmpfs_node *n",
    paramNames := ["tf", "n"], body := heldRelease }
def heldBusyFn : Fn :=
  { name := "tmpfs_held_busy", params := "struct tmpfs *tf", paramNames := ["tf"],
    body := heldBusy absAcquire absRelease, retType := "uint64_t", retVal := some (.var "bz") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/tmpfs_held.lean by `lake build tmpfs_held_gen`.
 * Do not edit. The Lean files hold the three functions, the proofs
 * (files/tmpfs_held_thm.lean: held_is_uses, vnode_count,
 * storage_count, in_use_live, freed_clean, get_counts_live,
 * leaves_zero, zero_stays, handout_from_zero, unit_beside,
 * release_not_last, handout_put_not_last, busy_exact, quiet,
 * no_handout, teardown_counts, teardown_leaves_none, freed_once,
 * release_reads_zero, name_lock_mutex, name_lock_outlives; inv_tso
 * and quiet_tso: the same under x86-TSO) and the printer that
 * produced this text.
 *
 * A tmpfs node is two: the storage node, the filesystem's own record
 * (n->own, counted by the filesystem's own references), and the
 * vnode (n->v), the one in the rest of the kernel's hands, in use
 * while its count is not zero. tf->held counts the nodes in use.
 * The name lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); vnode_put is files/vnode.c's.
 * The callers (files/tmpfs.c, files/vfs.c) are trusted C: what the
 * proofs assume of them is files/INVARIANTS.md's list.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/tmpfs.h\"
"

end Files.TmpfsHeld

def main : IO Unit :=
  IO.print (Model.emit Files.TmpfsHeld.ctx Files.TmpfsHeld.header
    [Files.TmpfsHeld.handOutFn, Files.TmpfsHeld.heldReleaseFn, Files.TmpfsHeld.heldBusyFn])
