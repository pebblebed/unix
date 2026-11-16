-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import devices.virtio.virtq_thm

/-! The printer's entry point for devices/virtio/virtq.c, kept apart
from the proof modules so that an edit to model/Print.lean rebuilds
the generators alone (HACKING.md, "Build times"). It imports the
module that holds the step theorem and the theorems, so no C is
emitted from a failed proof.

Emitted: virtq.lean's four functions at the kernel's queue size
`QN`, which divides 65536 as the theorems ask (`qn_dvd`). The
driver's own words are plain: every access is under the queue's lock
(devices/virtio/INVARIANTS.md, "The queue's lock"). The words the
device also reads or writes are atomic loads and stores, so the
compiler keeps each a single access and keeps the stores' order;
the barrier before the notification decision is the `fence`. -/

namespace Devices.Virtq
open Model

/-- The kernel's queue size, `VIRTQ_N` of devices/virtio/virtq.h. -/
def QN : Nat := 64

theorem qn_dvd : QN ∣ 65536 := by decide

def ctx : Ctx where
  global := fun g =>
    if g = "nfree" then "q->nfree" else if g = "a_sh" then "q->a_sh"
    else if g = "l_used" then "q->l_used" else if g = "r_len" then "q->r_len"
    else if g = "a_idx" then "q->avail->idx" else if g = "u_idx" then "q->used->idx"
    else if g = "u_flags" then "q->used->flags" else g
  indexed := fun g i =>
    if g = "st" then s!"q->st[{i}]" else if g = "free" then s!"q->free[{i}]"
    else if g = "baddr" then s!"q->baddr[{i}]"
    else if g = "d_addr" then s!"q->desc[{i}].addr"
    else if g = "d_len" then s!"q->desc[{i}].len"
    else if g = "d_flags" then s!"q->desc[{i}].flags"
    else if g = "a_ring" then s!"q->avail->ring[{i}]"
    else if g = "u_id" then s!"q->used->ring[{i}].id"
    else if g = "u_len" then s!"q->used->ring[{i}].len"
    else s!"{g}[{i}]"
  prim := fun p => if p = "virtq_misuse" then "virtq_misuse(q, d)" else s!"{p}()"
  plain := fun g =>
    g == "st" || g == "free" || g == "nfree" || g == "a_sh" || g == "l_used" || g == "r_len" ||
      g == "baddr"

def fns : List Fn :=
  [ { name := "virtq_alloc", params := "struct virtq *q", paramNames := ["q"],
      body := allocS, retType := "uint64_t", retVal := some (.var "d") },
    { name := "virtq_free", params := "struct virtq *q, uint64_t d", paramNames := ["q", "d"],
      body := freeS QN },
    { name := "virtq_offer", params := "struct virtq *q, uint64_t d, uint64_t len, uint64_t fl",
      paramNames := ["q", "d", "len", "fl"], body := offerS QN,
      retType := "uint64_t", retVal := some (.var "kick") },
    { name := "virtq_reap", params := "struct virtq *q", paramNames := ["q"],
      body := reapS QN, retType := "uint64_t", retVal := some (.var "d") } ]

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/virtio/virtq.lean by `lake build virtq_gen`.
 * Do not edit. The driver's side of a virtio split virtqueue; the
 * Lean files hold the functions below and their proofs: the driver's
 * own accounting and every index inside its array against any device
 * that cannot write the driver's words (virtq_inv.lean: `pinv_reachH`,
 * `index_safe`), and against a device within its contract
 * (virtq_thm.lean: `inv_greach`) a descriptor in one place, a buffer
 * not offered never written by the device, the rings' indexes
 * wrapping correctly, a reaped entry always one that was offered.
 * devices/virtio/virtq_gen.lean is the printer that produced this
 * text. The caller holds the queue's lock (devices/virtio/virtq.h).
 */
#include <stdint.h>
#include \"devices/virtio/virtq.h\"

_Static_assert(VIRTQ_N == " ++ toString QN ++ ", \"the queue size the theorems were stated for\");
"

end Devices.Virtq

def main : IO Unit :=
  IO.print (Model.emit Devices.Virtq.ctx Devices.Virtq.header Devices.Virtq.fns)
