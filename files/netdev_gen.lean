-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.netdev_step

/-! The printer's entry point for files/netdev.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports
files/netdev_step.lean, the invariant's step theorem and what it says
of a run, so no C is emitted from a failed proof.

What is emitted is netdev.lean's five operations (`openS`,
`releaseS`, `take`, `send`, `poll`), not its `test` and not the
driver's rounds. The calls print their text: the driver's
(virtio_net_recv, virtio_net_send, virtio_net_readable,
virtio_net_seq, virtio_net_wait) are devices/virtio/virtio_net.h's,
the stage, the sink and netdev_tx_room files/netdev_glue.c's, all
trusted (arch/x86_64/INVARIANTS.md). The one word of memory is the
open count, `netdev_owner`, exchanged and never stored plainly. The
ghost `mine` is the proof's alone. -/

namespace Files.Netdev
open Model

def ctx : Ctx where
  global  := fun g => if g = "owner" then "netdev_owner" else g
  indexed := fun g i => s!"{g}[{i}]"
  prim    := fun q => s!"{q}()"
  localType := fun x => if x = "buf" then "const void *" else "uint64_t"
  wordType := fun _ => "uint64_t"
  indexType := fun _ => "uint64_t"
  plain := fun _ => False

def openFn : Fn :=
  { name := "netdev_open", params := "void", paramNames := [], body := openS,
    retType := "uint64_t", retVal := some (.var "r"), ghost := ["mine"] }
def releaseFn : Fn :=
  { name := "netdev_release", params := "void", paramNames := [], body := releaseS,
    ghost := ["mine"], extraLocals := ["r"] }
def takeFn : Fn :=
  { name := "netdev_take", params := "uint64_t nb", paramNames := ["nb"], body := take,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["r", "sq", "ws"] }
def sendFn : Fn :=
  { name := "netdev_send", params := "const void *buf, uint64_t len, uint64_t nb",
    paramNames := ["buf", "len", "nb"], body := send,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["s", "sq", "ws"] }
def pollFn : Fn :=
  { name := "netdev_poll", params := "void", paramNames := [], body := poll,
    retType := "uint64_t", retVal := some (.var "ev"), extraLocals := ["rd", "wr"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/netdev.lean by `lake build netdev_gen`. Do
 * not edit. The Lean files hold the frame descriptor's operations,
 * the proofs (netdev_inv and netdev_step: open_exclusive,
 * no_lost_wakeup_reader and _writer, owe_paid, send_len, and
 * netdev_tso, the same under x86-TSO: the program has no plain
 * store) and the printer that produced this text. The driver's calls
 * are devices/virtio/virtio_net.h's, the stage and the tests
 * files/netdev_prims.h's; files/netdev_glue.c makes the file, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/netdev_prims.h\"
#include \"syscall/syscall.h\"
"

end Files.Netdev

def main : IO Unit :=
  IO.print (Model.emit Files.Netdev.ctx Files.Netdev.header
    [Files.Netdev.openFn, Files.Netdev.releaseFn, Files.Netdev.takeFn, Files.Netdev.sendFn,
     Files.Netdev.pollFn])
