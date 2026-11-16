-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.sock_wake
import files.sock_cover

/-! The printer's entry point for files/sock.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports
files/sock_wake.lean and files/sock_cover.lean (which imports
sock_step.lean and sock_inv.lean), the three invariants and their
step theorems, so no C is emitted from a failed proof.

What is emitted is sock.lean's five operations (`alloc`, `free`,
`notify`, `abort`, `waitw`), not its `test`. A table is a number in
no model word and its address in the C: `n`. A slot's words are the
fields of `sock_slot(n, i)`; `down` is the table's; `ctr` is one
counter for every table, `netsock_ctr`, so that an id is drawn once
whatever table it is for (the model's counter is one table's: the
kernel's is at least as fresh). Each word is exchanged,
compared-and-swapped or counted and never stored plainly. The calls
print their text; they are files/sock_prims.h's, trusted
(arch/x86_64/INVARIANTS.md). -/

namespace Files.Sock
open Model

def ctx : Ctx where
  global  := fun g => if g = "ctr" then "netsock_ctr" else if g = "down" then "n->down" else g
  indexed := fun g i => s!"sock_slot(n, {i})->{g}"
  prim    := fun q => s!"{q}()"
  localType := fun _ => "uint64_t"
  wordType := fun _ => "uint64_t"
  indexType := fun _ => "uint64_t"
  plain := fun _ => False

def allocFn : Fn :=
  { name := "sock_alloc", params := "struct netsock *n", paramNames := ["n"], body := alloc,
    retType := "uint64_t", retVal := some (.var "r") }
def freeFn : Fn :=
  { name := "sock_free", params := "struct netsock *n, uint64_t id", paramNames := ["n", "id"],
    body := free }
def notifyFn : Fn :=
  { name := "sock_notify", params := "struct netsock *n, uint64_t id, uint64_t sq, uint64_t m",
    paramNames := ["n", "id", "sq", "m"], body := notify,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["r"] }
def abortFn : Fn :=
  { name := "sock_abort", params := "struct netsock *n", paramNames := ["n"], body := abort }
def waitFn : Fn :=
  { name := "sock_wait", params := "struct netsock *n, uint64_t i, uint64_t w0",
    paramNames := ["n", "i", "w0"], body := waitw,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["ws", "r"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/sock.lean by `lake build sock_gen`. Do not
 * edit. The Lean files hold the socket table's operations, the
 * proofs (sock_wake: no_lost_wakeup, owe_paid, word_owed; sock_inv
 * and sock_step: notify_exact, one_owner, holder_named, id_slot,
 * id_ticket, draw_fresh; sock_cover: abort_covers, word_step,
 * stale_ignored, dead_stays; and sock_tso, the same under x86-TSO:
 * the program has no plain store) and the printer that produced
 * this text. The wait and the wake are files/sock_prims.h's;
 * files/sock_glue.c makes a table, the socket files and the
 * requests to the daemon, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/sock_prims.h\"
#include \"syscall/syscall.h\"
"

end Files.Sock

def main : IO Unit :=
  IO.print (Model.emit Files.Sock.ctx Files.Sock.header
    [Files.Sock.allocFn, Files.Sock.freeFn, Files.Sock.notifyFn, Files.Sock.abortFn,
     Files.Sock.waitFn])
