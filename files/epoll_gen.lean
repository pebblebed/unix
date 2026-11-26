-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.epoll_inv

/-! The printer's entry point for files/epoll.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports
files/epoll_inv.lean, the invariant and its step theorem, so no C is
emitted from a failed proof.

What is emitted is epoll.lean's two operations (`ctl`, `waitUser`,
which holds `take`), not its `test`. The calls print their text: the
lock (adaptive_acquire, adaptive_release), the probe, the event's
packing, the poll queue's sequence, its notify and the wait are
files/epoll_prims.h's and scheduler/pollwait.h's, trusted
(arch/x86_64/INVARIANTS.md); the copy is syscall/ucopy.c's, emitted.
An epoll is `ep` in the model, a number, and `struct epoll *` in the
C; slot `j`'s word at `ep * EPOLL_WATCH_MAX + j` is
`ep->slot[j].word` (the index is below EPOLL_WATCH_MAX:
`slot_in_bounds`), and the cursor is `ep->cur`. No word is plain:
every one is loaded by an atomic load and written by an exchange. -/

namespace Files.Epoll
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

def baseC : Ctx where
  global  := fun g => g
  indexed := fun g i => s!"{i}->{g}"
  prim    := fun q => q
  localType := fun x => if x = "ep" then "struct epoll *" else "uint64_t"
  wordType := fun _ => "uint64_t"
  indexType := fun _ => "struct epoll *"
  plain := fun _ => False

/-- Slot `j`'s word at `ep * EPOLL_WATCH_MAX + j` is
`ep->slot[j].word`. -/
def cellC (name : String) : Expr → Option String
  | .add (.mul (.var q) _) i => some s!"{q}->slot[{i.toC baseC}].{name}"
  | _ => none

def ctx : Ctx := { baseC with indexedE := cellC }

def ctlFn : Fn :=
  { name := "epoll_ctl_slot",
    params := "struct epoll *ep, uint64_t op, uint64_t fd, uint64_t id, uint64_t ev, uint64_t et, uint64_t data",
    paramNames := ["ep", "op", "fd", "id", "ev", "et", "data"],
    body := ctl Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "r") }
def waitFn : Fn :=
  { name := "epoll_wait_user",
    params := "struct epoll *ep, uint64_t p, uint64_t max, uint64_t zero, uint64_t peek, uint64_t deadline, uint64_t forever",
    paramNames := ["ep", "p", "max", "zero", "peek", "deadline", "forever"],
    body := waitUser Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease,
    retType := "uint64_t", retVal := some (.var "ret"),
    extraLocals := ["sq", "m", "pid", "pgen", "left", "ws"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/epoll.lean by `lake build epoll_gen`. Do not
 * edit. The Lean files hold the epoll's operations, the proofs
 * (epoll_inv: epoll_mutex, list_nodup, slot_in_bounds, report_sound,
 * stale_only, copy_in_range, and epoll_tso, the same under x86-TSO:
 * the program has no plain store) and the printer that produced this
 * text. The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the probe, the event's packing
 * and the wait are files/epoll_prims.h's; files/epoll_alloc.c makes
 * an epoll and its open file and frees it, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/epoll_prims.h\"
#include \"syscall/syscall.h\"
"

end Files.Epoll

def main : IO Unit :=
  IO.print (Model.emit Files.Epoll.ctx Files.Epoll.header
    [Files.Epoll.ctlFn, Files.Epoll.waitFn])
