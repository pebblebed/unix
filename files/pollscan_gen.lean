-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.pollscan

/-! The printer's entry point for files/pollscan.c, kept apart from
the proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Files.PollScan
open Model

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"
  localType := fun _ => "uint64_t"

/-- The scan: the user range's base and its pollfds' count. `left`
and `r` are assigned by the calls' texts. -/
def scanFn : Fn :=
  { name := "poll_scan_user", params := "uint64_t p, uint64_t nfds",
    paramNames := ["p", "nfds"], body := scan, retType := "uint64_t",
    retVal := some (.var "ret"), extraLocals := ["left", "r"] }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pollscan.lean by `lake build pollscan_gen`. Do
 * not edit. The Lean file holds one scan of poll's pollfds, read from
 * the caller's memory a pollfd at a time, the proof that every copy
 * lies inside the range the dispatcher checked and that a scan makes
 * at most nfds passes, and the printer that produced this text. The
 * primitives are files/pollscan_prims.h (files/calls.c) and the
 * scratch copies (syscall/ucopy.c); sys_poll and sys_ppoll call this
 * with the dispatcher's checked range.
 */
#include <stdint.h>
#include \"files/pollscan_prims.h\"
#include \"syscall/syscall.h\"
#include \"syscall/dispatch_prims.h\"
"

end Files.PollScan

def main : IO Unit :=
  IO.print (Model.emit Files.PollScan.ctx Files.PollScan.header [Files.PollScan.scanFn])
