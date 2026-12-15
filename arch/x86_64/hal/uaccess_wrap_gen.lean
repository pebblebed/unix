-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import arch.x86_64.hal.uaccess_wrap

/-! The printer's entry point for arch/x86_64/hal/uaccess_wrap.c,
kept apart from the proof module so that an edit to model/Print.lean
rebuilds the generators alone (HACKING.md, "Build times"). -/

namespace Arch.UaccessWrap
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"

/-- The two wrappers: a kernel buffer and a user range, as the raw
routines take them. `left`, `again` and `ok` are assigned by the
calls' texts; `calls` is the proof's and has no C. -/
def inFn : Fn :=
  { name := "uaccess_copy_in", params := "void *dst, const void *src, uint64_t n",
    paramNames := ["dst", "src", "n"], body := copyInBody, retType := "uint64_t",
    retVal := some (.var "left"), extraLocals := ["left", "again", "ok"] }
def outFn : Fn :=
  { name := "uaccess_copy_out", params := "void *dst, const void *src, uint64_t n",
    paramNames := ["dst", "src", "n"], body := copyOutBody, retType := "uint64_t",
    retVal := some (.var "left"), extraLocals := ["left", "again", "ok"] }

def fileInFn : Fn := { inFn with name := "uaccess_file_in", body := fileInBody }
def fileOutFn : Fn := { outFn with name := "uaccess_file_out", body := fileOutBody }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/uaccess_wrap.lean by `lake build
 * uaccess_wrap_gen`. Do not edit. The Lean file holds the two copy
 * wrappers, the proof that each makes at most UACCESS_COW_TRIES + 1
 * raw copies, each of the range it was given, asking vm to make the
 * range's pages readable (a copy in) or the thread's own (a copy
 * out) only after a residue (raw_calls_bounded,
 * raw_in_calls_bounded, fault_in_asked, fault_in_read_asked,
 * args_kept), and the printer that produced this text. The enter,
 * the leave and the fault-ins are hal/uaccess_wrap_prims.h
 * (hal/user.c).
 */
#include <stdint.h>
#include \"arch/x86_64/hal/uaccess_wrap_prims.h\"
#include \"arch/x86_64/hal/user.h\"
"

end Arch.UaccessWrap

def main : IO Unit :=
  IO.print (Model.emit Arch.UaccessWrap.ctx Arch.UaccessWrap.header
    [Arch.UaccessWrap.inFn, Arch.UaccessWrap.outFn,
     Arch.UaccessWrap.fileInFn, Arch.UaccessWrap.fileOutFn])
