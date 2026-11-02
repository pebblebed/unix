-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import concurrency.corelock

/-! The printer's entry point, kept apart from the module so that
other modules can import `concurrency.corelock` for its `acquire` and
`release` without colliding on `main`.
The printer's context, functions and header live here with `main`,
not in the proof module, so an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Concurrency.CoreLock
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => s!"l->{g}"
  prim   := fun p => s!"{p}()"

def acquireFn : Fn := { name := "corelock_acquire", params := "struct corelock *l", body := acquire1 }
def serveFn : Fn := { name := "corelock_serve", params := "struct corelock *l", body := serve1 }
def releaseFn : Fn := { name := "corelock_release", params := "struct corelock *l", body := release1 }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/corelock.lean by `lake build corelock_gen`.
 * Do not edit. The Lean file holds the model, the mutual-exclusion
 * proof, and the printer that produced this text.
 */
#include <stdint.h>
#include \"concurrency/corelock.h\"
#include \"concurrency/corelock_prims.h\"
"


end Concurrency.CoreLock

def main : IO Unit :=
  IO.print (Model.emit Concurrency.CoreLock.ctx Concurrency.CoreLock.header
    [Concurrency.CoreLock.acquireFn, Concurrency.CoreLock.serveFn,
     Concurrency.CoreLock.releaseFn])
