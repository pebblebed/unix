-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.corelock

/-! The printer's entry point, kept apart from the module so that
other modules can import `concurrency.corelock` for its `acquire` and
`release` without colliding on `main`. -/

def main : IO Unit :=
  IO.print (Model.emit Concurrency.CoreLock.ctx Concurrency.CoreLock.header
    [Concurrency.CoreLock.acquireFn, Concurrency.CoreLock.serveFn,
     Concurrency.CoreLock.releaseFn])
