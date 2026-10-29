-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.thread

/-! The printer's entry point, kept apart from the module so that
scheduler/loop.lean can import `threads.thread` and have a printer of
its own without colliding on `main`. -/

def main : IO Unit :=
  IO.print (Model.emit Threads.ctx Threads.header
    [Threads.claimFn, Threads.enterFn, Threads.leaveFn, Threads.wakeFn, Threads.drainedFn])
