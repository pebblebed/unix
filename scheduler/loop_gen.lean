-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop

/-! The printer's entry point for scheduler/loop.c, kept apart from the
module so that `scheduler.loop` can be imported (it imports
`threads.thread`, which has a printer of its own in thread_gen.lean). -/

def main : IO Unit :=
  IO.print (Model.emit Scheduler.Loop.ctx Scheduler.Loop.header
    [Scheduler.Loop.scheduleFn, Scheduler.Loop.finishFn])
