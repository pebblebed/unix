-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_step
import concurrency.adaptive_spec

/-! The printer's entry point for concurrency/adaptive.c, kept apart
from the module so that it can be imported. It imports the step module
so that adaptive.c is never emitted without its proofs. -/

def main : IO Unit :=
  IO.print (Model.emit Concurrency.Adaptive.ctx Concurrency.Adaptive.header
    [Concurrency.Adaptive.acquireFn, Concurrency.Adaptive.releaseFn])
