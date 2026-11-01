-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile_step

/-! The printer's entry point for concurrency/turnstile.c, kept apart
from the module so that it can be imported. It imports the step module
so that turnstile.c cannot be emitted from a model whose proof fails. -/

def main : IO Unit :=
  IO.print (Model.emit Concurrency.Turnstile.ctx Concurrency.Turnstile.header
    [Concurrency.Turnstile.blockFn, Concurrency.Turnstile.wakeoneFn])
