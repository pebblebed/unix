-- Copyright 2026 Pebblebed Management Company, LLC.
import memory_management.page_alloc.frame

/-! The printer's entry point for memory_management/page_alloc/frame.c,
kept apart from the module so that it can be imported. -/

def main : IO Unit :=
  IO.print (Model.emit MemoryManagement.Frame.ctx MemoryManagement.Frame.header
    [MemoryManagement.Frame.allocFn, MemoryManagement.Frame.freeFn])
