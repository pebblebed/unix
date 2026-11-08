-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.mem

/-! The printer's entry point for files/mem.c, kept apart from the
proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Files.Mem
open Model

/-! ## Emitting C -/

/-- `buf` is the caller's kernel buffer, a byte array the thread owns,
so its store is a plain assignment (the module's docstring). -/
def ctx : Ctx where
  global := fun g => g
  prim   := fun p => s!"{p}()"
  plain  := fun w => w = "buf"
  wordType := fun w => if w = "buf" then "uint8_t" else "uint64_t"
  localType := fun x => if x = "buf" then "uint8_t *" else "uint64_t"

def zeroReadFn : Fn :=
  { name := "mem_zero_read", params := "uint8_t *buf, uint64_t n", paramNames := ["buf", "n"],
    body := zeroRead, retType := "uint64_t", retVal := some (.var "ret") }
def nullReadFn : Fn :=
  { name := "mem_null_read", params := "uint8_t *buf, uint64_t n", paramNames := ["buf", "n"],
    body := .seq (.prim "unused_buf") (.seq (.prim "unused_n") nullRead), retType := "uint64_t",
    retVal := some (.var "ret") }
def writeFn : Fn :=
  { name := "mem_write", params := "const uint8_t *buf, uint64_t n", paramNames := ["buf", "n"],
    body := .seq (.prim "unused_buf") memWrite, retType := "uint64_t", retVal := some (.var "ret") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/mem.lean by `lake build mem_gen`. Do not edit.
 * The Lean file holds /dev/zero's and /dev/null's read and write over
 * a kernel buffer, the proof that /dev/zero's store stays inside the
 * buffer (zero_in_bounds), and the printer that produced this text.
 * files/memdev.c registers them as the file operations of major 1.
 */
#include <stdint.h>
#include \"files/mem.h\"

#define unused_buf() (void)buf
#define unused_n() (void)n
"

end Files.Mem

def main : IO Unit :=
  IO.print (Model.emit Files.Mem.ctx Files.Mem.header [Files.Mem.zeroReadFn, Files.Mem.nullReadFn, Files.Mem.writeFn])
