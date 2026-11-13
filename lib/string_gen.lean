-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import lib.string_run

/-! The generator for lib/string.c: the printer's context and the
five routines of lib/string.lean. It imports the proofs
(lib/string_run.lean), so no C is emitted from a failed one. -/

namespace Lib.Str
open Model

/-- The one store target is `d`, a `uint8_t *`; every load is
through a pointer to const bytes. -/
def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "mbyte" then (if i = "d" then "*d" else s!"*(const uint8_t *)({i})")
    else s!"{g}[{i}]"
  prim    := fun p => p
  plain   := fun _ => true
  localType := fun x =>
    if x = "d" then "uint8_t *"
    else if x = "sp" ∨ x = "x" ∨ x = "y" then "const uint8_t *"
    else if x = "p" ∨ x = "sx" ∨ x = "sy" then "const char *"
    else if x = "n" then "size_t"
    else if x = "r" then "int"
    else "uint64_t"
  wordType := fun w => if w = "mbyte" then "uint8_t" else "uint64_t"
  indexType := fun w => if w = "mbyte" then "const uint8_t *" else "uint64_t"

def memcpyFn : Fn :=
  { name := "memcpy", params := "void *dst, const void *src, size_t n",
    paramNames := ["dst", "src", "n"], body := memcpyS,
    retType := "void *", retVal := some (.var "dst") }
def memsetFn : Fn :=
  { name := "memset", params := "void *dst, int c, size_t n",
    paramNames := ["dst", "c", "n"], body := memsetS,
    retType := "void *", retVal := some (.var "dst") }
def memcmpFn : Fn :=
  { name := "memcmp", params := "const void *a, const void *b, size_t n",
    paramNames := ["a", "b", "n"], body := memcmpS,
    retType := "int", retVal := some (.var "r") }
def strlenFn : Fn :=
  { name := "strlen", params := "const char *str", paramNames := ["str"],
    body := strlenS, retType := "size_t", retVal := some (.var "n") }
def strncmpFn : Fn :=
  { name := "strncmp", params := "const char *a, const char *b, size_t n",
    paramNames := ["a", "b", "n"], body := strncmpS,
    retType := "int", retVal := some (.var "r") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from lib/string.lean by `lake build string_gen`. Do not
 * edit. The Lean files hold five of lib/string.h's routines (memcpy,
 * memset, memcmp, strlen, strncmp), the proofs of what each writes,
 * reads and returns (lib/string_run.lean), and the printer that
 * produced this text. strstr is lib/strstr.c, trusted. memcpy and
 * memset are also what the compiler emits for struct copies and
 * clears; this file is built with the kernel's -ffreestanding
 * -fno-builtin, so no body here is compiled into a call of itself.
 */
#include <stddef.h>
#include <stdint.h>
#include \"lib/string.h\"
"

end Lib.Str

def main : IO Unit :=
  IO.print (Model.emit Lib.Str.ctx Lib.Str.header
    [Lib.Str.memcpyFn, Lib.Str.memsetFn, Lib.Str.memcmpFn, Lib.Str.strlenFn, Lib.Str.strncmpFn])
