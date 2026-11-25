-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.tmpfs_opts

/-! The generator for files/tmpfs_opts.c: the printer's context and
files/tmpfs_opts.lean's one function. -/

namespace Files.TmpfsOpts
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "pbyte" then s!"*(const uint8_t *)({i})"
    else if g.startsWith "o_" then s!"{i}->{g.drop 2}"
    else s!"{g}[{i}]"
  prim    := fun p => p
  plain   := fun _ => true
  localType := fun x => if x = "s" then "const char *" else if x = "o" then "struct tmpfs_opts *" else "uint64_t"
  wordType := fun _ => "uint64_t"
  indexType := fun w => if w = "pbyte" then "const char *" else "struct tmpfs_opts *"

def parseFn : Fn :=
  { name := "tmpfs_opts_parse",
    params := "const char *s, uint64_t len, uint64_t src0, struct tmpfs_opts *o",
    paramNames := ["s", "len", "src0", "o"], body := parseS,
    retType := "uint64_t", retVal := some (.var "err") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/tmpfs_opts.lean by `lake build tmpfs_opts_gen`.
 * Do not edit. The Lean files hold the reading of mount(2)'s data
 * string for the filesystem type \"tmpfs\", byte by byte, as the
 * reference kernel reads it; the proofs (files/tmpfs_opts_run.lean:
 * no byte is read past the length given, and the run ends within a
 * bound linear in it); and the printer that produced this text.
 */
#include <stdint.h>
#include \"files/tmpfs_opts.h\"
"

end Files.TmpfsOpts

def main : IO Unit :=
  IO.print (Model.emit Files.TmpfsOpts.ctx Files.TmpfsOpts.header [Files.TmpfsOpts.parseFn])
