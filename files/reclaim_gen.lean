-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.reclaim

namespace Files.Reclaim
open Model

def ctx : Ctx where
  global := id
  indexed := fun g i => s!"{g}[{i}]"
  prim := id
  plain := fun _ => true
  localType := fun _ => "uint64_t"
  wordType := fun _ => "uint64_t"
  indexType := fun _ => "uint64_t"

def decision (name : String) (args : List String) (body : Stmt) : Fn :=
  { name := "reclaim_" ++ name, params := String.intercalate ", " (args.map ("uint64_t " ++ ·)),
    paramNames := args, body, retType := "uint64_t", retVal := some (.var "r") }

def header := "/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/reclaim.lean by `lake build reclaim_gen`. Do not edit.
 */
#include <stdint.h>
"

end Files.Reclaim

open Files.Reclaim in
def main : IO Unit :=
  IO.print (Model.emit ctx header [
    decision "scan" ["used"] scan,
    decision "isolate" ["clean", "busy", "builders"] isolate,
    decision "recheck" ["same", "clean"] recheck,
    decision "drop" ["valid", "shared", "dropped"] drop])
