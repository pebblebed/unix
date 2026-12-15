-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import memory_management.page_alloc.share

/-! The printer's entry point for memory_management/page_alloc/share.c,
kept apart from the proof module so that an edit to model/Print.lean
rebuilds the generators alone (HACKING.md, "Build times"). It imports
the proof, so share.c cannot be emitted from a model whose proof
fails. -/

namespace MM.Share
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "shared" then s!"{i}->shared"
    else if g = "dropped" then s!"{i}->dropped"
    else s!"{g}[{i}]"   -- `live` is the model's word for the allocator's owner tag, in a call's body only
  prim    := fun p => s!"{p}()"
  cpu     := "cpu_id()"
  localType := fun x => if x = "f" then "struct frame *" else "uint64_t"
  wordType  := fun _ => "uint64_t"
  indexType := fun x => if x = "shared" ∨ x = "dropped" then "struct frame *" else "uint64_t"

def shareFn : Fn :=
  { name := "frame_share", params := "struct frame *f", paramNames := ["f"], body := share }
def dropFn : Fn :=
  { name := "frame_drop", params := "struct frame *f", paramNames := ["f"], body := drop, extraLocals := ["d"] }
def soleFn : Fn :=
  { name := "frame_sole", params := "struct frame *f", paramNames := ["f"], body := sole,
    retType := "bool", returns := some (.eq (.var "s") (.var "d")) }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/page_alloc/share.lean by `lake build share_gen`.
 * Do not edit. The Lean file holds the share count of a frame (the
 * references copy-on-write's mappings hold), the proofs that the
 * count is the references held, that no frame is freed while one is
 * held and that frame_sole's yes is true, and the printer that
 * produced this text. The two words are struct frame's (frame.h);
 * frame_free is frame.c's.
 */
#include <stdbool.h>
#include <stdint.h>
#include \"memory_management/page_alloc/frame.h\"
"

end MM.Share

def main : IO Unit :=
  IO.print (Model.emit MM.Share.ctx MM.Share.header
    [MM.Share.shareFn, MM.Share.dropFn, MM.Share.soleFn])
