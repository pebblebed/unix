-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import syscall.ucopy

/-! The printer's entry point for syscall/ucopy.c, kept apart from
the proof module so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). -/

namespace Syscall.Ucopy
open Model

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => g
  prim   := fun p =>
    if p = "panic_scratch_in" then "panic(\"copy_in_scratch: %lu bytes\", n)"
    else if p = "panic_scratch_out" then "panic(\"copy_out_scratch: %lu bytes\", n)"
    else if p = "panic_chunk_in" then "panic(\"vfs_copy_in_chunk: %lu bytes\", n)"
    else if p = "panic_chunk_out" then "panic(\"vfs_copy_out_chunk: %lu bytes\", n)"
    else if p = "panic_random" then "panic(\"copy_out_random: %lu bytes\", n)"
    else if p = "panic_stage_in" then "panic(\"vfs_copy_in_stage: %lu bytes\", n)"
    else s!"{p}()"
  localType := fun x =>
    if x = "word" then "uint32_t" else if x = "fr" then "struct frame *" else "uint64_t"

/-- A body over `(p, n)` that returns the HAL's residue. `left` is
assigned by the call's text. -/
def rangeFn (name : String) (body : Stmt) : Fn :=
  { name := name, params := "uint64_t p, uint64_t n", paramNames := ["p", "n"],
    body := body, retType := "uint64_t", retVal := some (.var "left"), extraLocals := ["left"] }

def fns : List Fn := [
  rangeFn "copy_in_scratch" copyInScratch,
  rangeFn "copy_out_scratch" copyOutScratch,
  rangeFn "vfs_copy_in_chunk" copyInChunk,
  rangeFn "vfs_copy_out_chunk" copyOutChunk,
  rangeFn "copy_out_random" copyOutRandom,
  { name := "copy_in_word", params := "uint64_t p, uint64_t *w", paramNames := ["p", "w"],
    body := copyInWord, retType := "uint64_t", retVal := some (.var "ret"),
    extraLocals := ["left"] },
  { name := "copy_out_word", params := "uint64_t p, uint64_t st", paramNames := ["p", "st"],
    body := copyOutWord, retType := "uint64_t", retVal := some (.var "left"),
    extraLocals := ["word", "left"] },
  { name := "copy_in_str", params := "char *dst, uint64_t src, uint64_t max",
    paramNames := ["dst", "src", "max"],
    body := copyInStr, retType := "uint64_t", retVal := some (.var "ret"),
    extraLocals := ["left", "c"] },
  { name := "exec_path", params := "uint64_t p", paramNames := ["p"],
    body := execPath, retType := "uint64_t", retVal := some (.var "ret"),
    extraLocals := ["left", "c"] },
  { name := "fpu_image_in", params := "uint8_t *img, uint64_t p", paramNames := ["img", "p"],
    body := copyInImage, retType := "uint64_t", retVal := some (.var "left"),
    extraLocals := ["left"] },
  { name := "vfs_copy_in_stage", params := "struct frame *fr, uint64_t p, uint64_t n",
    paramNames := ["fr", "p", "n"],
    body := copyInStage, retType := "uint64_t", retVal := some (.var "left"),
    extraLocals := ["left"] }
]

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from syscall/ucopy.lean by `lake build ucopy_gen`. Do not
 * edit. The Lean file holds the bodies between a primitive's call
 * and the HAL's user copy, the proof that every copy they ask for
 * lies inside the range their arguments name and fits the kernel
 * buffer (copies_within), and the printer that produced this text.
 * Each copy is asked for in one shape: u and len assigned, then the
 * call with them. The buffers and the chunk's fill are
 * syscall/ucopy_prims.h, and a pipe write's stage frame
 * (files/rw.lean); the callers are the dispatcher
 * (syscall/dispatch.lean), the file layer's chunk loops
 * (files/rw.lean) and the glue syscall/INVARIANTS.md lists.
 */
#include <stdint.h>
#include \"syscall/syscall.h\"
#include \"syscall/ucopy_prims.h\"
#include \"arch/x86_64/hal/user.h\"
#include \"lib/panic.h\"
#include \"memory_management/page_alloc/frame.h\"
#include \"files/pipe_prims.h\"   /* PIPE_BUF */
"

end Syscall.Ucopy

def main : IO Unit :=
  IO.print (Model.emit Syscall.Ucopy.ctx Syscall.Ucopy.header Syscall.Ucopy.fns)
