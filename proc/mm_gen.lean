-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import proc.futex
import proc.rmap
import proc.mm_thm
import proc.pager

/-! The printer's entry point for proc/mm.c, from proc/mm.lean, kept
apart from the proof modules so that an edit to model/Print.lean
rebuilds the generators alone (HACKING.md, "Build times"). It
imports proc/mm_thm.lean, which imports the step theorem's four
windows, so no C is emitted from a failed proof.

What is emitted is mm.lean's four functions (`new`, `fork`, `get`,
`put`), not its `test`, which is the callers (proc/proc.c,
proc/exec.c, proc/sys.c: trusted C, read against the test;
proc/INVARIANTS.md). The lock's index `l` emits nothing. The calls
print their text: the lock (adaptive_acquire and adaptive_release
on `&mm->lock`), the mm_fork_space and mm_release_space wrappers,
files/wcount.h's `vnode_image_get` and `vnode_image_put`, and
proc/mm_alloc.c's
`mm_alloc`, `mm_free` and `mm_account_copy`, trusted
(arch/x86_64/INVARIANTS.md). An mm is a number in the model and
`struct mm *` in the C; its words are `mm->refs`, `mm->space` and
`mm->exe`. All three are written only by read-modify-writes (the
count by compare-and-swap and fetch-and-add, the space and
executable vnode by an exchange), which is what makes the program
store-free (`prog_storeFree`). -/

namespace Proc.Mm
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Emitting C -/

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i =>
    if g = "next" ∨ g = "prev" then s!"{i}->{g}"
    else if g = "refs" then s!"{i}->refs"
    else if g = "mspace" then s!"{i}->space"
    else if g = "mexe" then s!"{i}->exe"
    else s!"{g}[{i}]"
  prim    := fun p => s!"{p}()"
  localType := fun x =>
    if x = "before" ∨ x = "after" then "struct reverse_link *"
    else if x = "mm" ∨ x = "n" then "struct mm *"
    else if x = "S" ∨ x = "sp" ∨ x = "ns" then "struct space *"
    else if x = "E" ∨ x = "ex" then "struct vnode *"
    else "uint64_t"
  wordType := fun x =>
    if x = "next" ∨ x = "prev" then "struct reverse_link *"
    else if x = "mspace" then "struct space *"
    else if x = "mexe" then "struct vnode *"
    else "uint64_t"
  plain := fun x => x = "next" ∨ x = "prev"
  indexType := fun x =>
    if x = "next" ∨ x = "prev" then "struct reverse_link *"
    else if x = "refs" ∨ x = "mspace" ∨ x = "mexe" then "struct mm *" else "uint64_t"

def joinFn : Fn :=
  { name := "rmap_join", params := "struct reverse_link *before, struct reverse_link *after",
    paramNames := ["before", "after"], body := Proc.Reverse.joinLinks }

def newFn : Fn :=
  { name := "mm_new", params := "struct space *S, struct vnode *E", paramNames := ["S", "E"],
    body := new, retType := "struct mm *", retVal := some (.var "n"), extraLocals := ["n"] }
def forkFn : Fn :=
  { name := "mm_fork", params := "struct mm *mm", paramNames := ["mm"],
    body := fork absAcquire absRelease, retType := "struct mm *", retVal := some (.var "n"),
    extraLocals := ["n", "ns"] }
def getFn : Fn :=
  { name := "mm_get", params := "struct mm *mm", paramNames := ["mm"],
    body := get, retType := "struct mm *", retVal := some (.var "mm") }
def tryFn : Fn :=
  { name := "mm_try_get", params := "struct mm *mm", paramNames := ["mm"],
    body := tryGet, retType := "bool", returns := some (.ne (v "ov") (.lit 0)) }
def putFn : Fn :=
  { name := "mm_put", params := "struct mm *mm", paramNames := ["mm"], body := put }

def classifyFn : Fn :=
  { name := "vma_classify", params := "uint64_t lo, uint64_t hi, uint64_t p",
    paramNames := ["lo", "hi", "p"], body := Proc.Vma.classify,
    retType := "uint64_t", retVal := some (.var "r") }

def fillFn : Fn :=
  { name := "pager_decide", params := "uint64_t current, uint64_t data",
    paramNames := ["current", "data"], body := Proc.PagerDecision.decideFill,
    retType := "uint64_t", retVal := some (.var "r") }

def vma_accessFn : Fn :=
  { name := "vma_access", params := "uint64_t readable, uint64_t writable, uint64_t need",
    paramNames := ["readable", "writable", "need"], body := Decision.vma_access.body,
    retType := "uint64_t", retVal := some (.var "r") }

def pager_cacheableFn : Fn :=
  { name := "pager_cacheable", params := "uint64_t extent, uint64_t clipped",
    paramNames := ["extent", "clipped"], body := Decision.pager_cacheable.body,
    retType := "uint64_t", retVal := some (.var "r") }

def rmap_currentFn : Fn :=
  { name := "rmap_current", params := "uint64_t saved, uint64_t epoch, uint64_t busy",
    paramNames := ["saved", "epoch", "busy"], body := Decision.rmap_current.body,
    retType := "uint64_t", retVal := some (.var "r") }

def rmap_pendingFn : Fn :=
  { name := "rmap_pending", params := "uint64_t seen, uint64_t epoch",
    paramNames := ["seen", "epoch"], body := Decision.rmap_pending.body,
    retType := "uint64_t", retVal := some (.var "r") }

def rmap_startFn : Fn :=
  { name := "rmap_start", params := "uint64_t off, uint64_t cut",
    paramNames := ["off", "cut"], body := Decision.rmap_start.body,
    retType := "uint64_t", retVal := some (.var "r") }

def futex_domainFn : Fn :=
  { name := "futex_domain", params := "uint64_t space, uint64_t obj, uint64_t shared",
    paramNames := ["space", "obj", "shared"], body := Decision.futex_domain.body,
    retType := "uint64_t", retVal := some (.var "r") }

def futex_offsetFn : Fn :=
  { name := "futex_offset", params := "uint64_t addr, uint64_t base, uint64_t off, uint64_t shared",
    paramNames := ["addr", "base", "off", "shared"], body := Decision.futex_offset.body,
    retType := "uint64_t", retVal := some (.var "r") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated by mm_gen from proc/mm.lean, proc/vma.lean and
 * proc/pager.lean with proc/rmap.lean and proc/futex.lean.
 * Do not edit.
 * The Lean files hold the mm's four functions, the proofs
 * (proc/mm_thm.lean: count_is_holders, counted_live, freed_clean,
 * get_counts_live, put_counts_live, last_put_alone, fork_free_alone,
 * space_in_hand, space_put_once, exe_count, exe_get_live,
 * exe_put_live, exe_put_once, exe_freed_clean, group_mm_live,
 * one_mm_a_space, call_holds_groups, lock_outlives, lock_mutex,
 * fork_excludes_call, sole_thread; inv_tso and lock_outlives_tso:
 * the same under x86-TSO) and the printer that produced this text.
 * The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); a record is made and freed, and
 * the bookkeeping copied, by proc/mm_alloc.c; a space is forked and
 * put by vm/space.h's; an executable vnode is taken and put by
 * files/wcount.h's image wrappers. The callers (proc/proc.c,
 * proc/exec.c, proc/sys.c)
 * are trusted C: what the proofs assume of them is
 * proc/INVARIANTS.md's list.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"proc/mm.h\"
#include \"proc/mm_prims.h\"
#include \"vm/space.h\"
#include \"files/wcount.h\"
"

end Proc.Mm

def main : IO Unit :=
  IO.print (Model.emit Proc.Mm.ctx Proc.Mm.header
    [Proc.Mm.joinFn, Proc.Mm.newFn, Proc.Mm.forkFn, Proc.Mm.getFn, Proc.Mm.tryFn, Proc.Mm.putFn, Proc.Mm.classifyFn, Proc.Mm.fillFn, Proc.Mm.vma_accessFn, Proc.Mm.pager_cacheableFn, Proc.Mm.rmap_currentFn, Proc.Mm.rmap_pendingFn, Proc.Mm.rmap_startFn, Proc.Mm.futex_domainFn, Proc.Mm.futex_offsetFn])
