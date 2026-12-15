-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Seq
import model.Tactics
import concurrency.adaptive_spec
import vm.tlb
import vm.space_prot

/-!
# vm/space.lean

Map, the batched unmap, the permission change and the destroy of a
space's user half (PLAN.md, item 9, address spaces, stages B and C,
and permissions), as vm/space_vm.c. This module holds the program and
its invariant; vm/space_sim.lean the link to the TLB machine and the
headlines. `space_protect(S, va, prot)` changes the permission of a
mapped page: a change that takes a right away is `narrow` (to
read-only, to copy-on-write or to none)
under the batch protocol (store, fence, cross-call, done), the rest
`widen` (vm/INVARIANTS.md, "Permissions"); `prm[v]` is the permission
half of entry `v`'s word, read as a `Perm` by vm/space_prot.lean. The
codes are read-only, writable, executable, none and copy-on-write
(`SPACE_PROT_COW`, read-only to the walker and marked: PLAN.md, item
9, copy-on-write; what a write fault does with the mark is
vm/space.c's, not this program's).

`space_map(S, va, f, prot)` writes the leaf entry of user page `va` of
space `S` to name frame `f` with permission `prot` (the word's two
halves are two model stores, `prm` then `pte`, and one store of the
C; `map` below says why that is the same); `space_unmap_run(S, va, n)` clears the
entries of the `n` pages from `va`, one batch, runs the shootdown
protocol of vm/tlb.lean once for the batch over the space's CPU set,
and returns the frames as a chain, each of which is by then in no TLB
and no table (`unmap_clean` below); `space_destroy(S)` frees a
space's user half as it stands, tables and frames, and then the space,
with no flush at all: its set is empty, so no CPU holds a pair of it
(`destroy_clean` below). All three run under the space's adaptive
lock, through its specification (concurrency/adaptive_spec.lean). The
protocol is vm/kva.lean's, with the owner the space's user half
instead of the kernel half: the snapshot is the space's set, not every
CPU, and the set changes as CPUs switch spaces, which the test program
does; the spaces themselves come and go, which it does too.

The words. `pte[e]` is the leaf entry `e` names (`pte_t *` in the C,
`e[0]`): 0 for none, `untouched` (a reserved value that is no frame:
the entry of a page not yet touched, which names none; vm/space.c)
or the frame it maps. A space's in-flight record is
`opn[S]` (`S->op.n`) and `opframe[S * SPACE_RUN_MAX + i]` for
`i < opn[S]` (`S->op.frame[i]`): the frames the space's batch has
detached so far; tlb.lean's `detached` status for the user half,
concrete. `next[f]` is the frame's chain link (`f->vnext`). `cr3[c]`
and `joined[c]` are ghost words of the model alone: the space CPU `c`
has loaded and the space it is joining (space + 1; 0 for none), what
tlb.lean's `cr3` and `joined` are and what the HAL's `struct
space::cpus` bitmask keeps (arch/x86_64/INVARIANTS.md, space_switch).
`dead` is a ghost local: set when the CPU's space is destroyed, it
and the pc say which spaces exist (`liveOf`), tlb.lean's `live`.
`own[X]` and `owe[q * MAX_CPUS + t]` are the test's (below): the CPU,
plus one, that space `X`'s thread was lent to or that took it for the
destroy, 0 while it is nobody's; and the space initiator `q`'s
eviction asks CPU `t` to leave, 0 when `t` owes `q` nothing, the
cross-call as its caller sees it (vm/space_switch.lean, `owe`).

The trusted primitives this module calls, each named by the call's
text and modelled by the statement inside the call (arch/x86_64/
INVARIANTS.md, "vm/space_prims.h"): `l = &S->lock` names the space's
lock, lock `S` of the model; `e = mmu_upte(S, va)` returns the leaf
entry of `va` in `S`, making the tables above it, and the model names
the entry by its page (`e = va`); `x = space_entry(e)` reads the entry
and answers its word by kind (0, `SPACE_UNTOUCHED` for any word that
is not zero and names no frame, else the word), one load to the
model; `word = space_word(f, prot)` and `f =
space_frame(x)` are the encoding of a present user entry and its
inverse, and the model identifies the word with the frame;
`space_bad_unmap(x)` and `space_bad_protect(x)` panic, by the kind of
`x`, on an entry that names no frame, paths the proof shows dead of
the test (its owner maps frames and never makes an untouched entry;
that no caller in the kernel reaches either so is proc/mm_calls.lean's
theorem of the callers' model);
`tlb_unmap_fence()` is the HAL's fence; `xcall2(XCALL_TLB_FLUSH, va,
n, S->cpus)` reads the space's set and flushes the `n` pages from `va`
on every member, returning when each has acknowledged
(concurrency/INVARIANTS.md, "Cross-call"): one `prim` to the program
and tlb.lean's `snapshot` followed by every member's `ack`;
`space_switch(T)` is the HAL's join then load (arch/x86_64/hal/mmu.c),
three ghost exchanges to the program and tlb.lean's `join` and `load`
(one step each here: that an eviction's handler never lands inside a
switch is vm/space_switch_thm.lean's theorem of the switch's own
text, not this module's);
`space_bad_run` panics on a batch longer than the record;
`S = space_create()` makes the space (vm/space.c), tlb.lean's `create`
of its root and the `map` of its one table; `space_destroy_check(S)`
panics unless the set is empty, a path the proof shows dead;
`space_half_free(S)` frees the half's tables and frames as they stand,
tlb.lean's `destroy`; `space_root_free(S)` frees the root and the
object, nothing to the model.

Two proofs, in the shape of kva.lean's. First, over the program with
the lock's specification inlined: a run's frames are held by their
owner or mapped at their pages in its space and by no other, the bad
paths are dead, the record of a space names its batch's frames, and a
CPU's ghost switch words say which space it has loaded and which it
is joining (`Inv`, `inv_step`). Second, the link to the TLB machine:
`Abs` reads a program state and any TLB contents as a state of
vm/tlb.lean, with a root and one table per space, the frames as pages,
each CPU's loaded and joined space off its ghost words and a space's
CPU set as the CPUs that have loaded or are joining it; every
instruction of the program is a stutter or a run of the machine's
steps (`sim`): the entry write is `map`, each clear of the batch
`unmap`, the cross-call `snapshot` then the members' `ack`s, the
record's clear `done`, the switch's first store `join` and its second
`load` (stutters when the CPU switches to the space it has loaded).
The create is tlb.lean's `create` then `map`, the destroy its
`destroy`, whose preconditions the program's invariant discharges: no
batch is in flight, and the set is empty, which is the eviction's
return and not a restriction of the test: any CPU may have loaded the
space, each such CPU was pushed to (`Inv.ev`), the wait saw each owe
nothing (`wtC`), and none can load it again, its thread being the
destroyer's from before the eviction (`ownD`). tlb.lean's invariant
therefore holds of every state the kernel and the hardware together
can reach, the program is never asked for a step the machine forbids
(`creachC_sim`), and `unmap_clean_c` and `destroy_clean_c` read off
`free_uncached` and `free_unreferenced`: every frame of the chain
`space_unmap_run` returns is in no CPU's TLB and in no table, and so
are a destroyed space's root, table and frames, no flush having been
done.

The test program: CPU `c` makes space `c + 1` (space 0 is the kernel
space, whose user half is empty) and owns a run of `K` pages of it,
page and frame `c * K + 2 + j` for `j < K` (0 is no frame and 1 the
untouched word, so neither is a page); at random it maps the run
page by page (with the code its last protection chose, read-only
before the first, so every code is a map's `prot` in some run),
unmaps it as one batch, or does one of the rounds of a space's
thread; `held` is the ghost flag that the run is unmapped. The
abstraction reads the space of a page off its number, since the test
gives each space its own pages; what the CPUs share is the TLB
machine, through the sets, and a space's set is any CPUs'.

A space's thread (PLAN.md, v7c2; vm/space_switch.lean's token, here
lent by the space's owner so that a thread exists only of a space
that does). The rounds: *lend*, the owner hands its space's thread,
if it is nobody's, to a CPU below MAX_CPUS; *attach*, a CPU that has
no thread takes one lent to it (`att`); *switch*, to the space of the
thread it has, or to the kernel space; *detach*, the thread is
nobody's again and the root stays loaded, the lazy root an eviction
is for; *leave*, XCALL_SPACE_LEAVE's handler and acknowledgement as
the target's own round: if the CPU owes an initiator and has the
request's space loaded it switches to the kernel space, and then owes
nothing; *destroy*, by the owner with the kernel space loaded and no
thread: it takes its space's thread, never to give it back (the
callers' proviso: no thread of the space runs again), evicts
(`space_evict` as vm/space_switch.lean has it for a caller: a request
pushed to each CPU whose root word names the space, the mask's read,
and the wait until none owes), destroys and halts. vm/
space_token_sim.py runs these rounds on executions, with the clauses
below checked and each piece turned off in turn.

Assumptions. As kva.lean's: the frame is unmapped at most at the one
page the owner mapped it at; the entries, the record and the links are
accessed under the space's lock (the DRF theorem is owed); the one
order the protocol itself needs, the clears before the set's read, is
the fence; the join's own order, the membership visible before the
root load, is the HAL's. The TLB machine is sequentially consistent.
A mask has a bit for a CPU below MAX_CPUS and the test lends a thread
to no other, so a CPU beyond it loads the kernel space alone. One
thread a space; the cross-call as `owe` (vm/space_switch.lean says
which of concurrency/xcall2.lean's theorems that is). The C compiler.
No wrap.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical

variable {n : Nat} {s : Sys n}

/-- No frame: the null pointer. -/
def fNONE : Expr := .sym "FRAME_NONE" 0
/-- The record's capacity: the longest batch, and the stride of the
record's slots in the model (a slot is below it). -/
def runMax : Expr := .sym "SPACE_RUN_MAX" 16

def pteOf (e : Expr) : Ref := Ref.at "pte" e
def opAt (S i : Expr) : Ref := Ref.at "opframe" (.add (.mul S runMax) i)
def opnOf (S : Expr) : Ref := Ref.at "opn" S
def nextOf (f : Expr) : Ref := Ref.at "next" f
def cr3Of (c : Expr) : Ref := Ref.at "cr3" c
def prmOf (e : Expr) : Ref := Ref.at "prm" e
def joinedOf (c : Expr) : Ref := Ref.at "joined" c

def acquireCall (acq : Stmt) : Stmt := .call "adaptive_acquire(l)" acq
def releaseCall (rel : Stmt) : Stmt := .call "adaptive_release(l)" rel
/-- The space's lock is lock `S` of the model. -/
def lockCall : Stmt := .call "l = &S->lock" (.assign "l" (.var "S"))

/-- `space_map(S, va, f, prot)`: the entry of an unmapped page comes to
name `f` with permission `prot`. No flush: a CPU holds no pair for an
entry that was empty. The word `space_word` makes carries both halves
and the C stores it once; the model's `prm` word, the permission half,
is written in the body of that call, while the entry is still empty
(the abstraction reads the permission of a mapped entry only), and the
`pte` word, the frame half, by the store the C prints. -/
def map (acq rel : Stmt) : Stmt :=
  .seq lockCall
  (.seq (acquireCall acq)
  (.seq (.call "e = mmu_upte(S, va)" (.assign "e" (.var "va")))
  (.seq (.load "x" (pteOf (.var "e")))
  (.seq (.ite (.ne (.var "x") (.lit 0))
          (.prim "space_bad_map")
          (.seq (.call "word = space_word(f, prot)"
                  (.seq (.assign "word" (.var "f")) (.store (prmOf (.var "e")) (.var "prot"))))
                (.store (pteOf (.var "e")) (.var "word"))))
        (releaseCall rel)))))

/-- The model's word of an untouched page: an entry that is not zero
and names no frame (PTE_LAZY in the C, with the permission the page
takes at its first touch; vm/space.c, "Untouched pages"). An entry is
of three kinds: none (0), untouched (this value) and mapped (the
frame). `space_entry` reads the entry and sorts its word: 0 for none,
`SPACE_UNTOUCHED` for every word that is not zero and names no frame,
else the word, which names a frame (vm/space_prims.h). The value is
below every frame of the test program (`pg`), so no frame is taken for
it; the C's macro is PTE_LAZY, a word no mapped entry is. -/
def untouched : Expr := .sym "SPACE_UNTOUCHED" 1

/-- `x = space_entry(e)`: the entry's word by its kind, one load. -/
def entryCall : Stmt := .call "x = space_entry(e)" (.load "x" (pteOf (.var "e")))

/-- The entry just read names no frame: none or untouched. The two
emitted functions that need a frame panic on it, each kind with its
own text (`space_bad_unmap(x)`, `space_bad_protect(x)`): a caller that
gets here has a broken lock (PLAN.md, x-space-entry-kinds, piece
(a)). -/
def noFrame : Cond := .or (.eq (.var "x") (.lit 0)) (.eq (.var "x") untouched)

/-- One page of the batch: record the frame, grow the record, clear
the entry, link the frame on the chain. -/
def unmapOne : Stmt :=
  .seq (.call "f = space_frame(x)" (.assign "f" (.var "x")))
  (.seq (.store (opAt (.var "S") (.var "i")) (.var "f"))
  (.seq (.store (opnOf (.var "S")) (.add (.var "i") (.lit 1)))
  (.seq (.store (pteOf (.var "e")) (.lit 0))
  (.seq (.store (nextOf (.var "f")) (.var "head"))
        (.assign "head" (.var "f"))))))

/-- The batch's loop body: the entry of page `va + i`, which must be
mapped: the panic on an entry that is none or untouched. -/
def unmapBody : Stmt :=
  .seq (.call "e = mmu_upte(S, va + (i << PAGE_SHIFT))" (.assign "e" (.add (.var "va") (.var "i"))))
  (.seq entryCall
  (.seq (.ite noFrame (.prim "space_bad_unmap") unmapOne)
        (.assign "i" (.add (.var "i") (.lit 1)))))

/-- `head = space_unmap_run(S, va, n)`: the protocol over a batch.
Clear the `n` entries one by one, each recorded as detached first,
then fence, read the space's set and flush the run on every member by
one cross-call, and mark the record empty; return the chain. -/
def unmapRun (acq rel : Stmt) : Stmt :=
  .seq (.ite (.lt runMax (.var "n")) (.prim "space_bad_run") .skip)
  (.seq lockCall
  (.seq (acquireCall acq)
  (.seq (.assign "head" fNONE)
  (.seq (.assign "i" (.lit 0))
  (.seq (.«while» (.lt (.var "i") (.var "n")) unmapBody)
  (.seq (.call "tlb_unmap_fence()" .fence)
  (.seq (.prim "space_flush")
  (.seq (.store (opnOf (.var "S")) (.lit 0))
        (releaseCall rel)))))))))

/-- The stride of a request's per-CPU words in the model, and the
number of CPUs a mask has a bit for; the C's MAX_CPUS. -/
def maxCpus : Expr := .sym "MAX_CPUS" 4096
def ownOf (X : Expr) : Ref := Ref.at "own" X
def oweOf (q t : Expr) : Ref := Ref.at "owe" (.add (.mul q maxCpus) t)

/-- `space_switch(T)` to the model: join `T` (the ghost word says
`T + 1`), load it (the ghost root word), done joining. The HAL does
the three as join then load (arch/x86_64/hal/mmu.c). Each is an
exchange: the membership is a locked instruction and the root load
drains the store buffer, so another CPU's read of either word (the
eviction's, below) is of memory. -/
def switchCall : Stmt :=
  .call "space_switch(T)"
    (.ghost (.seq (.xchg "_" (joinedOf .cpu) (.add (.var "T") (.lit 1)))
            (.seq (.xchg "_" (cr3Of .cpu) (.var "T"))
                  (.xchg "_" (joinedOf .cpu) (.lit 0)))))

/-- `space_destroy(S)`: under the space's lock, the trusted check that
the space's set is empty (the proof shows it is: `destroy_step`), then
the trusted free of the user half's tables and frames as they stand,
which to the model is tlb.lean's `destroy` (the ghost `dead` marks
it); the lock released, the root frame and the object. No flush: the
machine's `destroy_clean`. -/
def destroy (acq rel : Stmt) : Stmt :=
  .seq lockCall
  (.seq (acquireCall acq)
  (.seq (.prim "space_destroy_check")
  (.seq (.call "space_half_free(S)" (.assign "dead" (.lit 1)))
  (.seq (releaseCall rel)
        (.prim "space_root_free")))))

/-- `SPACE_PROT_R`: the model's code for a read-only page. The codes
are the HAL's `SPACE_PROT_*` (space.h): 0 read-only, 1 writable, 2
executable, 4 kept with no access (`SPACE_PROT_NONE`, the present bit
clear and the frame kept; PLAN.md decision 14); `permOfProt` reads
them as `Perm` (vm/space_prot.lean). -/
def rNONE : Expr := .sym "SPACE_PROT_R" 0
def pNONE : Expr := .sym "SPACE_PROT_NONE" 4
/-- `SPACE_PROT_COW`: read-only to the walker and marked copy-on-write
(vm/space_prot.lean, `PROT_COW`). -/
def pCOW : Expr := .sym "SPACE_PROT_COW" 8
/-- The permission the narrowing stores first: `SPACE_PROT_NONE` when
that is the target, copy-on-write when that is, read-only otherwise;
`prot - prot % 4` on the codes, `prot & ~(SPACE_PROT_W |
SPACE_PROT_X)` in the C, the same number. -/
def floorProt : Expr := .sub (.var "prot") (.mod (.var "prot") (.lit 4))

/-- The narrowing half of `space_protect`: the page goes to read-only
by a store of the entry's word (the model's `prm` word is the word's
permission half, the frame half staying), then the batch protocol:
fence, the cross-call over the space's set, and `done` (the ghost
`pdone`, the record not being needed since nothing is detached). -/
def narrowing : Stmt :=
  .seq (.call "word = space_word(f, prot & ~(uint64_t)(SPACE_PROT_W | SPACE_PROT_X))" (.assign "word" floorProt))
  (.seq (.store (prmOf (.var "e")) (.var "word"))
  (.seq (.call "tlb_unmap_fence()" .fence)
  (.seq (.prim "space_flush_one")
  (.seq (.ghost (.assign "pdone" (.lit 1)))
        (.assign "old" floorProt)))))

/-- The widening half: a store of the entry's word with the larger
permission; no flush. -/
def widening : Stmt :=
  .seq (.call "word = space_word(f, prot)" (.assign "word" (.var "prot")))
       (.store (prmOf (.var "e")) (.var "word"))

/-- `space_protect(S, va, prot)`: change the permission of the mapped
page `va` of `S` to `prot`, under the space's lock. A change that takes
a right away (`¬ Perm.le old prot` on the codes, vm/space_prot.lean's
`takes_right_iff`: `old` is not `prot` and not NONE, and is not
read-only or copy-on-write unless `prot` is NONE; the test is written
as a conjunction of the two "unless", which is the same condition and
prints without an `&&` under an `||`) narrows first, to
NONE, to copy-on-write or to read-only, under the unmap protocol over the space's set; the widening
then needs no flush. A change that only gives rights is the widening
alone. -/
def protect (acq rel : Stmt) : Stmt :=
  .seq lockCall
  (.seq (acquireCall acq)
  (.seq (.call "e = mmu_upte(S, va)" (.assign "e" (.var "va")))
  (.seq entryCall
  (.seq (.ite noFrame
          (.prim "space_bad_protect")
          (.seq (.call "f = space_frame(x)" (.assign "f" (.var "x")))
          (.seq (.call "old = space_prot(x)" (.load "old" (prmOf (.var "e"))))
          (.seq (.ite (.and (.and (.ne (.var "old") (.var "prot")) (.ne (.var "old") pNONE))
                            (.and (.or (.ne (.var "old") rNONE) (.eq (.var "prot") pNONE))
                                  (.or (.ne (.var "old") pCOW) (.eq (.var "prot") pNONE))))
                   narrowing .skip)
                (.ite (.ne (.var "old") (.var "prot")) widening .skip)))))
        (releaseCall rel)))))

/-- Pages per CPU in the test program. -/
def K : Nat := 4

/-- The trusted scan of `space_tables_detach(S, va, end)`
(vm/space_prims.h; arch/x86_64/hal/mmu.c, mmu_utables_detach), as the
model has it: `k` is nonzero only if every entry of the space's table
is zero. The model's table is the run's `K` entries, read one by one;
the primitive may also answer zero for an empty table (a space of two
groups: vm/INVARIANTS.md, "Empty tables"), which is the `choose`. -/
def trimScan : Stmt :=
  .seq (.choose "k" (.lit 2))
  (.seq (.assign "j" (.lit 0))
        (.«while» (.lt (.var "j") (.lit K))
          (.seq (.load "x" (pteOf (.add (.var "va") (.var "j"))))
          (.seq (.ite (.ne (.var "x") (.lit 0)) (.assign "k" (.lit 0)) .skip)
                (.assign "j" (.add (.var "j") (.lit 1)))))))

/-- `space_trim(S, va, end)`: under the space's lock, the empty page
tables of the range are detached (the trusted primitive: the entry
above each cleared, the frames on the space's record `S->tgone`); if
any was, the fence, one cross-call under which every member of the
space's set drops every pair it holds, and the frames go back. To
the model the space's user half is one table: the ghost `gone` is 0
while it is there, 2 from its detach (tlb.lean's `unmap` of the
root's entry, which opens the operation) to the cross-call's return,
and 1 once it is free (`done`), until a mapper's reserve makes one
again (`map`, the test's reserve round). `space_tables_free` hands
to the allocator what `done` has freed: nothing to the model, and
after the cross-call in the text. -/
def trim (acq rel : Stmt) : Stmt :=
  .seq lockCall
  (.seq (acquireCall acq)
  (.seq (.call "k = space_tables_detach(S, va, end)" trimScan)
  (.seq (.ite (.ne (.var "k") (.lit 0))
          (.seq (.ghost (.assign "gone" (.lit 2)))
          (.seq (.call "tlb_unmap_fence()" .fence)
          (.seq (.prim "space_flush_all")
          (.seq (.ghost (.assign "gone" (.lit 1)))
                (.prim "space_tables_free")))))
          .skip)
        (releaseCall rel))))

/-- `space_evict(S)` as its caller sees it (vm/space_switch.lean has
the text; PLAN.md, v7c): a request pushed to every CPU that has `S`
loaded, then the wait until none owes. The mask's read is the read of
each CPU's root word. (The counter is `tc`: the lock's real body has
a private local `t`, and the two share a CPU's locals.) -/
def evictH : Stmt :=
  .seq (.assign "tc" (.lit 0))
  (.seq (.«while» (.lt (.var "tc") maxCpus)
          (.seq (.load "y" (cr3Of (.var "tc")))
          (.seq (.ite (.eq (.var "y") (.var "S")) (.xchg "_" (oweOf .cpu (.var "tc")) (.var "S")) .skip)
                (.assign "tc" (.add (.var "tc") (.lit 1))))))
  (.seq (.assign "tc" (.lit 0))
        (.«while» (.lt (.var "tc") maxCpus)
          (.seq (.load "d" (oweOf .cpu (.var "tc")))
          (.seq (.«while» (.ne (.var "d") (.lit 0)) (.load "d" (oweOf .cpu (.var "tc"))))
                (.assign "tc" (.add (.var "tc") (.lit 1))))))))

/-- XCALL_SPACE_LEAVE's handler and the acknowledgement, as the
target's own round: if this CPU owes initiator `q` a run, then, the
request's space being the one loaded, the switch to the kernel space;
and it owes no more. -/
def leaveH : Stmt :=
  .seq (.choose "q" maxCpus)
  (.seq (.load "arg" (oweOf (.var "q") .cpu))
        (.ite (.ne (.var "arg") (.lit 0))
          (.seq (.load "cur" (cr3Of .cpu))
          (.seq (.ite (.eq (.var "cur") (.var "arg")) (.seq (.assign "T" (.lit 0)) switchCall) .skip)
                (.xchg "_" (oweOf (.var "q") .cpu) (.lit 0))))
          .skip))

/-- What a CPU does at random in one round: the operations of the
earlier stages, and the rounds of a space's thread and its eviction
(the module's head, "The test program"). -/
def dispatch (acq rel : Stmt) : Stmt :=
  .seq (.choose "op" (.lit 9))
    (.ite (.eq (.var "op") (.lit 0))
      (.ite (.and (.ne (.var "held") (.lit 0)) (.eq (.var "gone") (.lit 0)))
        (.seq (.assign "i" (.lit 0))
        (.seq (.«while» (.lt (.var "i") (.lit K))
                (.seq (.assign "va" (.add (.var "run") (.var "i")))
                (.seq (.assign "f" (.var "va"))
                (.seq (.call "space_map(S, va, f, prot)" (map acq rel))
                      (.assign "i" (.add (.var "i") (.lit 1)))))))
              (.ghost (.assign "held" (.lit 0)))))
        .skip)
      (.ite (.eq (.var "op") (.lit 1))
        (.ite (.eq (.var "held") (.lit 0))
          (.seq (.assign "va" (.var "run"))
          (.seq (.assign "n" (.lit K))
          (.seq (.call "head = space_unmap_run(S, va, n)" (unmapRun acq rel))
                (.ghost (.assign "held" (.lit 1))))))
          .skip)
        (.ite (.lt (.var "op") (.lit 4))
          (.seq (.ite (.eq (.var "op") (.lit 2)) (.assign "T" (.var "att")) (.assign "T" (.lit 0)))
                switchCall)
        (.ite (.eq (.var "op") (.lit 4))
          (.ite (.and (.eq (.var "T") (.lit 0)) (.eq (.var "att") (.lit 0)))
            (.seq (.cas "o" (ownOf (.var "S")) (.lit 0) (.add .cpu (.lit 1)))
                  (.ite (.eq (.var "o") (.lit 0))
                    (.seq (.call "space_evict(S)" evictH)
                          (.call "space_destroy(S)" (destroy acq rel)))
                    .skip))
            .skip)
        (.ite (.eq (.var "op") (.lit 5))
          (.seq (.choose "to" maxCpus)
                (.cas "o" (ownOf (.var "S")) (.lit 0) (.add (.var "to") (.lit 1))))
        (.ite (.eq (.var "op") (.lit 6))
          (.ite (.and (.eq (.var "att") (.lit 0)) (.lt .cpu maxCpus))
            (.seq (.choose "X" maxCpus)
            (.seq (.assign "X" (.add (.var "X") (.lit 1)))
            (.seq (.load "o" (ownOf (.var "X")))
                  (.ite (.eq (.var "o") (.add .cpu (.lit 1))) (.assign "att" (.var "X")) .skip))))
            .skip)
        (.ite (.eq (.var "op") (.lit 7))
          (.ite (.ne (.var "att") (.lit 0))
            (.seq (.assign "h" (.var "att"))
            (.seq (.assign "att" (.lit 0))
                  (.xchg "_" (ownOf (.var "h")) (.lit 0))))
            .skip)
          (.ite (.lt .cpu maxCpus) leaveH .skip))))))))

/-- After each round, while the space exists and its run is mapped, at
random: protect the run's first page with a code chosen below nine
(read-only, writable, executable, none, copy-on-write; a choice that
is no code does nothing). `prot` keeps the code, and the next
`space_map`s of the run take it: the map's permission is whatever the
last protection chose, read-only before the first. -/
def protectHarness (acq rel : Stmt) : Stmt :=
  .ite (.and (.eq (.var "dead") (.lit 0)) (.eq (.var "held") (.lit 0)))
    (.seq (.choose "pr" (.lit 9))
    (.ite (.or (.and (.ne (.var "pr") (.lit 3)) (.lt (.var "pr") (.lit 5))) (.eq (.var "pr") pCOW))
      (.seq (.assign "va" (.var "run"))
      (.seq (.assign "prot" (.var "pr"))
            (.call "space_protect(S, va, prot)" (protect acq rel))))
      .skip))
    .skip

/-- After the protection, while the space exists, at random: trim
the run's table, whatever stands in it (a table with an entry is
kept: the scan), or, the table gone, reserve one again
(`space_reserve`, vm/space.c: the machine's `map` of a free page at
the root's entry; the map round asks for it, `gone` zero). The
owner's rounds come one after another, which is what the mm lock of
the space's one group gives the kernel's mappers. -/
def trimHarness (acq rel : Stmt) : Stmt :=
  .ite (.eq (.var "dead") (.lit 0))
    (.seq (.choose "tr" (.lit 3))
    (.ite (.eq (.var "tr") (.lit 1))
      (.ite (.eq (.var "gone") (.lit 0))
        (.seq (.assign "va" (.var "run"))
              (.call "space_trim(S, va, end)" (trim acq rel)))
        .skip)
      (.ite (.and (.eq (.var "tr") (.lit 2)) (.eq (.var "gone") (.lit 1)))
        (.ghost (.assign "gone" (.lit 0)))
        .skip)))
    .skip

/-- What every CPU in the proof runs: it makes its space, `cpu + 1`
(`space_create`, the machine's `create` and the `map` of the space's
table); its run starts at page `cpu * K + 2` and its frames are its
pages; then at random it maps the run page by page, unmaps it as a
batch, switches to its space or to the kernel space, or, when it has
the kernel space loaded, destroys its space, populated or not, and
halts; and, while the run is mapped, protects its first page. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.seq (.ghost (.assign "held" (.lit 1)))
  (.seq (.assign "run" (.add (.mul .cpu (.lit K)) (.lit 2)))
  (.seq (.call "S = space_create()" (.assign "S" (.add .cpu (.lit 1))))
  (.«while» (.eq (.var "dead") (.lit 0))
    (.seq (dispatch acq rel) (.seq (protectHarness acq rel) (trimHarness acq rel)))))))

/-- The program the proof is over, the lock's specification inlined. -/
def progA : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 8000 in
theorem progA_eq : progA =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .assign "held" (.lit 1),   -- 2
      .assign "run" (.add (.mul .cpu (.lit 4)) (.lit 2)),   -- 3
      .assign "S" (.add .cpu (.lit 1)),   -- 4
      .br (.eq (.var "dead") (.lit 0)) 229,   -- 5
      .choose "op" (.lit 9),   -- 6
      .br (.eq (.var "op") (.lit 0)) 36,   -- 7
      .br (.and (.ne (.var "held") (.lit 0)) (.eq (.var "gone") (.lit 0))) 35,   -- 8
      .assign "i" (.lit 0),   -- 9
      .br (.lt (.var "i") (.lit 4)) 33,   -- 10
      .assign "va" (.add (.var "run") (.var "i")),   -- 11
      .assign "f" (.var "va"),   -- 12
      .assign "l" (.var "S"),   -- 13
      .assign "me" .cpu,   -- 14
      .load "self" (Ref.at "current" (.var "me")),   -- 15
      .br .tt 22,   -- 16
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 17
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 21,   -- 18
      .jmp 22,   -- 19
      .jmp 21,   -- 20
      .jmp 16,   -- 21
      .assign "e" (.var "va"),   -- 22
      .load "x" (Ref.at "pte" (.var "e")),   -- 23
      .br (.ne (.var "x") (.lit 0)) 27,   -- 24
      .prim "space_bad_map",   -- 25
      .jmp 30,   -- 26
      .assign "word" (.var "f"),   -- 27
      .store (Ref.at "prm" (.var "e")) (.var "prot"),   -- 28
      .store (Ref.at "pte" (.var "e")) (.var "word"),   -- 29
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 30
      .assign "i" (.add (.var "i") (.lit 1)),   -- 31
      .jmp 10,   -- 32
      .assign "held" (.lit 0),   -- 33
      .jmp 35,   -- 34
      .jmp 155,   -- 35
      .br (.eq (.var "op") (.lit 1)) 75,   -- 36
      .br (.eq (.var "held") (.lit 0)) 74,   -- 37
      .assign "va" (.var "run"),   -- 38
      .assign "n" (.lit 4),   -- 39
      .br (.lt (.sym "SPACE_RUN_MAX" 16) (.var "n")) 43,   -- 40
      .prim "space_bad_run",   -- 41
      .jmp 43,   -- 42
      .assign "l" (.var "S"),   -- 43
      .assign "me" .cpu,   -- 44
      .load "self" (Ref.at "current" (.var "me")),   -- 45
      .br .tt 52,   -- 46
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 47
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 51,   -- 48
      .jmp 52,   -- 49
      .jmp 51,   -- 50
      .jmp 46,   -- 51
      .assign "head" (.sym "FRAME_NONE" 0),   -- 52
      .assign "i" (.lit 0),   -- 53
      .br (.lt (.var "i") (.var "n")) 68,   -- 54
      .assign "e" (.add (.var "va") (.var "i")),   -- 55
      .load "x" (Ref.at "pte" (.var "e")),   -- 56
      .br (.or (.eq (.var "x") (.lit 0)) (.eq (.var "x") (.sym "SPACE_UNTOUCHED" 1))) 60,   -- 57
      .prim "space_bad_unmap",   -- 58
      .jmp 66,   -- 59
      .assign "f" (.var "x"),   -- 60
      .store (Ref.at "opframe" (.add (.mul (.var "S") (.sym "SPACE_RUN_MAX" 16)) (.var "i"))) (.var "f"),   -- 61
      .store (Ref.at "opn" (.var "S")) (.add (.var "i") (.lit 1)),   -- 62
      .store (Ref.at "pte" (.var "e")) (.lit 0),   -- 63
      .store (Ref.at "next" (.var "f")) (.var "head"),   -- 64
      .assign "head" (.var "f"),   -- 65
      .assign "i" (.add (.var "i") (.lit 1)),   -- 66
      .jmp 54,   -- 67
      .fence,   -- 68
      .prim "space_flush",   -- 69
      .store (Ref.at "opn" (.var "S")) (.lit 0),   -- 70
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 71
      .assign "held" (.lit 1),   -- 72
      .jmp 74,   -- 73
      .jmp 155,   -- 74
      .br (.lt (.var "op") (.lit 4)) 84,   -- 75
      .br (.eq (.var "op") (.lit 2)) 79,   -- 76
      .assign "T" (.var "att"),   -- 77
      .jmp 80,   -- 78
      .assign "T" (.lit 0),   -- 79
      .xchg "_" (Ref.at "joined" .cpu) (.add (.var "T") (.lit 1)),   -- 80
      .xchg "_" (Ref.at "cr3" .cpu) (.var "T"),   -- 81
      .xchg "_" (Ref.at "joined" .cpu) (.lit 0),   -- 82
      .jmp 155,   -- 83
      .br (.eq (.var "op") (.lit 4)) 120,   -- 84
      .br (.and (.eq (.var "T") (.lit 0)) (.eq (.var "att") (.lit 0))) 119,   -- 85
      .cas "o" (Ref.at "own" (.var "S")) (.lit 0) (.add .cpu (.lit 1)),   -- 86
      .br (.eq (.var "o") (.lit 0)) 118,   -- 87
      .assign "tc" (.lit 0),   -- 88
      .br (.lt (.var "tc") (.sym "MAX_CPUS" 4096)) 96,   -- 89
      .load "y" (Ref.at "cr3" (.var "tc")),   -- 90
      .br (.eq (.var "y") (.var "S")) 94,   -- 91
      .xchg "_" (Ref.at "owe" (.add (.mul .cpu (.sym "MAX_CPUS" 4096)) (.var "tc"))) (.var "S"),   -- 92
      .jmp 94,   -- 93
      .assign "tc" (.add (.var "tc") (.lit 1)),   -- 94
      .jmp 89,   -- 95
      .assign "tc" (.lit 0),   -- 96
      .br (.lt (.var "tc") (.sym "MAX_CPUS" 4096)) 104,   -- 97
      .load "d" (Ref.at "owe" (.add (.mul .cpu (.sym "MAX_CPUS" 4096)) (.var "tc"))),   -- 98
      .br (.ne (.var "d") (.lit 0)) 102,   -- 99
      .load "d" (Ref.at "owe" (.add (.mul .cpu (.sym "MAX_CPUS" 4096)) (.var "tc"))),   -- 100
      .jmp 99,   -- 101
      .assign "tc" (.add (.var "tc") (.lit 1)),   -- 102
      .jmp 97,   -- 103
      .assign "l" (.var "S"),   -- 104
      .assign "me" .cpu,   -- 105
      .load "self" (Ref.at "current" (.var "me")),   -- 106
      .br .tt 113,   -- 107
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 108
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 112,   -- 109
      .jmp 113,   -- 110
      .jmp 112,   -- 111
      .jmp 107,   -- 112
      .prim "space_destroy_check",   -- 113
      .assign "dead" (.lit 1),   -- 114
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 115
      .prim "space_root_free",   -- 116
      .jmp 118,   -- 117
      .jmp 119,   -- 118
      .jmp 155,   -- 119
      .br (.eq (.var "op") (.lit 5)) 124,   -- 120
      .choose "to" (.sym "MAX_CPUS" 4096),   -- 121
      .cas "o" (Ref.at "own" (.var "S")) (.lit 0) (.add (.var "to") (.lit 1)),   -- 122
      .jmp 155,   -- 123
      .br (.eq (.var "op") (.lit 6)) 134,   -- 124
      .br (.and (.eq (.var "att") (.lit 0)) (.lt .cpu (.sym "MAX_CPUS" 4096))) 133,   -- 125
      .choose "X" (.sym "MAX_CPUS" 4096),   -- 126
      .assign "X" (.add (.var "X") (.lit 1)),   -- 127
      .load "o" (Ref.at "own" (.var "X")),   -- 128
      .br (.eq (.var "o") (.add .cpu (.lit 1))) 132,   -- 129
      .assign "att" (.var "X"),   -- 130
      .jmp 132,   -- 131
      .jmp 133,   -- 132
      .jmp 155,   -- 133
      .br (.eq (.var "op") (.lit 7)) 141,   -- 134
      .br (.ne (.var "att") (.lit 0)) 140,   -- 135
      .assign "h" (.var "att"),   -- 136
      .assign "att" (.lit 0),   -- 137
      .xchg "_" (Ref.at "own" (.var "h")) (.lit 0),   -- 138
      .jmp 140,   -- 139
      .jmp 155,   -- 140
      .br (.lt .cpu (.sym "MAX_CPUS" 4096)) 155,   -- 141
      .choose "q" (.sym "MAX_CPUS" 4096),   -- 142
      .load "arg" (Ref.at "owe" (.add (.mul (.var "q") (.sym "MAX_CPUS" 4096)) .cpu)),   -- 143
      .br (.ne (.var "arg") (.lit 0)) 154,   -- 144
      .load "cur" (Ref.at "cr3" .cpu),   -- 145
      .br (.eq (.var "cur") (.var "arg")) 152,   -- 146
      .assign "T" (.lit 0),   -- 147
      .xchg "_" (Ref.at "joined" .cpu) (.add (.var "T") (.lit 1)),   -- 148
      .xchg "_" (Ref.at "cr3" .cpu) (.var "T"),   -- 149
      .xchg "_" (Ref.at "joined" .cpu) (.lit 0),   -- 150
      .jmp 152,   -- 151
      .xchg "_" (Ref.at "owe" (.add (.mul (.var "q") (.sym "MAX_CPUS" 4096)) .cpu)) (.lit 0),   -- 152
      .jmp 154,   -- 153
      .jmp 155,   -- 154
      .br (.and (.eq (.var "dead") (.lit 0)) (.eq (.var "held") (.lit 0))) 191,   -- 155
      .choose "pr" (.lit 9),   -- 156
      .br (.or (.and (.ne (.var "pr") (.lit 3)) (.lt (.var "pr") (.lit 5))) (.eq (.var "pr") (.sym "SPACE_PROT_COW" 8))) 190,   -- 157
      .assign "va" (.var "run"),   -- 158
      .assign "prot" (.var "pr"),   -- 159
      .assign "l" (.var "S"),   -- 160
      .assign "me" .cpu,   -- 161
      .load "self" (Ref.at "current" (.var "me")),   -- 162
      .br .tt 169,   -- 163
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 164
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 168,   -- 165
      .jmp 169,   -- 166
      .jmp 168,   -- 167
      .jmp 163,   -- 168
      .assign "e" (.var "va"),   -- 169
      .load "x" (Ref.at "pte" (.var "e")),   -- 170
      .br (.or (.eq (.var "x") (.lit 0)) (.eq (.var "x") (.sym "SPACE_UNTOUCHED" 1))) 174,   -- 171
      .prim "space_bad_protect",   -- 172
      .jmp 188,   -- 173
      .assign "f" (.var "x"),   -- 174
      .load "old" (Ref.at "prm" (.var "e")),   -- 175
      .br (.and (.and (.ne (.var "old") (.var "prot")) (.ne (.var "old") (.sym "SPACE_PROT_NONE" 4))) (.and (.or (.ne (.var "old") (.sym "SPACE_PROT_R" 0)) (.eq (.var "prot") (.sym "SPACE_PROT_NONE" 4))) (.or (.ne (.var "old") (.sym "SPACE_PROT_COW" 8)) (.eq (.var "prot") (.sym "SPACE_PROT_NONE" 4))))) 184,   -- 176
      .assign "word" (.sub (.var "prot") (.mod (.var "prot") (.lit 4))),   -- 177
      .store (Ref.at "prm" (.var "e")) (.var "word"),   -- 178
      .fence,   -- 179
      .prim "space_flush_one",   -- 180
      .assign "pdone" (.lit 1),   -- 181
      .assign "old" (.sub (.var "prot") (.mod (.var "prot") (.lit 4))),   -- 182
      .jmp 184,   -- 183
      .br (.ne (.var "old") (.var "prot")) 188,   -- 184
      .assign "word" (.var "prot"),   -- 185
      .store (Ref.at "prm" (.var "e")) (.var "word"),   -- 186
      .jmp 188,   -- 187
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 188
      .jmp 190,   -- 189
      .jmp 191,   -- 190
      .br (.eq (.var "dead") (.lit 0)) 228,   -- 191
      .choose "tr" (.lit 3),   -- 192
      .br (.eq (.var "tr") (.lit 1)) 224,   -- 193
      .br (.eq (.var "gone") (.lit 0)) 223,   -- 194
      .assign "va" (.var "run"),   -- 195
      .assign "l" (.var "S"),   -- 196
      .assign "me" .cpu,   -- 197
      .load "self" (Ref.at "current" (.var "me")),   -- 198
      .br .tt 205,   -- 199
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 200
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 204,   -- 201
      .jmp 205,   -- 202
      .jmp 204,   -- 203
      .jmp 199,   -- 204
      .choose "k" (.lit 2),   -- 205
      .assign "j" (.lit 0),   -- 206
      .br (.lt (.var "j") (.lit 4)) 214,   -- 207
      .load "x" (Ref.at "pte" (.add (.var "va") (.var "j"))),   -- 208
      .br (.ne (.var "x") (.lit 0)) 212,   -- 209
      .assign "k" (.lit 0),   -- 210
      .jmp 212,   -- 211
      .assign "j" (.add (.var "j") (.lit 1)),   -- 212
      .jmp 207,   -- 213
      .br (.ne (.var "k") (.lit 0)) 221,   -- 214
      .assign "gone" (.lit 2),   -- 215
      .fence,   -- 216
      .prim "space_flush_all",   -- 217
      .assign "gone" (.lit 1),   -- 218
      .prim "space_tables_free",   -- 219
      .jmp 221,   -- 220
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 221
      .jmp 223,   -- 222
      .jmp 227,   -- 223
      .br (.and (.eq (.var "tr") (.lit 2)) (.eq (.var "gone") (.lit 1))) 227,   -- 224
      .assign "gone" (.lit 0),   -- 225
      .jmp 227,   -- 226
      .jmp 228,   -- 227
      .jmp 5   -- 228
    ] := by
  decide

/-! ## Roles by pc -/

/-- This CPU's thread owns its space's lock: from a successful CAS to
the release, in the map path, the batch path and the destroy. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 18 ∧ c.l "old" = 0) ∨ c.pc = 19 ∨ (22 ≤ c.pc ∧ c.pc ≤ 30) ∨
  (c.pc = 48 ∧ c.l "old" = 0) ∨ c.pc = 49 ∨ (52 ≤ c.pc ∧ c.pc ≤ 71) ∨
  (c.pc = 109 ∧ c.l "old" = 0) ∨ c.pc = 110 ∨ (113 ≤ c.pc ∧ c.pc ≤ 115) ∨
  (c.pc = 165 ∧ c.l "old" = 0) ∨ c.pc = 166 ∨ (169 ≤ c.pc ∧ c.pc ≤ 188) ∨
  (c.pc = 201 ∧ c.l "old" = 0) ∨ c.pc = 202 ∨ (205 ≤ c.pc ∧ c.pc ≤ 221)

/-- A batch may be in flight on this CPU: the record may be nonempty.
From the loop's head to the record's clear. -/
def inOp (c : Cpu) : Prop := 54 ≤ c.pc ∧ c.pc ≤ 70

/-! ## Pages of a CPU

CPU `id` owns space `id + 1` and pages `pg id j` for `j < K` in it,
and its frames are its pages. The invariant speaks of them through
these predicates on the `pte`, `opframe` and `next` words, structures
so that a step that writes other words leaves each clause's statement
textually the same (kva.lean). -/

def pg (id j : Nat) : Nat := id * 4 + 2 + j

/-- The space a page of the test program belongs to, off its number. -/
def spaceOf (v : Nat) : Nat := (v - 2) / 4 + 1

theorem spaceOf_pg (id j : Nat) (hj : j < 4) : spaceOf (pg id j) = id + 1 := by
  unfold spaceOf pg; omega

/-- Pages below `m` of the run are mapped at themselves. -/
structure mappedBelow (pte : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, j < m → pte (pg id j) = pg id j
/-- Pages from `m` on are empty. -/
structure clearedFrom (pte : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, m ≤ j → j < 4 → pte (pg id j) = 0
/-- Pages below `m` are empty. -/
structure clearedBelow (pte : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, j < m → pte (pg id j) = 0
/-- Pages from `m` on are mapped at themselves. -/
structure mappedFrom (pte : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, m ≤ j → j < 4 → pte (pg id j) = pg id j
/-- The space's record slots below `m` name the run's frames in order. -/
structure recBelow (opframe : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, j < m → opframe ((id + 1) * 16 + j) = pg id j
/-- The chain link of the run's frame `j`: the frame before it, none for the first. -/
def prevOf (id j : Nat) : Nat := if j = 0 then 0 else pg id (j - 1)
/-- The chain links of the run's frames below `m` are in place. -/
structure chainBelow (next : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ j, j < m → next (pg id j) = prevOf id j

theorem pg_pos (id j : Nat) : pg id j ≠ 0 := by unfold pg; omega

/-- No page of the test program, and so no frame of it, is the
untouched word. -/
theorem pg_ne_untouched (id j : Nat) : pg id j ≠ 1 := by unfold pg; omega

theorem pg_inj {id j id' j' : Nat} (hj : j < 4) (hj' : j' < 4) (h : pg id j = pg id' j') : id = id' ∧ j = j' := by
  unfold pg at h; omega

theorem mappedBelow_zero {p : Nat → Nat} {id : Nat} : mappedBelow p id 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem clearedBelow_zero {p : Nat → Nat} {id : Nat} : clearedBelow p id 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem recBelow_zero {p : Nat → Nat} {id : Nat} : recBelow p id 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem chainBelow_zero {p : Nat → Nat} {id : Nat} : chainBelow p id 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem clearedFrom_four {p : Nat → Nat} {id m : Nat} (hm : 4 ≤ m) : clearedFrom p id m :=
  ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' hm))⟩
theorem mappedFrom_four {p : Nat → Nat} {id m : Nat} (hm : 4 ≤ m) : mappedFrom p id m :=
  ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' hm))⟩
theorem mappedFrom_of_below {p : Nat → Nat} {id m : Nat} (hm : 4 ≤ m) (h : mappedBelow p id m) : mappedFrom p id 0 :=
  ⟨fun j _ hj => h.h j (Nat.lt_of_lt_of_le hj hm)⟩
theorem clearedFrom_of_below {p : Nat → Nat} {id m : Nat} (hm : 4 ≤ m) (h : clearedBelow p id m) : clearedFrom p id 0 :=
  ⟨fun j _ hj => h.h j (Nat.lt_of_lt_of_le hj hm)⟩

theorem mappedBelow_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat}
    (hm : m ≤ 4) : mappedBelow p' id m ↔ mappedBelow p id m := by
  constructor
  · intro hh; exact ⟨fun j hj => by rw [← h j (by omega)]; exact hh.h j hj⟩
  · intro hh; exact ⟨fun j hj => by rw [h j (by omega)]; exact hh.h j hj⟩
theorem clearedFrom_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat} :
    clearedFrom p' id m ↔ clearedFrom p id m := by
  constructor
  · intro hh; exact ⟨fun j hj hj4 => by rw [← h j hj4]; exact hh.h j hj hj4⟩
  · intro hh; exact ⟨fun j hj hj4 => by rw [h j hj4]; exact hh.h j hj hj4⟩
theorem clearedBelow_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat}
    (hm : m ≤ 4) : clearedBelow p' id m ↔ clearedBelow p id m := by
  constructor
  · intro hh; exact ⟨fun j hj => by rw [← h j (by omega)]; exact hh.h j hj⟩
  · intro hh; exact ⟨fun j hj => by rw [h j (by omega)]; exact hh.h j hj⟩
theorem mappedFrom_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat} :
    mappedFrom p' id m ↔ mappedFrom p id m := by
  constructor
  · intro hh; exact ⟨fun j hj hj4 => by rw [← h j hj4]; exact hh.h j hj hj4⟩
  · intro hh; exact ⟨fun j hj hj4 => by rw [h j hj4]; exact hh.h j hj hj4⟩
theorem recBelow_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 16 → p' ((id + 1) * 16 + j) = p ((id + 1) * 16 + j))
    {m : Nat} (hm : m ≤ 4) : recBelow p' id m ↔ recBelow p id m := by
  constructor
  · intro hh; exact ⟨fun j hj => by rw [← h j (by omega)]; exact hh.h j hj⟩
  · intro hh; exact ⟨fun j hj => by rw [h j (by omega)]; exact hh.h j hj⟩
theorem chainBelow_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ j, j < 4 → p' (pg id j) = p (pg id j)) {m : Nat}
    (hm : m ≤ 4) : chainBelow p' id m ↔ chainBelow p id m := by
  constructor
  · intro hh; exact ⟨fun j hj => by rw [← h j (by omega)]; exact hh.h j hj⟩
  · intro hh; exact ⟨fun j hj => by rw [h j (by omega)]; exact hh.h j hj⟩

/-- A word of the store other than the one written. -/
theorem Store.set_other (g : Store) (n : String) (i v : Nat) (n' : String) (h : n' ≠ n) :
    g.set n i v n' = g n' := by
  funext i'; simp [Store.set_def, h]

/-- Initiator `id` is owed nothing by the CPUs below `m`. -/
structure owedNone (owe : Nat → Nat) (id m : Nat) : Prop where
  h : ∀ d, d < m → d < 4096 → owe (id * 4096 + d) = 0

theorem owedNone_zero {p : Nat → Nat} {id : Nat} : owedNone p id 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
/-- Past the last CPU a mask has a bit for, the count does not
matter. -/
theorem owedNone_all {p : Nat → Nat} {id m m' : Nat} (hm : 4096 ≤ m) (h : owedNone p id m) : owedNone p id m' :=
  ⟨fun d _ h4 => h.h d (Nat.lt_of_lt_of_le h4 hm) h4⟩
theorem owedNone_succ {p : Nat → Nat} {id m : Nat} (h : owedNone p id m) (hm : p (id * 4096 + m) = 0) :
    owedNone p id (m + 1) :=
  ⟨fun d hd h4 => by
    by_cases e : d = m
    · rw [e]; exact hm
    · exact h.h d (by omega) h4⟩
theorem owedNone_congr {p p' : Nat → Nat} {id : Nat} (h : ∀ d, d < 4096 → p (id * 4096 + d) = 0 → p' (id * 4096 + d) = 0)
    {m : Nat} (hh : owedNone p id m) : owedNone p' id m :=
  ⟨fun d hd h4 => h d h4 (hh.h d hd h4)⟩

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 229
  dead : c.pc ≠ 20 ∧ c.pc ≠ 25 ∧ c.pc ≠ 26 ∧ c.pc ≠ 41 ∧ c.pc ≠ 42 ∧ c.pc ≠ 50 ∧ c.pc ≠ 58 ∧ c.pc ≠ 59 ∧ c.pc ≠ 111
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me : ((15 ≤ c.pc ∧ c.pc ≤ 32) ∨ (45 ≤ c.pc ∧ c.pc ≤ 73) ∨ (106 ≤ c.pc ∧ c.pc ≤ 117) ∨
        (162 ≤ c.pc ∧ c.pc ≤ 189) ∨ (198 ≤ c.pc ∧ c.pc ≤ 222)) → c.l "me" = c.id
  self : ((16 ≤ c.pc ∧ c.pc ≤ 32) ∨ (46 ≤ c.pc ∧ c.pc ≤ 73) ∨ (107 ≤ c.pc ∧ c.pc ≤ 117) ∨
          (163 ≤ c.pc ∧ c.pc ≤ 189) ∨ (199 ≤ c.pc ∧ c.pc ≤ 222)) → c.l "self" = c.id + 1
  lS : ((14 ≤ c.pc ∧ c.pc ≤ 32) ∨ (44 ≤ c.pc ∧ c.pc ≤ 73) ∨ (105 ≤ c.pc ∧ c.pc ≤ 117) ∨
        (161 ≤ c.pc ∧ c.pc ≤ 189) ∨ (197 ≤ c.pc ∧ c.pc ≤ 222)) → c.l "l" = c.id + 1
  holds : holdsL c → g "owner" (c.id + 1) = c.id + 1
  run : 4 ≤ c.pc → c.l "run" = c.id * 4 + 2
  sp : 5 ≤ c.pc → c.l "S" = c.id + 1
  heldInit : c.pc ≤ 2 → c.l "held" = 0
  held3 : (c.pc = 3 ∨ c.pc = 4) → c.l "held" = 1
  heldVal : c.l "held" = 0 ∨ c.l "held" = 1
  pteUnborn : c.pc ≤ 4 → clearedFrom (g "pte") c.id 0
  /-- The run is mapped or unmapped as `held` says, outside the two
  bodies and the ghost updates after them. -/
  ownM : 5 ≤ c.pc → ¬ (10 ≤ c.pc ∧ c.pc ≤ 33) → ¬ (54 ≤ c.pc ∧ c.pc ≤ 72) → c.l "held" = 0 →
    mappedFrom (g "pte") c.id 0
  ownC : 5 ≤ c.pc → ¬ (10 ≤ c.pc ∧ c.pc ≤ 33) → ¬ (54 ≤ c.pc ∧ c.pc ≤ 72) → c.l "held" ≠ 0 →
    clearedFrom (g "pte") c.id 0
  -- the ghost switch words: a CPU beyond the masks loads no user
  -- space; the joined word is empty outside a switch's middle; the
  -- target of the round's switch is the kernel space or the space
  -- whose thread this CPU has, the handler's the kernel space
  cr3Lt : g "cr3" c.id ≠ 0 → c.id < 4096
  joined0 : ¬ (c.pc = 81 ∨ c.pc = 82 ∨ c.pc = 149 ∨ c.pc = 150) → g "joined" c.id = 0
  joinedT : (c.pc = 81 ∨ c.pc = 82 ∨ c.pc = 149 ∨ c.pc = 150) → g "joined" c.id = c.l "T" + 1
  tHoldO : (c.pc = 78 ∨ (80 ≤ c.pc ∧ c.pc ≤ 82)) → c.l "T" ≠ 0 → g "own" (c.l "T") = c.id + 1
  tHoldL : (c.pc = 78 ∨ (80 ≤ c.pc ∧ c.pc ≤ 82)) → c.l "T" ≠ 0 → c.id < 4096
  tL : (148 ≤ c.pc ∧ c.pc ≤ 150) → c.l "T" = 0
  cr3T : (c.pc = 82 ∨ c.pc = 150) → g "cr3" c.id = c.l "T"
  /-- Outside a switch's middle the last target is the loaded space. -/
  tCr3 : c.pc ≠ 78 → c.pc ≠ 80 → c.pc ≠ 81 → c.pc ≠ 148 → c.pc ≠ 149 → c.l "T" = g "cr3" c.id
  -- the space's life: `dead` is set by the destroy (pc 114), after
  -- which the CPU halts; the destroy runs with the kernel space loaded
  dead0 : (c.pc ≤ 4 ∨ (6 ≤ c.pc ∧ c.pc ≤ 114) ∨ (120 ≤ c.pc ∧ c.pc ≤ 154)) → c.l "dead" = 0
  dead1 : ((115 ≤ c.pc ∧ c.pc ≤ 117) ∨ c.pc = 229) → c.l "dead" = 1
  deadVal : c.l "dead" = 0 ∨ c.l "dead" = 1
  deadCr3 : c.l "dead" = 1 → g "cr3" c.id = 0
  desCr3 : (86 ≤ c.pc ∧ c.pc ≤ 117) → g "cr3" c.id = 0
  -- the record is empty outside the batch
  opnZero : ¬ (54 ≤ c.pc ∧ c.pc ≤ 70) → g "opn" (c.id + 1) = 0
  -- the map loop
  mapHeld : (9 ≤ c.pc ∧ c.pc ≤ 33) → c.l "held" = 1
  mapI : (11 ≤ c.pc ∧ c.pc ≤ 31) → c.l "i" < 4
  mapI4 : (c.pc = 10 ∨ c.pc = 32 ∨ c.pc = 33) → c.l "i" ≤ 4
  mapI32 : c.pc = 33 → c.l "i" = 4
  mapLo : ((10 ≤ c.pc ∧ c.pc ≤ 29) ∨ (32 ≤ c.pc ∧ c.pc ≤ 33)) → mappedBelow (g "pte") c.id (c.l "i")
  mapHi : ((10 ≤ c.pc ∧ c.pc ≤ 29) ∨ (32 ≤ c.pc ∧ c.pc ≤ 33)) → clearedFrom (g "pte") c.id (c.l "i")
  mapLo' : (30 ≤ c.pc ∧ c.pc ≤ 31) → mappedBelow (g "pte") c.id (c.l "i" + 1)
  mapHi' : (30 ≤ c.pc ∧ c.pc ≤ 31) → clearedFrom (g "pte") c.id (c.l "i" + 1)
  mapVa : (12 ≤ c.pc ∧ c.pc ≤ 31) → c.l "va" = pg c.id (c.l "i")
  mapF : (13 ≤ c.pc ∧ c.pc ≤ 30) → c.l "f" = pg c.id (c.l "i")
  mapE : (23 ≤ c.pc ∧ c.pc ≤ 30) → c.l "e" = pg c.id (c.l "i")
  mapX : (24 ≤ c.pc ∧ c.pc ≤ 27) → c.l "x" = 0
  mapW : (c.pc = 28 ∨ c.pc = 29) → c.l "word" = pg c.id (c.l "i")
  -- the batch
  unHeld0 : (38 ≤ c.pc ∧ c.pc ≤ 72) → c.l "held" = 0
  unVa : (39 ≤ c.pc ∧ c.pc ≤ 72) → c.l "va" = c.id * 4 + 2
  unN : (40 ≤ c.pc ∧ c.pc ≤ 72) → c.l "n" = 4
  unI : (55 ≤ c.pc ∧ c.pc ≤ 66) → c.l "i" < 4
  unI4 : (c.pc = 54 ∨ c.pc = 67) → c.l "i" ≤ 4
  unIEnd : (68 ≤ c.pc ∧ c.pc ≤ 72) → c.l "i" = 4
  unLo : ((54 ≤ c.pc ∧ c.pc ≤ 63) ∨ (67 ≤ c.pc ∧ c.pc ≤ 71)) → clearedBelow (g "pte") c.id (c.l "i")
  unHi : ((54 ≤ c.pc ∧ c.pc ≤ 63) ∨ (67 ≤ c.pc ∧ c.pc ≤ 71)) → mappedFrom (g "pte") c.id (c.l "i")
  unLo' : (64 ≤ c.pc ∧ c.pc ≤ 66) → clearedBelow (g "pte") c.id (c.l "i" + 1)
  unHi' : (64 ≤ c.pc ∧ c.pc ≤ 66) → mappedFrom (g "pte") c.id (c.l "i" + 1)
  unAll : c.pc = 72 → clearedFrom (g "pte") c.id 0
  unRec : ((54 ≤ c.pc ∧ c.pc ≤ 61) ∨ (67 ≤ c.pc ∧ c.pc ≤ 71)) → recBelow (g "opframe") c.id (c.l "i")
  unRec' : (62 ≤ c.pc ∧ c.pc ≤ 66) → recBelow (g "opframe") c.id (c.l "i" + 1)
  unOpn : ((54 ≤ c.pc ∧ c.pc ≤ 62) ∨ (67 ≤ c.pc ∧ c.pc ≤ 70)) → g "opn" (c.id + 1) = c.l "i"
  unOpn' : (63 ≤ c.pc ∧ c.pc ≤ 66) → g "opn" (c.id + 1) = c.l "i" + 1
  unChain : ((54 ≤ c.pc ∧ c.pc ≤ 64) ∨ (67 ≤ c.pc ∧ c.pc ≤ 72)) → chainBelow (g "next") c.id (c.l "i")
  unChain' : (65 ≤ c.pc ∧ c.pc ≤ 66) → chainBelow (g "next") c.id (c.l "i" + 1)
  unHead0 : c.pc = 53 → c.l "head" = 0
  unHead : ((54 ≤ c.pc ∧ c.pc ≤ 65) ∨ (67 ≤ c.pc ∧ c.pc ≤ 72)) → c.l "head" = prevOf c.id (c.l "i")
  unHead' : c.pc = 66 → c.l "head" = pg c.id (c.l "i")
  unE : (56 ≤ c.pc ∧ c.pc ≤ 63) → c.l "e" = pg c.id (c.l "i")
  unX : (57 ≤ c.pc ∧ c.pc ≤ 60) → c.l "x" = pg c.id (c.l "i")
  unF : (61 ≤ c.pc ∧ c.pc ≤ 65) → c.l "f" = pg c.id (c.l "i")
  -- the protection: its dead pcs, the window in which the run is mapped
  -- and the space exists, the first page's names, and the entry's
  -- permission word against `old` through the narrowing and the widening
  dead2 : c.pc ≠ 167 ∧ c.pc ≠ 172 ∧ c.pc ≠ 173
  pLive : (156 ≤ c.pc ∧ c.pc ≤ 190) → c.l "held" = 0 ∧ c.l "dead" = 0
  pVa : (159 ≤ c.pc ∧ c.pc ≤ 188) → c.l "va" = pg c.id 0
  pE : (170 ≤ c.pc ∧ c.pc ≤ 188) → c.l "e" = pg c.id 0
  pX : (171 ≤ c.pc ∧ c.pc ≤ 188) → c.l "x" = pg c.id 0
  pPr5 : (157 ≤ c.pc ∧ c.pc ≤ 159) → c.l "pr" < 9
  pPr : (158 ≤ c.pc ∧ c.pc ≤ 159) → VM.Prot.Code (c.l "pr")
  /-- `prot` is a code at every pc: the last protection's, which the
  next maps take; read-only before the first. (`Code` is kept folded:
  the closers' `omega` would case on its disjunction at every goal.) -/
  protC : VM.Prot.Code (c.l "prot")
  pPrm0 : VM.Prot.Code (g "prm" (pg c.id 0))
  pOld0 : (177 ≤ c.pc ∧ c.pc ≤ 178) → c.l "old" ≠ 4
  pOld1 : (176 ≤ c.pc ∧ c.pc ≤ 178) → g "prm" (pg c.id 0) = c.l "old"
  pOld2 : (179 ≤ c.pc ∧ c.pc ≤ 182) → g "prm" (pg c.id 0) = c.l "prot" - c.l "prot" % 4
  pOld3 : (183 ≤ c.pc ∧ c.pc ≤ 186) → g "prm" (pg c.id 0) = c.l "old"
  pOld4 : c.pc = 183 → c.l "old" = c.l "prot" - c.l "prot" % 4
  pOld5 : c.pc = 184 → c.l "old" = 4 ∨ c.l "old" = c.l "prot" ∨ ((c.l "old" = 0 ∨ c.l "old" = 8) ∧ c.l "prot" ≠ 4)
  pOld6 : (c.pc = 185 ∨ c.pc = 186) → c.l "old" = 4 ∨ ((c.l "old" = 0 ∨ c.l "old" = 8) ∧ c.l "prot" ≠ 4)
  pWord1 : c.pc = 178 → c.l "word" = c.l "prot" - c.l "prot" % 4
  pWord2 : c.pc = 186 → c.l "word" = c.l "prot"
  -- a space's thread: `own[X]` is the CPU, plus one, it was lent to
  -- or that took it for the destroy; `att` is the space whose thread
  -- this CPU has attached
  holdO : c.l "att" ≠ 0 → g "own" (c.l "att") = c.id + 1
  holdL : c.l "att" ≠ 0 → c.id < 4096
  attN : c.pc = 136 → c.l "att" ≠ 0
  attZ : c.pc = 138 → c.l "att" = 0
  own0 : c.pc ≤ 4 → g "own" (c.id + 1) = 0
  /-- From the take to the end the space's thread is its destroyer's. -/
  ownD : ((c.pc = 87 ∧ c.l "o" = 0) ∨ (88 ≤ c.pc ∧ c.pc ≤ 117) ∨ c.l "dead" = 1) → g "own" (c.id + 1) = c.id + 1
  aLt : (126 ≤ c.pc ∧ c.pc ≤ 131) → c.id < 4096
  aO : c.pc = 129 → c.l "o" = c.id + 1 → g "own" (c.l "X") = c.id + 1
  aX : c.pc = 130 → g "own" (c.l "X") = c.id + 1
  hH : (c.pc = 137 ∨ c.pc = 138) → g "own" (c.l "h") = c.id + 1
  -- the eviction: the loop counters, and the wait's progress
  tlt : ((90 ≤ c.pc ∧ c.pc ≤ 94) ∨ (98 ≤ c.pc ∧ c.pc ≤ 102)) → c.l "tc" < 4096
  wtA : ((97 ≤ c.pc ∧ c.pc ≤ 101) ∨ c.pc = 103) → owedNone (g "owe") c.id (c.l "tc")
  wtB : c.pc = 102 → owedNone (g "owe") c.id (c.l "tc" + 1)
  wtC : (104 ≤ c.pc ∧ c.pc ≤ 114) → owedNone (g "owe") c.id 4096
  wd : (c.pc = 99 ∨ c.pc = 101) → c.l "d" = 0 → g "owe" (c.id * 4096 + c.l "tc") = 0
  -- the leave round: the request is initiator `q`'s, and past the
  -- handler the loaded space is not the request's
  lLt : (142 ≤ c.pc ∧ c.pc ≤ 153) → c.id < 4096
  qLt : (143 ≤ c.pc ∧ c.pc ≤ 153) → c.l "q" < 4096
  argV : (144 ≤ c.pc ∧ c.pc ≤ 153) → c.l "arg" = 0 ∨ c.l "arg" = c.l "q" + 1
  argN : (145 ≤ c.pc ∧ c.pc ≤ 153) → c.l "arg" ≠ 0
  curL : c.pc = 146 → c.l "cur" = g "cr3" c.id
  postL : (150 ≤ c.pc ∧ c.pc ≤ 152) → g "cr3" c.id ≠ c.l "arg"
  -- the trim (PLAN.md, m3b): the table of the space is there (`gone`
  -- 0), detached by the trim in flight (2) or free (1); it is gone
  -- only while the run is unmapped; the scan answers nonzero only
  -- for an empty table
  dead3 : c.pc ≠ 203
  tLive : (192 ≤ c.pc ∧ c.pc ≤ 227) → c.l "dead" = 0
  goneVal : c.l "gone" ≤ 2
  goneInit : c.pc ≤ 4 → c.l "gone" = 0
  goneHeld : c.l "gone" = 0 ∨ c.l "held" = 1
  gone2R : c.l "gone" ≠ 2 ∨ (216 ≤ c.pc ∧ c.pc ≤ 218)
  mapGone : (9 ≤ c.pc ∧ c.pc ≤ 33) → c.l "gone" = 0
  tGone0 : (195 ≤ c.pc ∧ c.pc ≤ 215) → c.l "gone" = 0
  tGone2 : (216 ≤ c.pc ∧ c.pc ≤ 218) → c.l "gone" = 2
  tGone1 : (219 ≤ c.pc ∧ c.pc ≤ 220) → c.l "gone" = 1
  tVa : (196 ≤ c.pc ∧ c.pc ≤ 221) → c.l "va" = c.id * 4 + 2
  tJ : (208 ≤ c.pc ∧ c.pc ≤ 212) → c.l "j" < 4
  tKj : (207 ≤ c.pc ∧ c.pc ≤ 208) → c.l "held" = 1 ∨ c.l "k" = 0 ∨ c.l "j" = 0
  tX : c.pc = 209 → c.l "held" = 1 ∨ c.l "x" ≠ 0 ∨ c.l "k" = 0
  tK1 : (211 ≤ c.pc ∧ c.pc ≤ 213) → c.l "held" = 1 ∨ c.l "k" = 0
  tJ1 : c.pc = 213 → c.l "j" ≠ 0
  tK4 : c.pc = 214 → c.l "held" = 1 ∨ c.l "k" = 0
  tHeld : (215 ≤ c.pc ∧ c.pc ≤ 220) → c.l "held" = 1
  rGone : c.pc = 225 → c.l "gone" = 1

/-- The pcs of the eviction and the destroy up to the half's free: the
space's thread taken, the set being emptied or empty. -/
abbrev evR (pc : Nat) : Prop := 88 ≤ pc ∧ pc ≤ 114

/-- The first CPU the eviction's read has not come to. At the branch
on the word just read, the CPU read is past if its word did not name
the space. -/
def rdF (c : Cpu) : Nat :=
  if c.pc = 88 then 0
  else if c.pc = 89 ∨ c.pc = 90 ∨ c.pc = 92 ∨ c.pc = 95 then c.l "tc"
  else if c.pc = 91 then (if c.l "y" = c.id + 1 then c.l "tc" else c.l "tc" + 1)
  else if c.pc = 93 ∨ c.pc = 94 then c.l "tc" + 1
  else 4096

/-- The eviction of CPU `c`'s space against CPU `d`: while it runs, a
CPU that has the space loaded has not been read yet or owes the
initiator a run. -/
def EvOK (g : Store) (c : Cpu) (d : Nat) : Prop :=
  evR c.pc → g "cr3" d = c.id + 1 → rdF c ≤ d ∨ g "owe" (c.id * 4096 + d) = c.id + 1

theorem EvOK.out {g : Store} {c : Cpu} {d : Nat} (h : ¬ evR c.pc) : EvOK g c d := fun hr => absurd hr h

/-- At the eviction's first instruction no CPU has been read. -/
theorem EvOK.enter {g : Store} {c : Cpu} {d : Nat} (h : rdF c = 0) : EvOK g c d :=
  fun _ _ => Or.inl (by rw [h]; exact Nat.zero_le _)

/-- The eviction's clause after a step of the initiator that writes
neither word and does not pass a CPU. -/
theorem EvOK.mono {g : Store} {c c' : Cpu} {d : Nat} (h : EvOK g c d) (hid : c'.id = c.id)
    (hr : evR c'.pc → evR c.pc ∧ rdF c' ≤ rdF c) : EvOK g c' d := by
  intro hr' hc
  obtain ⟨h1, h2⟩ := hr hr'
  rw [hid] at hc ⊢
  rcases h h1 hc with h3 | h3
  · exact Or.inl (Nat.le_trans h2 h3)
  · exact Or.inr h3

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  /-- An entry that names a frame is a page of some CPU's run. -/
  pteCpu : ∀ v, s.g "pte" v ≠ 0 → ∃ c : Fin n, ∃ j, j < 4 ∧ v = pg c.val j
  /-- Every eviction against every CPU. -/
  ev : ∀ c d : Fin n, EvOK s.g (s.cpu c) d.val
  /-- What a target owes an initiator is the initiator's space. -/
  oweVal : ∀ q d, d < 4096 → s.g "owe" (q * 4096 + d) = 0 ∨ s.g "owe" (q * 4096 + d) = q + 1
  /-- A thread that is somebody's is the thread of some CPU's space. -/
  ownCpu : ∀ X, s.g "own" X ≠ 0 → ∃ c : Fin n, X = c.val + 1

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor <;> simp [init, holdsL, inOp, VM.Prot.Code] <;> first | exact ⟨fun _ _ _ => rfl⟩ | exact ⟨fun _ _ => rfl⟩
  pteCpu := fun v hv => absurd rfl hv
  ev := fun c d => EvOK.out (by simp [evR, init])
  oweVal := fun _ _ _ => Or.inl rfl
  ownCpu := fun _ hX => absurd rfl hX

theorem Inv.id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

/-- Another CPU's pages are not this CPU's. -/
theorem pg_ne_of_id {id id' j j' : Nat} (hne : id ≠ id') (hj : j < 4) (hj' : j' < 4) : pg id j ≠ pg id' j' :=
  fun e => hne (pg_inj hj hj' e).1

/-- Another CPU's record slots are not this CPU's. -/
theorem slot_ne_of_id {id id' j j' : Nat} (hne : id ≠ id') (hj : j < 16) (hj' : j' < 16) :
    (id + 1) * 16 + j ≠ (id' + 1) * 16 + j' := by omega

/-- CpuOK survives a change of globals that leaves this CPU's own
words alone: its `current`, its lock word, its switch words, its
pages' entries and links, and its space's record; that keeps a thread
it has (a word of `own` that names it) and its own space's thread
unlent while it is; and that leaves what it is owed nothing of at
nothing. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : g' "owner" (c.id + 1) = g "owner" (c.id + 1))
    (hcr3 : g' "cr3" c.id = g "cr3" c.id)
    (hjoined : g' "joined" c.id = g "joined" c.id)
    (hpte : ∀ j, j < 4 → g' "pte" (pg c.id j) = g "pte" (pg c.id j))
    (hnext : ∀ j, j < 4 → g' "next" (pg c.id j) = g "next" (pg c.id j))
    (hopf : ∀ j, j < 16 → g' "opframe" ((c.id + 1) * 16 + j) = g "opframe" ((c.id + 1) * 16 + j))
    (hopn : g' "opn" (c.id + 1) = g "opn" (c.id + 1))
    (hprm : ∀ j, j < 4 → g' "prm" (pg c.id j) = g "prm" (pg c.id j))
    (hownH : ∀ X, g "own" X = c.id + 1 → g' "own" X = c.id + 1)
    (hown0 : c.pc ≤ 4 → g "own" (c.id + 1) = 0 → g' "own" (c.id + 1) = 0)
    (howe : ∀ d, d < 4096 → g "owe" (c.id * 4096 + d) = 0 → g' "owe" (c.id * 4096 + d) = 0) : CpuOK g' c where
  pcMax := h.pcMax
  dead := h.dead
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lS := h.lS
  holds := fun hh => by rw [hown]; exact h.holds hh
  run := h.run
  sp := h.sp
  heldInit := h.heldInit
  held3 := h.held3
  heldVal := h.heldVal
  pteUnborn := fun hp => (clearedFrom_congr hpte).2 (h.pteUnborn hp)
  ownM := fun h1 h2 h3 h0 => (mappedFrom_congr hpte).2 (h.ownM h1 h2 h3 h0)
  ownC := fun h1 h2 h3 h0 => (clearedFrom_congr hpte).2 (h.ownC h1 h2 h3 h0)
  cr3Lt := by rw [hcr3]; exact h.cr3Lt
  joined0 := fun hp => by rw [hjoined]; exact h.joined0 hp
  joinedT := fun hp => by rw [hjoined]; exact h.joinedT hp
  tHoldO := fun hp hT => hownH _ (h.tHoldO hp hT)
  tHoldL := h.tHoldL
  tL := h.tL
  cr3T := fun hp => by rw [hcr3]; exact h.cr3T hp
  tCr3 := fun h1 h2 h3 h4 h5 => by rw [hcr3]; exact h.tCr3 h1 h2 h3 h4 h5
  dead0 := h.dead0
  dead1 := h.dead1
  deadVal := h.deadVal
  deadCr3 := fun hd => by rw [hcr3]; exact h.deadCr3 hd
  desCr3 := fun hp => by rw [hcr3]; exact h.desCr3 hp
  opnZero := fun hp => by rw [hopn]; exact h.opnZero hp
  mapHeld := h.mapHeld
  mapI := h.mapI
  mapI4 := h.mapI4
  mapI32 := h.mapI32
  mapLo := fun hp => (mappedBelow_congr hpte (by have := h.mapI; have := h.mapI4; omega)).2 (h.mapLo hp)
  mapHi := fun hp => (clearedFrom_congr hpte).2 (h.mapHi hp)
  mapLo' := fun hp => (mappedBelow_congr hpte (by have := h.mapI (by omega); omega)).2 (h.mapLo' hp)
  mapHi' := fun hp => (clearedFrom_congr hpte).2 (h.mapHi' hp)
  mapVa := h.mapVa
  mapF := h.mapF
  mapE := h.mapE
  mapX := h.mapX
  mapW := h.mapW
  unHeld0 := h.unHeld0
  unVa := h.unVa
  unN := h.unN
  unI := h.unI
  unI4 := h.unI4
  unIEnd := h.unIEnd
  unLo := fun hp => (clearedBelow_congr hpte (by have := h.unI; have := h.unI4; have := h.unIEnd; omega)).2 (h.unLo hp)
  unHi := fun hp => (mappedFrom_congr hpte).2 (h.unHi hp)
  unLo' := fun hp => (clearedBelow_congr hpte (by have := h.unI (by omega); omega)).2 (h.unLo' hp)
  unHi' := fun hp => (mappedFrom_congr hpte).2 (h.unHi' hp)
  unAll := fun hp => (clearedFrom_congr hpte).2 (h.unAll hp)
  unRec := fun hp => (recBelow_congr hopf (by have := h.unI; have := h.unI4; have := h.unIEnd; omega)).2 (h.unRec hp)
  unRec' := fun hp => (recBelow_congr hopf (by have := h.unI (by omega); omega)).2 (h.unRec' hp)
  unOpn := fun hp => by rw [hopn]; exact h.unOpn hp
  unOpn' := fun hp => by rw [hopn]; exact h.unOpn' hp
  unChain := fun hp => (chainBelow_congr hnext (by have := h.unI; have := h.unI4; have := h.unIEnd; omega)).2 (h.unChain hp)
  unChain' := fun hp => (chainBelow_congr hnext (by have := h.unI (by omega); omega)).2 (h.unChain' hp)
  unHead0 := h.unHead0
  unHead := h.unHead
  unHead' := h.unHead'
  unE := h.unE
  unX := h.unX
  unF := h.unF
  dead2 := h.dead2
  pLive := h.pLive
  pVa := h.pVa
  pE := h.pE
  pX := h.pX
  pPr5 := h.pPr5
  pPr := h.pPr
  protC := h.protC
  pPrm0 := by rw [hprm 0 (by omega)]; exact h.pPrm0
  pOld0 := h.pOld0
  pOld1 := fun hp => by rw [hprm 0 (by omega)]; exact h.pOld1 hp
  pOld2 := fun hp => by rw [hprm 0 (by omega)]; exact h.pOld2 hp
  pOld3 := fun hp => by rw [hprm 0 (by omega)]; exact h.pOld3 hp
  pOld4 := h.pOld4
  pOld5 := h.pOld5
  pOld6 := h.pOld6
  pWord1 := h.pWord1
  pWord2 := h.pWord2
  holdO := fun ha => hownH _ (h.holdO ha)
  holdL := h.holdL
  attN := h.attN
  attZ := h.attZ
  own0 := fun hp => hown0 hp (h.own0 hp)
  ownD := fun hp => hownH _ (h.ownD hp)
  aLt := h.aLt
  aO := fun hp ho => hownH _ (h.aO hp ho)
  aX := fun hp => hownH _ (h.aX hp)
  hH := fun hp => hownH _ (h.hH hp)
  tlt := h.tlt
  wtA := fun hp => owedNone_congr howe (h.wtA hp)
  wtB := fun hp => owedNone_congr howe (h.wtB hp)
  wtC := fun hp => owedNone_congr howe (h.wtC hp)
  wd := fun hp hd => howe _ (h.tlt (Or.inr (by omega))) (h.wd hp hd)
  lLt := h.lLt
  qLt := h.qLt
  argV := h.argV
  argN := h.argN
  dead3 := h.dead3
  tLive := h.tLive
  goneVal := h.goneVal
  goneInit := h.goneInit
  goneHeld := h.goneHeld
  gone2R := h.gone2R
  mapGone := h.mapGone
  tGone0 := h.tGone0
  tGone2 := h.tGone2
  tGone1 := h.tGone1
  tVa := h.tVa
  tJ := h.tJ
  tKj := h.tKj
  tX := h.tX
  tK1 := h.tK1
  tJ1 := h.tJ1
  tK4 := h.tK4
  tHeld := h.tHeld
  rGone := h.rGone
  curL := fun hp => by rw [hcr3]; exact h.curL hp
  postL := fun hp => by rw [hcr3]; exact h.postL hp

/-- The words the invariant reads. -/
def relevant (w : String) : Prop :=
  w = "current" ∨ w = "owner" ∨ w = "pte" ∨ w = "opframe" ∨ w = "opn" ∨ w = "next" ∨ w = "cr3" ∨ w = "joined" ∨ w = "prm" ∨
  w = "own" ∨ w = "owe"

/-- The eviction clauses after a step by `k` that writes neither a
root word nor a word of `owe`. -/
theorem Inv.ev_same {k : Fin n} {c' : Cpu} {g' : Store} (h : Inv s)
    (hcr3 : ∀ i, g' "cr3" i = s.g "cr3" i) (howe : ∀ i, g' "owe" i = s.g "owe" i)
    (hev : ∀ d : Fin n, EvOK s.g c' d.val) : ∀ c d : Fin n, EvOK g' (upd s.cpu k c' c) d.val := by
  intro c d hr hc
  rw [hcr3] at hc; rw [howe]
  by_cases hck : c = k
  · subst hck; simp only [upd_same] at hr hc ⊢; exact hev d hr hc
  · simp only [upd_ne _ _ _ _ hck] at hr hc ⊢; exact h.ev c d hr hc

theorem Inv.oweVal_same {g' : Store} (h : Inv s) (howe : ∀ i, g' "owe" i = s.g "owe" i) :
    ∀ q d, d < 4096 → g' "owe" (q * 4096 + d) = 0 ∨ g' "owe" (q * 4096 + d) = q + 1 := by
  intro q d hd; rw [howe]; exact h.oweVal q d hd

theorem Inv.ownCpu_same {g' : Store} (h : Inv s) (hown : ∀ i, g' "own" i = s.g "own" i) :
    ∀ X, g' "own" X ≠ 0 → ∃ c : Fin n, X = c.val + 1 := by
  intro X hX; rw [hown] at hX; exact h.ownCpu X hX

/-- The same after `k` wrote its own space's thread. -/
theorem Inv.ownCpu_set {k : Fin n} {val : Nat} (h : Inv s) :
    ∀ X, (s.g.set "own" ((s.cpu k).id + 1) val) "own" X ≠ 0 → ∃ c : Fin n, X = c.val + 1 := by
  intro X hX
  simp only [Store.set_def, true_and] at hX
  split at hX
  · rename_i e; exact ⟨k, by rw [e, h.ids k]⟩
  · exact h.ownCpu X hX

/-- A step by `k` that changes, among the relevant words, only words
of `k`'s own: its `current`, its joined word and its lock word. -/
theorem Inv.local (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ w i, relevant w → ¬ ((w = "current" ∨ w = "joined") ∧ i = (s.cpu k).id) →
          ¬ (w = "owner" ∧ i = (s.cpu k).id + 1) → g' w i = s.g w i)
    (hev : ∀ d : Fin n, EvOK s.g c' d.val)
    (hok : CpuOK g' c') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hcr3 : ∀ i, g' "cr3" i = s.g "cr3" i := fun i => hg _ _ (by simp [relevant]) (by simp) (by simp)
  have howe : ∀ i, g' "owe" i = s.g "owe" i := fun i => hg _ _ (by simp [relevant]) (by simp) (by simp)
  have hown : ∀ i, g' "own" i = s.g "own" i := fun i => hg _ _ (by simp [relevant]) (by simp) (by simp)
  refine ⟨ids_upd' h k c' hid, fun c => ?_, fun v hv => ?_, h.ev_same hcr3 howe hev, h.oweVal_same howe,
    h.ownCpu_same hown⟩
  · by_cases hck : c = k
    · subst hck; simpa [upd_same] using hok
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      refine (h.cpu c).frame (hg _ _ (by simp [relevant]) (fun e => hne e.2) (by simp))
        (hg _ _ (by simp [relevant]) (by simp) (fun e => hne (by omega)))
        (hcr3 _)
        (hg _ _ (by simp [relevant]) (fun e => hne e.2) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun _ _ => hg _ _ (by simp [relevant]) (by simp) (by simp))
        (fun X hX => by rw [hown]; exact hX) (fun _ h0 => by rw [hown]; exact h0)
        (fun d _ h0 => by rw [howe]; exact h0)
  · exact h.pteCpu v (by rw [← hg "pte" v (by simp [relevant]) (by simp) (by simp)]; exact hv)

/-! ## Closers -/

/-- A chosen value is below its bound. -/
theorem choose_lt (v n : Nat) (h : 0 < n) : (if v < n then v else 0) < n := by
  by_cases hv : v < n
  · rw [ite_eq_left hv]; exact hv
  · rw [ite_eq_right hv]; exact h

set_option hygiene false in
/-- A clause the step left as it was: the old clause, its premise as
introduced. Tried before any arithmetic: `omega` on a goal it cannot
prove fails only after every case of every disjunction in the context
(at pc 184 that was 42 s and 2.6 GB of a window's 7; with this first,
5 s and 0.6 GB). -/
macro "sp_fast" : tactic =>
  `(tactic| first
     | (apply kownM; assumption) | (apply kownC; assumption)
     | (apply kholdO; assumption) | (apply kholdL; assumption)
     | (apply kcr3Lt; assumption) | (apply kdeadCr3; assumption)
     | (apply kownD; assumption) | (apply ktHoldO <;> assumption)
     | (apply ktHoldL <;> assumption) | (apply kwd <;> assumption)
     | (apply kaO <;> assumption))

set_option hygiene false in
/-- A clause that is an implication from a fact of the store or of a
local, by the old clause of the same name or the one it follows from:
the premise by arithmetic or as it stands. An old clause the pc made
vacuous is not in the context and its alternative fails. -/
macro "sp_imp" : tactic =>
  `(tactic| first
     | (apply kholdO <;> first | omega | assumption)
     | (apply ktHoldO <;> first | omega | assumption)
     | (apply kownD <;> first | omega | assumption)
     | (apply kown0 <;> first | omega | assumption)
     | (apply kaO <;> first | omega | assumption)
     | (apply kwd <;> first | omega | assumption)
     | (apply kcr3Lt <;> first | omega | assumption)
     | (apply kholdL <;> first | omega | assumption)
     | (apply ktHoldL <;> first | omega | assumption)
     | (apply kdeadCr3 <;> first | omega | assumption))

set_option hygiene false in
/-- `k`'s CpuOK at a plain pc: the ranges by arithmetic, the page
predicates from its old clauses, the rest from the instruction. The
old state's clauses are cut to those in force at the pc once, before
the goal is split into its clauses (model/Cut.lean says what that
saves; HACKING.md, "A closer over a per-pc structure"). -/
macro "sp_ok " hp:ident : tactic =>
  `(tactic| (have ⟨kpcMax, kdead, kcur, kme, kself, klS, kholds, krun, ksp, kheldInit, kheld3, kheldVal, kpteUnborn,
                   kownM, kownC, kcr3Lt, kjoined0, kjoinedT, ktHoldO, ktHoldL, ktL, kcr3T, ktCr3, kdead0, kdead1, kdeadVal,
                   kdeadCr3, kdesCr3, kopnZero,
                   kmapHeld, kmapI, kmapI4, kmapI32, kmapLo, kmapHi, kmapLo', kmapHi', kmapVa, kmapF, kmapE, kmapX, kmapW,
                   kunHeld0, kunVa, kunN, kunI, kunI4, kunIEnd, kunLo, kunHi, kunLo', kunHi', kunAll, kunRec, kunRec',
                   kunOpn, kunOpn', kunChain, kunChain', kunHead0, kunHead, kunHead', kunE, kunX, kunF,
                   kdead2, kpLive, kpVa, kpE, kpX, kpPr5, kpPr, kprotC, kpPrm0, kpOld0, kpOld1, kpOld2, kpOld3, kpOld4, kpOld5, kpOld6, kpWord1, kpWord2,
                   kholdO, kholdL, kattN, kattZ, kown0, kownD, kaLt, kaO, kaX, khH, ktlt, kwtA, kwtB, kwtC, kwd,
                   klLt, kqLt, kargV, kargN, kcurL, kpostL,
                   kdead3, ktLive, kgoneVal, kgoneInit, kgoneHeld, kgone2R, kmapGone, ktGone0, ktGone2, ktGone1,
                   ktVa, ktJ, ktKj, ktX, ktK1, ktJ1, ktK4, ktHeld, krGone⟩ := hk
             simp only [$hp:ident, holdsL, inOp, upd_apply, Store.set_other, Store.set_def, String.reduceEq, ↓reduceIte,
                          ite_true, ite_false, true_and, and_true, false_and, and_false, false_or, or_false, true_or, or_true,
                          Nat.add_eq, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ne_eq,
                          true_implies, false_implies, imp_self, forall_const, not_true_eq_false,
                          not_false_eq_true, and_imp, pg, prevOf, Nat.add_one_ne_zero, Nat.succ_ne_zero,
                          Nat.add_sub_cancel] at *
             constructor <;>
               (try simp only [$hp:ident, holdsL, inOp, upd_apply, Store.set_other, Store.set_def, String.reduceEq, ↓reduceIte,
                          ite_true, ite_false, true_and, and_true, false_and, and_false, false_or, or_false, true_or, or_true,
                          Nat.add_eq, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ne_eq,
                          true_implies, false_implies, imp_self, forall_const, not_true_eq_false,
                          not_false_eq_true, and_imp, pg, prevOf, Nat.add_one_ne_zero, Nat.succ_ne_zero,
                          Nat.add_sub_cancel]) <;> intros <;>
               first | assumption | sp_fast | omega | apply mappedBelow_zero | apply clearedBelow_zero | apply recBelow_zero
                     | apply chainBelow_zero | (apply clearedFrom_four; omega) | (apply mappedFrom_four; omega)
                     | (apply choose_lt; omega)
                     | (apply kownM; omega) | (apply kownC; omega)
                     | apply owedNone_zero | sp_imp
                     | (split <;> assumption) | (simp only [VM.Prot.Code] at * <;> omega)
                     | (split <;> first | rfl | omega | assumption | sp_imp)))

set_option hygiene false in
/-- `k`'s eviction clauses after a step of its own that writes neither
word: outside the eviction at once; inside, the old clause, the read
not having passed a CPU. -/
macro "sp_ev " hp:ident : tactic =>
  `(tactic| (intro d
             first
               | (apply EvOK.out; simp [evR]; done)
               | (apply EvOK.enter; simp [rdF]; done)
               | (refine (h.ev k d).mono rfl (fun _ => ⟨?_, ?_⟩)
                  · simp [evR, $hp:ident]
                  · simp only [rdF, $hp:ident, upd_apply, String.reduceEq, ↓reduceIte, ite_true, ite_false,
                               Nat.reduceEqDiff, or_self, or_false, false_or, or_true, true_or, Nat.le_refl]
                    first | done | omega)))

set_option hygiene false in
/-- The obligations of `Inv.local` at a pc that writes no relevant
word; `k`'s CpuOK by `sp_ok`. -/
macro "sp_close " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?hg ?hev ?hok
             case hg => intro w i hw _ _; first | rfl | (rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Store.set_def])
             case hev => sp_ev $hp
             case hok => sp_ok $hp))

set_option hygiene false in
macro "sp_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch2 " hp:ident hc:ident hc2:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
             simp only [$hc:ident, $hc2:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl,
                        or_true, true_or, or_false, false_or]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch3 " hp:ident hc:ident hc2:ident hc3:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
             simp only [$hc:ident, $hc2:ident, $hc3:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl,
                        or_true, true_or, or_false, false_or, Nat.reduceEqDiff]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch4 " hp:ident hc:ident hc2:ident hc3:ident hc4:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
             simp only [$hc:ident, $hc2:ident, $hc3:ident, $hc4:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl,
                        or_true, true_or, or_false, false_or, Nat.reduceEqDiff]
             sp_close $hp))

set_option hygiene false in
macro "sp_branch5 " hp:ident hc:ident hc2:ident hc3:ident hc4:ident hc5:ident : tactic =>
  `(tactic| (step_simp $hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
             simp only [$hc:ident, $hc2:ident, $hc3:ident, $hc4:ident, $hc5:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        Nat.add_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        Bool.and_eq_true, and_true, and_false, true_and, false_and, Bool.or_eq_true, Nat.lt_irrefl,
                        or_true, true_or, or_false, false_or, Nat.reduceEqDiff]
             sp_close $hp))

/-! ## The special steps -/

/-- pc 0: this CPU's `current` word. -/
theorem Inv.cur0 (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  refine Inv.local k _ _ h rfl ?_ (by sp_ev hp) ?_
  · intro w i hw hne _
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Store.set_def, true_and]
      by_cases e : i = (s.cpu k).id
      · exact absurd ⟨by simp, e⟩ hne
      · simp [e]
    all_goals simp [Store.set_def]
  · sp_ok hp

set_option maxHeartbeats 1000000 in
/-- The CAS on the space's lock word, at pcs 17, 47, 108, 164 and 200: if the
lock was free this CPU is the holder. -/
theorem Inv.cas (k : Fin n) (v : Nat)
    (h : Inv s) (hp : (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 108 ∨ (s.cpu k).pc = 164 ∨
                      (s.cpu k).pc = 200) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl := hk.lS (by omega)
  have hself := hk.self (by omega)
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    simp only [hl]
    by_cases e : s.g "owner" ((s.cpu k).id + 1) = 0
    · simp only [e, ite_true]
      refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) (by sp_ev hp) ?_
      sp_ok hp
    · simp only [e, ite_false]
      refine Inv.local k _ _ h rfl (fun w i _ _ _ => rfl) (by sp_ev hp) ?_
      sp_ok hp

set_option maxHeartbeats 4000000 in
/-- The release, at pcs 30, 71, 115, 188 and 221. After the batch's
release the whole run is empty. -/
theorem Inv.release (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 71 ∨ (s.cpu k).pc = 115 ∨ (s.cpu k).pc = 188 ∨ (s.cpu k).pc = 221) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hl := hk.lS (by omega)
  rcases hp with hp | hp | hp | hp | hp
  · step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    simp only [hl]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) (by sp_ev hp) ?_
    sp_ok hp
  rotate_left
  · step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    simp only [hl]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) (by sp_ev hp) ?_
    sp_ok hp
  · step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    simp only [hl]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) (by sp_ev hp) ?_
    sp_ok hp
  · step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    simp only [hl]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) (by sp_ev hp) ?_
    sp_ok hp
  · have hall : clearedFrom (s.g "pte") (s.cpu k).id 0 :=
      clearedFrom_of_below (by have := hk.unIEnd (by omega); omega) (hk.unLo (by omega))
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    simp only [hl]
    refine Inv.local k _ _ h rfl (fun w i _ _ ho => by simp only [Store.set_def, ho, ite_false]) (by sp_ev hp) ?_
    sp_ok hp

/-- pc 33: the map loop is done, the whole run is mapped; `held` says so. -/
theorem Inv.mapDone (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 33) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hall : mappedFrom (s.g "pte") (s.cpu k).id 0 :=
    mappedFrom_of_below (by have := hk.mapI32 hp; omega) (hk.mapLo (by omega))
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  sp_close hp

set_option maxHeartbeats 4000000 in
/-- pcs 15, 45, 106, 162 and 198: `self` is this CPU's thread, read through `me`. -/
theorem Inv.loadSelf (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 15 ∨ (s.cpu k).pc = 45 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 162 ∨ (s.cpu k).pc = 198) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hme := hk.me (by omega)
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    simp only [hme]
    sp_close hp

/-- pc 23: the entry of page `i` of the run is read through `e`; it is
empty, as the pages from `i` on are. -/
theorem Inv.loadXMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 23) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.mapE (by omega)
  have hi := hk.mapI (by omega)
  have hx : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = 0 := (hk.mapHi (by omega)).h _ (Nat.le_refl _) hi
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he, hx]
  sp_close hp

/-- pc 56: the entry of page `i` of the run is read through `e`; it
names the page, as the pages from `i` on do. -/
theorem Inv.loadXUn (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 56) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.unE (by omega)
  have hi := hk.unI (by omega)
  have hx : s.g "pte" (pg (s.cpu k).id ((s.cpu k).l "i")) = pg (s.cpu k).id ((s.cpu k).l "i") :=
    (hk.unHi (by omega)).h _ (Nat.le_refl _) hi
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he, hx]
  sp_close hp

/-- After `k` writes an entry of its own page: no other CPU's pages change. -/
theorem other_pte {k : Fin n} {g : Store} {id a w : Nat} (c : Fin n) (hid : (s.cpu c).id ≠ id) (ha : a = pg id ((s.cpu k).l "i"))
    (hi : (s.cpu k).l "i" < 4) :
    ∀ j, j < 4 → (g.set "pte" a w) "pte" (pg (s.cpu c).id j) = g "pte" (pg (s.cpu c).id j) := by
  intro j hj
  simp only [Store.set_def, true_and]
  have : pg (s.cpu c).id j ≠ a := by rw [ha]; exact pg_ne_of_id hid hj hi
  simp [this]

set_option hygiene false in
/-- The frame of another CPU `c` after `k` wrote one of its own words:
every hypothesis of `CpuOK.frame` by `simp`, the one the write could
touch by the given tactic. -/
macro "sp_frame " c:ident tac:tactic : tactic =>
  `(tactic| (refine (h.cpu $c).frame ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
             first | (simp [Store.set_def]; done) | (intro j hj; simp [Store.set_def]; done)
                   | (intros; simp only [Store.set_def, String.reduceEq, false_and, ite_false]; assumption)
                   | ($tac:tactic)))

/-- pc 29: the entry of page `i` of the run comes to name its frame. -/
theorem Inv.storeMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 29) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.mapE (by omega)
  have hw := hk.mapW (Or.inr hp)
  have hi := hk.mapI (by omega)
  have hlo := hk.mapLo (by omega)
  have hhi := hk.mapHi (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he, hw]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_same (by intro i; simp [Store.set_def])⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hlo' : mappedBelow ((s.g.set "pte" (pg (s.cpu c).id ((s.cpu c).l "i")) (pg (s.cpu c).id ((s.cpu c).l "i"))) "pte")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj => ?_⟩
        simp only [Store.set_def, true_and]
        by_cases hj' : j = (s.cpu c).l "i"
        · subst hj'; simp
        · have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => hj' (pg_inj (by omega) hi e).2
          simp only [this, ite_false]; exact hlo.h j (by omega)
      have hhi' : clearedFrom ((s.g.set "pte" (pg (s.cpu c).id ((s.cpu c).l "i")) (pg (s.cpu c).id ((s.cpu c).l "i"))) "pte")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj hj4 => ?_⟩
        simp only [Store.set_def, true_and]
        have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => by have := (pg_inj hj4 hi e).2; omega
        simp only [this, ite_false]; exact hhi.h j (by omega) hj4
      sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (exact other_pte c hne rfl hi)
  · simp only [Store.set_def] at hv
    by_cases e : v = pg (s.cpu k).id ((s.cpu k).l "i")
    · exact ⟨k, (s.cpu k).l "i", hi, by rw [e, hidk]⟩
    · simp [e] at hv; exact h.pteCpu v hv

/-- pc 63: the clear of page `i` of the run. -/
theorem Inv.storeClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 63) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.unE (by omega)
  have hi := hk.unI (by omega)
  have hlo := hk.unLo (by omega)
  have hhi := hk.unHi (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_same (by intro i; simp [Store.set_def])⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hlo' : clearedBelow ((s.g.set "pte" (pg (s.cpu c).id ((s.cpu c).l "i")) 0) "pte")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj => ?_⟩
        simp only [Store.set_def, true_and]
        by_cases hj' : j = (s.cpu c).l "i"
        · subst hj'; simp
        · have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => hj' (pg_inj (by omega) hi e).2
          simp only [this, ite_false]; exact hlo.h j (by omega)
      have hhi' : mappedFrom ((s.g.set "pte" (pg (s.cpu c).id ((s.cpu c).l "i")) 0) "pte")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj hj4 => ?_⟩
        simp only [Store.set_def, true_and]
        have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => by have := (pg_inj hj4 hi e).2; omega
        simp only [this, ite_false]; exact hhi.h j (by omega) hj4
      sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (exact other_pte c hne rfl hi)
  · simp only [Store.set_def] at hv
    by_cases e : v = pg (s.cpu k).id ((s.cpu k).l "i")
    · simp [e] at hv
    · simp [e] at hv; exact h.pteCpu v hv

/-- pc 61: slot `i` of the space's record comes to name frame `i` of the run. -/
theorem Inv.opSet (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 61) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hf := hk.unF (by omega)
  have hi := hk.unI (by omega)
  have hS := hk.sp (by omega)
  have hrec := hk.unRec (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hf, hS]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_same (by intro i; simp [Store.set_def])⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hrec' : recBelow ((s.g.set "opframe" (((s.cpu c).id + 1) * 16 + (s.cpu c).l "i") (pg (s.cpu c).id ((s.cpu c).l "i"))) "opframe")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj => ?_⟩
        simp only [Store.set_def, true_and]
        by_cases hj' : j = (s.cpu c).l "i"
        · subst hj'; simp
        · have : ((s.cpu c).id + 1) * 16 + j ≠ ((s.cpu c).id + 1) * 16 + (s.cpu c).l "i" := by omega
          simp only [this, ite_false]; exact hrec.h j (by omega)
      sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (intro j hj; simp only [Store.set_def, true_and]; split <;> first | rfl | (exfalso; omega))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

/-- pc 62: the record grows by the slot; the frame is still mapped. -/
theorem Inv.opGrow (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 62) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hS := hk.sp (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hS]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_same (by intro i; simp [Store.set_def])⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (simp only [Store.set_def, true_and]; split <;> first | rfl | (exfalso; omega))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

/-- pc 64: frame `i` of the run is linked behind the chain's head. -/
theorem Inv.link (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 64) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hf := hk.unF (by omega)
  have hi := hk.unI (by omega)
  have hhead := hk.unHead (by omega)
  have hchain := hk.unChain (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hf, hhead]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_same (by intro i; simp [Store.set_def])⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have hchain' : chainBelow ((s.g.set "next" (pg (s.cpu c).id ((s.cpu c).l "i")) (prevOf (s.cpu c).id ((s.cpu c).l "i"))) "next")
          (s.cpu c).id ((s.cpu c).l "i" + 1) := by
        refine ⟨fun j hj => ?_⟩
        simp only [Store.set_def, true_and]
        by_cases hj' : j = (s.cpu c).l "i"
        · subst hj'; simp
        · have : pg (s.cpu c).id j ≠ pg (s.cpu c).id ((s.cpu c).l "i") := fun e => hj' (pg_inj (by omega) hi e).2
          simp only [this, ite_false]; exact hchain.h j (by omega)
      sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (intro j hj; simp only [Store.set_def, true_and, pg]; split <;> first | rfl | (exfalso; omega))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

/-- pc 70: the record is empty again. -/
theorem Inv.opClear (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 70) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hS := hk.sp (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hS]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_same (by intro i; simp [Store.set_def])⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (simp only [Store.set_def, true_and]; split <;> first | rfl | (exfalso; omega))
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

/-- A step of `k` that writes its own root word with `T`, the kernel
space or a space whose thread `k` has: no eviction's clause is
broken, since the space an eviction names has its thread in the
evictor's hands and `k` is not that CPU. -/
theorem Inv.ev_cr3 (h : Inv s) (k : Fin n) {c' : Cpu} {T : Nat}
    (hT : T ≠ 0 → s.g "own" T = (s.cpu k).id + 1) (hout : ¬ evR c'.pc) :
    ∀ c d : Fin n, EvOK (s.g.set "cr3" (s.cpu k).id T) (upd s.cpu k c' c) d.val := by
  intro c d
  by_cases hck : c = k
  · subst hck; simp only [upd_same]; exact EvOK.out hout
  · simp only [upd_ne _ _ _ _ hck]
    intro hr hc
    have hne := h.id_ne hck
    simp only [Store.set_def, true_and, String.reduceEq, false_and, ite_false] at hc ⊢
    by_cases hd : d.val = (s.cpu k).id
    · exfalso
      simp only [hd, ite_true] at hc
      have h1 := hT (by omega)
      have h2 := (h.cpu c).ownD (Or.inr (Or.inl ⟨hr.1, Nat.le_trans hr.2 (by decide)⟩))
      rw [hc] at h1; omega
    · simp only [hd, ite_false] at hc
      exact h.ev c d hr hc

set_option maxHeartbeats 4000000 in
/-- A switch's three exchanges, pcs 80, 81 and 82 in a round and 148,
149 and 150 in the handler: this CPU's own switch words. -/
theorem Inv.switch (k : Fin n) (v : Nat) (h : Inv s)
    (hp : (s.cpu k).pc = 80 ∨ (s.cpu k).pc = 81 ∨ (s.cpu k).pc = 82 ∨
          (s.cpu k).pc = 148 ∨ (s.cpu k).pc = 149 ∨ (s.cpu k).pc = 150) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hg : ∀ (val : Nat),
      ∀ w i, relevant w → ¬ ((w = "current" ∨ w = "joined") ∧ i = (s.cpu k).id) →
      ¬ (w = "owner" ∧ i = (s.cpu k).id + 1) → (s.g.set "joined" (s.cpu k).id val) w i = s.g w i := by
    intro val w i _ hne _
    simp only [Store.set_def]
    by_cases hw : w = "joined"
    · subst hw
      by_cases e : i = (s.cpu k).id
      · exact absurd ⟨Or.inr rfl, e⟩ hne
      · simp [e]
    · simp [hw]
  have hT : (s.cpu k).pc = 81 ∨ (s.cpu k).pc = 149 → (s.cpu k).l "T" ≠ 0 →
      s.g "own" ((s.cpu k).l "T") = (s.cpu k).id + 1 := by
    intro hp' hT
    rcases hp' with hp' | hp'
    · exact hk.tHoldO (by omega) hT
    · exact absurd (hk.tL (by omega)) hT
  by_cases hc3 : (s.cpu k).pc = 81 ∨ (s.cpu k).pc = 149
  · rcases hc3 with hp' | hp'
    all_goals
      have hT' := hT (by omega)
      step_simp hp' progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
      refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_, h.ev_cr3 k hT' (by simp [evR]),
        h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_same (by intro i; simp [Store.set_def])⟩
      · by_cases hck : c = k
        · subst hck; simp only [upd_same]; sp_ok hp'
        · simp only [upd_ne _ _ _ _ hck]
          have hne := h.id_ne hck
          sp_frame c (simp only [Store.set_def, true_and]; split <;> first | rfl | (exfalso; omega))
      · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv
  · have hp' : (s.cpu k).pc = 80 ∨ (s.cpu k).pc = 82 ∨ (s.cpu k).pc = 148 ∨ (s.cpu k).pc = 150 := by omega
    rcases hp' with hp' | hp' | hp' | hp'
    all_goals
      step_simp hp' progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
      refine Inv.local k _ _ h rfl (hg _) (by sp_ev hp') ?_
      sp_ok hp'

/-- pc 170: the entry of the run's first page is read through `e`; the
run is mapped, so it names the page. -/
theorem Inv.loadXProt (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 170) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.pE (by omega)
  have hlive := hk.pLive (by omega)
  have hx : s.g "pte" (pg (s.cpu k).id 0) = pg (s.cpu k).id 0 :=
    (hk.ownM (by omega) (by omega) (by omega) hlive.1).h 0 (Nat.le_refl _) (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he, hx]
  sp_close hp

/-- pc 208, the trim's scan: entry `j` of the run is read. With the
run mapped it names its page, so the scan's answer goes to zero at
the branch after. -/
theorem Inv.loadXTrim (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 208) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hva := hk.tVa (by omega)
  have hj := hk.tJ (by omega)
  have hx : (s.cpu k).l "held" = 1 ∨ s.g "pte" ((s.cpu k).id * 4 + 2 + (s.cpu k).l "j") ≠ 0 := by
    rcases hk.heldVal with h0 | h1
    · right
      have := (hk.ownM (by omega) (by omega) (by omega) h0).h _ (Nat.zero_le _) hj
      unfold pg at this; rw [this]; omega
    · exact Or.inl h1
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [hva]
  sp_close hp

/-- pc 175: the entry's permission word is read through `e`. -/
theorem Inv.loadOld (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 175) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.pE (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he]
  sp_close hp

set_option maxHeartbeats 4000000 in
/-- pc 28, the permission half of the word `space_word` makes for the
map: this CPU's own page `i`'s `prm`, the entry still empty. -/
theorem Inv.storePrmMap (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28) : Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.mapE (by omega)
  have hi := hk.mapI (by omega)
  step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
  simp only [he]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_same (by intro i; simp [Store.set_def])⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]; sp_ok hp
    · simp only [upd_ne _ _ _ _ hck]
      have hne := h.id_ne hck
      sp_frame c (intro j hj
                  have hne' : pg (s.cpu c).id j ≠ pg (s.cpu k).id ((s.cpu k).l "i") := pg_ne_of_id hne hj hi
                  simp [Store.set_def, hne'])
  · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

set_option maxHeartbeats 4000000 in
/-- pcs 178 and 186, the store of the entry's permission word: the
narrowing's and the widening's. It writes this CPU's own first page's
`prm` and nothing else the invariant reads but through `pOld*`. -/
theorem Inv.storePrm (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 178 ∨ (s.cpu k).pc = 186) :
    Inv (step progA s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have he := hk.pE (by omega)
  rcases hp with hp | hp
  all_goals
    step_simp hp progA_eq with [pteOf, opAt, opnOf, nextOf, cr3Of, joinedOf, curOf, ownerOf, stateOf, ownOf, oweOf, maxCpus]
    simp only [he]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_, fun v hv => ?_,
      h.ev_same (by intro i; simp [Store.set_def]) (by intro i; simp [Store.set_def]) (fun d => EvOK.out (by simp [evR])),
      h.oweVal_same (by intro i; simp [Store.set_def]), h.ownCpu_same (by intro i; simp [Store.set_def])⟩
    · by_cases hck : c = k
      · subst hck; simp only [upd_same]; sp_ok hp
      · simp only [upd_ne _ _ _ _ hck]
        have hne := h.id_ne hck
        sp_frame c (intro j hj
                    have hne' : pg (s.cpu c).id j ≠ pg (s.cpu k).id 0 := pg_ne_of_id hne hj (by omega)
                    simp [Store.set_def, hne'])
    · simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv; exact h.pteCpu v hv

/-! ## The step theorem

In modules of their own: the steps of a space's thread, the eviction
and the leave round in space_thr.lean, then one window each in
space_step_a.lean to space_step_h.lean, joined in space_step.lean with `inv_reach` and the
invariant's consequences. -/

/-- One leaf under space, counting a kept or lazy word as occupied.
    Clearing a present translation must finish its shootdown before
    exposing an empty leaf to a publisher. -/
inductive Leaf where
  | empty | flushing | occupied (word : Nat)
  deriving DecidableEq

def tryMap (x : Leaf) (frame : Nat) : Leaf × Bool :=
  match x with
  | .empty => (.occupied frame, true)
  | _ => (x, false)

theorem install_empty (x : Leaf) (f : Nat) :
    ((tryMap x f).2 = true ↔ x = .empty) ∧
    ((tryMap x f).2 = false → (tryMap x f).1 = x) ∧
    ∀ g, (tryMap (tryMap x f).1 g).2 = false := by
  cases x <;> simp [tryMap]

end VM.Space

namespace VM.FilePage
open Model Model.Seq

/-- Used at install, mprotect and fork. Only a private writable
    translation with another owner needs narrowing. -/
def protect : Stmt :=
  .ite (.and (.eq (.var "prot") (.sym "SPACE_PROT_W" 1))
        (.and (.eq (.var "shared") (.lit 0)) (.ne (.var "many") (.lit 0))))
    (.assign "r" (.sym "SPACE_PROT_COW" 8)) (.assign "r" (.var "prot"))

def prog : List Instr := compile protect 0

theorem permission (l : Loc) (id : Nat) :
    Tr (fun _ _ => none) id protect.size (fun _ x => x = l) protect
      (fun _ x => x "r" =
        if l "prot" = 1 ∧ l "shared" = 0 ∧ l "many" ≠ 0 then 8 else l "prot") :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [protect, wp, Cond.eval, Expr.eval]
    grind)

end VM.FilePage
