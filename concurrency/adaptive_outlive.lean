-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_spec
import model.Wait

/-!
# concurrency/adaptive_outlive.lean

The lifetime hypothesis of the adaptive lock's specification
(concurrency/adaptive_spec.lean; PLAN.md, p4), stated by name so that
a client says how it holds of its locks.

The specification gives a client a release that is one exchange of
the owner word, and an acquire that is a loop of them. The real
bodies (concurrency/adaptive.lean) do more, on words the
specification calls private: a release, AFTER its exchange, loads the
lock's `waiters` word and, if it is set, reads the lock's class,
takes its chain lock, reads and writes the lock's turnstile and may
store to `waiters`; an acquire that finds the lock held reads the
same words between its attempts. The refinement (model/Refine.lean)
is sound about values: those instructions are stutters of the
client's program. It says nothing of memory. A lock lives in an
object, the object is freed, and the allocator hands its memory out
again; a release still running on it then reads and writes another
object's words. No theorem of a client over the specification can
see that, because the instructions are in no client's program. So
the specification has a hypothesis, and this is it:

**`LockOutlives`: the lock's memory is live from before acquire's
first step until after release's last, for every thread that calls
them.**

In a client's abstract program the real bodies' instructions stand at
known pcs: `acquireMap` sends each instruction of the real acquire
to one of `absAcquire`'s (`acquireMap_in`), and `releaseMap` sends
the real release's exchange to `absRelease`'s and every instruction
after it to the pc that follows (`releaseMap_tail`). So "inside a
call" is, for the abstract program, a CPU at an instruction of
`absAcquire`, at `absRelease`'s exchange, or at the pc after that
exchange (`Sites.inCall`): a thread of the concrete program that is
anywhere in the real release is, under the refinement's pc map, at
one of the last two. The hypothesis is then a predicate of the
abstract program's states, which a client proves with its own
invariant: at each such pc, the lock its local `l` names is in an
object that is not freed.

A client whose locks are never freed has it with `fun _ _ => True`.
A client that frees the object a lock is in has to say what keeps
the object while a thread is at one of those pcs, and the form that
can be checked by a census of the kernel's kinds
(concurrency/INVARIANTS.md, "A lock outlives its calls") is: the
object is freed when an atomic count held outside the lock reaches
its end, and every thread at such a pc holds one of the count. The
pipe is the first to prove it (files/pipe2_safe.lean,
`lock_outlives`, of both its locks); before p4 it did not hold of the pipe, whose close
decided the free under the pipe's own lock, and the pc after its
last exchange had nothing of the pipe.

Lending's walk reads a lock's class and chain from another thread's
record (concurrency/lend.c); what keeps THAT lock's memory is the
walk's protocol, not this hypothesis, which is of a thread's own
calls.
-/

set_option warningAsError true

namespace Concurrency.Adaptive.Spec
open Model Model.Wait

/-- Where a client's abstract program calls the lock: the pc of the
first instruction of each inlined `absAcquire`, and the pc of each
`absRelease`. -/
structure Sites where
  acq : List Nat
  rel : List Nat

/-- `absAcquire`'s instructions: me, self, the loop's head, the
exchange, its test, the return, a dead jump, the loop back. -/
def acqLen : Nat := (compile absAcquire 0).length

theorem acqLen_eq : acqLen = 8 := by decide

/-- Every instruction of the real acquire stands at one of
`absAcquire`'s. -/
theorem acquireMap_in : ∀ i ∈ acquireMap, i < acqLen := by decide

/-- The real release's exchange stands at `absRelease`'s, and every
instruction after it at the pc that follows. -/
theorem releaseMap_tail : releaseMap.head? = some 0 ∧ ∀ i ∈ releaseMap.tail, i = 1 := by decide

/-- A pc inside a call of the lock: an instruction of an acquire, a
release's exchange, or the pc after it, where the real release's
other instructions stand. -/
def Sites.inCall (S : Sites) (pc : Nat) : Bool :=
  S.acq.any (fun b => decide (b ≤ pc) && decide (pc < b + acqLen)) ||
  S.rel.any (fun r => pc == r || pc == r + 1)

/-- The sites are the program's calls of the lock, and all of them:
at each `acq` stand `absAcquire`'s instructions, at each `rel` is
`absRelease`, and no instruction outside them writes an owner word. -/
def Sites.ok (S : Sites) (prog : List Instr) : Bool :=
  S.acq.all (fun b => decide ((prog.drop b).take acqLen = compile absAcquire b)) &&
  S.rel.all (fun r => decide (prog[r]? = some (Instr.xchg "_" (ownerOf (.var "l")) cNONE))) &&
  allPcs prog (fun pc ins =>
    match ins.wref? with
    | some r => r.name != "owner" || S.inCall pc
    | none => true)

/-- **The lifetime hypothesis** of the lock's specification, of a
state of a client's abstract program: every CPU inside a call of the
lock is at a lock whose memory is live (`live g l`: in the state's
store, the object lock `l` is in is allocated and not freed). The
lock is the one the CPU's local `l` names, as `absAcquire` and
`absRelease` name it. -/
def LockOutlives {n : Nat} (S : Sites) (live : Store → Nat → Prop) (s : Sys n) : Prop :=
  ∀ c : Fin n, S.inCall (s.cpu c).pc = true → live s.g ((s.cpu c).l "l")

/-- The first client's sites (adaptive_spec.lean's counter under the
lock): its locks are never freed. -/
def counterSites : Sites := ⟨[5], [16]⟩

theorem counterSites_ok : counterSites.ok progA = true := by decide

theorem counter_outlives {n : Nat} (s : Sys n) : LockOutlives counterSites (fun _ _ => True) s :=
  fun _ _ => trivial

end Concurrency.Adaptive.Spec
