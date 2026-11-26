-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang

/-!
# concurrency/adaptive_words.lean

The adaptive lock's words: the names its model and every client's
are written with, and nothing that runs (PLAN.md, "x-seal-lock").

A lock is its owner word (`ownerOf l`: the thread that holds it, or
THREAD_NONE, `cNONE`). A CPU's thread is `curOf c`, and a thread's
state word `stateOf t`. The rest are the lock's own, which no client
reads: the waiters flag, the turnstile's enrolment and count, the
chain locks. `initCpu` is the prologue every test begins with: this
CPU runs thread cpu + 1; `offCpu`, a holder taken off its CPU and put
back inside its section.

Cut out of concurrency/adaptive.lean, which imports it, so that the
lock's abstract bodies and its contract (concurrency/
adaptive_spec.lean, adaptive_contract.lean) are written with the
same words as the real bodies and import none of them: a client
that imports the contract cannot name an instruction of the real
acquire or release (tools/sealcheck.py is the build's check).
-/

set_option warningAsError true

namespace Concurrency.Adaptive
open Model

/-! ## Constants -/

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
/-- Off its CPU and able to run: preempted (threads/thread.lean). -/
def RUNNABLE : Nat := 2
def WAKING   : Nat := 3
/-- Threads are 1..NTHREADS; one per CPU in the test. The number is
the kernel's MAX_CPUS (scheduler/ccb.h), as concurrency/
lendlock_view.lean's `MAX_CPUS` is: the lock's theorems are of as
many CPUs as the kernel is built for (PLAN.md, G8n). -/
def NTHREADS : Nat := 8
def NT1 : Nat := NTHREADS + 1
/-- Locks are 1..NLOCKS; 0 is "no lock" in `onts`. -/
def NLOCKS : Nat := 3
/-- Chains are 1..NCHAIN; the C's SQ_LOCK index. -/
def NCHAIN : Nat := 2

def cRUNNING : Expr := .sym "THREAD_RUNNING" RUNNING
/-- No thread: a free lock's owner word (threads/thread.h). -/
def cNONE : Expr := .sym "THREAD_NONE" 0

/-! ## The words -/

def ownerOf (l : Expr) : Ref := Ref.at "owner" l
def waitersOf (l : Expr) : Ref := Ref.at "waiters" l
def stateOf (t : Expr) : Ref := Ref.at "state" t
def ontsOf (t : Expr) : Ref := Ref.at "onts" t
def curOf (c : Expr) : Ref := Ref.at "current" c
def blkOf (c : Expr) : Ref := Ref.at "blk" c
def lkNext (b : Expr) : Ref := Ref.at "lk_next" b
def lkOwner (b : Expr) : Ref := Ref.at "lk_owner" b
def nwaitOf (l : Expr) : Ref := Ref.at "nwait" l

/-! ## What a test is written with -/

/-- The once-per-CPU prologue: this CPU runs thread cpu + 1. -/
def initCpu : Stmt :=
  .seq (.xchg "_" (curOf .cpu) (.add .cpu (.lit 1)))
       (.xchg "_" (stateOf (.add .cpu (.lit 1))) (.lit RUNNING))

/-- Inside its section a holder may be taken off its CPU and put
back: preempted, in the scheduler's words. Its state word leaves
RUNNING for RUNNABLE (scheduler/loop.lean's switch-out of a thread
that did not block) and returns to it (a CPU's pick and claim,
RUNNABLE -> RUNNING, collapsed into the thread's own exchange as the
block path's resume is). While it is away a spinner on its lock reads
a state that is not RUNNING and blocks. -/
def offCpu : Stmt :=
  .seq (.choose "off" (.lit 2))
       (.ite (.eq (.var "off") (.lit 1))
         (.seq (.xchg "_" (stateOf (.var "self")) (.lit RUNNABLE))
               (.xchg "_" (stateOf (.var "self")) (.lit RUNNING)))
         .skip)

end Concurrency.Adaptive
