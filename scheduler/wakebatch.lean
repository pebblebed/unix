-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain

/-!
# scheduler/wakebatch.lean

The per-CPU wake list with its drain in batches (PLAN.md, X12b):
scheduler/wakelist.lean's structure, protocol and proof with one
function changed. The push is wakelist.lean's, instruction for
instruction. The drain no longer takes its CPU's whole list and walks
it: a pass takes the remainder the pass before it left, or the list
when there is none, makes at most DRAIN_BATCH threads of the chain
runnable, leaves the rest where the next pass finds it, and asks for
that pass:

    rst = xchg(rest[cpu], 0);
    if (rst == 0) cur = xchg(head[cpu], 0); else cur = rst;
    cnt = 0;
    while (cur != 0 && cnt < DRAIN_BATCH) {
        nxt = next[cur]; while (nxt == PENDING) nxt = next[cur];
        state[cur] = RUNNABLE;            /* thread_drained */
        cur = nxt; cnt = cnt + 1;
    }
    xchg(rest[cpu], cur);
    if (cur != 0 || rst != 0) wakelist_rearm();

so that the drain is bounded by DRAIN_BATCH trips and not by the
number of threads that can be listed (the bound itself is
scheduler/whole3_live.lean's, of the scheduler's pass). This module
is beside wakelist.lean until the scheduler loop's family has its
twins over the batched drain (scheduler/whole3.lean); the kernel's
wakelist.c is emitted from wakelist.lean until then.

The remainder. `rest[cpu]` is a word only its CPU reads or writes,
and only inside its drain. It is modelled as a second word of the
heads' array, `head[cpu + MAX_CPUS]`: a remainder is then a list like
any other to the invariant, and a woken thread is on a list (its
CPU's, or a remainder) or on a drainer's private chain, as before.
The C spells the word `this_ccb()->wake_rest`
(scheduler/wakebatch_gen.lean). With more than MAX_CPUS CPUs in the
model the word of one CPU's remainder is another's head; nothing here
assumes otherwise: no push names it (`ROK`'s second clause: a push's
destination is below NCPUS), so the only store of a thread to it is
its CPU's, and a CPU that takes it as its own list drains a chain
like any other.

Why the call for another pass has that test. A pass that begins with
a remainder does not look at its list (`rst != 0`), so a thread
pushed before it is still listed when it ends, whether or not the
remainder ran out; and the scheduler clears need-resched after its
drain (scheduler/loop.lean), so the push's own request is spent. The
call is `wakelist_rearm` (scheduler/wakelist_prims.h: the reschedule
interrupt to this CPU, latched while the pass is masked and taken
when the thread switched to unmasks). It is a `prim`: nothing here
depends on it, and what it buys is in the model only as the test's
shape, a CPU draining again and again (scheduler/loop_irq3_sim.py
checks that a CPU with a thread listed has a pass coming).

What is proved, for any number of CPUs under every interleaving of a
test in which each CPU forever either blocks a thread, wakes a thread
onto an arbitrary CPU's list, or drains its own list in batches:

* `chains_separate`: the lists, the remainders and the drainers'
  private chains are each free of duplicates and pairwise disjoint.
* `waking_in_flight`: a thread is WAKING exactly when a CPU is between
  winning its wake CAS and publishing it, or it is on some list,
  remainder or private chain. So a pushed thread stays on exactly one
  of them until the drain that marks it RUNNABLE, which removes it:
  every push is drained at most once, and a thread a pass leaves is
  still listed (the store of the remainder is to an empty
  word, `rest_empty`).
* `drain_pops_head`: the drain's RUNNABLE store is to the head of that
  CPU's private chain, which is WAKING and on no list.
* `pending_has_linker`: a chain node whose link reads PENDING has
  exactly one CPU about to write it.

Not proved here: that a listed thread is made runnable, and within
how many passes. That is of the scheduler's passes
(scheduler/whole3_sim.py counts them on executions; PLAN.md, X12b).

The count. `BATCH` is the program's value and stands in for the
kernel's `DRAIN_BATCH` (scheduler/wakelist.h), as the model's twelve
threads stand in for THREADS_MAX: the scheduler loop's test has eight
threads to wake, and a batch of sixteen would never leave a
remainder there. No theorem here reads the value.

Assumptions beyond the model: as wakelist.lean's. The proofs here are
against SC; the x86-TSO theorems of the batched drain are owed
(wakelist_tso.lean's are of the whole-list drain). The remainder's
word is read and written by exchanges only.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.WakeBatch
open Model

/-! ## Constants and the program -/

/-- BLOCKED is 0 so that a zero-initialised thread table holds threads
that have not been created yet, and RUNNABLE means exactly "on a run
queue" (scheduler/runqueue.lean). -/
def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def RUNNABLE : Nat := 2
def WAKING   : Nat := 3

/-- Threads are 1..NTHREADS; 0 means "no thread": the empty list. -/
def NTHREADS : Nat := 64
/-- CPUs are 0..NCPUS-1 as list owners. -/
def NCPUS : Nat := 8
/-- The link value of a thread that has been exchanged in but not yet
linked. Neither a thread id nor 0. -/
def PENDING : Nat := NTHREADS + 1
/-- No thread (threads/thread.h, THREAD_NONE): an empty list. -/
def cNONE : Expr := .sym "THREAD_NONE" 0

def stateOf (t : Expr) : Ref := Ref.at "state" t
def nextOf (t : Expr) : Ref := Ref.at "next" t
def headOf (d : Expr) : Ref := Ref.at "head" d

/-- `wakelist_push(t, d)`: publish `t`, already WAKING, on CPU `d`'s
list. Callable from a stub. -/
def push : Stmt :=
  .seq (.store (nextOf (.var "t")) (.sym "WAKE_LINK_PENDING" PENDING))
  (.seq (.xchg "prev" (headOf (.var "d")) (.var "t"))
        (.store (nextOf (.var "t")) (.var "prev")))

/-- The drain's batch in the program: the kernel's DRAIN_BATCH's
stand-in. -/
def BATCH : Nat := 2
/-- The kernel's batch (scheduler/wakelist.h): the most threads a pass
makes runnable off its wake list. Proposed at sixteen (PLAN.md,
X12b); the owner's to change. -/
def DRAIN_BATCH : Nat := 16
theorem batch_le : BATCH ≤ DRAIN_BATCH := by decide
def cBATCH : Expr := .sym "DRAIN_BATCH" BATCH

/-- The remainder's word of this CPU: `head[cpu + MAX_CPUS]`. -/
def restOf : Ref := Ref.at "head" (.add .cpu (.sym "MAX_CPUS" NCPUS))

/-- `wakelist_drain()`: take the remainder, or this CPU's list when
there is none, mark at most DRAIN_BATCH threads of it RUNNABLE (the
`thread_drained` transition, inlined; wakelist.lean says what the C's
`sched_enqueue_home(cur)` is to this store), leave the rest as the
remainder and ask for another pass if threads may still be listed. -/
def drain : Stmt :=
  .seq (.xchg "rst" restOf cNONE)
  (.seq (.ite (.eq (.var "rst") cNONE) (.xchg "cur" (headOf .cpu) cNONE) (.assign "cur" (.var "rst")))
  (.seq (.assign "cnt" (.lit 0))
  (.seq (.«while» (.and (.ne (.var "cur") cNONE) (.lt (.var "cnt") cBATCH))
         (.seq (.load "nxt" (nextOf (.var "cur")))
         (.seq (.«while» (.eq (.var "nxt") (.sym "WAKE_LINK_PENDING" PENDING))
                 (.load "nxt" (nextOf (.var "cur"))))
         (.seq (.call "sched_enqueue_home(cur)" (.store (stateOf (.var "cur")) (.lit RUNNABLE)))
         (.seq (.assign "cur" (.var "nxt"))
               (.assign "cnt" (.add (.var "cnt") (.lit 1))))))))
  (.seq (.xchg "_" restOf (.var "cur"))
        (.ite (.or (.ne (.var "cur") cNONE) (.ne (.var "rst") cNONE))
          (.prim "wakelist_rearm") .skip)))))

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "op" (.lit 3))
      (.ite (.eq (.var "op") (.lit 0))
        -- block: RUNNABLE -> BLOCKED, abstracting the switch-out
        (.seq (.choose "t" (.lit NTHREADS))
        (.seq (.assign "t" (.add (.var "t") (.lit 1)))
              (.cas "ob" (stateOf (.var "t")) (.lit RUNNABLE) (.lit BLOCKED))))
      (.ite (.eq (.var "op") (.lit 1))
        -- stub wake: BLOCKED -> WAKING, then push
        (.seq (.choose "t" (.lit NTHREADS))
        (.seq (.assign "t" (.add (.var "t") (.lit 1)))
        (.seq (.choose "d" (.lit NCPUS))
        (.seq (.cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING))
              (.ite (.eq (.var "old") (.lit BLOCKED)) push .skip)))))
        -- drain this CPU's list
        drain)))

def prog : List Instr := compile test 0


/-- The flat form, so pcs can be named in the invariant. -/
theorem prog_eq : prog =
    [ .br .tt 38,                                                      -- 0
      .choose "op" (.lit 3),                                           -- 1
      .br (.eq (.var "op") (.lit 0)) 7,                                -- 2
      .choose "t" (.lit NTHREADS),                                     -- 3
      .assign "t" (.add (.var "t") (.lit 1)),                          -- 4
      .cas "ob" (stateOf (.var "t")) (.lit RUNNABLE) (.lit BLOCKED),   -- 5
      .jmp 37,                                                         -- 6
      .br (.eq (.var "op") (.lit 1)) 18,                               -- 7
      .choose "t" (.lit NTHREADS),                                     -- 8
      .assign "t" (.add (.var "t") (.lit 1)),                          -- 9
      .choose "d" (.lit NCPUS),                                        -- 10
      .cas "old" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING),    -- 11
      .br (.eq (.var "old") (.lit BLOCKED)) 17,                        -- 12
      .store (nextOf (.var "t")) (.sym "WAKE_LINK_PENDING" PENDING),   -- 13
      .xchg "prev" (headOf (.var "d")) (.var "t"),                     -- 14
      .store (nextOf (.var "t")) (.var "prev"),                        -- 15
      .jmp 17,                                                         -- 16
      .jmp 37,                                                         -- 17
      .xchg "rst" restOf (.sym "THREAD_NONE" 0),                       -- 18
      .br (.eq (.var "rst") (.sym "THREAD_NONE" 0)) 22,                -- 19
      .xchg "cur" (headOf .cpu) (.sym "THREAD_NONE" 0),                -- 20
      .jmp 23,                                                         -- 21
      .assign "cur" (.var "rst"),                                      -- 22
      .assign "cnt" (.lit 0),                                          -- 23
      .br (.and (.ne (.var "cur") (.sym "THREAD_NONE" 0))
                (.lt (.var "cnt") (.sym "DRAIN_BATCH" BATCH))) 33,     -- 24
      .load "nxt" (nextOf (.var "cur")),                               -- 25
      .br (.eq (.var "nxt") (.sym "WAKE_LINK_PENDING" PENDING)) 29,    -- 26
      .load "nxt" (nextOf (.var "cur")),                               -- 27
      .jmp 26,                                                         -- 28
      .store (stateOf (.var "cur")) (.lit RUNNABLE),                   -- 29
      .assign "cur" (.var "nxt"),                                      -- 30
      .assign "cnt" (.add (.var "cnt") (.lit 1)),                      -- 31
      .jmp 24,                                                         -- 32
      .xchg "_" restOf (.var "cur"),                                   -- 33
      .br (.or (.ne (.var "cur") (.sym "THREAD_NONE" 0))
               (.ne (.var "rst") (.sym "THREAD_NONE" 0))) 37,          -- 34
      .prim "wakelist_rearm",                                          -- 35
      .jmp 37,                                                         -- 36
      .jmp 0 ] := by                                                   -- 37
  decide

/-! ## Chains

A list is the chain from a head through successor links to 0
(model/Chain.lean). The successor of a node is its link word, except
while the link reads PENDING, when it is the `prev` of the CPU about
to write it. -/

/-- CPU `c` has won the wake CAS for `τ` and not yet exchanged it in. -/
def preparing (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 12 ∧ c.l "old" = BLOCKED) ∨ c.pc = 13 ∨ c.pc = 14)
/-- CPU `c` has exchanged `τ` in and not yet written its link. -/
def linking (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ c.pc = 15
def pushing (c : Cpu) (τ : Nat) : Prop := preparing c τ ∨ linking c τ
/-- CPU `c` is about to link `τ` to `b`. -/
def linkTo (c : Cpu) (τ b : Nat) : Prop := linking c τ ∧ c.l "prev" = b

/-- The root of CPU `c`'s private chain: the remainder found, until it
is `cur` (and 0 where the list is about to be taken instead); `cur`
while walking; `nxt` between dropping `cur` and advancing; 0 when not
draining, and once the chain is stored as the remainder. -/
def droot (c : Cpu) : Nat :=
  if c.pc = 19 ∨ c.pc = 22 then c.l "rst"
  else if c.pc = 21 ∨ (23 ≤ c.pc ∧ c.pc ≤ 29) ∨ (31 ≤ c.pc ∧ c.pc ≤ 33) then c.l "cur"
  else if c.pc = 30 then c.l "nxt" else 0

variable {n : Nat}

def Succ (s : Sys n) (a b : Nat) : Prop :=
  (s.g "next" a ≠ PENDING ∧ s.g "next" a = b) ∨
  (s.g "next" a = PENDING ∧ ∃ c, linkTo (s.cpu c) a b)

/-! ## The invariant -/

/-- The witness: the list hanging off each head, and each CPU's
private chain. -/
structure Lists (n : Nat) where
  LH : Nat → List Nat
  LD : Fin n → List Nat

def Lists.mem (L : Lists n) (τ : Nat) : Prop := (∃ d, τ ∈ L.LH d) ∨ (∃ c, τ ∈ L.LD c)

/-- No duplicates within, no sharing across. -/
structure Lists.Sep (L : Lists n) : Prop where
  nodH : ∀ d, (L.LH d).Nodup
  nodD : ∀ c, (L.LD c).Nodup
  HH : ∀ d d' τ, τ ∈ L.LH d → τ ∈ L.LH d' → d = d'
  DD : ∀ c c' τ, τ ∈ L.LD c → τ ∈ L.LD c' → c = c'
  HD : ∀ d c τ, τ ∈ L.LH d → τ ∉ L.LD c

/-- The witness describes the state, and the state word agrees. -/
structure ListsOK (s : Sys n) (L : Lists n) : Prop where
  chH  : ∀ d, Chain (Succ s) (s.g "head" d) (L.LH d)
  chD  : ∀ c, Chain (Succ s) (droot (s.cpu c)) (L.LD c)
  sep  : L.Sep
  memW : ∀ τ, L.mem τ → s.g "state" τ = WAKING
  memB : ∀ τ, L.mem τ → τ ≤ NTHREADS
  memP : ∀ τ c, L.mem τ → ¬ preparing (s.cpu c) τ
  wakI : ∀ τ, s.g "state" τ = WAKING → (∃ c, preparing (s.cpu c) τ) ∨ L.mem τ

/-- What one CPU's locals satisfy at each pc. -/
def CpuOK (g : Store) (c : Cpu) : Prop :=
  ((c.pc = 4 ∨ c.pc = 9) → c.l "t" < NTHREADS) ∧
  ((c.pc = 5 ∨ (10 ≤ c.pc ∧ c.pc ≤ 15)) → 1 ≤ c.l "t" ∧ c.l "t" ≤ NTHREADS) ∧
  ((25 ≤ c.pc ∧ c.pc ≤ 29) → c.l "cur" ≠ 0) ∧
  ((c.pc = 26 ∨ c.pc = 28) → c.l "nxt" = PENDING ∨ g "next" (c.l "cur") = c.l "nxt") ∧
  (c.pc = 29 → c.l "nxt" ≠ PENDING ∧ g "next" (c.l "cur") = c.l "nxt") ∧
  (c.pc = 14 → g "next" (c.l "t") = PENDING) ∧
  (c.pc = 15 → g "next" (c.l "t") = PENDING ∧ c.l "prev" ≤ NTHREADS)

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  cpus  : ∀ c, CpuOK s.g (s.cpu c)
  pushW : ∀ c τ, pushing (s.cpu c) τ → s.g "state" τ = WAKING
  pushU : ∀ c c' τ, pushing (s.cpu c) τ → pushing (s.cpu c') τ → c = c'
  lists : ∃ L : Lists n, ListsOK s L

/-! ## Facts simp needs -/

@[simp] theorem op_t : ("op" = "t") = False := by decide
@[simp] theorem op_ob : ("op" = "ob") = False := by decide
@[simp] theorem op_d : ("op" = "d") = False := by decide
@[simp] theorem op_old : ("op" = "old") = False := by decide
@[simp] theorem op_prev : ("op" = "prev") = False := by decide
@[simp] theorem op_cur : ("op" = "cur") = False := by decide
@[simp] theorem op_nxt : ("op" = "nxt") = False := by decide
@[simp] theorem t_op : ("t" = "op") = False := by decide
@[simp] theorem t_ob : ("t" = "ob") = False := by decide
@[simp] theorem t_d : ("t" = "d") = False := by decide
@[simp] theorem t_old : ("t" = "old") = False := by decide
@[simp] theorem t_prev : ("t" = "prev") = False := by decide
@[simp] theorem t_cur : ("t" = "cur") = False := by decide
@[simp] theorem t_nxt : ("t" = "nxt") = False := by decide
@[simp] theorem ob_op : ("ob" = "op") = False := by decide
@[simp] theorem ob_t : ("ob" = "t") = False := by decide
@[simp] theorem ob_d : ("ob" = "d") = False := by decide
@[simp] theorem ob_old : ("ob" = "old") = False := by decide
@[simp] theorem ob_prev : ("ob" = "prev") = False := by decide
@[simp] theorem ob_cur : ("ob" = "cur") = False := by decide
@[simp] theorem ob_nxt : ("ob" = "nxt") = False := by decide
@[simp] theorem d_op : ("d" = "op") = False := by decide
@[simp] theorem d_t : ("d" = "t") = False := by decide
@[simp] theorem d_ob : ("d" = "ob") = False := by decide
@[simp] theorem d_old : ("d" = "old") = False := by decide
@[simp] theorem d_prev : ("d" = "prev") = False := by decide
@[simp] theorem d_cur : ("d" = "cur") = False := by decide
@[simp] theorem d_nxt : ("d" = "nxt") = False := by decide
@[simp] theorem old_op : ("old" = "op") = False := by decide
@[simp] theorem old_t : ("old" = "t") = False := by decide
@[simp] theorem old_ob : ("old" = "ob") = False := by decide
@[simp] theorem old_d : ("old" = "d") = False := by decide
@[simp] theorem old_prev : ("old" = "prev") = False := by decide
@[simp] theorem old_cur : ("old" = "cur") = False := by decide
@[simp] theorem old_nxt : ("old" = "nxt") = False := by decide
@[simp] theorem prev_op : ("prev" = "op") = False := by decide
@[simp] theorem prev_t : ("prev" = "t") = False := by decide
@[simp] theorem prev_ob : ("prev" = "ob") = False := by decide
@[simp] theorem prev_d : ("prev" = "d") = False := by decide
@[simp] theorem prev_old : ("prev" = "old") = False := by decide
@[simp] theorem prev_cur : ("prev" = "cur") = False := by decide
@[simp] theorem prev_nxt : ("prev" = "nxt") = False := by decide
@[simp] theorem cur_op : ("cur" = "op") = False := by decide
@[simp] theorem cur_t : ("cur" = "t") = False := by decide
@[simp] theorem cur_ob : ("cur" = "ob") = False := by decide
@[simp] theorem cur_d : ("cur" = "d") = False := by decide
@[simp] theorem cur_old : ("cur" = "old") = False := by decide
@[simp] theorem cur_prev : ("cur" = "prev") = False := by decide
@[simp] theorem cur_nxt : ("cur" = "nxt") = False := by decide
@[simp] theorem nxt_op : ("nxt" = "op") = False := by decide
@[simp] theorem nxt_t : ("nxt" = "t") = False := by decide
@[simp] theorem nxt_ob : ("nxt" = "ob") = False := by decide
@[simp] theorem nxt_d : ("nxt" = "d") = False := by decide
@[simp] theorem nxt_old : ("nxt" = "old") = False := by decide
@[simp] theorem nxt_prev : ("nxt" = "prev") = False := by decide
@[simp] theorem nxt_cur : ("nxt" = "cur") = False := by decide
@[simp] theorem rst_op : ("rst" = "op") = False := by decide
@[simp] theorem op_rst : ("op" = "rst") = False := by decide
@[simp] theorem rst_t : ("rst" = "t") = False := by decide
@[simp] theorem t_rst : ("t" = "rst") = False := by decide
@[simp] theorem rst_ob : ("rst" = "ob") = False := by decide
@[simp] theorem ob_rst : ("ob" = "rst") = False := by decide
@[simp] theorem rst_d : ("rst" = "d") = False := by decide
@[simp] theorem d_rst : ("d" = "rst") = False := by decide
@[simp] theorem rst_old : ("rst" = "old") = False := by decide
@[simp] theorem old_rst : ("old" = "rst") = False := by decide
@[simp] theorem rst_prev : ("rst" = "prev") = False := by decide
@[simp] theorem prev_rst : ("prev" = "rst") = False := by decide
@[simp] theorem rst_cur : ("rst" = "cur") = False := by decide
@[simp] theorem cur_rst : ("cur" = "rst") = False := by decide
@[simp] theorem rst_nxt : ("rst" = "nxt") = False := by decide
@[simp] theorem nxt_rst : ("nxt" = "rst") = False := by decide
@[simp] theorem rst_cnt : ("rst" = "cnt") = False := by decide
@[simp] theorem rst_u : ("rst" = "_") = False := by decide
@[simp] theorem cnt_op : ("cnt" = "op") = False := by decide
@[simp] theorem op_cnt : ("op" = "cnt") = False := by decide
@[simp] theorem cnt_t : ("cnt" = "t") = False := by decide
@[simp] theorem t_cnt : ("t" = "cnt") = False := by decide
@[simp] theorem cnt_ob : ("cnt" = "ob") = False := by decide
@[simp] theorem ob_cnt : ("ob" = "cnt") = False := by decide
@[simp] theorem cnt_d : ("cnt" = "d") = False := by decide
@[simp] theorem d_cnt : ("d" = "cnt") = False := by decide
@[simp] theorem cnt_old : ("cnt" = "old") = False := by decide
@[simp] theorem old_cnt : ("old" = "cnt") = False := by decide
@[simp] theorem cnt_prev : ("cnt" = "prev") = False := by decide
@[simp] theorem prev_cnt : ("prev" = "cnt") = False := by decide
@[simp] theorem cnt_cur : ("cnt" = "cur") = False := by decide
@[simp] theorem cur_cnt : ("cur" = "cnt") = False := by decide
@[simp] theorem cnt_nxt : ("cnt" = "nxt") = False := by decide
@[simp] theorem nxt_cnt : ("nxt" = "cnt") = False := by decide
@[simp] theorem cnt_rst : ("cnt" = "rst") = False := by decide
@[simp] theorem cnt_u : ("cnt" = "_") = False := by decide
@[simp] theorem u_op : ("_" = "op") = False := by decide
@[simp] theorem op_u : ("op" = "_") = False := by decide
@[simp] theorem u_t : ("_" = "t") = False := by decide
@[simp] theorem t_u : ("t" = "_") = False := by decide
@[simp] theorem u_ob : ("_" = "ob") = False := by decide
@[simp] theorem ob_u : ("ob" = "_") = False := by decide
@[simp] theorem u_d : ("_" = "d") = False := by decide
@[simp] theorem d_u : ("d" = "_") = False := by decide
@[simp] theorem u_old : ("_" = "old") = False := by decide
@[simp] theorem old_u : ("old" = "_") = False := by decide
@[simp] theorem u_prev : ("_" = "prev") = False := by decide
@[simp] theorem prev_u : ("prev" = "_") = False := by decide
@[simp] theorem u_cur : ("_" = "cur") = False := by decide
@[simp] theorem cur_u : ("cur" = "_") = False := by decide
@[simp] theorem u_nxt : ("_" = "nxt") = False := by decide
@[simp] theorem nxt_u : ("nxt" = "_") = False := by decide
@[simp] theorem u_rst : ("_" = "rst") = False := by decide
@[simp] theorem u_cnt : ("_" = "cnt") = False := by decide
@[simp] theorem g_state_next : ("state" = "next") = False := by decide
@[simp] theorem g_state_head : ("state" = "head") = False := by decide
@[simp] theorem g_next_state : ("next" = "state") = False := by decide
@[simp] theorem g_next_head : ("next" = "head") = False := by decide
@[simp] theorem g_head_state : ("head" = "state") = False := by decide
@[simp] theorem g_head_next : ("head" = "next") = False := by decide

theorem preparing_pc {τ : Nat} {c : Cpu} (h : preparing c τ) : c.pc = 12 ∨ c.pc = 13 ∨ c.pc = 14 := by
  unfold preparing at h; omega
theorem linking_pc {τ : Nat} {c : Cpu} (h : linking c τ) : c.pc = 15 := h.2
theorem pushing_pc {τ : Nat} {c : Cpu} (h : pushing c τ) : 12 ≤ c.pc ∧ c.pc ≤ 15 := by
  unfold pushing preparing linking at h; omega
theorem pushing_t {τ : Nat} {c : Cpu} (h : pushing c τ) : c.l "t" = τ := by
  unfold pushing preparing linking at h; rcases h with h | h <;> exact h.1

theorem PENDING_gt : NTHREADS < PENDING := by decide
theorem WAKING_ne_RUNNABLE : WAKING ≠ RUNNABLE := by decide
theorem WAKING_ne_BLOCKED : WAKING ≠ BLOCKED := by decide

/-! ## Succ is a function, and chains are unique -/

theorem Succ_functional {s : Sys n} (h : Inv s) {a b b' : Nat}
    (h1 : Succ s a b) (h2 : Succ s a b') : b = b' := by
  rcases h1 with ⟨hn, e⟩ | ⟨hn, c, hc, e⟩ <;> rcases h2 with ⟨hn', e'⟩ | ⟨hn', c', hc', e'⟩
  · omega
  · exact absurd hn' hn
  · exact absurd hn hn'
  · have := h.pushU c c' a (Or.inr hc) (Or.inr hc'); subst this; omega

theorem Chain.unique_of_inv {s : Sys n} (h : Inv s) {r : Nat} {L L' : List Nat}
    (h1 : Chain (Succ s) r L) (h2 : Chain (Succ s) r L') : L = L' :=
  Chain.unique (R := Succ s) (fun _ _ _ ha hb => Succ_functional h ha hb) h1 h2

/-! ## Preservation: the pieces -/

theorem Succ_congr_at {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store} (a : Nat)
    (hnext : g' "next" a = s.g "next" a)
    (hlink : ∀ b, linkTo c' a b ↔ linkTo (s.cpu k) a b) (b : Nat) :
    Succ { s with g := g', cpu := upd s.cpu k c' } a b ↔ Succ s a b := by
  have hl : (∃ c, linkTo (upd s.cpu k c' c) a b) ↔ (∃ c, linkTo (s.cpu c) a b) := by
    constructor
    · rintro ⟨c, hc⟩; by_cases hck : c = k
      · subst hck; exact ⟨c, (hlink b).1 (by simpa [upd_apply] using hc)⟩
      · exact ⟨c, by simpa [upd_apply, hck] using hc⟩
    · rintro ⟨c, hc⟩; by_cases hck : c = k
      · subst hck; exact ⟨c, by simpa [upd_apply] using (hlink b).2 hc⟩
      · exact ⟨c, by simpa [upd_apply, hck] using hc⟩
  simp only [Succ, hnext]
  rw [hl]

theorem CpuOK.congr {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hn : ∀ τ, g' "next" τ = g "next" τ) : CpuOK g' c := by
  unfold CpuOK at *; simp only [hn]; exact h

theorem ids_upd {s : Sys n} (k : Fin n) (c' : Cpu) (h : ∀ c, (s.cpu c).id = c.val)
    (hid : c'.id = (s.cpu k).id) : ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_apply, hid, h]
  · simp [upd_apply, hck, h]

theorem cpus_upd {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store)
    (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c)) (hk : CpuOK g' c') :
    ∀ c, CpuOK g' (upd s.cpu k c' c) := by
  intro c; by_cases hck : c = k
  · subst hck; simpa [upd_apply] using hk
  · simpa [upd_apply, hck] using hoth c hck

theorem pushU_upd {s : Sys n} (k : Fin n) (c' : Cpu)
    (h : ∀ c c' τ, pushing (s.cpu c) τ → pushing (s.cpu c') τ → c = c')
    (hk : ∀ τ, pushing c' τ → pushing (s.cpu k) τ ∨ ∀ c, ¬ pushing (s.cpu c) τ) :
    ∀ c c'' τ, pushing (upd s.cpu k c' c) τ → pushing (upd s.cpu k c' c'') τ → c = c'' := by
  intro c c'' τ h1 h2
  by_cases hck : c = k <;> by_cases hck' : c'' = k
  · exact hck.trans hck'.symm
  · subst hck; simp [upd_apply, hck'] at h1 h2
    rcases hk τ h1 with h3 | h3
    · exact h _ _ τ h3 h2
    · exact absurd h2 (h3 c'')
  · subst hck'; simp [upd_apply, hck] at h1 h2
    rcases hk τ h2 with h3 | h3
    · exact h _ _ τ h1 h3
    · exact absurd h1 (h3 c)
  · simp [upd_apply, hck, hck'] at h1 h2; exact h _ _ τ h1 h2

theorem pushW_upd {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store)
    (hoth : ∀ c τ, c ≠ k → pushing (s.cpu c) τ → g' "state" τ = WAKING)
    (hk : ∀ τ, pushing c' τ → g' "state" τ = WAKING) :
    ∀ c τ, pushing (upd s.cpu k c' c) τ → g' "state" τ = WAKING := by
  intro c τ h1; by_cases hck : c = k
  · subst hck; simp [upd_apply] at h1; exact hk τ h1
  · simp [upd_apply, hck] at h1; exact hoth c τ hck h1

/-- The witness survives a step that keeps every head, keeps `Succ`
on every member, keeps `k`'s chain root, does not make `k` prepare a
member, keeps `k`'s preparing role, and keeps members WAKING. -/
theorem ListsOK.local {s : Sys n} {L : Lists n} (k : Fin n) (c' : Cpu) (g' : Store)
    (h : ListsOK s L)
    (hhead : ∀ d, g' "head" d = s.g "head" d)
    (hsucc : ∀ a, L.mem a → ∀ b, Succ { s with g := g', cpu := upd s.cpu k c' } a b ↔ Succ s a b)
    (hroot : droot c' = droot (s.cpu k))
    (hprepN : ∀ τ, L.mem τ → ¬ preparing c' τ)
    (hprepK : ∀ τ, preparing (s.cpu k) τ → preparing c' τ)
    (hstW : ∀ τ, L.mem τ → g' "state" τ = WAKING)
    (hstI : ∀ τ, g' "state" τ = WAKING → s.g "state" τ = WAKING ∨ preparing c' τ) :
    ListsOK { s with g := g', cpu := upd s.cpu k c' } L where
  chH := fun d => by
    simp only [hhead]
    exact (h.chH d).congr_on fun a ha b => (hsucc a (Or.inl ⟨d, ha⟩) b).symm
  chD := fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same, hroot]
      exact (h.chD c).congr_on fun a ha b => (hsucc a (Or.inr ⟨c, ha⟩) b).symm
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.chD c).congr_on fun a ha b => (hsucc a (Or.inr ⟨c, ha⟩) b).symm
  sep := h.sep
  memW := hstW
  memB := h.memB
  memP := fun τ c hm => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hprepN τ hm
    · simp only [upd_ne _ _ _ _ hck]; exact h.memP τ c hm
  wakI := fun τ hw => by
    rcases hstI τ hw with hw' | hp
    · rcases h.wakI τ hw' with ⟨c, hc⟩ | hm
      · refine Or.inl ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp only [upd_same]; exact hprepK τ hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
      · exact Or.inr hm
    · exact Or.inl ⟨k, by simp only [upd_same]; exact hp⟩

/-- A step that changes only CPU `k`, leaving the globals alone and
`k`'s roles as they were. -/
theorem Inv.local {s : Sys n} (k : Fin n) (c' : Cpu) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hprep : ∀ τ, preparing c' τ ↔ preparing (s.cpu k) τ)
    (hlink : ∀ τ b, linkTo c' τ b ↔ linkTo (s.cpu k) τ b)
    (hroot : droot c' = droot (s.cpu k))
    (hok : CpuOK s.g c') :
    Inv { s with cpu := upd s.cpu k c' } := by
  have hpush : ∀ τ, pushing c' τ ↔ pushing (s.cpu k) τ := by
    intro τ; unfold pushing
    rw [hprep]
    constructor
    · rintro (h1 | h1); exact Or.inl h1
      exact Or.inr ((hlink τ (c'.l "prev")).1 ⟨h1, rfl⟩).1
    · rintro (h1 | h1); exact Or.inl h1
      exact Or.inr ((hlink τ ((s.cpu k).l "prev")).2 ⟨h1, rfl⟩).1
  obtain ⟨L, hL⟩ := h.lists
  refine ⟨ids_upd k c' h.ids hid, cpus_upd k c' s.g (fun c _ => h.cpus c) hok, ?_, ?_, L, ?_⟩
  · exact pushW_upd k c' s.g (fun c τ _ hp => h.pushW c τ hp) (fun τ hp => h.pushW k τ ((hpush τ).1 hp))
  · exact pushU_upd k c' h.pushU (fun τ hp => Or.inl ((hpush τ).1 hp))
  · exact hL.local k c' s.g (fun _ => rfl)
      (fun a _ b => Succ_congr_at a rfl (hlink a) b) hroot
      (fun τ hm hp => hL.memP τ k hm ((hprep τ).1 hp)) (fun τ hp => (hprep τ).2 hp)
      hL.memW (fun τ hw => Or.inl hw)

/-! ## Preservation: the interesting instructions -/

/-- Blocking (pc 5, state was RUNNABLE): the thread is on no list and
nobody is pushing it. -/
theorem Inv.block {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 5)
    (h0 : s.g "state" ((s.cpu k).l "t") = RUNNABLE) :
    Inv { s with g := s.g.set "state" ((s.cpu k).l "t") BLOCKED,
                 cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "ob" RUNNABLE } } := by
  obtain ⟨L, hL⟩ := h.lists
  have hnp : ∀ c, ¬ pushing (s.cpu c) ((s.cpu k).l "t") := fun c hc => by
    have := h.pushW c _ hc; rw [h0] at this; exact WAKING_ne_RUNNABLE this.symm
  have hnm : ¬ L.mem ((s.cpu k).l "t") := fun hm => by
    have := hL.memW _ hm; rw [h0] at this; exact WAKING_ne_RUNNABLE this.symm
  have hnext : ∀ τ, (s.g.set "state" ((s.cpu k).l "t") BLOCKED) "next" τ = s.g "next" τ := by
    intro τ; simp [Store.set_def]
  refine ⟨ids_upd k _ h.ids rfl, cpus_upd k _ _ (fun c _ => (h.cpus c).congr hnext) ?_, ?_, ?_, L, ?_⟩
  · simp [CpuOK]
  · refine pushW_upd k _ _ (fun c τ _ hc => ?_) (fun τ hc => by simp [pushing, preparing, linking] at hc)
    have hne : τ ≠ (s.cpu k).l "t" := fun e => hnp c (e ▸ hc)
    simp [Store.set_def, hne]; exact h.pushW c τ hc
  · exact pushU_upd k _ h.pushU (fun τ hc => by simp [pushing, preparing, linking] at hc)
  · refine hL.local k _ _ (fun d => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ?_
    · intro a _ b
      refine Succ_congr_at a (hnext a) (fun b => ?_) b
      simp [linkTo, linking, hp]
    · simp [droot, hp]
    · intro τ _; simp [preparing]
    · intro τ hc; simp [preparing, hp] at hc
    · intro τ hm
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnm (e ▸ hm)
      simp [Store.set_def, hne]; exact hL.memW τ hm
    · intro τ hw
      by_cases hne : τ = (s.cpu k).l "t"
      · subst hne; simp [Store.set_def] at hw; exact absurd hw.symm WAKING_ne_BLOCKED
      · simp [Store.set_def, hne] at hw; exact Or.inl hw

/-- Winning the wake (pc 11, state was BLOCKED): `k` becomes the
unique pusher of a thread on no list. -/
theorem Inv.wake {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 11)
    (h2 : s.g "state" ((s.cpu k).l "t") = BLOCKED) :
    Inv { s with g := s.g.set "state" ((s.cpu k).l "t") WAKING,
                 cpu := upd s.cpu k { s.cpu k with pc := 12, l := upd (s.cpu k).l "old" BLOCKED } } := by
  obtain ⟨L, hL⟩ := h.lists
  have hnp : ∀ c, ¬ pushing (s.cpu c) ((s.cpu k).l "t") := fun c hc => by
    have := h.pushW c _ hc; rw [h2] at this; exact WAKING_ne_BLOCKED this.symm
  have hnm : ¬ L.mem ((s.cpu k).l "t") := fun hm => by
    have := hL.memW _ hm; rw [h2] at this; exact WAKING_ne_BLOCKED this.symm
  have hnext : ∀ τ, (s.g.set "state" ((s.cpu k).l "t") WAKING) "next" τ = s.g "next" τ := by
    intro τ; simp [Store.set_def]
  have hkt := (h.cpus k).2.1 (by omega)
  refine ⟨ids_upd k _ h.ids rfl, cpus_upd k _ _ (fun c _ => (h.cpus c).congr hnext) ?_, ?_, ?_, L, ?_⟩
  · simp [CpuOK]; omega
  · refine pushW_upd k _ _ (fun c τ _ hc => ?_) (fun τ hc => ?_)
    · have hne : τ ≠ (s.cpu k).l "t" := fun e => hnp c (e ▸ hc)
      simp [Store.set_def, hne]; exact h.pushW c τ hc
    · have := pushing_t hc; simp at this; subst this; simp [Store.set_def]
  · refine pushU_upd k _ h.pushU (fun τ hc => Or.inr ?_)
    have := pushing_t hc; simp at this; subst this; exact hnp
  · refine hL.local k _ _ (fun d => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ?_
    · intro a _ b
      refine Succ_congr_at a (hnext a) (fun b => ?_) b
      simp [linkTo, linking, hp]
    · simp [droot, hp]
    · intro τ hm hc; have := hc.1; simp at this; subst this; exact hnm hm
    · intro τ hc; simp [preparing, hp] at hc
    · intro τ hm
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnm (e ▸ hm)
      simp [Store.set_def, hne]; exact hL.memW τ hm
    · intro τ hw
      by_cases hne : τ = (s.cpu k).l "t"
      · subst hne; exact Or.inr ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
      · simp [Store.set_def, hne] at hw; exact Or.inl hw

/-- Writing PENDING (pc 13): the link of a thread on no chain. -/
theorem Inv.pend {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 13) :
    Inv { s with g := s.g.set "next" ((s.cpu k).l "t") PENDING,
                 cpu := upd s.cpu k { s.cpu k with pc := 14 } } := by
  obtain ⟨L, hL⟩ := h.lists
  have hkp : preparing (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr (Or.inl hp)⟩
  have hnm : ¬ L.mem ((s.cpu k).l "t") := fun hm => hL.memP _ k hm hkp
  have honly : ∀ c, pushing (s.cpu c) ((s.cpu k).l "t") → c = k :=
    fun c hc => h.pushU c k _ hc (Or.inl hkp)
  have hkt := (h.cpus k).2.1 (by omega)
  refine ⟨ids_upd k _ h.ids rfl, cpus_upd k _ _ (fun c hck => ?_) ?_, ?_, ?_, L, ?_⟩
  · -- another CPU's clauses mention `next` only at its own `cur` (a
    -- member, so not `t`) or its own `t` (not `t` by uniqueness)
    have hc := h.cpus c
    have hcur : (25 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 29) → (s.cpu c).l "cur" ≠ (s.cpu k).l "t" := by
      intro hr e
      have hd := hL.chD c
      have hm : L.mem ((s.cpu c).l "cur") := by
        refine Or.inr ⟨c, ?_⟩
        have hroot : droot (s.cpu c) = (s.cpu c).l "cur" := by
          unfold droot; split
          · omega
          · split
            · rfl
            · omega
        rw [hroot] at hd
        exact hd.head_mem (hc.2.2.1 hr)
      exact hnm (e ▸ hm)
    have htc : ((s.cpu c).pc = 14 ∨ (s.cpu c).pc = 15) → (s.cpu c).l "t" ≠ (s.cpu k).l "t" := by
      intro hr e
      have : pushing (s.cpu c) ((s.cpu k).l "t") := by
        rcases hr with hr | hr
        · exact Or.inl ⟨e, Or.inr (Or.inr hr)⟩
        · exact Or.inr ⟨e, hr⟩
      exact hck (honly c this)
    unfold CpuOK at hc ⊢
    refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro hr; have := hcur (by omega); simp [Store.set_def, this]; exact hc.2.2.2.1 hr
    · intro hr; have := hcur (by omega); simp [Store.set_def, this]; exact hc.2.2.2.2.1 hr
    · intro hr; have := htc (Or.inl hr); simp [Store.set_def, this]; exact hc.2.2.2.2.2.1 hr
    · intro hr; have := htc (Or.inr hr); simp [Store.set_def, this]; exact hc.2.2.2.2.2.2 hr
  · simp [CpuOK, Store.set_def]; omega
  · refine pushW_upd k _ _ (fun c τ _ hc => by simp [Store.set_def]; exact h.pushW c τ hc)
      (fun τ hc => by simp [Store.set_def]; exact h.pushW k τ (by
        have := pushing_t hc; simp at this; subst this; exact Or.inl hkp))
  · refine pushU_upd k _ h.pushU (fun τ hc => Or.inl ?_)
    have := pushing_t hc; simp at this; subst this; exact Or.inl hkp
  · refine hL.local k _ _ (fun d => by simp [Store.set_def]) ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha b
      have hne : a ≠ (s.cpu k).l "t" := fun e => hnm (e ▸ ha)
      refine Succ_congr_at a (by simp [Store.set_def, hne]) (fun b => ?_) b
      simp [linkTo, linking, hp]
    · simp [droot, hp]
    · intro τ hm hc; have := hc.1; simp at this; subst this; exact hnm hm
    · intro τ hc; exact ⟨hc.1, Or.inr (Or.inr rfl)⟩
    · intro τ hm; simp [Store.set_def]; exact hL.memW τ hm
    · intro τ hw; simp [Store.set_def] at hw; exact Or.inl hw

/-- The exchange (pc 14): `t` goes onto CPU `d`'s list, in front; `k`
is now linking it to the old head. -/
theorem Inv.xchgPush {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 14) :
    Inv { s with g := s.g.set "head" ((s.cpu k).l "d") ((s.cpu k).l "t"),
                 cpu := upd s.cpu k { s.cpu k with pc := 15, l := upd (s.cpu k).l "prev" (s.g "head" ((s.cpu k).l "d")) } } := by
  obtain ⟨L, hL⟩ := h.lists
  have hkp : preparing (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr (Or.inr hp)⟩
  have hnm : ¬ L.mem ((s.cpu k).l "t") := fun hm => hL.memP _ k hm hkp
  have honly : ∀ c, pushing (s.cpu c) ((s.cpu k).l "t") → c = k :=
    fun c hc => h.pushU c k _ hc (Or.inl hkp)
  have hkt := (h.cpus k).2.1 (by omega)
  have hkn := (h.cpus k).2.2.2.2.2.1 hp
  have hnext : ∀ τ, (s.g.set "head" ((s.cpu k).l "d") ((s.cpu k).l "t")) "next" τ = s.g "next" τ := by
    intro τ; simp [Store.set_def]
  -- the old head is 0 or a member, so it is a thread id
  have hhead : s.g "head" ((s.cpu k).l "d") ≤ NTHREADS := by
    rcases (hL.chH ((s.cpu k).l "d")).head_cases with e | hm
    · rw [e]; exact Nat.zero_le _
    · exact hL.memB _ (Or.inl ⟨_, hm⟩)
  -- the witness: t in front of list d
  let L' : Lists n := { LH := fun d => if d = (s.cpu k).l "d" then (s.cpu k).l "t" :: L.LH d else L.LH d,
                        LD := L.LD }
  have hmem' : ∀ τ, L'.mem τ ↔ τ = (s.cpu k).l "t" ∨ L.mem τ := by
    intro τ; constructor
    · rintro (⟨d, hd⟩ | ⟨c, hc⟩)
      · by_cases hdk : d = (s.cpu k).l "d"
        · simp only [L', hdk, ite_true, List.mem_cons] at hd
          rcases hd with hd | hd
          · exact Or.inl hd
          · exact Or.inr (Or.inl ⟨_, hd⟩)
        · simp only [L', hdk, ite_false] at hd; exact Or.inr (Or.inl ⟨_, hd⟩)
      · exact Or.inr (Or.inr ⟨c, hc⟩)
    · rintro (e | ⟨d, hd⟩ | ⟨c, hc⟩)
      · exact Or.inl ⟨(s.cpu k).l "d", by simp [L', e]⟩
      · refine Or.inl ⟨d, ?_⟩
        by_cases hdk : d = (s.cpu k).l "d"
        · rw [hdk] at hd; simp only [L', hdk, ite_true, List.mem_cons]; exact Or.inr hd
        · simp only [L', hdk, ite_false]; exact hd
      · exact Or.inr ⟨c, hc⟩
  -- Succ is unchanged on members (none is t)
  have hsucc : ∀ a, L.mem a → ∀ b,
      Succ { s with g := s.g.set "head" ((s.cpu k).l "d") ((s.cpu k).l "t"),
                    cpu := upd s.cpu k { s.cpu k with pc := 15, l := upd (s.cpu k).l "prev" (s.g "head" ((s.cpu k).l "d")) } } a b
      ↔ Succ s a b := by
    intro a ha b
    have hne : a ≠ (s.cpu k).l "t" := fun e => hnm (e ▸ ha)
    refine Succ_congr_at a (hnext a) (fun b => ?_) b
    simp [linkTo, linking, hp, hne, Ne.symm hne]
  refine ⟨ids_upd k _ h.ids rfl, cpus_upd k _ _ (fun c _ => (h.cpus c).congr hnext) ?_, ?_, ?_, L', ?_⟩
  · simp [CpuOK, Store.set_def]; omega
  · refine pushW_upd k _ _ (fun c τ _ hc => by simp [Store.set_def]; exact h.pushW c τ hc)
      (fun τ hc => by simp [Store.set_def]; exact h.pushW k τ (by
        have := pushing_t hc; simp at this; subst this; exact Or.inl hkp))
  · refine pushU_upd k _ h.pushU (fun τ hc => Or.inl ?_)
    have := pushing_t hc; simp at this; subst this; exact Or.inl hkp
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d
      by_cases hdk : d = (s.cpu k).l "d"
      · subst hdk
        simp only [L', ite_true, Store.set_def, and_self]
        refine Chain.cons (h' := s.g "head" ((s.cpu k).l "d")) (by omega) ?_ ?_
        · -- Succ t (old head) through k's prev
          refine Or.inr ⟨by simp [Store.set_def, hkn], k, ?_⟩
          simp [linkTo, linking, upd_apply]
        · exact (hL.chH _).congr_on fun a ha b => (hsucc a (Or.inl ⟨_, ha⟩) b).symm
      · simp only [L', hdk, ite_false, Store.set_def, and_false, ite_false]
        have hdk' : ¬ (d = (s.cpu k).l "d" ∧ 0 = 0) := fun e => hdk e.1
        exact (hL.chH d).congr_on fun a ha b => (hsucc a (Or.inl ⟨d, ha⟩) b).symm
    · intro c
      by_cases hck : c = k
      · subst hck
        have hr : droot (s.cpu c) = 0 := by simp [droot, hp]
        have hr' : droot { s.cpu c with pc := 15, l := upd (s.cpu c).l "prev" (s.g "head" ((s.cpu c).l "d")) } = 0 := by
          simp [droot]
        simp only [upd_same, hr']
        have := hL.chD c; rw [hr] at this; rw [this.zero]; exact .nil
      · simp only [upd_ne _ _ _ _ hck]
        exact (hL.chD c).congr_on fun a ha b => (hsucc a (Or.inr ⟨c, ha⟩) b).symm
    · -- separation: t joins list d, and was nowhere
      have hsep := hL.sep
      refine ⟨?_, hsep.nodD, ?_, hsep.DD, ?_⟩
      · intro d; by_cases hdk : d = (s.cpu k).l "d"
        · simp only [L', hdk, ite_true]
          exact List.nodup_cons.2 ⟨fun hm => hnm (Or.inl ⟨_, hm⟩), hsep.nodH _⟩
        · simp only [L', hdk, ite_false]; exact hsep.nodH d
      · intro d d' τ h1 h2
        by_cases hdk : d = (s.cpu k).l "d" <;> by_cases hdk' : d' = (s.cpu k).l "d"
        · exact hdk.trans hdk'.symm
        · simp only [L', hdk, hdk', ite_true, ite_false, List.mem_cons] at h1 h2
          rcases h1 with h1 | h1
          · exact absurd (Or.inl ⟨d', h1 ▸ h2⟩) hnm
          · rw [hdk]; exact hsep.HH _ _ τ h1 h2
        · simp only [L', hdk, hdk', ite_true, ite_false, List.mem_cons] at h1 h2
          rcases h2 with h2 | h2
          · exact absurd (Or.inl ⟨d, h2 ▸ h1⟩) hnm
          · rw [hdk']; exact hsep.HH _ _ τ h1 h2
        · simp only [L', hdk, hdk', ite_false] at h1 h2; exact hsep.HH d d' τ h1 h2
      · intro d c τ h1 h2
        by_cases hdk : d = (s.cpu k).l "d"
        · simp only [L', hdk, ite_true, List.mem_cons] at h1
          rcases h1 with h1 | h1
          · exact hnm (Or.inr ⟨c, h1 ▸ h2⟩)
          · exact hsep.HD _ c τ h1 h2
        · simp only [L', hdk, ite_false] at h1; exact hsep.HD d c τ h1 h2
    · intro τ hm; rcases (hmem' τ).1 hm with e | hm'
      · subst e; simp [Store.set_def]; exact h.pushW k _ (Or.inl hkp)
      · simp [Store.set_def]; exact hL.memW τ hm'
    · intro τ hm; rcases (hmem' τ).1 hm with e | hm'
      · subst e; exact hkt.2
      · exact hL.memB τ hm'
    · intro τ c hm hc
      by_cases hck : c = k
      · subst hck; simp [preparing] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc
        rcases (hmem' τ).1 hm with e | hm'
        · subst e; exact hck (honly c (Or.inl hc))
        · exact hL.memP τ c hm' hc
    · intro τ hw
      simp [Store.set_def] at hw
      rcases hL.wakI τ hw with ⟨c, hc⟩ | hm
      · by_cases hck : c = k
        · subst hck; have := hc.1; subst this; exact Or.inr ((hmem' _).2 (Or.inl rfl))
        · exact Or.inl ⟨c, by simp only [upd_ne _ _ _ _ hck]; exact hc⟩
      · exact Or.inr ((hmem' τ).2 (Or.inr hm))

/-- Writing the link (pc 15): `Succ` at `t` was `k`'s `prev` and now
is the link word; nothing else moves. -/
theorem Inv.link {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 15) :
    Inv { s with g := s.g.set "next" ((s.cpu k).l "t") ((s.cpu k).l "prev"),
                 cpu := upd s.cpu k { s.cpu k with pc := 16 } } := by
  obtain ⟨L, hL⟩ := h.lists
  have hkl : linking (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, hp⟩
  have honly : ∀ c, pushing (s.cpu c) ((s.cpu k).l "t") → c = k :=
    fun c hc => h.pushU c k _ hc (Or.inr hkl)
  have hkt := (h.cpus k).2.1 (by omega)
  have hk15 := (h.cpus k).2.2.2.2.2.2 hp
  have hprev : (s.cpu k).l "prev" ≠ PENDING := by have := PENDING_gt; omega
  -- Succ agrees everywhere: at t by the linker being k, elsewhere by inertia
  have hsucc : ∀ a b,
      Succ { s with g := s.g.set "next" ((s.cpu k).l "t") ((s.cpu k).l "prev"),
                    cpu := upd s.cpu k { s.cpu k with pc := 16 } } a b ↔ Succ s a b := by
    intro a b
    by_cases hat : a = (s.cpu k).l "t"
    · subst hat
      constructor
      · rintro (⟨_, e⟩ | ⟨hn, c, hc⟩)
        · simp [Store.set_def] at e; subst e
          exact Or.inr ⟨hk15.1, k, ⟨hkl, rfl⟩⟩
        · simp [Store.set_def] at hn; exact absurd hn hprev
      · rintro (⟨hn, _⟩ | ⟨_, c, hc⟩)
        · exact absurd hk15.1 hn
        · have hck : c = k := honly c (Or.inr hc.1)
          subst hck
          exact Or.inl ⟨by simp [Store.set_def, hprev], by simp [Store.set_def, hc.2]⟩
    · refine Succ_congr_at a (by simp [Store.set_def, hat]) (fun b => ?_) b
      simp [linkTo, linking, hp, Ne.symm hat]
  refine ⟨ids_upd k _ h.ids rfl, cpus_upd k _ _ (fun c hck => ?_) ?_, ?_, ?_, L, ?_⟩
  · have hc := h.cpus c
    have htc : ((s.cpu c).pc = 14 ∨ (s.cpu c).pc = 15) → (s.cpu c).l "t" ≠ (s.cpu k).l "t" := by
      intro hr e
      have : pushing (s.cpu c) ((s.cpu k).l "t") := by
        rcases hr with hr | hr
        · exact Or.inl ⟨e, Or.inr (Or.inr hr)⟩
        · exact Or.inr ⟨e, hr⟩
      exact hck (honly c this)
    unfold CpuOK at hc ⊢
    refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro hr
      rcases hc.2.2.2.1 hr with h1 | h1
      · exact Or.inl h1
      · by_cases e : (s.cpu c).l "cur" = (s.cpu k).l "t"
        · rw [e, hk15.1] at h1; exact Or.inl h1.symm
        · simp [Store.set_def, e]; exact Or.inr h1
    · intro hr
      have h1 := hc.2.2.2.2.1 hr
      have e : (s.cpu c).l "cur" ≠ (s.cpu k).l "t" := fun e => by
        rw [e, hk15.1] at h1; exact h1.1 h1.2.symm
      simp [Store.set_def, e]; exact h1
    · intro hr; have := htc (Or.inl hr); simp [Store.set_def, this]; exact hc.2.2.2.2.2.1 hr
    · intro hr; have := htc (Or.inr hr); simp [Store.set_def, this]; exact hc.2.2.2.2.2.2 hr
  · simp [CpuOK]
  · refine pushW_upd k _ _ (fun c τ _ hc => by simp [Store.set_def]; exact h.pushW c τ hc)
      (fun τ hc => by simp [pushing, preparing, linking] at hc)
  · exact pushU_upd k _ h.pushU (fun τ hc => by simp [pushing, preparing, linking] at hc)
  · refine hL.local k _ _ (fun d => by simp [Store.set_def]) (fun a _ b => hsucc a b) ?_ ?_ ?_ ?_ ?_
    · simp [droot, hp]
    · intro τ _; simp [preparing]
    · intro τ hc; simp [preparing, hp] at hc
    · intro τ hm; simp [Store.set_def]; exact hL.memW τ hm
    · intro τ hw; simp [Store.set_def] at hw; exact Or.inl hw

/-- Taking a list (pcs 18 and 20): the list at head word `d`, the
remainder's or the CPU's own, becomes CPU `k`'s private chain, which
was empty. -/
theorem Inv.take {s : Sys n} (k : Fin n) (h : Inv s) (d : Nat) (x : String) (p' : Nat)
    (hroot0 : droot (s.cpu k) = 0)
    (hnp : ∀ τ, ¬ pushing (s.cpu k) τ)
    (hnp' : ∀ τ, ¬ pushing { s.cpu k with pc := p', l := upd (s.cpu k).l x (s.g "head" d) } τ)
    (hroot' : droot { s.cpu k with pc := p', l := upd (s.cpu k).l x (s.g "head" d) } = s.g "head" d)
    (hok : CpuOK (s.g.set "head" d 0) { s.cpu k with pc := p', l := upd (s.cpu k).l x (s.g "head" d) }) :
    Inv { s with g := s.g.set "head" d 0,
                 cpu := upd s.cpu k { s.cpu k with pc := p', l := upd (s.cpu k).l x (s.g "head" d) } } := by
  obtain ⟨L, hL⟩ := h.lists
  have hnext : ∀ τ, (s.g.set "head" d 0) "next" τ = s.g "next" τ := by
    intro τ; simp [Store.set_def]
  have hsucc : ∀ a b,
      Succ { s with g := s.g.set "head" d 0,
                    cpu := upd s.cpu k { s.cpu k with pc := p', l := upd (s.cpu k).l x (s.g "head" d) } } a b
      ↔ Succ s a b := by
    intro a b
    refine Succ_congr_at a (hnext a) (fun b => ?_) b
    constructor
    · intro hh; exact absurd (Or.inr hh.1) (hnp' a)
    · intro hh; exact absurd (Or.inr hh.1) (hnp a)
  have hkD : L.LD k = [] := by
    have := hL.chD k
    rw [hroot0] at this; exact this.zero
  let L' : Lists n := { LH := fun d' => if d' = d then [] else L.LH d',
                        LD := fun c => if c = k then L.LH d else L.LD c }
  have hmem' : ∀ τ, L'.mem τ ↔ L.mem τ := by
    intro τ; constructor
    · rintro (⟨d', hd⟩ | ⟨c, hc⟩)
      · by_cases hdk : d' = d
        · simp [L', hdk] at hd
        · simp only [L', hdk, ite_false] at hd; exact Or.inl ⟨d', hd⟩
      · by_cases hck : c = k
        · simp only [L', hck, ite_true] at hc; exact Or.inl ⟨_, hc⟩
        · simp only [L', hck, ite_false] at hc; exact Or.inr ⟨c, hc⟩
    · rintro (⟨d', hd⟩ | ⟨c, hc⟩)
      · by_cases hdk : d' = d
        · rw [hdk] at hd; exact Or.inr ⟨k, by simp [L']; exact hd⟩
        · exact Or.inl ⟨d', by simp [L', hdk]; exact hd⟩
      · by_cases hck : c = k
        · subst hck; rw [hkD] at hc; simp at hc
        · exact Or.inr ⟨c, by simp [L', hck]; exact hc⟩
  refine ⟨ids_upd k _ h.ids rfl, cpus_upd k _ _ (fun c _ => (h.cpus c).congr hnext) ?_, ?_, ?_, L', ?_⟩
  · exact hok
  · refine pushW_upd k _ _ (fun c τ _ hc => by simp [Store.set_def]; exact h.pushW c τ hc)
      (fun τ hc => absurd hc (hnp' τ))
  · exact pushU_upd k _ h.pushU (fun τ hc => absurd hc (hnp' τ))
  · have hsep := hL.sep
    refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro d'
      by_cases hdk : d' = d
      · rw [hdk]; simp only [L', ite_true, Store.set_def, and_self]; exact .nil
      · simp only [L', hdk, ite_false, Store.set_def, and_false]
        exact (hL.chH d').congr_on fun a _ b => (hsucc a b).symm
    · intro c
      by_cases hck : c = k
      · subst hck
        simp only [L', upd_same, hroot', ite_true]
        exact (hL.chH _).congr_on fun a _ b => (hsucc a b).symm
      · simp only [L', upd_ne _ _ _ _ hck, hck, ite_false]
        exact (hL.chD c).congr_on fun a _ b => (hsucc a b).symm
    · intro d'; by_cases hdk : d' = d
      · simp [L', hdk]
      · simp only [L', hdk, ite_false]; exact hsep.nodH d'
    · intro c; by_cases hck : c = k
      · simp only [L', hck, ite_true]; exact hsep.nodH _
      · simp only [L', hck, ite_false]; exact hsep.nodD c
    · intro d1 d2 τ h1 h2
      by_cases hdk : d1 = d
      · simp [L', hdk] at h1
      · by_cases hdk' : d2 = d
        · simp [L', hdk'] at h2
        · simp only [L', hdk, hdk', ite_false] at h1 h2; exact hsep.HH d1 d2 τ h1 h2
    · intro c c' τ h1 h2
      by_cases hck : c = k <;> by_cases hck' : c' = k
      · exact hck.trans hck'.symm
      · simp only [L', hck, hck', ite_true, ite_false] at h1 h2
        exact absurd h2 (hsep.HD _ c' τ h1)
      · simp only [L', hck, hck', ite_true, ite_false] at h1 h2
        exact absurd h1 (hsep.HD _ c τ h2)
      · simp only [L', hck, hck', ite_false] at h1 h2; exact hsep.DD c c' τ h1 h2
    · intro d1 c τ h1 h2
      by_cases hdk : d1 = d
      · simp [L', hdk] at h1
      · by_cases hck : c = k
        · simp only [L', hdk, hck, ite_true, ite_false] at h1 h2
          exact hdk (hsep.HH d1 _ τ h1 h2)
        · simp only [L', hdk, hck, ite_false] at h1 h2; exact hsep.HD d1 c τ h1 h2
    · intro τ hm; simp [Store.set_def]; exact hL.memW τ ((hmem' τ).1 hm)
    · intro τ hm; exact hL.memB τ ((hmem' τ).1 hm)
    · intro τ c hm hc
      by_cases hck : c = k
      · subst hck; simp only [upd_same] at hc; exact hnp' τ (Or.inl hc)
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hL.memP τ c ((hmem' τ).1 hm) hc
    · intro τ hw
      simp [Store.set_def] at hw
      rcases hL.wakI τ hw with ⟨c, hc⟩ | hm
      · refine Or.inl ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; exact absurd (Or.inl hc) (hnp τ)
        · simp only [upd_ne _ _ _ _ hck]; exact hc
      · exact Or.inr ((hmem' τ).2 hm)

/-- Leaving the remainder (pc 33): what is left of CPU `k`'s private
chain becomes the list at its remainder's word, which was empty. -/
theorem Inv.leave {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 33)
    (hz : s.g "head" ((s.cpu k).id + NCPUS) = 0) :
    Inv { s with g := s.g.set "head" ((s.cpu k).id + NCPUS) ((s.cpu k).l "cur"),
                 cpu := upd s.cpu k { s.cpu k with pc := 34, l := upd (s.cpu k).l "_" (s.g "head" ((s.cpu k).id + NCPUS)) } } := by
  obtain ⟨L, hL⟩ := h.lists
  have hnext : ∀ τ, (s.g.set "head" ((s.cpu k).id + NCPUS) ((s.cpu k).l "cur")) "next" τ = s.g "next" τ := by
    intro τ; simp [Store.set_def]
  have hsucc : ∀ a b,
      Succ { s with g := s.g.set "head" ((s.cpu k).id + NCPUS) ((s.cpu k).l "cur"),
                    cpu := upd s.cpu k { s.cpu k with pc := 34, l := upd (s.cpu k).l "_" (s.g "head" ((s.cpu k).id + NCPUS)) } } a b
      ↔ Succ s a b := by
    intro a b
    refine Succ_congr_at a (hnext a) (fun b => ?_) b
    simp [linkTo, linking, hp]
  have hH0 : L.LH ((s.cpu k).id + NCPUS) = [] := by
    have := hL.chH ((s.cpu k).id + NCPUS)
    rw [hz] at this; exact this.zero
  have hr : droot (s.cpu k) = (s.cpu k).l "cur" := by simp [droot, hp]
  let L' : Lists n := { LH := fun d' => if d' = (s.cpu k).id + NCPUS then L.LD k else L.LH d',
                        LD := fun c => if c = k then [] else L.LD c }
  have hmem' : ∀ τ, L'.mem τ ↔ L.mem τ := by
    intro τ; constructor
    · rintro (⟨d', hd⟩ | ⟨c, hc⟩)
      · by_cases hdk : d' = (s.cpu k).id + NCPUS
        · simp only [L', hdk, ite_true] at hd; exact Or.inr ⟨k, hd⟩
        · simp only [L', hdk, ite_false] at hd; exact Or.inl ⟨d', hd⟩
      · by_cases hck : c = k
        · simp [L', hck] at hc
        · simp only [L', hck, ite_false] at hc; exact Or.inr ⟨c, hc⟩
    · rintro (⟨d', hd⟩ | ⟨c, hc⟩)
      · by_cases hdk : d' = (s.cpu k).id + NCPUS
        · rw [hdk, hH0] at hd; simp at hd
        · exact Or.inl ⟨d', by simp [L', hdk]; exact hd⟩
      · by_cases hck : c = k
        · rw [hck] at hc; exact Or.inl ⟨(s.cpu k).id + NCPUS, by simp [L']; exact hc⟩
        · exact Or.inr ⟨c, by simp [L', hck]; exact hc⟩
  refine ⟨ids_upd k _ h.ids rfl, cpus_upd k _ _ (fun c _ => (h.cpus c).congr hnext) ?_, ?_, ?_, L', ?_⟩
  · simp [CpuOK]
  · refine pushW_upd k _ _ (fun c τ _ hc => by simp [Store.set_def]; exact h.pushW c τ hc)
      (fun τ hc => by simp [pushing, preparing, linking] at hc)
  · exact pushU_upd k _ h.pushU (fun τ hc => by simp [pushing, preparing, linking] at hc)
  · have hsep := hL.sep
    refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro d'
      by_cases hdk : d' = (s.cpu k).id + NCPUS
      · rw [hdk]; simp only [L', ite_true, Store.set_def, and_self]
        have := hL.chD k; rw [hr] at this
        exact this.congr_on fun a _ b => (hsucc a b).symm
      · simp only [L', hdk, ite_false, Store.set_def, and_false]
        exact (hL.chH d').congr_on fun a _ b => (hsucc a b).symm
    · intro c
      by_cases hck : c = k
      · subst hck
        have hr' : droot { s.cpu c with pc := 34, l := upd (s.cpu c).l "_" (s.g "head" ((s.cpu c).id + NCPUS)) } = 0 := by
          simp [droot]
        simp only [L', upd_same, hr', ite_true]; exact .nil
      · simp only [L', upd_ne _ _ _ _ hck, hck, ite_false]
        exact (hL.chD c).congr_on fun a _ b => (hsucc a b).symm
    · intro d'; by_cases hdk : d' = (s.cpu k).id + NCPUS
      · simp only [L', hdk, ite_true]; exact hsep.nodD k
      · simp only [L', hdk, ite_false]; exact hsep.nodH d'
    · intro c; by_cases hck : c = k
      · simp [L', hck]
      · simp only [L', hck, ite_false]; exact hsep.nodD c
    · intro d1 d2 τ h1 h2
      by_cases hdk : d1 = (s.cpu k).id + NCPUS <;> by_cases hdk' : d2 = (s.cpu k).id + NCPUS
      · exact hdk.trans hdk'.symm
      · simp only [L', hdk, hdk', ite_true, ite_false] at h1 h2
        exact absurd h1 (hsep.HD d2 k τ h2)
      · simp only [L', hdk, hdk', ite_true, ite_false] at h1 h2
        exact absurd h2 (hsep.HD d1 k τ h1)
      · simp only [L', hdk, hdk', ite_false] at h1 h2; exact hsep.HH d1 d2 τ h1 h2
    · intro c c' τ h1 h2
      by_cases hck : c = k
      · simp [L', hck] at h1
      · by_cases hck' : c' = k
        · simp [L', hck'] at h2
        · simp only [L', hck, hck', ite_false] at h1 h2; exact hsep.DD c c' τ h1 h2
    · intro d1 c τ h1 h2
      by_cases hck : c = k
      · simp [L', hck] at h2
      · by_cases hdk : d1 = (s.cpu k).id + NCPUS
        · simp only [L', hdk, hck, ite_true, ite_false] at h1 h2
          exact hck (hsep.DD c k τ h2 h1)
        · simp only [L', hdk, hck, ite_false] at h1 h2; exact hsep.HD d1 c τ h1 h2
    · intro τ hm; simp [Store.set_def]; exact hL.memW τ ((hmem' τ).1 hm)
    · intro τ hm; exact hL.memB τ ((hmem' τ).1 hm)
    · intro τ c hm hc
      by_cases hck : c = k
      · subst hck; simp [preparing] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hL.memP τ c ((hmem' τ).1 hm) hc
    · intro τ hw
      simp [Store.set_def] at hw
      rcases hL.wakI τ hw with ⟨c, hc⟩ | hm
      · refine Or.inl ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp [preparing, hp] at hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
      · exact Or.inr ((hmem' τ).2 hm)

/-- Draining a node (pc 29): `cur` is the head of `k`'s chain; it
leaves the chain and becomes RUNNABLE. -/
theorem Inv.drainOne {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 29) :
    Inv { s with g := s.g.set "state" ((s.cpu k).l "cur") RUNNABLE,
                 cpu := upd s.cpu k { s.cpu k with pc := 30 } } := by
  obtain ⟨L, hL⟩ := h.lists
  have hk := h.cpus k
  have hcur0 : (s.cpu k).l "cur" ≠ 0 := hk.2.2.1 (by omega)
  have hnx := hk.2.2.2.2.1 hp
  have hr : droot (s.cpu k) = (s.cpu k).l "cur" := by simp [droot, hp]
  have hd := hL.chD k; rw [hr] at hd
  obtain ⟨h', L', hLk, hs, hd'⟩ := hd.uncons hcur0
  have hh' : h' = (s.cpu k).l "nxt" := by
    rcases hs with ⟨_, e⟩ | ⟨e, _⟩
    · rw [← e, hnx.2]
    · exact absurd (hnx.2 ▸ e) hnx.1
  subst hh'
  have hcm : L.mem ((s.cpu k).l "cur") := Or.inr ⟨k, by rw [hLk]; exact List.mem_cons_self⟩
  have hsep := hL.sep
  have hcL' : (s.cpu k).l "cur" ∉ L' := by
    have := hsep.nodD k; rw [hLk] at this; exact (List.nodup_cons.1 this).1
  have hnext : ∀ τ, (s.g.set "state" ((s.cpu k).l "cur") RUNNABLE) "next" τ = s.g "next" τ := by
    intro τ; simp [Store.set_def]
  have hsucc : ∀ a b,
      Succ { s with g := s.g.set "state" ((s.cpu k).l "cur") RUNNABLE, cpu := upd s.cpu k { s.cpu k with pc := 30 } } a b
      ↔ Succ s a b := by
    intro a b
    refine Succ_congr_at a (hnext a) (fun b => ?_) b
    simp [linkTo, linking, hp]
  let L2 : Lists n := { LH := L.LH, LD := fun c => if c = k then L' else L.LD c }
  -- membership in the new witness: the old one, minus cur
  have hmem2 : ∀ τ, L2.mem τ → L.mem τ ∧ τ ≠ (s.cpu k).l "cur" := by
    intro τ hm
    rcases hm with ⟨d, hd⟩ | ⟨c, hc⟩
    · refine ⟨Or.inl ⟨d, hd⟩, fun e => ?_⟩
      exact hsep.HD d k τ hd (by rw [hLk, e]; exact List.mem_cons_self)
    · by_cases hck : c = k
      · subst hck; simp only [L2, ite_true] at hc
        exact ⟨Or.inr ⟨c, by rw [hLk]; exact List.mem_cons_of_mem _ hc⟩, fun e => hcL' (e ▸ hc)⟩
      · simp only [L2, hck, ite_false] at hc
        refine ⟨Or.inr ⟨c, hc⟩, fun e => ?_⟩
        exact hck (hsep.DD c k τ hc (by rw [hLk, e]; exact List.mem_cons_self))
  have hmem2' : ∀ τ, L.mem τ → τ ≠ (s.cpu k).l "cur" → L2.mem τ := by
    intro τ hm hne
    rcases hm with ⟨d, hd⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨d, hd⟩
    · by_cases hck : c = k
      · subst hck; rw [hLk] at hc
        rcases List.mem_cons.1 hc with e | hc'
        · exact absurd e hne
        · exact Or.inr ⟨c, by simp only [L2, ite_true]; exact hc'⟩
      · exact Or.inr ⟨c, by simp only [L2, hck, ite_false]; exact hc⟩
  -- nobody is pushing cur
  have hnp : ∀ c, ¬ pushing (s.cpu c) ((s.cpu k).l "cur") := by
    intro c hc
    rcases hc with hc | hc
    · exact hL.memP _ c hcm hc
    · have := (h.cpus c).2.2.2.2.2.2 hc.2
      rw [hc.1] at this; exact hnx.1 (hnx.2 ▸ this.1)
  refine ⟨ids_upd k _ h.ids rfl, cpus_upd k _ _ (fun c _ => (h.cpus c).congr hnext) ?_, ?_, ?_, L2, ?_⟩
  · simp [CpuOK]
  · refine pushW_upd k _ _ (fun c τ _ hc => ?_) (fun τ hc => by simp [pushing, preparing, linking] at hc)
    have hne : τ ≠ (s.cpu k).l "cur" := fun e => hnp c (e ▸ hc)
    simp [Store.set_def, hne]; exact h.pushW c τ hc
  · exact pushU_upd k _ h.pushU (fun τ hc => by simp [pushing, preparing, linking] at hc)
  · refine ⟨?_, ?_, ⟨hsep.nodH, ?_, hsep.HH, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro d; simp only [L2, Store.set_def, and_false, ite_false]
      exact (hL.chH d).congr_on fun a _ b => (hsucc a b).symm
    · intro c
      by_cases hck : c = k
      · subst hck
        have hr' : droot { s.cpu c with pc := 30 } = (s.cpu c).l "nxt" := by simp [droot]
        simp only [L2, upd_same, hr', ite_true]
        exact hd'.congr_on fun a _ b => (hsucc a b).symm
      · simp only [L2, upd_ne _ _ _ _ hck, hck, ite_false]
        exact (hL.chD c).congr_on fun a _ b => (hsucc a b).symm
    · intro c; by_cases hck : c = k
      · simp only [L2, hck, ite_true]
        have := hsep.nodD k; rw [hLk] at this; exact (List.nodup_cons.1 this).2
      · simp only [L2, hck, ite_false]; exact hsep.nodD c
    · intro c c' τ h1 h2
      have m1 : τ ∈ L.LD c := by
        by_cases hck : c = k
        · subst hck; simp only [L2, ite_true] at h1; rw [hLk]; exact List.mem_cons_of_mem _ h1
        · simpa [L2, hck] using h1
      have m2 : τ ∈ L.LD c' := by
        by_cases hck : c' = k
        · subst hck; simp only [L2, ite_true] at h2; rw [hLk]; exact List.mem_cons_of_mem _ h2
        · simpa [L2, hck] using h2
      exact hsep.DD c c' τ m1 m2
    · intro d c τ h1 h2
      have m2 : τ ∈ L.LD c := by
        by_cases hck : c = k
        · subst hck; simp only [L2, ite_true] at h2; rw [hLk]; exact List.mem_cons_of_mem _ h2
        · simpa [L2, hck] using h2
      exact hsep.HD d c τ h1 m2
    · intro τ hm; obtain ⟨hm, hne⟩ := hmem2 τ hm
      simp [Store.set_def, hne]; exact hL.memW τ hm
    · intro τ hm; exact hL.memB τ (hmem2 τ hm).1
    · intro τ c hm hc
      by_cases hck : c = k
      · subst hck; simp [preparing] at hc
      · simp only [upd_ne _ _ _ _ hck] at hc; exact hL.memP τ c (hmem2 τ hm).1 hc
    · intro τ hw
      have hne : τ ≠ (s.cpu k).l "cur" := fun e => by
        subst e; simp [Store.set_def] at hw; exact WAKING_ne_RUNNABLE hw.symm
      simp [Store.set_def, hne] at hw
      rcases hL.wakI τ hw with ⟨c, hc⟩ | hm
      · refine Or.inl ⟨c, ?_⟩
        by_cases hck : c = k
        · subst hck; simp [preparing, hp] at hc
        · simp only [upd_ne _ _ _ _ hck]; exact hc
      · exact Or.inr (hmem2' τ hm hne)

/-! ## Every step preserves the invariant -/

/-- The simp set that evaluates one step of `prog` at a known pc. -/
macro "step_simp" hp:ident : tactic =>
  `(tactic| simp [step, prog_eq, $hp:ident, execInstr, Expr.eval, Ref.eval, Cond.eval,
                  stateOf, nextOf, headOf, restOf, Ref.at, Ref.scalar])

/-- The obligations of `Inv.local` for a step with no role before or
after, discharged by evaluation at the known pc. -/
macro "local_roles" hp:ident : tactic =>
  `(tactic| first
      | (refine Inv.local _ _ ‹Inv _› rfl ?_ ?_ ?_ ?_
         · intro τ; simp [preparing, $hp:ident]
         · intro τ b; simp [linkTo, linking, $hp:ident]
         · simp [droot, $hp:ident]
         · simp [CpuOK, upd_apply, $hp:ident]))

theorem inv_init (n : Nat) : Inv (init n) where
  ids := fun _ => rfl
  cpus := fun c => by simp [init, CpuOK]
  pushW := fun c τ hc => by simp [init, pushing, preparing, linking] at hc
  pushU := fun c c' τ hc _ => by simp [init, pushing, preparing, linking] at hc
  lists := ⟨{ LH := fun _ => [], LD := fun _ => [] }, {
    chH := fun d => by simp [init]; exact .nil
    chD := fun c => by simp [init, droot]; exact .nil
    sep := ⟨fun _ => List.nodup_nil, fun _ => List.nodup_nil,
            fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
    memW := fun τ hm => by simp [Lists.mem] at hm
    memB := fun τ hm => by simp [Lists.mem] at hm
    memP := fun τ c hm => by simp [Lists.mem] at hm
    wakI := fun τ hw => by simp [init, WAKING] at hw }⟩

/-- What the remainder's word needs of each CPU, beside `Inv`: inside
its drain, from the remainder's exchange to its store, its
remainder's word is empty; and a push's destination is a CPU's list,
never a remainder's word. -/
def ROK (g : Store) (c : Cpu) : Prop :=
  ((19 ≤ c.pc ∧ c.pc ≤ 33) → g "head" (c.id + NCPUS) = 0) ∧
  ((11 ≤ c.pc ∧ c.pc ≤ 14) → c.l "d" < NCPUS)

theorem rok_upd {s : Sys n} (k : Fin n) (c' : Cpu) (g' : Store) (hR : ∀ c, ROK s.g (s.cpu c))
    (hoth : ∀ c, c ≠ k → g' "head" ((s.cpu c).id + NCPUS) = s.g "head" ((s.cpu c).id + NCPUS) ∨
                          g' "head" ((s.cpu c).id + NCPUS) = 0)
    (hk : ROK g' c') : ∀ c, ROK g' (upd s.cpu k c' c) := by
  intro c; by_cases hck : c = k
  · subst hck; simpa [upd_apply] using hk
  · simp only [upd_ne _ _ _ _ hck]
    refine ⟨fun hr => ?_, (hR c).2⟩
    rcases hoth c hck with e | e
    · rw [e]; exact (hR c).1 hr
    · exact e

set_option hygiene false in
/-- `ROK` after a step that writes no head word: the other CPUs' as it
was, the stepping CPU's by evaluation at the known pc. -/
macro "rok" hp:ident : tactic =>
  `(tactic| (refine rok_upd k _ _ hR (fun c _ => Or.inl (by simp [Store.set_def])) ?_
             have hRk := hR k
             simp [ROK, $hp:ident] at hRk
             simp [ROK, upd_apply, $hp:ident] <;> first | omega | simp_all))

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hR : ∀ c, ROK s.g (s.cpu c)) :
    Inv (step prog s k v) ∧ ∀ c, ROK (step prog s k v).g ((step prog s k v).cpu c) := by
  have hk := h.cpus k
  rcases (by omega : (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨ (s.cpu k).pc = 3 ∨
      (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨ (s.cpu k).pc = 7 ∨
      (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 10 ∨ (s.cpu k).pc = 11 ∨
      (s.cpu k).pc = 12 ∨ (s.cpu k).pc = 13 ∨ (s.cpu k).pc = 14 ∨ (s.cpu k).pc = 15 ∨
      (s.cpu k).pc = 16 ∨ (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨
      (s.cpu k).pc = 20 ∨ (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 23 ∨
      (s.cpu k).pc = 24 ∨ (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 27 ∨
      (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 31 ∨
      (s.cpu k).pc = 32 ∨ (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 35 ∨
      (s.cpu k).pc = 36 ∨ (s.cpu k).pc = 37 ∨ 38 ≤ (s.cpu k).pc) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · -- 0: br tt
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 1 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 1: choose op
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 2, l := upd (s.cpu k).l "op" (if v < 3 then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 2: branch on op == 0
    by_cases hop : (s.cpu k).l "op" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 3 } } := by step_simp hp; simp [hop]
      rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 7 } } := by step_simp hp; simp [hop]
      rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 3: choose t
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 4, l := upd (s.cpu k).l "t" (if v < NTHREADS then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp, NTHREADS]; by_cases hv : v < 64 <;> simp [hv]
  · -- 4: t = t + 1
    have ht := hk.1 (by omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 5, l := upd (s.cpu k).l "t" ((s.cpu k).l "t" + 1) } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp]; omega
  · -- 5: block
    by_cases h0 : s.g "state" ((s.cpu k).l "t") = RUNNABLE
    · have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") BLOCKED, cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "ob" RUNNABLE } } := by step_simp hp; simp [h0]
      rw [e]; refine ⟨?_, by rok hp⟩; exact Inv.block k h hp h0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 6, l := upd (s.cpu k).l "ob" (s.g "state" ((s.cpu k).l "t")) } } := by step_simp hp; simp [h0]
      rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 6: jmp 37
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 37 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 7: branch on op == 1
    by_cases hop : (s.cpu k).l "op" = 1
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 8 } } := by step_simp hp; simp [hop]
      rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 18 } } := by step_simp hp; simp [hop]
      rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 8: choose t
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 9, l := upd (s.cpu k).l "t" (if v < NTHREADS then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp, NTHREADS]; by_cases hv : v < 64 <;> simp [hv]
  · -- 9: t = t + 1
    have ht := hk.1 (by omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 10, l := upd (s.cpu k).l "t" ((s.cpu k).l "t" + 1) } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp]; omega
  · -- 10: choose d
    have ht := hk.2.1 (by omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 11, l := upd (s.cpu k).l "d" (if v < NCPUS then v else 0) } } := by step_simp hp <;> rfl
    rw [e]; refine ⟨?_, rok_upd k _ _ hR (fun c _ => Or.inl rfl) (by simp [ROK, upd_apply]; split <;> first | assumption | decide)⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp]; omega
  · -- 11: wake
    have ht := hk.2.1 (by omega)
    by_cases h2 : s.g "state" ((s.cpu k).l "t") = BLOCKED
    · have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "t") WAKING, cpu := upd s.cpu k { s.cpu k with pc := 12, l := upd (s.cpu k).l "old" BLOCKED } } := by step_simp hp; simp [h2]
      rw [e]; refine ⟨?_, by rok hp⟩; exact Inv.wake k h hp h2
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 12, l := upd (s.cpu k).l "old" (s.g "state" ((s.cpu k).l "t")) } } := by step_simp hp; simp [h2]
      rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
      · intro τ; simp [preparing, hp, upd_apply, h2]
      · intro τ b; simp [linkTo, linking, hp]
      · simp [droot, hp]
      · simp [CpuOK, upd_apply, hp]; omega
  · -- 12: branch on the wake's result
    have ht := hk.2.1 (by omega)
    by_cases hold : (s.cpu k).l "old" = BLOCKED
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 13 } } := by step_simp hp; simp [hold]
      rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
      · intro τ; simp [preparing, hp, hold]
      · intro τ b; simp [linkTo, linking, hp]
      · simp [droot, hp]
      · simp [CpuOK, upd_apply, hp]; omega
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 17 } } := by step_simp hp; simp [hold]
      rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
      · intro τ; simp [preparing, hp, hold]
      · intro τ b; simp [linkTo, linking, hp]
      · simp [droot, hp]
      · simp [CpuOK, upd_apply, hp]
  · -- 13: next[t] = PENDING
    have e : step prog s k v = { s with g := s.g.set "next" ((s.cpu k).l "t") PENDING, cpu := upd s.cpu k { s.cpu k with pc := 14 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; exact Inv.pend k h hp
  · -- 14: prev = xchg(head[d], t)
    have e : step prog s k v = { s with g := s.g.set "head" ((s.cpu k).l "d") ((s.cpu k).l "t"), cpu := upd s.cpu k { s.cpu k with pc := 15, l := upd (s.cpu k).l "prev" (s.g "head" ((s.cpu k).l "d")) } } := by step_simp hp
    have hd := (hR k).2 (by omega)
    rw [e]; exact ⟨Inv.xchgPush k h hp, rok_upd k _ _ hR (fun c _ => Or.inl (by
      simp only [Store.set_def]; split
      · rename_i hh; have := hh.2; omega
      · rfl)) (by simp [ROK])⟩
  · -- 15: next[t] = prev
    have e : step prog s k v = { s with g := s.g.set "next" ((s.cpu k).l "t") ((s.cpu k).l "prev"), cpu := upd s.cpu k { s.cpu k with pc := 16 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; exact Inv.link k h hp
  · -- 16: jmp 17
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 17 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 17: jmp 37
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 37 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 18: rst = xchg(rest[cpu], 0)
    have e : step prog s k v = { s with g := s.g.set "head" ((s.cpu k).id + NCPUS) 0, cpu := upd s.cpu k { s.cpu k with pc := 19, l := upd (s.cpu k).l "rst" (s.g "head" ((s.cpu k).id + NCPUS)) } } := by step_simp hp
    rw [e]; refine ⟨?_, rok_upd k _ _ hR (fun c _ => by simp only [Store.set_def]; split <;> simp)
      (by simp [ROK, upd_apply, Store.set_def])⟩
    refine Inv.take k h _ "rst" 19 (by simp [droot, hp]) (fun τ hc => by have := pushing_pc hc; omega)
      (fun τ hc => by have := pushing_pc hc; simp at this) (by simp [droot, upd_apply]) (by simp [CpuOK])
  · -- 19: branch on rst == 0
    by_cases hr : (s.cpu k).l "rst" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 20 } } := by step_simp hp; simp [hr]
      rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
      · intro τ; simp [preparing, hp]
      · intro τ b; simp [linkTo, linking, hp]
      · simp [droot, hp, hr]
      · simp [CpuOK, upd_apply, hp]
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 22 } } := by step_simp hp; simp [hr]
      rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
      · intro τ; simp [preparing, hp]
      · intro τ b; simp [linkTo, linking, hp]
      · simp [droot, hp]
      · simp [CpuOK, upd_apply, hp]
  · -- 20: cur = xchg(head[cpu], 0)
    have e : step prog s k v = { s with g := s.g.set "head" (s.cpu k).id 0, cpu := upd s.cpu k { s.cpu k with pc := 21, l := upd (s.cpu k).l "cur" (s.g "head" (s.cpu k).id) } } := by step_simp hp
    have hRk := (hR k).1 (by omega)
    rw [e]; refine ⟨?_, rok_upd k _ _ hR (fun c _ => by simp only [Store.set_def]; split <;> simp)
      (by simp [ROK, upd_apply, Store.set_def, hRk])⟩
    refine Inv.take k h _ "cur" 21 (by simp [droot, hp]) (fun τ hc => by have := pushing_pc hc; omega)
      (fun τ hc => by have := pushing_pc hc; simp at this) (by simp [droot, upd_apply]) (by simp [CpuOK])
  · -- 21: jmp 23
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 23 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp]
  · -- 22: cur = rst
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 23, l := upd (s.cpu k).l "cur" ((s.cpu k).l "rst") } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp, upd_apply]
    · simp [CpuOK, upd_apply, hp]
  · -- 23: cnt = 0
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 24, l := upd (s.cpu k).l "cnt" 0 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp, upd_apply]
    · simp [CpuOK, upd_apply, hp]
  · -- 24: branch on cur != 0 and cnt < DRAIN_BATCH
    by_cases hc : (s.cpu k).l "cur" = 0
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 33 } } := by step_simp hp; simp [hc]
      rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
      · intro τ; simp [preparing, hp]
      · intro τ b; simp [linkTo, linking, hp]
      · simp [droot, hp]
      · simp [CpuOK, upd_apply, hp]
    · by_cases hb : (s.cpu k).l "cnt" < BATCH
      · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 25 } } := by step_simp hp; simp [hc, hb]
        rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
        · intro τ; simp [preparing, hp]
        · intro τ b; simp [linkTo, linking, hp]
        · simp [droot, hp]
        · simp [CpuOK, upd_apply, hp, hc]
      · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 33 } } := by step_simp hp; simp [hc, hb]
        rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
        · intro τ; simp [preparing, hp]
        · intro τ b; simp [linkTo, linking, hp]
        · simp [droot, hp]
        · simp [CpuOK, upd_apply, hp]
  · -- 25: nxt = next[cur]
    have hc := hk.2.2.1 (by omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 26, l := upd (s.cpu k).l "nxt" (s.g "next" ((s.cpu k).l "cur")) } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp, hc]
  · -- 26: branch on nxt == PENDING
    have hc := hk.2.2.1 (by omega)
    have hn := hk.2.2.2.1 (by omega)
    by_cases hpn : (s.cpu k).l "nxt" = PENDING
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 27 } } := by step_simp hp; simp [hpn]
      rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
      · intro τ; simp [preparing, hp]
      · intro τ b; simp [linkTo, linking, hp]
      · simp [droot, hp]
      · simp [CpuOK, upd_apply, hp, hc]
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 29 } } := by step_simp hp; simp [hpn]
      rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
      · intro τ; simp [preparing, hp]
      · intro τ b; simp [linkTo, linking, hp]
      · simp [droot, hp]
      · simp [CpuOK, upd_apply, hp, hc, hpn]; rcases hn with hn | hn
        · exact absurd hn hpn
        · exact hn
  · -- 27: nxt = next[cur], again
    have hc := hk.2.2.1 (by omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 28, l := upd (s.cpu k).l "nxt" (s.g "next" ((s.cpu k).l "cur")) } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp, hc]
  · -- 28: jmp 26
    have hc := hk.2.2.1 (by omega)
    have hn := hk.2.2.2.1 (by omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 26 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp, hc]; exact hn
  · -- 29: state[cur] = RUNNABLE
    have e : step prog s k v = { s with g := s.g.set "state" ((s.cpu k).l "cur") RUNNABLE, cpu := upd s.cpu k { s.cpu k with pc := 30 } } := by step_simp hp
    rw [e]; exact ⟨Inv.drainOne k h hp, by rok hp⟩
  · -- 30: cur = nxt
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 31, l := upd (s.cpu k).l "cur" ((s.cpu k).l "nxt") } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp, upd_apply]
    · simp [CpuOK, upd_apply, hp]
  · -- 31: cnt = cnt + 1
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 32, l := upd (s.cpu k).l "cnt" ((s.cpu k).l "cnt" + 1) } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp, upd_apply]
    · simp [CpuOK, upd_apply, hp]
  · -- 32: jmp 24
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 24 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; refine Inv.local _ _ h rfl ?_ ?_ ?_ ?_
    · intro τ; simp [preparing, hp]
    · intro τ b; simp [linkTo, linking, hp]
    · simp [droot, hp]
    · simp [CpuOK, upd_apply, hp]
  · -- 33: xchg(rest[cpu], cur)
    have e : step prog s k v = { s with g := s.g.set "head" ((s.cpu k).id + NCPUS) ((s.cpu k).l "cur"), cpu := upd s.cpu k { s.cpu k with pc := 34, l := upd (s.cpu k).l "_" (s.g "head" ((s.cpu k).id + NCPUS)) } } := by step_simp hp
    rw [e]; refine ⟨Inv.leave k h hp ((hR k).1 (by omega)), rok_upd k _ _ hR (fun c hck => Or.inl ?_) (by simp [ROK])⟩
    have h1 := h.ids c; have h2 := h.ids k
    have h3 : c.val ≠ k.val := fun e => hck (Fin.ext e)
    simp only [Store.set_def]; split
    · rename_i hh; have := hh.2; omega
    · rfl
  · -- 34: branch on cur != 0 or rst != 0
    by_cases hc : (s.cpu k).l "cur" = 0
    · by_cases hr : (s.cpu k).l "rst" = 0
      · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 37 } } := by step_simp hp; simp [hc, hr]
        rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
      · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 35 } } := by step_simp hp; simp [hc, hr]
        rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
    · have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 35 } } := by step_simp hp; simp [hc]
      rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 35: wakelist_rearm()
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 36 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 36: jmp 37
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 37 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- 37: loop
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 0 } } := by step_simp hp
    rw [e]; refine ⟨?_, by rok hp⟩; local_roles hp
  · -- off the end
    have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact ⟨h, hR⟩

/-! ## The theorems -/

theorem inv_reach' {s : Sys n} (h : Reach prog (init n) s) : Inv s ∧ ∀ c, ROK s.g (s.cpu c) :=
  Reach.inv (P := fun s => Inv s ∧ ∀ c, ROK s.g (s.cpu c)) ⟨inv_init n, fun c => by simp [init, ROK]⟩
    (fun s k v hs => inv_step s k v hs.1 hs.2) h

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s := (inv_reach' h).1

/-- Inside its drain, from the remainder's exchange to its store, a
CPU's remainder's word is empty: the store that leaves a remainder
overwrites no listed thread. -/
theorem rest_empty {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : 19 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 33) : s.g "head" ((s.cpu c).id + NCPUS) = 0 :=
  ((inv_reach' h).2 c).1 hp

/-- A thread on some CPU's list. -/
def onList (s : Sys n) (τ : Nat) : Prop :=
  ∃ d L, Chain (Succ s) (s.g "head" d) L ∧ τ ∈ L
/-- A thread on some CPU's private chain, taken from its list and not
yet drained. -/
def onChain (s : Sys n) (τ : Nat) : Prop :=
  ∃ c L, Chain (Succ s) (droot (s.cpu c)) L ∧ τ ∈ L

/-- Any chain the reader names is the witness's. -/
theorem onList_mem {s : Sys n} (h : Inv s) {L : Lists n} (hL : ListsOK s L) (τ : Nat) :
    onList s τ ↔ ∃ d, τ ∈ L.LH d := by
  constructor
  · rintro ⟨d, L', hc, hm⟩
    exact ⟨d, (Chain.unique_of_inv h hc (hL.chH d)) ▸ hm⟩
  · rintro ⟨d, hm⟩; exact ⟨d, _, hL.chH d, hm⟩

theorem onChain_mem {s : Sys n} (h : Inv s) {L : Lists n} (hL : ListsOK s L) (τ : Nat) :
    onChain s τ ↔ ∃ c, τ ∈ L.LD c := by
  constructor
  · rintro ⟨c, L', hc, hm⟩
    exact ⟨c, (Chain.unique_of_inv h hc (hL.chD c)) ▸ hm⟩
  · rintro ⟨c, hm⟩; exact ⟨c, _, hL.chD c, hm⟩

/-- Lists and private chains have no duplicates and share no thread:
a thread is on at most one of them, at most once. -/
theorem chains_separate {s : Sys n} (h : Reach prog (init n) s) :
    (∀ d L, Chain (Succ s) (s.g "head" d) L → L.Nodup) ∧
    (∀ c L, Chain (Succ s) (droot (s.cpu c)) L → L.Nodup) ∧
    (∀ d d' L L', Chain (Succ s) (s.g "head" d) L → Chain (Succ s) (s.g "head" d') L' →
       ∀ τ, τ ∈ L → τ ∈ L' → d = d') ∧
    (∀ c c' L L', Chain (Succ s) (droot (s.cpu c)) L → Chain (Succ s) (droot (s.cpu c')) L' →
       ∀ τ, τ ∈ L → τ ∈ L' → c = c') ∧
    (∀ d c L L', Chain (Succ s) (s.g "head" d) L → Chain (Succ s) (droot (s.cpu c)) L' →
       ∀ τ, τ ∈ L → τ ∉ L') := by
  have hi := inv_reach h
  obtain ⟨L, hL⟩ := hi.lists
  have eqH : ∀ d L', Chain (Succ s) (s.g "head" d) L' → L' = L.LH d :=
    fun d L' hc => Chain.unique_of_inv hi hc (hL.chH d)
  have eqD : ∀ c L', Chain (Succ s) (droot (s.cpu c)) L' → L' = L.LD c :=
    fun c L' hc => Chain.unique_of_inv hi hc (hL.chD c)
  refine ⟨fun d L' hc => ?_, fun c L' hc => ?_, fun d d' L1 L2 h1 h2 τ m1 m2 => ?_,
          fun c c' L1 L2 h1 h2 τ m1 m2 => ?_, fun d c L1 L2 h1 h2 τ m1 m2 => ?_⟩
  · rw [eqH d L' hc]; exact hL.sep.nodH d
  · rw [eqD c L' hc]; exact hL.sep.nodD c
  · rw [eqH d L1 h1] at m1; rw [eqH d' L2 h2] at m2; exact hL.sep.HH d d' τ m1 m2
  · rw [eqD c L1 h1] at m1; rw [eqD c' L2 h2] at m2; exact hL.sep.DD c c' τ m1 m2
  · rw [eqH d L1 h1] at m1; rw [eqD c L2 h2] at m2; exact hL.sep.HD d c τ m1 m2

/-- WAKING is exactly "in flight": won but not yet published, or on a
list, or on a private chain. Hence a pushed thread is on exactly one
list or chain until the drain that marks it RUNNABLE. -/
theorem waking_in_flight {s : Sys n} (h : Reach prog (init n) s) (τ : Nat) :
    s.g "state" τ = WAKING ↔
      (∃ c, preparing (s.cpu c) τ) ∨ onList s τ ∨ onChain s τ := by
  have hi := inv_reach h
  obtain ⟨L, hL⟩ := hi.lists
  rw [onList_mem hi hL, onChain_mem hi hL]
  constructor
  · intro hw
    rcases hL.wakI τ hw with hp | hm | hm
    · exact Or.inl hp
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr hm)
  · rintro (⟨c, hc⟩ | hm | hm)
    · exact hi.pushW c τ (Or.inl hc)
    · exact hL.memW τ (Or.inl hm)
    · exact hL.memW τ (Or.inr hm)

/-- The drain's RUNNABLE store (pc 29) is to the head of that CPU's
private chain: a WAKING thread that is on no list and on no other
chain. With `waking_in_flight`, every push is drained exactly once. -/
theorem drain_pops_head {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 29) :
    (∃ L, Chain (Succ s) (droot (s.cpu c)) ((s.cpu c).l "cur" :: L)) ∧
    s.g "state" ((s.cpu c).l "cur") = WAKING ∧
    ¬ onList s ((s.cpu c).l "cur") ∧
    (∀ c' L, c' ≠ c → Chain (Succ s) (droot (s.cpu c')) L → (s.cpu c).l "cur" ∉ L) := by
  have hi := inv_reach h
  obtain ⟨L, hL⟩ := hi.lists
  have hcur0 : (s.cpu c).l "cur" ≠ 0 := (hi.cpus c).2.2.1 (by omega)
  have hr : droot (s.cpu c) = (s.cpu c).l "cur" := by simp [droot, hp]
  have hd := hL.chD c
  rw [hr] at hd
  obtain ⟨h', L', hLk, _, _⟩ := hd.uncons hcur0
  have hm : L.mem ((s.cpu c).l "cur") := Or.inr ⟨c, by rw [hLk]; exact List.mem_cons_self⟩
  refine ⟨⟨L', by rw [hr, ← hLk]; exact hd⟩, hL.memW _ hm, ?_, ?_⟩
  · intro hl
    obtain ⟨d, hd'⟩ := (onList_mem hi hL _).1 hl
    exact hL.sep.HD d c _ hd' (by rw [hLk]; exact List.mem_cons_self)
  · intro c' L2 hne hc hm'
    rw [Chain.unique_of_inv hi hc (hL.chD c')] at hm'
    exact hne (hL.sep.DD c' c _ hm' (by rw [hLk]; exact List.mem_cons_self))

/-- A chain node whose link reads PENDING has exactly one CPU about to
write it: the drainer's spin waits for one store by one CPU. -/
theorem pending_has_linker {s : Sys n} (h : Reach prog (init n) s) {r : Nat} {L : List Nat}
    (hc : Chain (Succ s) r L) (a : Nat) (ha : a ∈ L) (hpend : s.g "next" a = PENDING) :
    ∃ c, linking (s.cpu c) a ∧ ∀ c', linking (s.cpu c') a → c' = c := by
  have hi := inv_reach h
  -- every node has a successor
  have hs : ∃ b, Succ s a b := by
    clear hi hpend
    induction hc with
    | nil => simp at ha
    | cons _ hr _ ih =>
      rcases List.mem_cons.1 ha with e | ha'
      · subst e; exact ⟨_, hr⟩
      · exact ih ha'
  obtain ⟨b, hb⟩ := hs
  rcases hb with ⟨hn, _⟩ | ⟨_, c, hl, _⟩
  · exact absurd hpend hn
  · exact ⟨c, hl, fun c' hl' => hi.pushU c' c a (Or.inr hl') (Or.inr hl)⟩

/-- info: 'Scheduler.WakeBatch.chains_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chains_separate

/-- info: 'Scheduler.WakeBatch.waking_in_flight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waking_in_flight

/-- info: 'Scheduler.WakeBatch.drain_pops_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_pops_head

/-- info: 'Scheduler.WakeBatch.pending_has_linker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_has_linker

end Scheduler.WakeBatch
