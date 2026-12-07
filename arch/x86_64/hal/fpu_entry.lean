-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import arch.x86_64.hal.fpu

/-!
# arch/x86_64/hal/fpu_entry.lean

The entry and return code as a program, with hal/fpu.c's four
functions in it, and the proof that the program is the machine of
hal/fpu.lean. hal/fpu_gen.lean prints hal/fpu.c from the statements
here. PLAN.md, item 12, and row S4 of the plan board: the FPU switch
emitted, and its refinement to the specification.

Since 2026-11-12 hal/fpu.c is not this program's text: the save at
every entry from ring 3 (`save`, fpu_user_entered) is gone, deferred
to the switch, and hal/fpu.c is printed from hal/fpu_defer.lean,
which is proved of the scheduler's own loop. This module stays as
proved: it is the scheme with the save at the entry, the refinement
of hal/fpu.lean's machine by a program, and the one place where a
fork's image and a thread's end are in the program (`spawn`, `reap`,
under the stand-in scheduler). Where the text below says hal/fpu.c
has these statements, read that it had them until then.

## The program

Every CPU and every thread's context runs `prog`, a program over
model/Lang.lean in the shape of scheduler/loop.lean: a CPU starts as
its idle (thread `c + 1`); a worker is a thread above `NCPU`. The
words are the machine's: `reg[c]`, CPU `c`'s floating-point
registers, written by ring 3 and by the load and by nothing else;
`area[t]`, thread `t`'s save area; `val[t]`, the ghost of the
registers `t` logically has; `st[t]`, where `t` is (FREE, PARKED in
the kernel saved on no CPU, MAKING by a clone, or `ON + c` on CPU
`c`); `prev[c]`, the thread CPU `c`'s idle publishes after a switch.
At the start (`initAt`, `init0`) every CPU is at pc 0 as its idle,
workers `NCPU + 1 .. NCPU + NLIVE` are parked with a context at
`RESUME` and every area and ghost 0, and the other workers are free.

A worker's instructions are the crossing-level steps of the entry
code, in the order the code has them (pcs from `prog_eq`):

* ring 3 computes (14: `choose v`; 15: `store reg[me] v`; 16: the
  ghost `val[self] := v`), then crosses (17: `label "enter"`,
  SYSCALL or an interrupt gate, with interrupts masked by IA32_FMASK
  or the gate);
* 18, 19: `save`, the body of fpu_user_entered: FXSAVE64 into the
  current thread's area (`load r reg[me]`; `store area[self] r`),
  called by syscall_entry and by intr_dispatch before anything else;
* 20: `label "sti"`, the STI of syscall_entry or the unmask of a
  fault's handler; from here the thread may be switched out: a block,
  or the preemption at sched_irq_exit, is `park` (23: `prev[me] :=
  self`, an exchange; 24: the switch to this CPU's idle, which
  publishes `st[prev] := PARKED` at 11 as sched_finish does, so the
  context is saved before any CPU may pick it); an idle picks a
  parked thread by CAS (7: `st[t] := ON + me`, the claim) and
  switches to it (9); it resumes at `RESUME` (25) on whatever CPU
  claimed it and reloads `me` (30): that is migration. A fresh
  context (clone's child) takes its own name there and does no kernel
  work before its first return, as user_thread_start does;
* the kernel's work on the area: `areaInit`, the body of
  fpu_area_init, exec's reset (34: `store area[self] v`; 35: the
  ghost `val[self] := v`; rt_sigreturn's image, hal/fpu_image.c's
  copy_in_fpu, is the same step with the image for `v`), or clone's
  (`spawn`: 40: claim a free thread by CAS; 42 to 44: `areaCopy`, the
  body of fpu_area_copy, the area and the ghost; 46: prepare its
  context at `RESUME`; 48: publish it parked, an exchange);
* 51: `label "cli"`, the CLI before sched_irq_exit (the exit path is
  masked from here to the return); 52, 53: `restore`, the body of
  fpu_user_return: FXRSTOR64 from the area (`load a area[self]`;
  `store reg[me] a`), last in user_return_prepare; 54: `label
  "leave"`, SYSRETQ or IRETQ;
* 55 to 57: `reap`, a thread's end: any context, at the bottom of its
  loop, may free a parked thread by CAS (`st[t]`: PARKED to FREE).
  This is the reaper's free of a zombie's record after the thread's
  final switch-out is published (threads/thread_life.lean); the
  program does not say which parked thread has exited, so the
  theorems hold whichever is reaped, and a freed thread's id is made
  a thread again by a later `spawn`, as a recycled record is.

Signal delivery is a read and then that same step: the frame's copy
of the area (hal/signal.c, through fpu_area_copy) is a read of
`area[self]` between 20 and 51, and `area_is_state_prog` says what it
reads; then the thread resets its own area (fpu_area_init, pc 34),
so the handler starts with the reset state, as Linux 6.12 gives it,
and rt_sigreturn brings the frame's image back.

## What is emitted

`save`, `restore`, `areaInit` and `areaCopy` are `call`s: the C is
the primitive each call's text names (hal/fpu_prims.h: FXSAVE64,
FXRSTOR64, the bytes of an image), and the proof sees the
primitive's effect on `reg` and `area`, the call's body. The four
functions hal/fpu_gen.lean prints are these four statements, the same
terms `test` runs, so hal/fpu.c is the program's text at pcs 18, 34,
42 and 52 and nothing else. The rest of `test` is the harness: ring
3, the crossings and masks (labels), the stand-in scheduler, the
choices; it has no C.

## What is proved

`abs` maps a program state to a state of `Fpu`'s machine (with `Cpu`,
`Thread` and `Val` all `Nat`): `reg` as it is; `area` as it is but
read as 0 for a FREE or MAKING thread, since a clone writes the
child's area before it publishes the child; `val` the ghost, except
at the one instruction between a store of `reg` or `area` and the
ghost store that follows it (`W`: pcs 16 and 35), where it is the
local `v` about to be stored, so that the machine's one step is the
program's first instruction and the second is a stutter; and a
thread's phase from `st` and, when it is on a CPU, that CPU's pc
(`phaseAt`: unsaved at 18 and 19, loaded at 54, in the kernel saved
from 20 to 53 and in the idle's claim and publish windows 8 to 11,
in ring 3 otherwise). The value `phaseAt` gives at a pc where no
thread is held is never read.

`Inv` is the program invariant: `st[τ] = ON + c` exactly when CPU
`c` holds `τ` (runs it as a worker, has claimed it, or has had it
switch to its idle and not yet published it); one creator per thread
being made; parked, claimed and released threads have a context at
`RESUME` that knows its thread; a CPU running a worker has its idle
saved at 10; and the locals the stores read (`r`, `a`, `p`) are what
they were loaded from. `inv_step` keeps it over every pc.

`sim` is the simulation: under `Inv`, every step of the program is a
step of `Fpu.Step False` on `abs` (the claim is `switchIn`, the
publish `switchOut`, 15 `compute`, 17 `enter`, 19 `save`, 34 `store`,
48 `spawn`, 53 `load`, 54 `leave`, the reap's CAS at 57 `exit`) or
leaves `abs` unchanged. Hence `abs_reach`, the refinement: every
reachable state of the program is a reachable state of the machine,
and fpu.lean's theorems read off the program: `user_registers_prog`
(a worker in ring 3, at 3, 4, 14, 15, 17 or 55 to 58, or loaded at
54, has `reg[c] = val[t]`, on whichever CPU, whatever ran in
between), `area_is_state_prog` (a worker in the kernel from 20 to
53, exec's two instructions apart, has `area[t] = val[t]`) and
`parked_area_is_state` (so has a parked thread, what the idle that
claims it will load). With fpu.lean's `val_step` (the ghost is a
register file of the thread's own, changed only by its own
instructions and requests) that is the specification: across
preemption and a blocking call (`park`), migration (the claim by any
CPU's idle), fork (`spawn`), exec and rt_sigreturn (`areaInit`),
signal delivery (a read), and a thread's end and its id's reuse
(`reap`, then `spawn`).

Under x86-TSO the same theorems are hal/fpu_tso.lean's.

`progLax` is the same program with one change of order: the save
after the unmask and the preemption point, the order the syscall
path had before 2026-11-06. `lax_breaks_prog` is a run of it on one
CPU with two threads, by `decide` in the kernel over `laxTrace`,
that ends with thread 4 in ring 3 holding thread 3's registers
(`reg[0] = val[3] ≠ val[4]`); `lax_not_simulated`: no reading of its
pcs that calls the compute ring 3 makes it a program of the machine
under `Step False`, since `user_registers` would hold of that state.
fpu.lean's `lax_breaks` is the same run on the machine. (`progLax`
has no reap; its run needs none.)

## What is read, not proved

* That the harness is the code around the four functions: that
  hal/user_entry.S, hal/entry.S, hal/trap.c, hal/user.c, proc/exec.c,
  hal/signal.c and scheduler/sched.c call them in this order, with
  the masks where the labels say, and that the C compiled
  -mgeneral-regs-only and the kernel's assembly have no instruction
  touching the registers.
* That `self` is the thread `this_ccb()->current` names, and the `t`
  user_return_prepare passes: not of this program. hal/fpu_loop.lean
  has the four statements in the scheduler's own program and proves
  it there (`current_is_self`), with the specification.
* The primitives: the hardware lines of arch/x86_64/INVARIANTS.md
  ("hal/fpu_prims.h"), and hal/fpu_image.c (the bring-up, the bytes,
  rt_sigreturn's image).
* The scheduler here is the idle's pick of any parked thread, not
  scheduler/loop.lean's program. Its words (`st`, `prev`) are
  written by compare-and-swap and exchange, so that a CPU's store
  buffer is empty at a switch (hal/fpu_tso.lean, "What is assumed").
  The four statements under the real loop, its switch with stores
  pending included, are hal/fpu_loop.lean and hal/fpu_loop_tso.lean;
  what stays this program's alone is `spawn` (the child's image is
  the parent's) and `reap` (a thread's end and its record's reuse).

XSAVE and the AVX state are not here. The model needs nothing new for
them: `Val` is the whole image whatever its size, and the area's
frame holds XSAVE's; what changes is the primitives (XSAVE64 and
XRSTOR64 with a feature mask, XSETBV at bring-up, the reset image's
header) and their axiom lines, and the signal frame's layout. A
state component the kernel saves only when in use (XSAVEOPT, the
init optimization) would make the save a function of more than
`reg`, which is where the model would have to grow.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.FpuEntry
open Model

/-! ## Constants and the program -/

def NCPU : Nat := 2
def NWORK : Nat := 4
/-- The workers parked at the start; the rest are free for `spawn`. -/
def NLIVE : Nat := 2
/-- The register values ring 3 may compute. -/
def VALS : Nat := 4

/-- `st[t]`: free, parked (in the kernel, saved, on no CPU), being
made by a `spawn`, or `ON + c`: on CPU `c`. -/
def FREE : Nat := 0
def PARKED : Nat := 1
def MAKING : Nat := 2
def ON : Nat := 3

def regOf (c : Expr) : Ref := Ref.at "reg" c
def areaOf (t : Expr) : Ref := Ref.at "area" t
def valOf (t : Expr) : Ref := Ref.at "val" t
def stOf (t : Expr) : Ref := Ref.at "st" t
def prevOf (c : Expr) : Ref := Ref.at "prev" c

/-- Once per CPU: the boot context is the idle, thread `c + 1`. -/
def initCpu : Stmt :=
  .seq (.assign "me" .cpu)
  (.seq (.assign "self" (.add .cpu (.lit 1)))
        (.ghost (.assign "fresh" (.lit 0))))

/-- The idle: claim any parked worker and switch to it; when a worker
switches back, publish it parked (sched_finish). -/
def idle : Stmt :=
  .seq (.choose "t" (.lit NWORK))
  (.seq (.assign "t" (.add (.var "t") (.lit (NCPU + 1))))
  (.seq (.cas "old" (stOf (.var "t")) (.lit PARKED) (.add (.var "me") (.lit ON)))
        (.ite (.eq (.var "old") (.lit PARKED))
          (.seq (.switch (.var "self") (.var "t"))
          (.seq (.load "p" (prevOf (.var "me")))
                (.xchg "_" (stOf (.var "p")) (.lit PARKED))))
          .skip)))

/-- Ring 3: compute, then cross (masked). -/
def user : Stmt :=
  .seq (.choose "v" (.lit VALS))
  (.seq (.store (regOf (.var "me")) (.var "v"))
  (.seq (.ghost (.store (valOf (.var "self")) (.var "v")))
        (.label "enter")))

/-- fpu_user_entered's body, as hal/fpu.c has it: FXSAVE64 of this
CPU's registers into the current thread's area. The call's text names
the primitive (hal/fpu_prims.h) whose effect on the modelled words is
the two instructions: the registers read, the area written. `self` is
the thread `this_ccb()->current` names (module docstring, "What is
read"). -/
def save : Stmt :=
  .call "fpu_fxsave(fpu_area_of(this_ccb()->current))"
    (.seq (.load "r" (regOf (.var "me")))
          (.store (areaOf (.var "self")) (.var "r")))

/-- fpu_area_init's body: the reset image into an area. In the program
the area is the calling thread's own and the image any value (`v`,
chosen before the call). -/
def areaInit : Stmt :=
  .call "fpu_image_reset(area)"
    (.seq (.store (areaOf (.var "self")) (.var "v"))
          (.ghost (.store (valOf (.var "self")) (.var "v"))))

/-- exec's reset of the area (fpu_area_init), or rt_sigreturn's image
(copy_in_fpu): the thread writes its own area in the kernel. -/
def exec : Stmt :=
  .seq (.choose "v" (.lit VALS)) areaInit


/-- A switch out (a block, or the preemption at sched_irq_exit) and
the resumption, on whichever CPU's idle claimed this thread. A fresh
context (clone's child) takes its own name and does no kernel work. -/
def park : Stmt :=
  .seq (.xchg "_" (prevOf (.var "me")) (.var "self"))
  (.seq (.switch (.var "self") (.add (.var "me") (.lit 1)))
  (.seq (.ghost (.ite (.eq (.var "fresh") (.lit 1))
                   (.seq (.assign "self" (.var "u"))
                   (.seq (.assign "fresh" (.lit 0)) (.assign "op" (.lit 0)))) .skip))
        (.assign "me" .cpu)))

/-- fpu_area_copy's body: one area to another. In the program the
source is the calling thread's and the destination the thread it is
making. -/
def areaCopy : Stmt :=
  .call "fpu_image_copy(dst, src)"
    (.seq (.load "a" (areaOf (.var "self")))
    (.seq (.store (areaOf (.var "u")) (.var "a"))
          (.ghost (.store (valOf (.var "u")) (.var "a")))))

/-- clone: a free thread gets a copy of this thread's area
(fpu_area_copy), a context at `resume`, and is published parked. -/
def spawn (resume : Nat) : Stmt :=
  .seq (.choose "u" (.lit NWORK))
  (.seq (.assign "u" (.add (.var "u") (.lit (NCPU + 1))))
  (.seq (.cas "old" (stOf (.var "u")) (.lit FREE) (.lit MAKING))
        (.ite (.eq (.var "old") (.lit FREE))
          (.seq areaCopy
          (.seq (.ghost (.assign "fresh" (.lit 1)))
          (.seq (.ctxinit (.var "u") resume)
          (.seq (.ghost (.assign "fresh" (.lit 0)))
                (.xchg "_" (stOf (.var "u")) (.lit PARKED))))))
          .skip)))

/-- fpu_user_return's body: FXRSTOR64 from the thread's area into this
CPU's registers. `t`, the C's parameter, is the current thread
(user_return_prepare passes `this_ccb()->current`), the model's
`self`. -/
def restore : Stmt :=
  .call "fpu_fxrstor(fpu_area_of(t))"
    (.seq (.load "a" (areaOf (.var "self")))
          (.store (regOf (.var "me")) (.var "a")))

/-- fpu_user_return, then the return. -/
def load : Stmt := .seq restore (.label "leave")

/-- One pass of a worker: ring 3, the entry, the kernel, the return.
With `lax` the save follows the unmask and the preemption point
instead of preceding the unmask: the order the syscall path had
before 2026-11-06. -/
def worker (lax : Bool) (resume : Nat) : Stmt :=
  .seq user
  (.seq (if lax then .skip else save)
  (.seq (.label "sti")
  (.seq (.choose "op" (.lit 4))
  (.seq (.ite (.eq (.var "op") (.lit 2)) park .skip)
  (.seq (if lax then save else .skip)
  (.seq (.ite (.eq (.var "op") (.lit 1)) exec
          (.ite (.eq (.var "op") (.lit 3)) (spawn resume) .skip))
  (.seq (.label "cli")
        load)))))))

/-- A thread's end: a parked thread is freed. This is the reaper's
free of a zombie's record (threads/thread_life.lean: after the
thread's final switch-out is published); the program does not say
which parked thread has exited, so any may be reaped, by any context
at the bottom of its loop. -/
def reap : Stmt :=
  .seq (.choose "t" (.lit NWORK))
  (.seq (.assign "t" (.add (.var "t") (.lit (NCPU + 1))))
        (.cas "old" (stOf (.var "t")) (.lit PARKED) (.lit FREE)))

def test (lax : Bool) (resume : Nat) : Stmt :=
  .seq initCpu
       (.«while» .tt
         (.seq (.ite (.eq (.var "self") (.add (.var "me") (.lit 1))) idle (worker lax resume))
               (if lax then .skip else reap)))

/-- The pc after `park`'s switch, where a context resumes. Fixed by
`prog_eq`. -/
def RESUME : Nat := 25

def prog : List Instr := compile (test false RESUME) 0

theorem prog_length : prog.length = 59 := by decide

theorem prog_eq : prog =
    [
      .assign "me" .cpu,   -- 0
      .assign "self" (.add .cpu (.lit 1)),   -- 1
      .assign "fresh" (.lit 0),   -- 2
      .br .tt 59,   -- 3
      .br (.eq (.var "self") (.add (.var "me") (.lit 1))) 14,   -- 4
      .choose "t" (.lit 4),   -- 5
      .assign "t" (.add (.var "t") (.lit 3)),   -- 6
      .cas "old" (Ref.at "st" (.var "t")) (.lit 1) (.add (.var "me") (.lit 3)),   -- 7
      .br (.eq (.var "old") (.lit 1)) 13,   -- 8
      .switch (.var "self") (.var "t"),   -- 9
      .load "p" (Ref.at "prev" (.var "me")),   -- 10
      .xchg "_" (Ref.at "st" (.var "p")) (.lit 1),   -- 11
      .jmp 13,   -- 12
      .jmp 55,   -- 13
      .choose "v" (.lit 4),   -- 14
      .store (Ref.at "reg" (.var "me")) (.var "v"),   -- 15
      .store (Ref.at "val" (.var "self")) (.var "v"),   -- 16
      .label "enter",   -- 17
      .load "r" (Ref.at "reg" (.var "me")),   -- 18
      .store (Ref.at "area" (.var "self")) (.var "r"),   -- 19
      .label "sti",   -- 20
      .choose "op" (.lit 4),   -- 21
      .br (.eq (.var "op") (.lit 2)) 32,   -- 22
      .xchg "_" (Ref.at "prev" (.var "me")) (.var "self"),   -- 23
      .switch (.var "self") (.add (.var "me") (.lit 1)),   -- 24
      .br (.eq (.var "fresh") (.lit 1)) 30,   -- 25
      .assign "self" (.var "u"),   -- 26
      .assign "fresh" (.lit 0),   -- 27
      .assign "op" (.lit 0),   -- 28
      .jmp 30,   -- 29
      .assign "me" .cpu,   -- 30
      .jmp 32,   -- 31
      .br (.eq (.var "op") (.lit 1)) 37,   -- 32
      .choose "v" (.lit 4),   -- 33
      .store (Ref.at "area" (.var "self")) (.var "v"),   -- 34
      .store (Ref.at "val" (.var "self")) (.var "v"),   -- 35
      .jmp 51,   -- 36
      .br (.eq (.var "op") (.lit 3)) 51,   -- 37
      .choose "u" (.lit 4),   -- 38
      .assign "u" (.add (.var "u") (.lit 3)),   -- 39
      .cas "old" (Ref.at "st" (.var "u")) (.lit 0) (.lit 2),   -- 40
      .br (.eq (.var "old") (.lit 0)) 50,   -- 41
      .load "a" (Ref.at "area" (.var "self")),   -- 42
      .store (Ref.at "area" (.var "u")) (.var "a"),   -- 43
      .store (Ref.at "val" (.var "u")) (.var "a"),   -- 44
      .assign "fresh" (.lit 1),   -- 45
      .ctxinit (.var "u") 25,   -- 46
      .assign "fresh" (.lit 0),   -- 47
      .xchg "_" (Ref.at "st" (.var "u")) (.lit 1),   -- 48
      .jmp 50,   -- 49
      .jmp 51,   -- 50
      .label "cli",   -- 51
      .load "a" (Ref.at "area" (.var "self")),   -- 52
      .store (Ref.at "reg" (.var "me")) (.var "a"),   -- 53
      .label "leave",   -- 54
      .choose "t" (.lit 4),   -- 55
      .assign "t" (.add (.var "t") (.lit 3)),   -- 56
      .cas "old" (Ref.at "st" (.var "t")) (.lit 1) (.lit 0),   -- 57
      .jmp 3   -- 58
    ] := by
  decide

/-- The pcs this file names, checked against `prog`. -/
theorem prog_landmarks :
    prog[7]? = some (.cas "old" (stOf (.var "t")) (.lit PARKED) (.add (.var "me") (.lit ON))) ∧
    prog[9]? = some (.switch (.var "self") (.var "t")) ∧
    prog[11]? = some (.xchg "_" (stOf (.var "p")) (.lit PARKED)) ∧
    prog[15]? = some (.store (regOf (.var "me")) (.var "v")) ∧
    prog[17]? = some (.label "enter") ∧
    prog[19]? = some (.store (areaOf (.var "self")) (.var "r")) ∧
    prog[20]? = some (.label "sti") ∧
    prog[24]? = some (.switch (.var "self") (.add (.var "me") (.lit 1))) ∧
    prog[RESUME]? = some (.br (.eq (.var "fresh") (.lit 1)) 30) ∧
    prog[34]? = some (.store (areaOf (.var "self")) (.var "v")) ∧
    prog[40]? = some (.cas "old" (stOf (.var "u")) (.lit FREE) (.lit MAKING)) ∧
    prog[46]? = some (.ctxinit (.var "u") RESUME) ∧
    prog[48]? = some (.xchg "_" (stOf (.var "u")) (.lit PARKED)) ∧
    prog[51]? = some (.label "cli") ∧
    prog[53]? = some (.store (regOf (.var "me")) (.var "a")) ∧
    prog[54]? = some (.label "leave") ∧
    prog[57]? = some (.cas "old" (stOf (.var "t")) (.lit PARKED) (.lit FREE)) := by
  decide

/-! ## The initial state

Every CPU at pc 0 as its idle; workers `NCPU + 1 .. NCPU + NLIVE`
parked with a context at `RESUME` that knows its thread, every area
and ghost 0; the other workers free. -/

def liveAtStart (t : Nat) : Prop := NCPU < t ∧ t ≤ NCPU + NLIVE

instance : DecidablePred liveAtStart := fun t => by unfold liveAtStart; infer_instance

def initAt (resume n : Nat) : Sys n :=
  { g := fun name i => if name = "st" ∧ liveAtStart i then PARKED else 0,
    cpu := fun i => { pc := 0, id := i.val, l := fun _ => 0 },
    ctx := fun t => if liveAtStart t
      then { pc := resume, l := fun x => if x = "self" then t else 0 }
      else { pc := 0, l := fun _ => 0 } }

def init0 (n : Nat) : Sys n := initAt RESUME n

/-! ## Roles by pc -/

def isWorker (τ : Nat) : Prop := NCPU < τ

/-- The thread whose context CPU `c` runs: in a fresh context at
`RESUME` or the instruction after, the ghost `self` is still the
creator's and the thread is `u`. -/
def run (c : Cpu) : Nat :=
  if (c.pc = 25 ∨ c.pc = 26) ∧ c.l "fresh" = 1 then c.l "u" else c.l "self"

def running (c : Cpu) (τ : Nat) : Prop := run c = τ ∧ isWorker τ

/-- The idle has claimed `τ` by CAS and not yet switched to it. -/
def claiming (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 8 ∧ c.l "old" = PARKED) ∨ c.pc = 9)

/-- A worker switched to this idle and is not yet published parked. -/
def releasing (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  (c.pc = 10 ∧ g "prev" c.id = τ) ∨ (c.pc = 11 ∧ c.l "p" = τ)

/-- The three ways CPU `c` holds thread `τ`: `st[τ] = ON + c`. -/
def owns (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  running c τ ∨ claiming c τ ∨ releasing g c τ

/-- `c` has claimed free `τ` for a spawn and not yet published it. -/
def creating (c : Cpu) (τ : Nat) : Prop :=
  c.l "u" = τ ∧ ((c.pc = 41 ∧ c.l "old" = FREE) ∨ (42 ≤ c.pc ∧ c.pc ≤ 48))

/-- A saved worker context: at `RESUME`, knowing its thread as `self`
or, fresh, as the creator's `u`. -/
def prepared (cx : Ctxt) (τ : Nat) : Prop :=
  cx.pc = RESUME ∧ ((cx.l "fresh" = 1 ∧ cx.l "u" = τ) ∨ (cx.l "fresh" = 0 ∧ cx.l "self" = τ))

/-- CPU `c`'s idle, saved while a worker runs there: resumes after its
switch, on its own CPU. -/
def idleCtx (cx : Ctxt) (c : Nat) : Prop :=
  cx.pc = 10 ∧ cx.l "self" = c + 1 ∧ cx.l "me" = c ∧ cx.l "fresh" = 0

/-- The per-CPU clauses. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 58
  /-- `me` is this CPU except in a just-resumed context, before 30. -/
  me : ((1 ≤ c.pc ∧ c.pc ≤ 24) ∨ 31 ≤ c.pc) → c.l "me" = c.id
  self0 : c.pc ≤ 1 → c.l "self" = 0
  runKind : 2 ≤ c.pc → (run c = c.id + 1 ∨ isWorker (run c))
  idlePc : (5 ≤ c.pc ∧ c.pc ≤ 13) → run c = c.id + 1
  workPc : (14 ≤ c.pc ∧ c.pc ≤ 54) → isWorker (run c)
  fresh0 : ¬ (c.pc = 25 ∨ c.pc = 26 ∨ c.pc = 27 ∨ c.pc = 46 ∨ c.pc = 47) → c.l "fresh" = 0
  fresh1 : (c.pc = 26 ∨ c.pc = 27 ∨ c.pc = 46 ∨ c.pc = 47) → c.l "fresh" = 1
  fresh01 : c.l "fresh" = 0 ∨ c.l "fresh" = 1
  tWorker : (7 ≤ c.pc ∧ c.pc ≤ 9) → isWorker (c.l "t")
  uWorker : (40 ≤ c.pc ∧ c.pc ≤ 48) → isWorker (c.l "u")
  /-- What the save stores is the registers. -/
  rLoc : c.pc = 19 → c.l "r" = g "reg" c.id
  /-- What the load and the copy store is the area. -/
  aLoc : (c.pc = 53 ∨ (43 ≤ c.pc ∧ c.pc ≤ 48)) → c.l "a" = g "area" (run c)
  areaU : (44 ≤ c.pc ∧ c.pc ≤ 48) → g "area" (c.l "u") = g "area" (run c)
  valU : (45 ≤ c.pc ∧ c.pc ≤ 48) → g "val" (c.l "u") = g "area" (run c)
  prevSlot : c.pc = 24 → g "prev" c.id = run c
  prevWorker : (c.pc = 10 ∨ c.pc = 11) → isWorker (g "prev" c.id)
  pLoc : c.pc = 11 → c.l "p" = g "prev" c.id

structure Inv {n : Nat} (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  small : n ≤ NCPU
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  /-- `st` names the holder, and the holder holds. -/
  ownS : ∀ c τ, owns s.g (s.cpu c) τ → s.g "st" τ = ON + c.val
  stO : ∀ (c : Fin n) τ, s.g "st" τ = ON + c.val → owns s.g (s.cpu c) τ
  crS : ∀ c τ, creating (s.cpu c) τ → s.g "st" τ = MAKING
  crU : ∀ c c' τ, creating (s.cpu c) τ → creating (s.cpu c') τ → c = c'
  /-- Idle ids are never parked, made or held. -/
  stIdle : ∀ τ, ¬ isWorker τ → s.g "st" τ = FREE
  /-- The contexts a switch may load. -/
  prep : ∀ τ, s.g "st" τ = PARKED → prepared (s.ctx τ) τ
  prepO : ∀ c τ, claiming (s.cpu c) τ ∨ releasing s.g (s.cpu c) τ → prepared (s.ctx τ) τ
  ctxU : ∀ c, ((s.cpu c).pc = 47 ∨ (s.cpu c).pc = 48) →
           prepared (s.ctx ((s.cpu c).l "u")) ((s.cpu c).l "u")
  /-- While a worker runs on `c`, `c`'s idle is saved. -/
  idle : ∀ c : Fin n, isWorker (run (s.cpu c)) → idleCtx (s.ctx (c.val + 1)) c.val

variable {n : Nat} {s : Sys n}

/-! ## Facts simp needs -/

@[simp] theorem self_me : ("self" = "me") = False := by decide
@[simp] theorem self_fresh : ("self" = "fresh") = False := by decide
@[simp] theorem self_u : ("self" = "u") = False := by decide
@[simp] theorem self_t : ("self" = "t") = False := by decide
@[simp] theorem self_old : ("self" = "old") = False := by decide
@[simp] theorem self_p : ("self" = "p") = False := by decide
@[simp] theorem self_v : ("self" = "v") = False := by decide
@[simp] theorem self_r : ("self" = "r") = False := by decide
@[simp] theorem self_a : ("self" = "a") = False := by decide
@[simp] theorem self_op : ("self" = "op") = False := by decide
@[simp] theorem u_fresh : ("u" = "fresh") = False := by decide
@[simp] theorem u_self : ("u" = "self") = False := by decide
@[simp] theorem u_me : ("u" = "me") = False := by decide
@[simp] theorem u_op : ("u" = "op") = False := by decide
@[simp] theorem u_a : ("u" = "a") = False := by decide
@[simp] theorem u_old : ("u" = "old") = False := by decide
@[simp] theorem fresh_self : ("fresh" = "self") = False := by decide
@[simp] theorem fresh_u : ("fresh" = "u") = False := by decide
@[simp] theorem fresh_me : ("fresh" = "me") = False := by decide
@[simp] theorem fresh_op : ("fresh" = "op") = False := by decide
@[simp] theorem fresh_a : ("fresh" = "a") = False := by decide
@[simp] theorem fresh_old : ("fresh" = "old") = False := by decide
@[simp] theorem fresh_t : ("fresh" = "t") = False := by decide
@[simp] theorem fresh_v : ("fresh" = "v") = False := by decide
@[simp] theorem fresh_r : ("fresh" = "r") = False := by decide
@[simp] theorem fresh_p : ("fresh" = "p") = False := by decide
@[simp] theorem me_self : ("me" = "self") = False := by decide
@[simp] theorem me_fresh : ("me" = "fresh") = False := by decide
@[simp] theorem me_u : ("me" = "u") = False := by decide
@[simp] theorem me_t : ("me" = "t") = False := by decide
@[simp] theorem me_old : ("me" = "old") = False := by decide
@[simp] theorem me_p : ("me" = "p") = False := by decide
@[simp] theorem me_v : ("me" = "v") = False := by decide
@[simp] theorem me_r : ("me" = "r") = False := by decide
@[simp] theorem me_a : ("me" = "a") = False := by decide
@[simp] theorem me_op : ("me" = "op") = False := by decide
@[simp] theorem t_self : ("t" = "self") = False := by decide
@[simp] theorem t_me : ("t" = "me") = False := by decide
@[simp] theorem t_fresh : ("t" = "fresh") = False := by decide
@[simp] theorem t_old : ("t" = "old") = False := by decide
@[simp] theorem t_u : ("t" = "u") = False := by decide
@[simp] theorem old_t : ("old" = "t") = False := by decide
@[simp] theorem old_u : ("old" = "u") = False := by decide
@[simp] theorem old_self : ("old" = "self") = False := by decide
@[simp] theorem old_fresh : ("old" = "fresh") = False := by decide
@[simp] theorem old_me : ("old" = "me") = False := by decide
@[simp] theorem old_a : ("old" = "a") = False := by decide
@[simp] theorem p_self : ("p" = "self") = False := by decide
@[simp] theorem p_me : ("p" = "me") = False := by decide
@[simp] theorem p_fresh : ("p" = "fresh") = False := by decide
@[simp] theorem p_t : ("p" = "t") = False := by decide
@[simp] theorem p_u : ("p" = "u") = False := by decide
@[simp] theorem v_self : ("v" = "self") = False := by decide
@[simp] theorem v_me : ("v" = "me") = False := by decide
@[simp] theorem v_fresh : ("v" = "fresh") = False := by decide
@[simp] theorem v_u : ("v" = "u") = False := by decide
@[simp] theorem v_a : ("v" = "a") = False := by decide
@[simp] theorem v_r : ("v" = "r") = False := by decide
@[simp] theorem r_self : ("r" = "self") = False := by decide
@[simp] theorem r_me : ("r" = "me") = False := by decide
@[simp] theorem r_fresh : ("r" = "fresh") = False := by decide
@[simp] theorem r_u : ("r" = "u") = False := by decide
@[simp] theorem r_v : ("r" = "v") = False := by decide
@[simp] theorem a_self : ("a" = "self") = False := by decide
@[simp] theorem a_me : ("a" = "me") = False := by decide
@[simp] theorem a_fresh : ("a" = "fresh") = False := by decide
@[simp] theorem a_u : ("a" = "u") = False := by decide
@[simp] theorem a_v : ("a" = "v") = False := by decide
@[simp] theorem a_r : ("a" = "r") = False := by decide
@[simp] theorem op_self : ("op" = "self") = False := by decide
@[simp] theorem op_me : ("op" = "me") = False := by decide
@[simp] theorem op_fresh : ("op" = "fresh") = False := by decide
@[simp] theorem op_u : ("op" = "u") = False := by decide
@[simp] theorem op_a : ("op" = "a") = False := by decide
@[simp] theorem op_v : ("op" = "v") = False := by decide
@[simp] theorem op_r : ("op" = "r") = False := by decide
@[simp] theorem reg_area : ("reg" = "area") = False := by decide
@[simp] theorem reg_val : ("reg" = "val") = False := by decide
@[simp] theorem reg_st : ("reg" = "st") = False := by decide
@[simp] theorem reg_prev : ("reg" = "prev") = False := by decide
@[simp] theorem area_reg : ("area" = "reg") = False := by decide
@[simp] theorem area_val : ("area" = "val") = False := by decide
@[simp] theorem area_st : ("area" = "st") = False := by decide
@[simp] theorem area_prev : ("area" = "prev") = False := by decide
@[simp] theorem val_reg : ("val" = "reg") = False := by decide
@[simp] theorem val_area : ("val" = "area") = False := by decide
@[simp] theorem val_st : ("val" = "st") = False := by decide
@[simp] theorem val_prev : ("val" = "prev") = False := by decide
@[simp] theorem st_reg : ("st" = "reg") = False := by decide
@[simp] theorem st_area : ("st" = "area") = False := by decide
@[simp] theorem st_val : ("st" = "val") = False := by decide
@[simp] theorem st_prev : ("st" = "prev") = False := by decide
@[simp] theorem prev_reg : ("prev" = "reg") = False := by decide
@[simp] theorem prev_area : ("prev" = "area") = False := by decide
@[simp] theorem prev_val : ("prev" = "val") = False := by decide
@[simp] theorem prev_st : ("prev" = "st") = False := by decide

/-! ## Initial state -/

theorem inv_init (hn : n ≤ NCPU) : Inv (init0 n) where
  ids := fun _ => rfl
  small := hn
  cpu := fun c => by
    constructor <;> simp [init0, initAt, run, isWorker] <;> omega
  ownS := fun c τ h => by
    simp [init0, initAt, owns, running, claiming, releasing, run, isWorker, NCPU] at h; omega
  stO := fun c τ h => by
    simp [init0, initAt, ON, PARKED] at h; split at h <;> omega
  crS := fun c τ h => by simp [init0, initAt, creating] at h
  crU := fun c c' τ h _ => by simp [init0, initAt, creating] at h
  stIdle := fun τ h => by
    simp [init0, initAt, liveAtStart, isWorker, FREE] at h ⊢; omega
  prep := fun τ h => by
    simp [init0, initAt, PARKED] at h
    simp [init0, initAt, prepared, h]
  prepO := fun c τ h => by
    simp [init0, initAt, claiming, releasing] at h
  ctxU := fun c h => by simp [init0, initAt] at h
  idle := fun c h => by simp [init0, initAt, run, isWorker, NCPU] at h

/-! ## Preservation: the generic step -/

/-- CpuOK reads `g` only at this CPU's own `reg` and `prev` slots, at
the area of its running thread and, while creating, at the area and
ghost of its `u`. -/
theorem CpuOK.congr {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hreg : c.pc = 19 → g' "reg" c.id = g "reg" c.id)
    (hareaR : (c.pc = 53 ∨ (43 ≤ c.pc ∧ c.pc ≤ 48)) → g' "area" (run c) = g "area" (run c))
    (hareaU : (44 ≤ c.pc ∧ c.pc ≤ 48) → g' "area" (c.l "u") = g "area" (c.l "u"))
    (hvalU : (45 ≤ c.pc ∧ c.pc ≤ 48) → g' "val" (c.l "u") = g "val" (c.l "u"))
    (hprev : (c.pc = 10 ∨ c.pc = 11 ∨ c.pc = 24) → g' "prev" c.id = g "prev" c.id) :
    CpuOK g' c where
  pcMax := h.pcMax
  me := h.me
  self0 := h.self0
  runKind := h.runKind
  idlePc := h.idlePc
  workPc := h.workPc
  fresh0 := h.fresh0
  fresh1 := h.fresh1
  fresh01 := h.fresh01
  tWorker := h.tWorker
  uWorker := h.uWorker
  rLoc := fun hh => by rw [hreg hh]; exact h.rLoc hh
  aLoc := fun hh => by rw [hareaR hh]; exact h.aLoc hh
  areaU := fun hh => by rw [hareaU hh, hareaR (Or.inr ⟨by omega, hh.2⟩)]; exact h.areaU hh
  valU := fun hh => by rw [hvalU hh, hareaR (Or.inr ⟨by omega, hh.2⟩)]; exact h.valU hh
  prevSlot := fun hh => by rw [hprev (Or.inr (Or.inr hh))]; exact h.prevSlot hh
  prevWorker := fun hh => by
    rw [hprev (by rcases hh with hh | hh <;> simp [hh])]; exact h.prevWorker hh
  pLoc := fun hh => by rw [hprev (Or.inr (Or.inl hh))]; exact h.pLoc hh

/-- A store to another word, or to this word at another index,
leaves a CPU's clauses alone. -/
theorem CpuOK.congr_g {g : Store} {c : Cpu} (h : CpuOK g c) (name : String) (i v : Nat)
    (hreg : name = "reg" → i = c.id → c.pc ≠ 19)
    (hareaR : name = "area" → i = run c → ¬ (c.pc = 53 ∨ (43 ≤ c.pc ∧ c.pc ≤ 48)))
    (hareaU : name = "area" → i = c.l "u" → ¬ (44 ≤ c.pc ∧ c.pc ≤ 48))
    (hvalU : name = "val" → i = c.l "u" → ¬ (45 ≤ c.pc ∧ c.pc ≤ 48))
    (hprev : name = "prev" → i = c.id → ¬ (c.pc = 10 ∨ c.pc = 11 ∨ c.pc = 24)) :
    CpuOK (g.set name i v) c := by
  refine h.congr ?_ ?_ ?_ ?_ ?_
  · intro hh; simp only [Store.set_def]
    split
    · rename_i hc; exact absurd hh (hreg hc.1.symm hc.2.symm)
    · rfl
  · intro hh; simp only [Store.set_def]
    split
    · rename_i hc; exact absurd hh (hareaR hc.1.symm hc.2.symm)
    · rfl
  · intro hh; simp only [Store.set_def]
    split
    · rename_i hc; exact absurd hh (hareaU hc.1.symm hc.2.symm)
    · rfl
  · intro hh; simp only [Store.set_def]
    split
    · rename_i hc; exact absurd hh (hvalU hc.1.symm hc.2.symm)
    · rfl
  · intro hh; simp only [Store.set_def]
    split
    · rename_i hc; exact absurd hh (hprev hc.1.symm hc.2.symm)
    · rfl

theorem owns_pc {g : Store} {c : Cpu} {τ : Nat} (h : owns g c τ) :
    running c τ ∨ c.pc = 8 ∨ c.pc = 9 ∨ c.pc = 10 ∨ c.pc = 11 := by
  rcases h with h | h | h
  · exact Or.inl h
  · unfold claiming at h; omega
  · unfold releasing at h; omega

/-- A CPU running a worker holds it, and it alone. -/
theorem Inv.run_st (h : Inv s) (k : Fin n) (hw : isWorker (run (s.cpu k))) :
    s.g "st" (run (s.cpu k)) = ON + k.val :=
  h.ownS k _ (Or.inl ⟨rfl, hw⟩)

theorem Inv.ids_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  intro heq; rw [h.ids, h.ids] at heq; exact hck (Fin.ext heq)

/-- Two CPUs' running workers differ. -/
theorem Inv.run_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) (hc : isWorker (run (s.cpu c)))
    (hk : isWorker (run (s.cpu k))) : run (s.cpu c) ≠ run (s.cpu k) := by
  intro e
  have h1 := h.run_st c hc
  have h2 := h.run_st k hk
  rw [e] at h1; rw [h1] at h2
  exact hck (Fin.ext (by omega))

/-- A thread being created is nobody's running worker. -/
theorem Inv.cr_ne_run (h : Inv s) {c k : Fin n} {τ : Nat} (hc : creating (s.cpu c) τ)
    (hk : isWorker (run (s.cpu k))) : τ ≠ run (s.cpu k) := by
  intro e
  have h1 := h.crS c τ hc
  have h2 := h.run_st k hk
  rw [e] at h1; rw [h1] at h2; unfold MAKING ON at h2; omega

/-- A store by `k` to its own `reg` or `prev` slot, to the area or
ghost of its running worker, or to those of the thread it is
creating, is at an index no other CPU's clause reads. -/
theorem Inv.other_ok (h : Inv s) (k c : Fin n) (hck : c ≠ k) (name : String) (i v : Nat)
    (hi : (name = "reg" ∨ name = "prev") → i = (s.cpu k).id)
    (hi2 : (name = "area" ∨ name = "val") →
             (isWorker (run (s.cpu k)) ∧ i = run (s.cpu k)) ∨ creating (s.cpu k) i) :
    CpuOK (s.g.set name i v) (s.cpu c) := by
  have hc := h.cpu c
  refine hc.congr_g name i v ?_ ?_ ?_ ?_ ?_
  · intro hn hic _; exact h.ids_ne hck (hic.symm.trans (hi (Or.inl hn)))
  · intro hn hic hpc
    have hw : isWorker (run (s.cpu c)) := hc.workPc (by omega)
    rcases hi2 (Or.inl hn) with ⟨hwk, hik⟩ | hcr
    · exact h.run_ne hck hw hwk (hic ▸ hik)
    · exact h.cr_ne_run hcr hw hic
  · intro hn hic hpc
    have hcc : creating (s.cpu c) i := ⟨hic.symm, Or.inr ⟨by omega, hpc.2⟩⟩
    rcases hi2 (Or.inl hn) with ⟨hwk, hik⟩ | hcr
    · exact h.cr_ne_run hcc hwk hik
    · exact hck (h.crU c k i hcc hcr)
  · intro hn hic hpc
    have hcc : creating (s.cpu c) i := ⟨hic.symm, Or.inr ⟨by omega, hpc.2⟩⟩
    rcases hi2 (Or.inr hn) with ⟨hwk, hik⟩ | hcr
    · exact h.cr_ne_run hcc hwk hik
    · exact hck (h.crU c k i hcc hcr)
  · intro hn hic _; exact h.ids_ne hck (hic.symm.trans (hi (Or.inr hn)))

/-- A step that changes only CPU `k` and words no other CPU's clause
reads at the changed index preserves `Inv`, provided `k`'s roles are
unchanged and its own clauses hold afterwards. -/
theorem Inv.local (k : Fin n) (c' : Cpu) (g' : Store) (h : Inv s)
    (hid : c'.id = (s.cpu k).id)
    (hst : ∀ τ, g' "st" τ = s.g "st" τ)
    (hprev : ∀ i, i ≠ (s.cpu k).id → g' "prev" i = s.g "prev" i)
    (hrun : isWorker (run c') ∨ isWorker (run (s.cpu k)) → run c' = run (s.cpu k))
    (hcl : ∀ τ, claiming c' τ ↔ claiming (s.cpu k) τ)
    (hrel : ∀ τ, releasing g' c' τ ↔ releasing s.g (s.cpu k) τ)
    (hcr : ∀ τ, creating c' τ ↔ creating (s.cpu k) τ)
    (hk : CpuOK g' c')
    (hother : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (hU : (c'.pc = 47 ∨ c'.pc = 48) →
            ((s.cpu k).pc = 47 ∨ (s.cpu k).pc = 48) ∧ c'.l "u" = (s.cpu k).l "u") :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hrunning : ∀ τ, running c' τ ↔ running (s.cpu k) τ := fun τ => by
    unfold running
    constructor
    · rintro ⟨e, hw⟩; exact ⟨(hrun (Or.inl (e ▸ hw))).symm.trans e, hw⟩
    · rintro ⟨e, hw⟩; exact ⟨(hrun (Or.inr (e ▸ hw))).trans e, hw⟩
  have hown : ∀ τ, owns g' c' τ ↔ owns s.g (s.cpu k) τ := fun τ => by
    unfold owns; rw [hrunning, hcl, hrel]
  have hownO : ∀ c, c ≠ k → ∀ τ, owns g' (s.cpu c) τ ↔ owns s.g (s.cpu c) τ := fun c hck τ => by
    unfold owns releasing; rw [hprev _ (h.ids_ne hck)]
  refine ⟨?_, h.small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · subst hck; simp [upd_apply, hid, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c; by_cases hck : c = k
    · subst hck; simpa [upd_apply] using hk
    · simp [upd_apply, hck]; exact hother c hck
  · intro c τ ho; simp only [hst]; by_cases hck : c = k
    · subst hck; simp [upd_apply] at ho; exact h.ownS _ _ ((hown τ).1 ho)
    · simp [upd_apply, hck] at ho; exact h.ownS _ _ ((hownO c hck τ).1 ho)
  · intro c τ hτ; simp only [hst] at hτ
    have hc := h.stO c τ hτ
    by_cases hck : c = k
    · subst hck; simp [upd_apply]; exact (hown τ).2 hc
    · simp [upd_apply, hck]; exact (hownO c hck τ).2 hc
  · intro c τ hc; simp only [hst]; by_cases hck : c = k
    · subst hck; simp [upd_apply] at hc; exact h.crS _ _ ((hcr τ).1 hc)
    · simp [upd_apply, hck] at hc; exact h.crS _ _ hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · subst hck; simp [upd_apply, hck'] at h1 h2; exact h.crU _ _ τ ((hcr τ).1 h1) h2
    · subst hck'; simp [upd_apply, hck] at h1 h2; exact h.crU _ _ τ h1 ((hcr τ).1 h2)
    · simp [upd_apply, hck, hck'] at h1 h2; exact h.crU _ _ τ h1 h2
  · intro τ hτ; simp only [hst]; exact h.stIdle τ hτ
  · intro τ hτ; simp only [hst] at hτ; exact h.prep τ hτ
  · intro c τ hc; by_cases hck : c = k
    · subst hck; simp only [upd_apply, ite_true] at hc
      simp only [hcl, hrel] at hc; exact h.prepO _ _ hc
    · simp only [upd_apply, hck, ite_false] at hc
      unfold releasing at hc; rw [hprev _ (h.ids_ne hck)] at hc
      exact h.prepO _ _ hc
  · intro c hc; by_cases hck : c = k
    · subst hck; simp only [upd_apply, ite_true] at hc ⊢
      obtain ⟨hpc, hu⟩ := hU hc; rw [hu]; exact h.ctxU _ hpc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.ctxU _ hc
  · intro c hc; by_cases hck : c = k
    · subst hck; simp only [upd_apply, ite_true] at hc ⊢; rw [hrun (Or.inl hc)] at hc; exact h.idle _ hc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.idle _ hc

/-! ## Every step preserves Inv

`local_case` handles an instruction that changes only this CPU, or a
word at an index no other CPU reads: it computes the post-state,
applies `Inv.local` and closes the obligations from the per-CPU facts
at the known pc. The CAS, the publishes, the switches and the ctxinit
name their lemma. The macros refer to the theorem's `k` and `h`,
hence `hygiene false`. -/

set_option hygiene false in
macro "tstep " hp:ident : tactic =>
  `(tactic| step_simp $hp prog_eq)

-- The per-CPU facts of `k` at its pc, as plain hypotheses.
set_option hygiene false in
macro "k_facts " hp:ident : tactic =>
  `(tactic| (obtain ⟨hpcMax, hme, hself0, hrunKind, hidlePc, hworkPc, hfresh0, hfresh1, hfresh01, htW, huW, hrLoc, haLoc, hareaU, hvalU, hprevSlot, hprevW, hpLoc⟩ := h.cpu k
             have hidk := h.ids k
             have hsmall : n ≤ 2 := h.small
             have hkv := k.isLt
             simp only [$hp:ident, hidk, run, isWorker, NCPU] at hme hself0 hrunKind hidlePc hworkPc hfresh0 hfresh1 htW huW hrLoc haLoc hareaU hvalU hprevSlot hprevW hpLoc
             simp at hme hself0 hrunKind hidlePc hworkPc hfresh0 hfresh1 htW huW hrLoc haLoc hareaU hvalU hprevSlot hprevW hpLoc
             (try simp [hfresh0, hfresh1] at hrunKind hidlePc hworkPc haLoc hareaU hvalU hprevSlot)))

set_option hygiene false in
macro "ok_closer" : tactic =>
  `(tactic| (constructor <;> simp [*, upd_apply, run, isWorker, NCPU, PARKED, FREE, MAKING, ON, Store.set_def] <;> (try omega)))

set_option hygiene false in
macro "finish_local " hp:ident : tactic =>
  `(tactic| (refine Inv.local k _ _ h rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first
      | (intro _; rfl)
      | (intro _ _; rfl)
      | (intro τ; simp [claiming, releasing, creating, run, $hp:ident, upd_apply, Store.set_def, PARKED, FREE, *]; done)
      | (intro i hi; simp [Store.set_def, hi]; done)
      | (intro c hc; exact h.cpu c)
      | (intro c hc; refine h.other_ok k c hc _ _ _ ?_ ?_ <;> simp [creating, run, isWorker, NCPU, $hp:ident, *]; done)
      | (intro hh; simp [run, isWorker, NCPU, $hp:ident, upd_apply, *] at hh ⊢; done)
      | (intro hh; simp [run, isWorker, NCPU, $hp:ident, upd_apply, *] at hh ⊢; omega)
      | ok_closer))

set_option hygiene false in
macro "local_case " hp:ident : tactic =>
  `(tactic| (k_facts $hp; tstep $hp; finish_local $hp))

set_option hygiene false in
macro "branch_case " hp:ident hc:ident : tactic =>
  `(tactic| (k_facts $hp
             (try simp [$hc:ident] at hrunKind hidlePc hworkPc haLoc hareaU hvalU hprevSlot)
             tstep $hp; simp only [$hc:ident, beq_iff_eq, beq_self_eq_true,
                                               ↓reduceIte, ite_true, ite_false]
             finish_local $hp))

/-! ## The seven steps that change `st` or a context -/

theorem CpuOK.set_st {g : Store} {c : Cpu} (h : CpuOK g c) (i v : Nat) :
    CpuOK (g.set "st" i v) c :=
  h.congr_g "st" i v (by simp) (by simp) (by simp) (by simp) (by simp)

theorem owns_set_st {g : Store} {c : Cpu} (i v τ : Nat) :
    owns (g.set "st" i v) c τ ↔ owns g c τ := by
  unfold owns releasing; simp [Store.set_def]

theorem releasing_set_st {g : Store} {c : Cpu} (i v τ : Nat) :
    releasing (g.set "st" i v) c τ ↔ releasing g c τ := by
  unfold releasing; simp [Store.set_def]

/-- A worker id is no idle id. -/
theorem Inv.worker_ne_idle (h : Inv s) (c : Fin n) {τ : Nat} (hw : isWorker τ) : τ ≠ c.val + 1 := by
  have := h.small; have := c.isLt; unfold isWorker NCPU at *; omega

/-- The thread an idle is claiming or releasing is a worker. -/
theorem Inv.held_worker (h : Inv s) (c : Fin n) {τ : Nat}
    (hc : claiming (s.cpu c) τ ∨ releasing s.g (s.cpu c) τ) : isWorker τ := by
  have hk := h.cpu c
  rcases hc with ⟨ht, hpc⟩ | ⟨hpc, hpr⟩ | ⟨hpc, hpl⟩
  · rw [← ht]; exact hk.tWorker (by omega)
  · rw [← hpr]; exact hk.prevWorker (Or.inl hpc)
  · rw [← hpl, hk.pLoc hpc]; exact hk.prevWorker (Or.inr hpc)

-- `subst` on `c = k` eliminates `k`; this keeps `k` (HACKING.md).
macro "substk " h:ident : tactic =>
  `(tactic| (have hsymm := ($h).symm; subst hsymm))

/-- The claim (pc 7, `st[t]` was PARKED): `k` holds `t`. -/
theorem Inv.claim (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 7)
    (h1 : s.g "st" ((s.cpu k).l "t") = 1) :
    Inv { s with g := s.g.set "st" ((s.cpu k).l "t") ((s.cpu k).l "me" + 3),
                 cpu := upd s.cpu k { s.cpu k with pc := 7 + 1, l := upd (s.cpu k).l "old" 1 } } := by
  k_facts hp
  have hnoOwn : ∀ c, ¬ owns s.g (s.cpu c) ((s.cpu k).l "t") := fun c ho => by
    have := h.ownS c _ ho; rw [h1] at this; unfold ON at this; omega
  have hnoCr : ∀ c, ¬ creating (s.cpu c) ((s.cpu k).l "t") := fun c hc => by
    have := h.crS c _ hc; rw [h1] at this; unfold MAKING at this; omega
  have hkNone : ∀ τ, ¬ owns s.g (s.cpu k) τ := fun τ ho => by
    rcases owns_pc ho with ⟨hr, hw⟩ | hpc
    · unfold run at hr; simp [hp] at hr; unfold isWorker NCPU at hw; omega
    · omega
  refine ⟨?_, h.small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · substk hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c; by_cases hck : c = k
    · substk hck; simp only [upd_same]
      constructor <;> simp [*, upd_apply, run, isWorker, NCPU, Store.set_def] <;> (try omega)
    · simp [upd_apply, hck]; exact (h.cpu c).set_st _ _
  · intro c τ ho; by_cases hck : c = k
    · substk hck; simp only [upd_same] at ho
      rcases ho with ⟨hr, hw⟩ | ⟨ht, _⟩ | hr
      · unfold run at hr; simp [upd_apply] at hr; unfold isWorker NCPU at hw; omega
      · subst ht; simp [Store.set_def, hme, ON] <;> omega
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at ho
      rw [owns_set_st] at ho
      have hs := h.ownS c τ ho
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnoOwn c (e ▸ ho)
      simp [Store.set_def, hne]; exact hs
  · intro c τ hτ
    by_cases hτt : τ = (s.cpu k).l "t"
    · subst hτt
      simp only [Store.set_def, and_true, ite_true, hme] at hτ
      have hck : c = k := Fin.ext (by unfold ON at hτ; omega)
      substk hck; simp only [upd_same]
      exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, by simp [upd_apply, PARKED]⟩⟩)
    · simp only [Store.set_def, hτt, and_false, ite_false] at hτ
      have hc := h.stO c τ hτ
      have hck : c ≠ k := fun e => hkNone τ (e ▸ hc)
      simp only [upd_apply, hck, ite_false]; rw [owns_set_st]; exact hc
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc; unfold creating at hc; simp at hc
    · simp only [upd_apply, hck, ite_false] at hc
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnoCr c (e ▸ hc)
      simp [Store.set_def, hne]; exact h.crS c τ hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · substk hck; simp only [upd_same] at h1; unfold creating at h1; simp at h1
    · substk hck'; simp only [upd_same] at h2; unfold creating at h2; simp at h2
    · simp only [upd_apply, hck, hck', ite_false] at h1 h2; exact h.crU _ _ τ h1 h2
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by subst e; unfold isWorker NCPU at hτ; omega
    simp [Store.set_def, hne]; exact h.stIdle τ hτ
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by
      subst e; simp [Store.set_def, PARKED] at hτ <;> omega
    simp [Store.set_def, hne] at hτ; exact h.prep τ hτ
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      rcases hc with ⟨ht, _⟩ | hr
      · subst ht; exact h.prep _ h1
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at hc
      rw [releasing_set_st] at hc; exact h.prepO c τ hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp [upd_apply] at hc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.ctxU c hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      unfold run at hc; simp [upd_apply] at hc; unfold isWorker NCPU at hc; omega
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.idle c hc

/-- The idle's switch to the worker it claimed (pc 9). -/
theorem Inv.switchIdle (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 9) :
    Inv { s with ctx := upd s.ctx ((s.cpu k).l "self") { pc := 9 + 1, l := (s.cpu k).l },
                 cpu := upd s.cpu k { s.cpu k with
                   pc := (upd s.ctx ((s.cpu k).l "self") { pc := 9 + 1, l := (s.cpu k).l } ((s.cpu k).l "t")).pc,
                   l := (upd s.ctx ((s.cpu k).l "self") { pc := 9 + 1, l := (s.cpu k).l } ((s.cpu k).l "t")).l } } := by
  k_facts hp
  have hclm : claiming (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr hp⟩
  have hst := h.ownS k _ (Or.inr (Or.inl hclm))
  have hpre := h.prepO k _ (Or.inl hclm)
  have hne : (s.cpu k).l "t" ≠ (s.cpu k).l "self" := by rw [hidlePc]; omega
  have hidleFree : s.g "st" ((s.cpu k).l "self") = FREE :=
    h.stIdle _ (by rw [hidlePc]; unfold isWorker NCPU; omega)
  simp only [upd_ne _ _ _ _ hne]
  obtain ⟨hcpc, hcl⟩ := hpre
  have hrun' : run { s.cpu k with pc := (s.ctx ((s.cpu k).l "t")).pc, l := (s.ctx ((s.cpu k).l "t")).l } =
      (s.cpu k).l "t" := by
    unfold run; simp only [hcpc, RESUME]
    rcases hcl with ⟨hf, hu⟩ | ⟨hf, hs⟩ <;> simp [*]
  have hkNone : ∀ τ, ¬ running (s.cpu k) τ := fun τ ⟨hr, hw⟩ => by
    unfold run at hr; simp [hp] at hr; rw [← hr] at hw; unfold isWorker NCPU at hw; omega
  refine ⟨?_, h.small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · substk hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c; by_cases hck : c = k
    · substk hck; simp only [upd_same]
      constructor <;> simp [*, run, hcpc, RESUME, isWorker, NCPU] <;> (try omega)
      all_goals (try (rcases hcl with ⟨hf, hu⟩ | ⟨hf, hu⟩ <;> simp [hf, hu]))
      all_goals (try omega)
    · simp [upd_apply, hck]; exact h.cpu c
  · intro c τ ho; by_cases hck : c = k
    · substk hck; simp only [upd_same] at ho
      rcases ho with ⟨hr, _⟩ | ⟨_, hpc⟩ | hr
      · rw [hrun'] at hr; subst hr; exact hst
      · simp [hcpc, RESUME] at hpc
      · unfold releasing at hr; simp [hcpc, RESUME] at hr
    · simp only [upd_apply, hck, ite_false] at ho; exact h.ownS c τ ho
  · intro c τ hτ
    have hc := h.stO c τ hτ
    by_cases hck : c = k
    · substk hck; simp only [upd_same]
      rcases hc with hr | ⟨ht, _⟩ | hr
      · exact absurd hr (hkNone τ)
      · subst ht; exact Or.inl ⟨hrun', htW⟩
      · unfold releasing at hr; omega
    · simp only [upd_apply, hck, ite_false]; exact hc
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc; unfold creating at hc; simp [hcpc, RESUME] at hc
    · simp only [upd_apply, hck, ite_false] at hc; exact h.crS c τ hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · substk hck; simp only [upd_same] at h1; unfold creating at h1; simp [hcpc, RESUME] at h1
    · substk hck'; simp only [upd_same] at h2; unfold creating at h2; simp [hcpc, RESUME] at h2
    · simp only [upd_apply, hck, hck', ite_false] at h1 h2; exact h.crU _ _ τ h1 h2
  · exact h.stIdle
  · intro τ hτ
    have hne' : τ ≠ (s.cpu k).l "self" := fun e => by
      subst e; rw [hidleFree] at hτ; unfold FREE PARKED at hτ; omega
    simp only [upd_ne _ _ _ _ hne']; exact h.prep τ hτ
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      rcases hc with ⟨_, hpc⟩ | hr
      · simp [hcpc, RESUME] at hpc
      · unfold releasing at hr; simp [hcpc, RESUME] at hr
    · simp only [upd_apply, hck, ite_false] at hc
      have hw := h.held_worker c hc
      have hne' : τ ≠ (s.cpu k).l "self" := by rw [hidlePc]; exact h.worker_ne_idle k hw
      simp only [upd_ne _ _ _ _ hne']; exact h.prepO c τ hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp [upd_apply, hcpc, RESUME] at hc
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      have hw := (h.cpu c).uWorker ⟨by omega, by omega⟩
      have hne' : (s.cpu c).l "u" ≠ (s.cpu k).l "self" := by rw [hidlePc]; exact h.worker_ne_idle k hw
      simp only [upd_ne _ _ _ _ hne']; exact h.ctxU c hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp only [hidlePc, upd_same]
      exact ⟨rfl, hidlePc, hme, hfresh0⟩
    · have hne' : c.val + 1 ≠ (s.cpu k).l "self" := by
        rw [hidlePc]; intro e; exact hck (Fin.ext (by omega))
      simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hne'] at hc ⊢; exact h.idle c hc

/-- The publish after a worker's switch (pc 11): `prev` is parked. -/
theorem Inv.publish (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 11) :
    Inv { s with g := s.g.set "st" ((s.cpu k).l "p") 1,
                 cpu := upd s.cpu k { s.cpu k with pc := 11 + 1, l := upd (s.cpu k).l "_" (s.g "st" ((s.cpu k).l "p")) } } := by
  k_facts hp
  have hrel : releasing s.g (s.cpu k) ((s.cpu k).l "p") := Or.inr ⟨hp, rfl⟩
  have hst := h.ownS k _ (Or.inr (Or.inr hrel))
  have hpre := h.prepO k _ (Or.inr hrel)
  have hpw : isWorker ((s.cpu k).l "p") := by rw [hpLoc]; unfold isWorker NCPU; omega
  have hkNone : ∀ τ, ¬ running (s.cpu k) τ := fun τ ⟨hr, hw⟩ => by
    unfold run at hr; simp [hp] at hr; rw [← hr] at hw; unfold isWorker NCPU at hw; omega
  have honly : ∀ c, owns s.g (s.cpu c) ((s.cpu k).l "p") → c = k := fun c hc => by
    have := h.ownS c _ hc; rw [hst] at this; exact Fin.ext (by unfold ON at this; omega)
  refine ⟨?_, h.small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · substk hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c; by_cases hck : c = k
    · substk hck; simp only [upd_same]
      constructor <;> simp [*, upd_apply, run, isWorker, NCPU, Store.set_def] <;> (try omega)
    · simp [upd_apply, hck]; exact (h.cpu c).set_st _ _
  · intro c τ ho; by_cases hck : c = k
    · substk hck; simp only [upd_same] at ho
      rcases ho with ⟨hr, hw⟩ | ⟨_, hpc⟩ | hr
      · unfold run at hr; simp at hr; rw [← hr] at hw; unfold isWorker NCPU at hw; omega
      · simp at hpc
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at ho
      rw [owns_set_st] at ho
      have hne : τ ≠ (s.cpu k).l "p" := fun e => hck (honly c (e ▸ ho))
      simp [Store.set_def, hne]; exact h.ownS c τ ho
  · intro c τ hτ
    have hne : τ ≠ (s.cpu k).l "p" := fun e => by
      subst e; simp [Store.set_def, ON] at hτ; omega
    simp [Store.set_def, hne] at hτ
    have hc := h.stO c τ hτ
    have hck : c ≠ k := fun e => by
      subst e
      rcases hc with hr | ⟨_, hpc⟩ | ⟨hpc, _⟩ | ⟨_, hpl⟩
      · exact hkNone τ hr
      · omega
      · omega
      · exact hne hpl.symm
    simp only [upd_apply, hck, ite_false]; rw [owns_set_st]; exact hc
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc; unfold creating at hc; simp at hc
    · simp only [upd_apply, hck, ite_false] at hc
      have := h.crS c τ hc
      have hne : τ ≠ (s.cpu k).l "p" := fun e => by rw [e, hst] at this; unfold MAKING ON at this; omega
      simp [Store.set_def, hne]; exact this
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · substk hck; simp only [upd_same] at h1; unfold creating at h1; simp at h1
    · substk hck'; simp only [upd_same] at h2; unfold creating at h2; simp at h2
    · simp only [upd_apply, hck, hck', ite_false] at h1 h2; exact h.crU _ _ τ h1 h2
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "p" := fun e => by subst e; exact hτ hpw
    simp [Store.set_def, hne]; exact h.stIdle τ hτ
  · intro τ hτ
    by_cases hτp : τ = (s.cpu k).l "p"
    · subst hτp; exact hpre
    · simp [Store.set_def, hτp] at hτ; exact h.prep τ hτ
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      rcases hc with ⟨_, hpc⟩ | hr
      · simp at hpc
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at hc
      rw [releasing_set_st] at hc; exact h.prepO c τ hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp [upd_apply] at hc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.ctxU c hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      unfold run at hc; simp at hc; unfold isWorker NCPU at hc; omega
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.idle c hc

/-- A worker's switch to the idle (pc 24). -/
theorem Inv.switchPark (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 24) :
    Inv { s with ctx := upd s.ctx ((s.cpu k).l "self") { pc := 24 + 1, l := (s.cpu k).l },
                 cpu := upd s.cpu k { s.cpu k with
                   pc := (upd s.ctx ((s.cpu k).l "self") { pc := 24 + 1, l := (s.cpu k).l } ((s.cpu k).l "me" + 1)).pc,
                   l := (upd s.ctx ((s.cpu k).l "self") { pc := 24 + 1, l := (s.cpu k).l } ((s.cpu k).l "me" + 1)).l } } := by
  k_facts hp
  have hw : isWorker ((s.cpu k).l "self") := by unfold isWorker NCPU; omega
  have hrunk : run (s.cpu k) = (s.cpu k).l "self" := by unfold run; simp [hp]
  have hst : s.g "st" ((s.cpu k).l "self") = ON + k.val := by
    have := h.run_st k (by rw [hrunk]; exact hw)
    rwa [hrunk] at this
  have hidl := h.idle k (by rw [hrunk]; exact hw)
  obtain ⟨hipc, hiself, hime, hifresh⟩ := hidl
  rw [hme]
  have hne : k.val + 1 ≠ (s.cpu k).l "self" := by omega
  simp only [upd_ne _ _ _ _ hne]
  have hrun' : run { s.cpu k with pc := (s.ctx (k.val + 1)).pc, l := (s.ctx (k.val + 1)).l } = k.val + 1 := by
    unfold run; simp [hipc, hiself]
  have honly : ∀ c, owns s.g (s.cpu c) ((s.cpu k).l "self") → c = k := fun c hc => by
    have := h.ownS c _ hc; rw [hst] at this; exact Fin.ext (by unfold ON at this; omega)
  refine ⟨?_, h.small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · substk hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c; by_cases hck : c = k
    · substk hck; simp only [upd_same]
      constructor <;> simp [*, run, hipc, hiself, hime, hifresh, isWorker, NCPU] <;> (try omega)
    · simp [upd_apply, hck]; exact h.cpu c
  · intro c τ ho; by_cases hck : c = k
    · substk hck; simp only [upd_same] at ho
      rcases ho with ⟨hr, hw⟩ | ⟨_, hpc⟩ | ⟨_, hpr⟩ | ⟨hpc, _⟩
      · rw [hrun'] at hr; rw [← hr] at hw; unfold isWorker NCPU at hw; omega
      · simp [hipc] at hpc
      · dsimp only at hpr ⊢; subst hpr; rw [hidk, hprevSlot]; exact hst
      · simp [hipc] at hpc
    · simp only [upd_apply, hck, ite_false] at ho; exact h.ownS c τ ho
  · intro c τ hτ
    have hc := h.stO c τ hτ
    by_cases hck : c = k
    · substk hck; simp only [upd_same]
      rcases hc with ⟨hr, _⟩ | ⟨_, hpc⟩ | hr
      · rw [hrunk] at hr
        exact Or.inr (Or.inr (Or.inl ⟨hipc, by rw [hidk, hprevSlot]; exact hr⟩))
      · omega
      · unfold releasing at hr; omega
    · simp only [upd_apply, hck, ite_false]; exact hc
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc; unfold creating at hc; simp [hipc] at hc
    · simp only [upd_apply, hck, ite_false] at hc; exact h.crS c τ hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · substk hck; simp only [upd_same] at h1; unfold creating at h1; simp [hipc] at h1
    · substk hck'; simp only [upd_same] at h2; unfold creating at h2; simp [hipc] at h2
    · simp only [upd_apply, hck, hck', ite_false] at h1 h2; exact h.crU _ _ τ h1 h2
  · exact h.stIdle
  · intro τ hτ
    have hne' : τ ≠ (s.cpu k).l "self" := fun e => by
      subst e; rw [hst] at hτ; unfold ON PARKED at hτ; omega
    simp only [upd_ne _ _ _ _ hne']; exact h.prep τ hτ
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      rcases hc with ⟨_, hpc⟩ | ⟨_, hpr⟩ | ⟨hpc, _⟩
      · simp [hipc] at hpc
      · dsimp only at hpr; rw [hidk, hprevSlot] at hpr; subst hpr; simp only [upd_same]
        exact ⟨rfl, Or.inr ⟨hfresh0, rfl⟩⟩
      · simp [hipc] at hpc
    · simp only [upd_apply, hck, ite_false] at hc
      have hne' : τ ≠ (s.cpu k).l "self" := fun e => hck (honly c (e ▸ Or.inr hc))
      simp only [upd_ne _ _ _ _ hne']; exact h.prepO c τ hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp [upd_apply, hipc] at hc
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      have hcr : creating (s.cpu c) ((s.cpu c).l "u") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
      have hne' : (s.cpu c).l "u" ≠ (s.cpu k).l "self" := by
        have h1 := h.crS c _ hcr; intro e; rw [e, hst] at h1; unfold MAKING ON at h1; omega
      simp only [upd_ne _ _ _ _ hne']; exact h.ctxU c hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc; rw [hrun'] at hc
      unfold isWorker NCPU at hc; omega
    · have hne' : c.val + 1 ≠ (s.cpu k).l "self" := (h.worker_ne_idle c hw).symm
      simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hne'] at hc ⊢; exact h.idle c hc

/-- The claim of a free thread for a spawn (pc 40, `st[u]` was FREE). -/
theorem Inv.mkClaim (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 40)
    (h0 : s.g "st" ((s.cpu k).l "u") = 0) :
    Inv { s with g := s.g.set "st" ((s.cpu k).l "u") 2,
                 cpu := upd s.cpu k { s.cpu k with pc := 40 + 1, l := upd (s.cpu k).l "old" 0 } } := by
  k_facts hp
  have hnoOwn : ∀ c, ¬ owns s.g (s.cpu c) ((s.cpu k).l "u") := fun c ho => by
    have := h.ownS c _ ho; rw [h0] at this; unfold ON at this; omega
  have hnoCr : ∀ c, ¬ creating (s.cpu c) ((s.cpu k).l "u") := fun c hc => by
    have := h.crS c _ hc; rw [h0] at this; unfold MAKING at this; omega
  have hw : isWorker ((s.cpu k).l "self") := by unfold isWorker NCPU; omega
  have hrunk : run (s.cpu k) = (s.cpu k).l "self" := by unfold run; simp [hp]
  have hst : s.g "st" ((s.cpu k).l "self") = ON + k.val := by
    have := h.run_st k (by rw [hrunk]; exact hw)
    rwa [hrunk] at this
  have hus : (s.cpu k).l "self" ≠ (s.cpu k).l "u" := fun e => by
    rw [e, h0] at hst; unfold ON at hst; omega
  refine ⟨?_, h.small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · substk hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c; by_cases hck : c = k
    · substk hck; simp only [upd_same]
      constructor <;> simp [*, upd_apply, run, isWorker, NCPU, Store.set_def] <;> (try omega)
    · simp [upd_apply, hck]; exact (h.cpu c).set_st _ _
  · intro c τ ho; by_cases hck : c = k
    · substk hck; simp only [upd_same] at ho
      rcases ho with ⟨hr, _⟩ | ⟨_, hpc⟩ | hr
      · unfold run at hr; simp [upd_apply] at hr; subst hr; simp [Store.set_def, hus]; exact hst
      · simp at hpc
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at ho
      rw [owns_set_st] at ho
      have hne : τ ≠ (s.cpu k).l "u" := fun e => hnoOwn c (e ▸ ho)
      simp [Store.set_def, hne]; exact h.ownS c τ ho
  · intro c τ hτ
    have hne : τ ≠ (s.cpu k).l "u" := fun e => by subst e; simp [Store.set_def, ON] at hτ; omega
    simp [Store.set_def, hne] at hτ
    have hc := h.stO c τ hτ
    by_cases hck : c = k
    · substk hck; simp only [upd_same]; rw [owns_set_st]
      rcases hc with ⟨hr, hw⟩ | ⟨_, hpc⟩ | hr
      · exact Or.inl ⟨by rw [hrunk] at hr; unfold run; simp [upd_apply]; exact hr, hw⟩
      · omega
      · unfold releasing at hr; omega
    · simp only [upd_apply, hck, ite_false]; rw [owns_set_st]; exact hc
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      obtain ⟨hu, _⟩ := hc; simp [upd_apply] at hu; subst hu; simp [Store.set_def, MAKING]
    · simp only [upd_apply, hck, ite_false] at hc
      have hne : τ ≠ (s.cpu k).l "u" := fun e => hnoCr c (e ▸ hc)
      simp [Store.set_def, hne]; exact h.crS c τ hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · substk hck; simp only [upd_same, upd_apply, hck', ite_false] at h1 h2
      obtain ⟨hu, _⟩ := h1; simp [upd_apply] at hu; subst hu; exact absurd h2 (hnoCr c')
    · substk hck'; simp only [upd_same, upd_apply, hck, ite_false] at h1 h2
      obtain ⟨hu, _⟩ := h2; simp [upd_apply] at hu; subst hu; exact absurd h1 (hnoCr c)
    · simp only [upd_apply, hck, hck', ite_false] at h1 h2; exact h.crU _ _ τ h1 h2
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "u" := fun e => by subst e; unfold isWorker NCPU at hτ; omega
    simp [Store.set_def, hne]; exact h.stIdle τ hτ
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "u" := fun e => by subst e; simp [Store.set_def, PARKED] at hτ <;> omega
    simp [Store.set_def, hne] at hτ; exact h.prep τ hτ
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      rcases hc with ⟨_, hpc⟩ | hr
      · simp at hpc
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at hc
      rw [releasing_set_st] at hc; exact h.prepO c τ hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp [upd_apply] at hc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.ctxU c hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc ⊢
      apply h.idle k; rw [hrunk]; unfold run at hc; simpa [upd_apply] using hc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.idle c hc

/-- The new thread's context (pc 46). -/
theorem Inv.ctxinit (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 46) :
    Inv { s with ctx := upd s.ctx ((s.cpu k).l "u") { pc := 25, l := (s.cpu k).l },
                 cpu := upd s.cpu k { s.cpu k with pc := 46 + 1 } } := by
  k_facts hp
  have hcr : creating (s.cpu k) ((s.cpu k).l "u") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hst := h.crS k _ hcr
  have hrunk : run (s.cpu k) = (s.cpu k).l "self" := by unfold run; simp [hp]
  have hcrEq : ∀ τ, creating { s.cpu k with pc := 46 + 1 } τ ↔ creating (s.cpu k) τ := fun τ => by
    unfold creating; simp [hp]
  refine ⟨?_, h.small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · substk hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c; by_cases hck : c = k
    · substk hck; simp only [upd_same]
      constructor <;> simp [*, upd_apply, run, isWorker, NCPU, Store.set_def] <;> (try omega)
    · simp [upd_apply, hck]; exact h.cpu c
  · intro c τ ho; by_cases hck : c = k
    · substk hck; simp only [upd_same] at ho
      refine h.ownS k τ ?_
      unfold owns running claiming releasing run at ho ⊢; simp [hp] at ho ⊢; exact ho
    · simp only [upd_apply, hck, ite_false] at ho; exact h.ownS c τ ho
  · intro c τ hτ
    have hc := h.stO c τ hτ
    by_cases hck : c = k
    · substk hck; simp only [upd_same]
      unfold owns running claiming releasing run at hc ⊢; simp [hp] at hc ⊢; exact hc
    · simp only [upd_apply, hck, ite_false]; exact hc
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc; exact h.crS k τ ((hcrEq τ).1 hc)
    · simp only [upd_apply, hck, ite_false] at hc; exact h.crS c τ hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · substk hck; simp only [upd_same, upd_apply, hck', ite_false] at h1 h2
      exact h.crU k c' τ ((hcrEq τ).1 h1) h2
    · substk hck'; simp only [upd_same, upd_apply, hck, ite_false] at h1 h2
      exact h.crU c k τ h1 ((hcrEq τ).1 h2)
    · simp only [upd_apply, hck, hck', ite_false] at h1 h2; exact h.crU _ _ τ h1 h2
  · exact h.stIdle
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "u" := fun e => by subst e; rw [hst] at hτ; unfold MAKING PARKED at hτ; omega
    simp only [upd_ne _ _ _ _ hne]; exact h.prep τ hτ
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      rcases hc with ⟨_, hpc⟩ | hr
      · simp at hpc
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at hc
      have hne : τ ≠ (s.cpu k).l "u" := fun e => by
        have := h.ownS c τ (Or.inr hc); rw [e, hst] at this; unfold MAKING ON at this; omega
      simp only [upd_ne _ _ _ _ hne]; exact h.prepO c τ hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp only [upd_same]
      exact ⟨rfl, Or.inl ⟨hfresh1, rfl⟩⟩
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢
      have hcr' : creating (s.cpu c) ((s.cpu c).l "u") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
      have hne : (s.cpu c).l "u" ≠ (s.cpu k).l "u" := fun e => hck (h.crU c k _ hcr' (e ▸ hcr))
      simp only [upd_ne _ _ _ _ hne]; exact h.ctxU c hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc ⊢
      have hne : k.val + 1 ≠ (s.cpu k).l "u" := (h.worker_ne_idle k huW).symm
      simp only [upd_ne _ _ _ _ hne]; apply h.idle k
      rw [hrunk]; unfold run at hc; simpa using hc
    · have hne : c.val + 1 ≠ (s.cpu k).l "u" := (h.worker_ne_idle c huW).symm
      simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hne] at hc ⊢; exact h.idle c hc

/-- The publish of the new thread (pc 48): parked, with its context. -/
theorem Inv.publishU (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 48) :
    Inv { s with g := s.g.set "st" ((s.cpu k).l "u") 1,
                 cpu := upd s.cpu k { s.cpu k with pc := 48 + 1, l := upd (s.cpu k).l "_" (s.g "st" ((s.cpu k).l "u")) } } := by
  k_facts hp
  have hcr : creating (s.cpu k) ((s.cpu k).l "u") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hst := h.crS k _ hcr
  have hpre := h.ctxU k (Or.inr hp)
  have hw : isWorker ((s.cpu k).l "self") := by unfold isWorker NCPU; omega
  have hrunk : run (s.cpu k) = (s.cpu k).l "self" := by unfold run; simp [hp]
  have hsts : s.g "st" ((s.cpu k).l "self") = ON + k.val := by
    have := h.run_st k (by rw [hrunk]; exact hw)
    rwa [hrunk] at this
  have hus : (s.cpu k).l "self" ≠ (s.cpu k).l "u" := fun e => by
    rw [e, hst] at hsts; unfold ON MAKING at hsts; omega
  have hnoOwn : ∀ c, ¬ owns s.g (s.cpu c) ((s.cpu k).l "u") := fun c ho => by
    have := h.ownS c _ ho; rw [hst] at this; unfold ON MAKING at this; omega
  refine ⟨?_, h.small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · substk hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c; by_cases hck : c = k
    · substk hck; simp only [upd_same]
      constructor <;> simp [*, upd_apply, run, isWorker, NCPU, Store.set_def] <;> (try omega)
    · simp [upd_apply, hck]; exact (h.cpu c).set_st _ _
  · intro c τ ho; by_cases hck : c = k
    · substk hck; simp only [upd_same] at ho
      rcases ho with ⟨hr, _⟩ | ⟨_, hpc⟩ | hr
      · unfold run at hr; simp at hr; subst hr; simp [Store.set_def, hus]; exact hsts
      · simp at hpc
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at ho
      rw [owns_set_st] at ho
      have hne : τ ≠ (s.cpu k).l "u" := fun e => hnoOwn c (e ▸ ho)
      simp [Store.set_def, hne]; exact h.ownS c τ ho
  · intro c τ hτ
    have hne : τ ≠ (s.cpu k).l "u" := fun e => by subst e; simp [Store.set_def, ON] at hτ; omega
    simp [Store.set_def, hne] at hτ
    have hc := h.stO c τ hτ
    by_cases hck : c = k
    · substk hck; simp only [upd_same]; rw [owns_set_st]
      rcases hc with ⟨hr, hw⟩ | ⟨_, hpc⟩ | hr
      · exact Or.inl ⟨by rw [hrunk] at hr; unfold run; simpa using hr, hw⟩
      · omega
      · unfold releasing at hr; omega
    · simp only [upd_apply, hck, ite_false]; rw [owns_set_st]; exact hc
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc; unfold creating at hc; simp at hc
    · simp only [upd_apply, hck, ite_false] at hc
      have hne : τ ≠ (s.cpu k).l "u" := fun e => hck (h.crU c k _ hc (e ▸ hcr))
      simp [Store.set_def, hne]; exact h.crS c τ hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · substk hck; simp only [upd_same] at h1; unfold creating at h1; simp at h1
    · substk hck'; simp only [upd_same] at h2; unfold creating at h2; simp at h2
    · simp only [upd_apply, hck, hck', ite_false] at h1 h2; exact h.crU _ _ τ h1 h2
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "u" := fun e => by subst e; exact hτ huW
    simp [Store.set_def, hne]; exact h.stIdle τ hτ
  · intro τ hτ
    by_cases hτu : τ = (s.cpu k).l "u"
    · subst hτu; exact hpre
    · simp [Store.set_def, hτu] at hτ; exact h.prep τ hτ
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      rcases hc with ⟨_, hpc⟩ | hr
      · simp at hpc
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at hc
      rw [releasing_set_st] at hc; exact h.prepO c τ hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp [upd_apply] at hc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.ctxU c hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc ⊢
      apply h.idle k; rw [hrunk]; unfold run at hc; simpa using hc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.idle c hc

/-- The reap (pc 57, `st[t]` was PARKED): `t` is free. -/
theorem Inv.reap (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 57)
    (h1 : s.g "st" ((s.cpu k).l "t") = 1) :
    Inv { s with g := s.g.set "st" ((s.cpu k).l "t") 0,
                 cpu := upd s.cpu k { s.cpu k with pc := 57 + 1, l := upd (s.cpu k).l "old" 1 } } := by
  k_facts hp
  have hnoOwn : ∀ c, ¬ owns s.g (s.cpu c) ((s.cpu k).l "t") := fun c ho => by
    have := h.ownS c _ ho; rw [h1] at this; unfold ON at this; omega
  have hnoCr : ∀ c, ¬ creating (s.cpu c) ((s.cpu k).l "t") := fun c hc => by
    have := h.crS c _ hc; rw [h1] at this; unfold MAKING at this; omega
  have hrunk : run { s.cpu k with pc := 57 + 1, l := upd (s.cpu k).l "old" 1 } = run (s.cpu k) := by
    unfold run; simp [hp, upd_apply]
  refine ⟨?_, h.small, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; by_cases hck : c = k
    · substk hck; simp [upd_apply, h.ids]
    · simp [upd_apply, hck, h.ids]
  · intro c; by_cases hck : c = k
    · substk hck; simp only [upd_same]
      constructor <;> simp [*, upd_apply, run, isWorker, NCPU, Store.set_def] <;> (try omega)
    · simp [upd_apply, hck]; exact (h.cpu c).set_st _ _
  · intro c τ ho; by_cases hck : c = k
    · substk hck; simp only [upd_same] at ho
      rcases ho with ⟨hr, hw⟩ | ⟨_, hpc⟩ | hr
      · rw [hrunk] at hr
        have ho' : owns s.g (s.cpu k) τ := Or.inl ⟨hr, hw⟩
        have hne : τ ≠ (s.cpu k).l "t" := fun e => hnoOwn k (e ▸ ho')
        simp [Store.set_def, hne]; exact h.ownS k τ ho'
      · simp at hpc
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at ho
      rw [owns_set_st] at ho
      have hs := h.ownS c τ ho
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnoOwn c (e ▸ ho)
      simp [Store.set_def, hne]; exact hs
  · intro c τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by
      subst e; simp [Store.set_def, ON] at hτ; omega
    simp only [Store.set_def, hne, and_false, ite_false] at hτ
    have hc := h.stO c τ hτ
    by_cases hck : c = k
    · substk hck; simp only [upd_same]; rw [owns_set_st]
      rcases hc with ⟨hr, hw⟩ | ⟨_, hpc⟩ | hr
      · exact Or.inl ⟨hrunk.trans hr, hw⟩
      · omega
      · unfold releasing at hr; omega
    · simp only [upd_apply, hck, ite_false]; rw [owns_set_st]; exact hc
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc; unfold creating at hc; simp at hc
    · simp only [upd_apply, hck, ite_false] at hc
      have hne : τ ≠ (s.cpu k).l "t" := fun e => hnoCr c (e ▸ hc)
      simp [Store.set_def, hne]; exact h.crS c τ hc
  · intro c c' τ h1 h2
    by_cases hck : c = k <;> by_cases hck' : c' = k
    · exact hck.trans hck'.symm
    · substk hck; simp only [upd_same] at h1; unfold creating at h1; simp at h1
    · substk hck'; simp only [upd_same] at h2; unfold creating at h2; simp at h2
    · simp only [upd_apply, hck, hck', ite_false] at h1 h2; exact h.crU _ _ τ h1 h2
  · intro τ hτ
    by_cases hτt : τ = (s.cpu k).l "t"
    · subst hτt; simp [Store.set_def, FREE]
    · simp [Store.set_def, hτt]; exact h.stIdle τ hτ
  · intro τ hτ
    have hne : τ ≠ (s.cpu k).l "t" := fun e => by
      subst e; simp [Store.set_def, PARKED] at hτ
    simp [Store.set_def, hne] at hτ; exact h.prep τ hτ
  · intro c τ hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc
      rcases hc with ⟨_, hpc⟩ | hr
      · simp at hpc
      · unfold releasing at hr; simp at hr
    · simp only [upd_apply, hck, ite_false] at hc
      rw [releasing_set_st] at hc; exact h.prepO c τ hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp [upd_apply] at hc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.ctxU c hc
  · intro c hc; by_cases hck : c = k
    · substk hck; simp only [upd_same] at hc ⊢
      rw [hrunk] at hc; exact h.idle k hc
    · simp only [upd_apply, hck, ite_false] at hc ⊢; exact h.idle c hc

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 59 with hp
  · local_case hp                                  -- 0  me = cpu
  · local_case hp                                  -- 1  self = cpu + 1
  · local_case hp                                  -- 2  fresh = 0
  · local_case hp                                  -- 3  loop
  · by_cases hd : (s.cpu k).l "self" = (s.cpu k).l "me" + 1   -- 4 dispatch
    · branch_case hp hd
    · branch_case hp hd
  · local_case hp                                  -- 5  choose t
  · local_case hp                                  -- 6  t = t + NCPU + 1
  · by_cases h1 : s.g "st" ((s.cpu k).l "t") = 1   -- 7  claim
    · tstep hp; simp only [h1, ite_true]; exact Inv.claim k h hp h1
    · k_facts hp; tstep hp; simp only [h1, ite_false]; finish_local hp
  · by_cases hold : (s.cpu k).l "old" = 1           -- 8  branch on the claim
    · branch_case hp hold
    · branch_case hp hold
  · tstep hp; exact Inv.switchIdle k h hp           -- 9  switch to the worker
  · local_case hp                                  -- 10 load p
  · tstep hp; exact Inv.publish k h hp              -- 11 publish parked
  · local_case hp                                  -- 12 jmp
  · local_case hp                                  -- 13 jmp
  · local_case hp                                  -- 14 choose v
  · local_case hp                                  -- 15 reg[me] = v
  · local_case hp                                  -- 16 val[self] = v
  · local_case hp                                  -- 17 enter
  · local_case hp                                  -- 18 load r
  · local_case hp                                  -- 19 area[self] = r
  · local_case hp                                  -- 20 sti
  · local_case hp                                  -- 21 choose op
  · by_cases hop : (s.cpu k).l "op" = 2             -- 22 branch on op
    · branch_case hp hop
    · branch_case hp hop
  · local_case hp                                  -- 23 prev[me] = self
  · tstep hp; exact Inv.switchPark k h hp           -- 24 switch to the idle
  · by_cases hf : (s.cpu k).l "fresh" = 1           -- 25 resume: fresh?
    · branch_case hp hf
    · branch_case hp hf
  · local_case hp                                  -- 26 self = u
  · local_case hp                                  -- 27 fresh = 0
  · local_case hp                                  -- 28 op = 0
  · local_case hp                                  -- 29 jmp
  · local_case hp                                  -- 30 me = cpu
  · local_case hp                                  -- 31 jmp
  · by_cases hop : (s.cpu k).l "op" = 1             -- 32 branch on op
    · branch_case hp hop
    · branch_case hp hop
  · local_case hp                                  -- 33 choose v
  · local_case hp                                  -- 34 area[self] = v
  · local_case hp                                  -- 35 val[self] = v
  · local_case hp                                  -- 36 jmp
  · by_cases hop : (s.cpu k).l "op" = 3             -- 37 branch on op
    · branch_case hp hop
    · branch_case hp hop
  · local_case hp                                  -- 38 choose u
  · local_case hp                                  -- 39 u = u + NCPU + 1
  · by_cases h0 : s.g "st" ((s.cpu k).l "u") = 0   -- 40 claim a free thread
    · tstep hp; simp only [h0, ite_true]; exact Inv.mkClaim k h hp h0
    · k_facts hp; tstep hp; simp only [h0, ite_false]; finish_local hp
  · by_cases hold : (s.cpu k).l "old" = 0           -- 41 branch on the claim
    · branch_case hp hold
    · branch_case hp hold
  · local_case hp                                  -- 42 load a
  · local_case hp                                  -- 43 area[u] = a
  · local_case hp                                  -- 44 val[u] = a
  · local_case hp                                  -- 45 fresh = 1
  · tstep hp; exact Inv.ctxinit k h hp              -- 46 ctxinit
  · local_case hp                                  -- 47 fresh = 0
  · tstep hp; exact Inv.publishU k h hp             -- 48 publish the new thread
  · local_case hp                                  -- 49 jmp
  · local_case hp                                  -- 50 jmp
  · local_case hp                                  -- 51 cli
  · local_case hp                                  -- 52 load a
  · local_case hp                                  -- 53 reg[me] = a
  · local_case hp                                  -- 54 leave
  · local_case hp                                  -- 55 choose t
  · local_case hp                                  -- 56 t = t + NCPU + 1
  · by_cases h1 : s.g "st" ((s.cpu k).l "t") = 1   -- 57 reap
    · tstep hp; simp only [h1, ite_true]; exact Inv.reap k h hp h1
    · k_facts hp; tstep hp; simp only [h1, ite_false]; finish_local hp
  · local_case hp                                  -- 58 loop
  · step_halted prog prog_eq h (s.cpu k).pc        -- off the end

/-! ## The abstraction to the machine

A thread's phase is read off `st` and, when it is on a CPU, that CPU's
pc: unsaved from the enter to the save, loaded from the load to the
leave, in the kernel saved from the save to the load and in the idle's
claim and publish windows, in ring 3 otherwise. The value at a pc
where no thread is held (the idle's other pcs, the init) is never
read. `W` is the one instruction between a store of `reg` or `area`
and the ghost store of `val` that follows it, where the machine's
`val` is the local `v` about to be stored. -/

def UNSAVED (pc : Nat) : Prop := pc = 18 ∨ pc = 19
def LOADED (pc : Nat) : Prop := pc = 54
def KSAVED (pc : Nat) : Prop := (8 ≤ pc ∧ pc ≤ 11) ∨ (20 ≤ pc ∧ pc ≤ 53)
def W (pc : Nat) : Prop := pc = 16 ∨ pc = 35

instance : DecidablePred UNSAVED := fun pc => by unfold UNSAVED; infer_instance
instance : DecidablePred LOADED := fun pc => by unfold LOADED; infer_instance
instance : DecidablePred KSAVED := fun pc => by unfold KSAVED; infer_instance
instance : DecidablePred W := fun pc => by unfold W; infer_instance

def phaseAt (pc c : Nat) : Fpu.Phase Nat :=
  if UNSAVED pc then .kernel false (some c)
  else if LOADED pc then .loaded c
  else if KSAVED pc then .kernel true (some c)
  else .user c

theorem phaseAt_cpu (pc c : Nat) : (phaseAt pc c).cpu = some c := by
  unfold phaseAt; split <;> (try split) <;> (try split) <;> rfl

/-- A thread with `st` FREE or MAKING: the machine reads its area and
ghost as 0 (a spawn writes them before it publishes). -/
def freeSt (x : Nat) : Prop := x = FREE ∨ x = MAKING
instance : DecidablePred freeSt := fun x => by unfold freeSt; infer_instance

/-- The CPU a thread with `st = ON + c` is on. -/
def cpuOf (s : Sys n) (τ : Nat) : Option (Fin n) :=
  if h : ON ≤ s.g "st" τ ∧ s.g "st" τ - ON < n then some ⟨s.g "st" τ - ON, h.2⟩ else none

def absPhase (P : Nat → Nat → Fpu.Phase Nat) (s : Sys n) (τ : Nat) : Fpu.Phase Nat :=
  if s.g "st" τ = PARKED then .kernel true none
  else match cpuOf s τ with
    | some c => P (s.cpu c).pc c.val
    | none => .free

def absArea (s : Sys n) (τ : Nat) : Nat := if freeSt (s.g "st" τ) then 0 else s.g "area" τ

def absVal (s : Sys n) (τ : Nat) : Nat :=
  if freeSt (s.g "st" τ) then 0
  else match cpuOf s τ with
    | some c => if W (s.cpu c).pc then (s.cpu c).l "v" else s.g "val" τ
    | none => s.g "val" τ

/-- The machine's state read off the program's, with `P` the phase a
held thread has at its CPU's pc. -/
def absP (P : Nat → Nat → Fpu.Phase Nat) (s : Sys n) : Fpu.St Nat Nat Nat :=
  { reg := fun c => s.g "reg" c, area := absArea s, phase := absPhase P s, val := absVal s }

def abs (s : Sys n) : Fpu.St Nat Nat Nat := absP phaseAt s

theorem st_ext {a b : Fpu.St Nat Nat Nat} (h1 : a.reg = b.reg) (h2 : a.area = b.area)
    (h3 : a.phase = b.phase) (h4 : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

theorem cpuOf_on {τ : Nat} {k : Fin n} (hst : s.g "st" τ = ON + k.val) : cpuOf s τ = some k := by
  unfold cpuOf
  split
  · congr 1; exact Fin.ext (by show s.g "st" τ - ON = k.val; rw [hst]; omega)
  · rename_i h1; exfalso; apply h1; rw [hst]; exact ⟨by omega, by have := k.isLt; omega⟩

theorem cpuOf_lt {τ : Nat} (hst : s.g "st" τ < ON) : cpuOf s τ = none := by
  unfold cpuOf
  split
  · rename_i h1; omega
  · rfl

theorem cpuOf_congr {s s' : Sys n} (τ : Nat) (hst : s'.g "st" τ = s.g "st" τ) : cpuOf s' τ = cpuOf s τ := by
  unfold cpuOf; simp only [hst]

theorem on_not_free {τ : Nat} {k : Fin n} (hst : s.g "st" τ = ON + k.val) : ¬ freeSt (s.g "st" τ) := by
  rw [hst]; unfold freeSt FREE MAKING ON; omega

theorem parked_not_free {τ : Nat} (hst : s.g "st" τ = PARKED) : ¬ freeSt (s.g "st" τ) := by
  rw [hst]; decide

theorem on_ne_parked {τ : Nat} {k : Fin n} (hst : s.g "st" τ = ON + k.val) : ¬ (s.g "st" τ = PARKED) := by
  rw [hst]; unfold ON PARKED; omega

theorem absPhase_on (P) {τ : Nat} {k : Fin n} (hst : s.g "st" τ = ON + k.val) :
    absPhase P s τ = P (s.cpu k).pc k.val := by
  unfold absPhase; rw [cpuOf_on hst]; simp only [on_ne_parked hst, ite_false]

theorem absPhase_parked (P) {τ : Nat} (hst : s.g "st" τ = PARKED) :
    absPhase P s τ = .kernel true none := by
  unfold absPhase; simp only [hst, ite_true]

theorem absPhase_free (P) {τ : Nat} (hst : freeSt (s.g "st" τ)) : absPhase P s τ = .free := by
  unfold absPhase
  rcases hst with hst | hst <;> rw [cpuOf_lt (by rw [hst]; decide)] <;> simp [hst, FREE, MAKING, PARKED]

theorem absArea_held {τ : Nat} (hst : ¬ freeSt (s.g "st" τ)) : absArea s τ = s.g "area" τ := by
  unfold absArea; simp only [hst, ite_false]

theorem absArea_free {τ : Nat} (hst : freeSt (s.g "st" τ)) : absArea s τ = 0 := by
  unfold absArea; simp only [hst, ite_true]

theorem absVal_on {τ : Nat} {k : Fin n} (hst : s.g "st" τ = ON + k.val) :
    absVal s τ = if W (s.cpu k).pc then (s.cpu k).l "v" else s.g "val" τ := by
  unfold absVal; rw [cpuOf_on hst]; simp only [on_not_free hst, ite_false]

theorem absVal_parked {τ : Nat} (hst : s.g "st" τ = PARKED) : absVal s τ = s.g "val" τ := by
  unfold absVal; rw [cpuOf_lt (by rw [hst]; decide)]; simp only [parked_not_free hst, ite_false]

theorem absVal_free {τ : Nat} (hst : freeSt (s.g "st" τ)) : absVal s τ = 0 := by
  unfold absVal; simp only [hst, ite_true]

/-- Which thread a CPU's pc speaks for: the one with `st = ON + k`,
which under `Inv` is its running worker (at a worker pc) or the
thread it is claiming or releasing. -/
theorem Inv.held (h : Inv s) (k : Fin n) {τ : Nat} (hst : s.g "st" τ = ON + k.val) :
    owns s.g (s.cpu k) τ := h.stO k τ hst

theorem Inv.held_run (h : Inv s) (k : Fin n) {τ : Nat} (hst : s.g "st" τ = ON + k.val)
    (hpc : 14 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 58) : τ = run (s.cpu k) := by
  rcases owns_pc (h.held k hst) with ⟨hr, _⟩ | hpc'
  · exact hr.symm
  · omega

/-! ## The simulation

Each step of the program is a step of `Fpu.Step False` on `abs`, or
leaves `abs` unchanged. The lemmas are stated over a post-state `s'`
given by equations, so the rewrites are syntactic. The per-thread
lemmas `*_other` say a thread sees only its own CPU. -/

theorem absPhase_other (P) {s' : Sys n} (τ : Nat) (hst : s'.g "st" τ = s.g "st" τ)
    (hcpu : ∀ c : Fin n, s.g "st" τ = ON + c.val → P (s'.cpu c).pc c.val = P (s.cpu c).pc c.val) :
    absPhase P s' τ = absPhase P s τ := by
  unfold absPhase; rw [cpuOf_congr τ hst, hst]
  split
  · rfl
  · split
    · rename_i c hc
      have hsc : s.g "st" τ = ON + c.val := by
        unfold cpuOf at hc; split at hc
        · cases hc; simp; omega
        · cases hc
      exact hcpu c hsc
    · rfl

theorem absVal_other {s' : Sys n} (τ : Nat) (hst : s'.g "st" τ = s.g "st" τ)
    (hval : s'.g "val" τ = s.g "val" τ)
    (hcpu : ∀ c : Fin n, s.g "st" τ = ON + c.val →
      (W (s'.cpu c).pc ↔ W (s.cpu c).pc) ∧ (W (s.cpu c).pc → (s'.cpu c).l "v" = (s.cpu c).l "v")) :
    absVal s' τ = absVal s τ := by
  unfold absVal; rw [cpuOf_congr τ hst, hst, hval]
  split
  · rfl
  · split
    · rename_i c hc
      have hsc : s.g "st" τ = ON + c.val := by
        unfold cpuOf at hc; split at hc
        · cases hc; simp; omega
        · cases hc
      obtain ⟨hw, hv⟩ := hcpu c hsc
      by_cases hW : W (s.cpu c).pc
      · have hW' := hw.2 hW; simp only [hW, hW', ite_true]; exact hv hW
      · have hW' : ¬ W (s'.cpu c).pc := fun e => hW (hw.1 e)
        simp only [hW, hW', ite_false]
    · rfl

theorem absArea_other {s' : Sys n} (τ : Nat) (hst : s'.g "st" τ = s.g "st" τ)
    (harea : s'.g "area" τ = s.g "area" τ) : absArea s' τ = absArea s τ := by
  unfold absArea; rw [hst, harea]

theorem abs_congr {s' : Sys n}
    (hreg : ∀ i, s'.g "reg" i = s.g "reg" i) (harea : ∀ i, s'.g "area" i = s.g "area" i)
    (hval : ∀ i, s'.g "val" i = s.g "val" i) (hst : ∀ i, s'.g "st" i = s.g "st" i)
    (hcpu : ∀ k : Fin n, (∃ τ, s.g "st" τ = ON + k.val) →
      phaseAt (s'.cpu k).pc k.val = phaseAt (s.cpu k).pc k.val ∧
      (W (s'.cpu k).pc ↔ W (s.cpu k).pc) ∧ (W (s.cpu k).pc → (s'.cpu k).l "v" = (s.cpu k).l "v")) :
    abs s' = abs s :=
  st_ext (funext hreg) (funext fun τ => absArea_other τ (hst τ) (harea τ))
    (funext fun τ => absPhase_other phaseAt τ (hst τ) (fun c hc => (hcpu c ⟨τ, hc⟩).1))
    (funext fun τ => absVal_other τ (hst τ) (hval τ) (fun c hc => (hcpu c ⟨τ, hc⟩).2))

/-- A step on `k` that leaves the four words alone stutters when `k`'s
new pc is in the same phase class and outside `W`. -/
theorem abs_local (k : Fin n) {s' : Sys n} (c' : Cpu) (hc : s'.cpu = upd s.cpu k c')
    (hreg : ∀ i, s'.g "reg" i = s.g "reg" i) (harea : ∀ i, s'.g "area" i = s.g "area" i)
    (hval : ∀ i, s'.g "val" i = s.g "val" i) (hst : ∀ i, s'.g "st" i = s.g "st" i)
    (hk : (∃ τ, s.g "st" τ = ON + k.val) →
      phaseAt c'.pc k.val = phaseAt (s.cpu k).pc k.val ∧
      (W c'.pc ↔ W (s.cpu k).pc) ∧ (W (s.cpu k).pc → c'.l "v" = (s.cpu k).l "v")) :
    abs s' = abs s := by
  refine abs_congr hreg harea hval hst ?_
  intro c hcc; rw [hc]; by_cases hck : c = k
  · substk hck; simp only [upd_same]; exact hk hcc
  · simp [upd_ne _ _ _ _ hck]

/-- At a worker pc, `k`'s running worker is the one thread with
`st = ON + k`. -/
theorem Inv.worker_at (h : Inv s) (k : Fin n) (hpc : 14 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 54) :
    isWorker (run (s.cpu k)) ∧ s.g "st" (run (s.cpu k)) = ON + k.val ∧
      ∀ τ, s.g "st" τ = ON + k.val → τ = run (s.cpu k) := by
  have hw := (h.cpu k).workPc hpc
  exact ⟨hw, h.run_st k hw, fun τ hτ => h.held_run k hτ ⟨hpc.1, by omega⟩⟩

/-- At an idle pc below the claim, `k` holds nothing. -/
theorem Inv.idle_none (h : Inv s) (k : Fin n) (hpc : 5 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 13)
    (hcl : ¬ ((s.cpu k).pc = 8 ∧ (s.cpu k).l "old" = PARKED)) (h9 : (s.cpu k).pc ≠ 9)
    (hrel : (s.cpu k).pc ≠ 10 ∧ (s.cpu k).pc ≠ 11) : ∀ τ, s.g "st" τ ≠ ON + k.val := by
  intro τ hτ
  rcases h.held k hτ with ⟨hr, hw⟩ | ⟨_, hpc'⟩ | hr
  · have := (h.cpu k).idlePc hpc; rw [← hr, this, h.ids] at hw; exact h.worker_ne_idle k hw rfl
  · rcases hpc' with hpc' | hpc'
    · exact hcl hpc'
    · exact h9 hpc'
  · unfold releasing at hr; omega

/-- A step on `k` at a worker pc that changes nothing but `k`'s pc:
the phase of `k`'s worker becomes the new pc's. -/
theorem abs_phase_step (k : Fin n) (h : Inv s) {s' : Sys n} (c' : Cpu)
    (hs' : s' = { s with cpu := upd s.cpu k c' })
    (hpc : 14 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 54)
    (hw0 : ¬ W (s.cpu k).pc) (hw1 : ¬ W c'.pc) :
    abs s' = { abs s with phase := Fpu.upd (abs s).phase (run (s.cpu k)) (phaseAt c'.pc k.val) } := by
  have hg : s'.g = s.g := by rw [hs']
  have hc : s'.cpu = upd s.cpu k c' := by rw [hs']
  obtain ⟨hw, hst, huniq⟩ := h.worker_at k hpc
  have hst2 : s'.g "st" (run (s.cpu k)) = ON + k.val := by rw [hg]; exact hst
  refine st_ext (by rw [show (abs s').reg = fun c => s'.g "reg" c from rfl, hg]; rfl)
    (funext fun τ => absArea_other τ (by rw [hg]) (by rw [hg])) (funext fun τ => ?_) (funext fun τ => ?_)
  · show absPhase phaseAt s' τ = Fpu.upd (absPhase phaseAt s) (run (s.cpu k)) (phaseAt c'.pc k.val) τ
    by_cases hτ : τ = run (s.cpu k)
    · subst hτ; rw [Fpu.upd_same, absPhase_on phaseAt hst2, hc, upd_same]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absPhase_other phaseAt τ (by rw [hg]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]
  · show absVal s' τ = absVal s τ
    by_cases hτ : τ = run (s.cpu k)
    · subst hτ; rw [absVal_on hst2, absVal_on hst, hc, upd_same, hg]
      simp only [hw0, hw1, ite_false]
    · refine absVal_other τ (by rw [hg]) (by rw [hg]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- Ring 3 computes (pc 15): `reg[k]` and the ghost become `v`. -/
theorem abs_compute (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 15) {s' : Sys n}
    (hs' : s' = { s with g := s.g.set "reg" ((s.cpu k).l "me") ((s.cpu k).l "v"), cpu := upd s.cpu k { s.cpu k with pc := 15 + 1 } }) :
    abs s' = { abs s with reg := Fpu.upd (abs s).reg k.val ((s.cpu k).l "v"),
                          val := Fpu.upd (abs s).val (run (s.cpu k)) ((s.cpu k).l "v") } := by
  have hg : s'.g = s.g.set "reg" ((s.cpu k).l "me") ((s.cpu k).l "v") := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := 15 + 1 } := by rw [hs']
  obtain ⟨hw, hst, huniq⟩ := h.worker_at k ⟨by omega, by omega⟩
  have hme := (h.cpu k).me (by omega)
  rw [h.ids] at hme
  have hst2 : s'.g "st" (run (s.cpu k)) = ON + k.val := by rw [hg]; simpa [Store.set_def] using hst
  refine st_ext (funext fun c => ?_) (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show s'.g "reg" c = Fpu.upd (fun c => s.g "reg" c) k.val _ c
    rw [hg]; simp [Store.set_def, Fpu.upd_apply, hme]
  · exact absArea_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def])
  · show absPhase phaseAt s' τ = absPhase phaseAt s τ
    refine absPhase_other phaseAt τ (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
    rw [hc]; by_cases hck : c = k
    · substk hck; simp [upd_same, hp, phaseAt, UNSAVED, LOADED, KSAVED]
    · rw [upd_ne _ _ _ _ hck]
  · show absVal s' τ = Fpu.upd (absVal s) (run (s.cpu k)) _ τ
    by_cases hτ : τ = run (s.cpu k)
    · subst hτ; rw [Fpu.upd_same, absVal_on hst2, hc, upd_same]
      simp [hp, W]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absVal_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The ghost store after a compute or an exec reset (pc 16, 35):
the machine's `val` was already `v`. -/
theorem abs_ghost (k : Fin n) (h : Inv s) (p : Nat) (hp : (s.cpu k).pc = p) (hw : p = 16 ∨ p = 35)
    {s' : Sys n} (hs' : s' = { s with g := s.g.set "val" ((s.cpu k).l "self") ((s.cpu k).l "v"),
                                       cpu := upd s.cpu k { s.cpu k with pc := p + 1 } }) :
    abs s' = abs s := by
  have hg : s'.g = s.g.set "val" ((s.cpu k).l "self") ((s.cpu k).l "v") := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := p + 1 } := by rw [hs']
  obtain ⟨hwk, hst, huniq⟩ := h.worker_at k ⟨by omega, by omega⟩
  have hrun : run (s.cpu k) = (s.cpu k).l "self" := by
    unfold run; rw [hp]; rcases hw with hw | hw <;> simp [hw]
  rw [hrun] at hst huniq
  have hst2 : s'.g "st" ((s.cpu k).l "self") = ON + k.val := by rw [hg]; simpa [Store.set_def] using hst
  refine st_ext (funext fun c => by show s'.g "reg" c = s.g "reg" c; rw [hg]; simp [Store.set_def])
    (funext fun τ => absArea_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def]))
    (funext fun τ => ?_) (funext fun τ => ?_)
  · show absPhase phaseAt s' τ = absPhase phaseAt s τ
    refine absPhase_other phaseAt τ (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
    rw [hc]; by_cases hck : c = k
    · substk hck; simp only [upd_same, hp]
      rcases hw with hw | hw <;> subst hw <;> simp [phaseAt, UNSAVED, LOADED, KSAVED]
    · rw [upd_ne _ _ _ _ hck]
  · show absVal s' τ = absVal s τ
    by_cases hτ : τ = (s.cpu k).l "self"
    · subst hτ; rw [absVal_on hst2, absVal_on hst, hc, upd_same, hg]
      simp only [Store.set_def, and_self, ite_true, hp]
      rcases hw with hw | hw <;> subst hw <;> simp [W]
    · refine absVal_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def, hτ]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The save (pc 19): the area becomes the registers. -/
theorem abs_save (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 19) {s' : Sys n}
    (hs' : s' = { s with g := s.g.set "area" ((s.cpu k).l "self") ((s.cpu k).l "r"), cpu := upd s.cpu k { s.cpu k with pc := 19 + 1 } }) :
    abs s' = { abs s with area := Fpu.upd (abs s).area (run (s.cpu k)) ((abs s).reg k.val),
                          phase := Fpu.upd (abs s).phase (run (s.cpu k)) (.kernel true (some k.val)) } := by
  have hg : s'.g = s.g.set "area" ((s.cpu k).l "self") ((s.cpu k).l "r") := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := 19 + 1 } := by rw [hs']
  obtain ⟨hw, hst, huniq⟩ := h.worker_at k ⟨by omega, by omega⟩
  have hrun : run (s.cpu k) = (s.cpu k).l "self" := by unfold run; simp [hp]
  have hr := (h.cpu k).rLoc hp
  rw [h.ids] at hr
  rw [hrun] at hst huniq ⊢
  have hst2 : s'.g "st" ((s.cpu k).l "self") = ON + k.val := by rw [hg]; simpa [Store.set_def] using hst
  refine st_ext (funext fun c => by show s'.g "reg" c = s.g "reg" c; rw [hg]; simp [Store.set_def])
    (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show absArea s' τ = Fpu.upd (absArea s) ((s.cpu k).l "self") (s.g "reg" k.val) τ
    by_cases hτ : τ = (s.cpu k).l "self"
    · subst hτ; rw [Fpu.upd_same, absArea_held (by rw [hg]; simpa [Store.set_def] using on_not_free hst), hg, hr]
      simp [Store.set_def]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      exact absArea_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def, hτ])
  · show absPhase phaseAt s' τ = Fpu.upd (absPhase phaseAt s) ((s.cpu k).l "self") _ τ
    by_cases hτ : τ = (s.cpu k).l "self"
    · subst hτ; rw [Fpu.upd_same, absPhase_on phaseAt hst2, hc, upd_same]
      simp [phaseAt, UNSAVED, LOADED, KSAVED]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absPhase_other phaseAt τ (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]
  · show absVal s' τ = absVal s τ
    by_cases hτ : τ = (s.cpu k).l "self"
    · subst hτ; rw [absVal_on hst2, absVal_on hst, hc, upd_same, hg]
      simp [hp, W, Store.set_def]
    · refine absVal_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- exec's reset (pc 34): area and ghost become `v`. -/
theorem abs_store (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 34) {s' : Sys n}
    (hs' : s' = { s with g := s.g.set "area" ((s.cpu k).l "self") ((s.cpu k).l "v"), cpu := upd s.cpu k { s.cpu k with pc := 34 + 1 } }) :
    abs s' = { abs s with area := Fpu.upd (abs s).area (run (s.cpu k)) ((s.cpu k).l "v"),
                          val := Fpu.upd (abs s).val (run (s.cpu k)) ((s.cpu k).l "v") } := by
  have hg : s'.g = s.g.set "area" ((s.cpu k).l "self") ((s.cpu k).l "v") := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := 34 + 1 } := by rw [hs']
  obtain ⟨hw, hst, huniq⟩ := h.worker_at k ⟨by omega, by omega⟩
  have hrun : run (s.cpu k) = (s.cpu k).l "self" := by unfold run; simp [hp]
  rw [hrun] at hst huniq ⊢
  have hst2 : s'.g "st" ((s.cpu k).l "self") = ON + k.val := by rw [hg]; simpa [Store.set_def] using hst
  refine st_ext (funext fun c => by show s'.g "reg" c = s.g "reg" c; rw [hg]; simp [Store.set_def])
    (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show absArea s' τ = Fpu.upd (absArea s) ((s.cpu k).l "self") _ τ
    by_cases hτ : τ = (s.cpu k).l "self"
    · subst hτ; rw [Fpu.upd_same, absArea_held (by rw [hg]; simpa [Store.set_def] using on_not_free hst), hg]
      simp [Store.set_def]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      exact absArea_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def, hτ])
  · show absPhase phaseAt s' τ = absPhase phaseAt s τ
    refine absPhase_other phaseAt τ (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
    rw [hc]; by_cases hck : c = k
    · substk hck; simp [upd_same, hp, phaseAt, UNSAVED, LOADED, KSAVED]
    · rw [upd_ne _ _ _ _ hck]
  · show absVal s' τ = Fpu.upd (absVal s) ((s.cpu k).l "self") _ τ
    by_cases hτ : τ = (s.cpu k).l "self"
    · subst hτ; rw [Fpu.upd_same, absVal_on hst2, hc, upd_same]
      simp [hp, W]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absVal_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The load (pc 53): the registers become the area. -/
theorem abs_load (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 53) {s' : Sys n}
    (hs' : s' = { s with g := s.g.set "reg" ((s.cpu k).l "me") ((s.cpu k).l "a"), cpu := upd s.cpu k { s.cpu k with pc := 53 + 1 } }) :
    abs s' = { abs s with reg := Fpu.upd (abs s).reg k.val ((abs s).area (run (s.cpu k))),
                          phase := Fpu.upd (abs s).phase (run (s.cpu k)) (.loaded k.val) } := by
  have hg : s'.g = s.g.set "reg" ((s.cpu k).l "me") ((s.cpu k).l "a") := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := 53 + 1 } := by rw [hs']
  obtain ⟨hw, hst, huniq⟩ := h.worker_at k ⟨by omega, by omega⟩
  have hme := (h.cpu k).me (by omega)
  rw [h.ids] at hme
  have ha := (h.cpu k).aLoc (Or.inl hp)
  have hst2 : s'.g "st" (run (s.cpu k)) = ON + k.val := by rw [hg]; simpa [Store.set_def] using hst
  refine st_ext (funext fun c => ?_) (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show s'.g "reg" c = Fpu.upd (fun c => s.g "reg" c) k.val (absArea s (run (s.cpu k))) c
    rw [hg, absArea_held (on_not_free hst)]; simp [Store.set_def, Fpu.upd_apply, hme, ha]
  · exact absArea_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def])
  · show absPhase phaseAt s' τ = Fpu.upd (absPhase phaseAt s) (run (s.cpu k)) _ τ
    by_cases hτ : τ = run (s.cpu k)
    · subst hτ; rw [Fpu.upd_same, absPhase_on phaseAt hst2, hc, upd_same]
      simp [phaseAt, UNSAVED, LOADED, KSAVED]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absPhase_other phaseAt τ (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]
  · show absVal s' τ = absVal s τ
    by_cases hτ : τ = run (s.cpu k)
    · subst hτ; rw [absVal_on hst2, absVal_on hst, hc, upd_same, hg]
      simp [hp, W, Store.set_def]
    · refine absVal_other τ (by rw [hg]; simp [Store.set_def]) (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The idle's claim (pc 7, `st[t]` was PARKED): `t` comes onto `k`. -/
theorem abs_claim (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 7)
    (h1 : s.g "st" ((s.cpu k).l "t") = 1) {s' : Sys n}
    (hs' : s' = { s with g := s.g.set "st" ((s.cpu k).l "t") ((s.cpu k).l "me" + 3), cpu := upd s.cpu k { s.cpu k with pc := 7 + 1, l := upd (s.cpu k).l "old" 1 } }) :
    abs s' = { abs s with phase := Fpu.upd (abs s).phase ((s.cpu k).l "t") (.kernel true (some k.val)) } := by
  have hg : s'.g = s.g.set "st" ((s.cpu k).l "t") ((s.cpu k).l "me" + 3) := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := 7 + 1, l := upd (s.cpu k).l "old" 1 } := by rw [hs']
  have hme := (h.cpu k).me (by omega)
  rw [h.ids] at hme
  have hkNone := h.idle_none k ⟨by omega, by omega⟩ (by omega) (by omega) ⟨by omega, by omega⟩
  have hst' : ∀ τ, s'.g "st" τ = if τ = (s.cpu k).l "t" then ON + k.val else s.g "st" τ := by
    intro τ; rw [hg]; simp [Store.set_def, hme, ON]; split <;> (try omega) <;> rfl
  have hst2 : s'.g "st" ((s.cpu k).l "t") = ON + k.val := by rw [hst']; simp
  refine st_ext (funext fun c => by show s'.g "reg" c = s.g "reg" c; rw [hg]; simp [Store.set_def])
    (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show absArea s' τ = absArea s τ
    by_cases hτ : τ = (s.cpu k).l "t"
    · subst hτ
      rw [absArea_held (by rw [hst2]; exact on_not_free (s := s') hst2 |> fun x => by rw [hst2] at x; exact x)]
      rw [absArea_held (parked_not_free h1), hg]; simp [Store.set_def]
    · exact absArea_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def])
  · show absPhase phaseAt s' τ = Fpu.upd (absPhase phaseAt s) ((s.cpu k).l "t") _ τ
    by_cases hτ : τ = (s.cpu k).l "t"
    · subst hτ; rw [Fpu.upd_same, absPhase_on phaseAt hst2, hc, upd_same]
      simp [phaseAt, UNSAVED, LOADED, KSAVED]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absPhase_other phaseAt τ (by rw [hst']; simp [hτ]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hkNone τ (e ▸ hcc)
      rw [hc, upd_ne _ _ _ _ hck]
  · show absVal s' τ = absVal s τ
    by_cases hτ : τ = (s.cpu k).l "t"
    · subst hτ; rw [absVal_on hst2, absVal_parked h1, hc, upd_same, hg]
      simp [W, Store.set_def]
    · refine absVal_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hkNone τ (e ▸ hcc)
      rw [hc, upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The publish (pc 11): `prev` goes off `k`, parked. -/
theorem abs_publish (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 11) {s' : Sys n}
    (hs' : s' = { s with g := s.g.set "st" ((s.cpu k).l "p") 1, cpu := upd s.cpu k { s.cpu k with pc := 11 + 1, l := upd (s.cpu k).l "_" (s.g "st" ((s.cpu k).l "p")) } }) :
    abs s' = { abs s with phase := Fpu.upd (abs s).phase ((s.cpu k).l "p") (.kernel true none) } := by
  have hg : s'.g = s.g.set "st" ((s.cpu k).l "p") 1 := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := 11 + 1, l := upd (s.cpu k).l "_" (s.g "st" ((s.cpu k).l "p")) } := by rw [hs']
  have hrel : releasing s.g (s.cpu k) ((s.cpu k).l "p") := Or.inr ⟨hp, rfl⟩
  have hst := h.ownS k _ (Or.inr (Or.inr hrel))
  have huniq : ∀ τ, s.g "st" τ = ON + k.val → τ = (s.cpu k).l "p" := fun τ hτ => by
    rcases h.held k hτ with ⟨hr, hw⟩ | ⟨_, hpc⟩ | ⟨hpc, _⟩ | ⟨_, hpl⟩
    · have := (h.cpu k).idlePc ⟨by omega, by omega⟩; rw [← hr, this, h.ids] at hw
      exact absurd rfl (h.worker_ne_idle k hw)
    · omega
    · omega
    · exact hpl.symm
  have hst' : ∀ τ, s'.g "st" τ = if τ = (s.cpu k).l "p" then PARKED else s.g "st" τ := by
    intro τ; rw [hg]; simp [Store.set_def, PARKED]
  have hst2 : s'.g "st" ((s.cpu k).l "p") = PARKED := by rw [hst']; simp
  refine st_ext (funext fun c => by show s'.g "reg" c = s.g "reg" c; rw [hg]; simp [Store.set_def])
    (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show absArea s' τ = absArea s τ
    by_cases hτ : τ = (s.cpu k).l "p"
    · subst hτ; rw [absArea_held (parked_not_free hst2), absArea_held (on_not_free hst), hg]
      simp [Store.set_def]
    · exact absArea_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def])
  · show absPhase phaseAt s' τ = Fpu.upd (absPhase phaseAt s) ((s.cpu k).l "p") _ τ
    by_cases hτ : τ = (s.cpu k).l "p"
    · subst hτ; rw [Fpu.upd_same, absPhase_parked phaseAt hst2]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absPhase_other phaseAt τ (by rw [hst']; simp [hτ]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]
  · show absVal s' τ = absVal s τ
    by_cases hτ : τ = (s.cpu k).l "p"
    · subst hτ; rw [absVal_parked hst2, absVal_on hst, hg]
      simp [hp, W, Store.set_def]
    · refine absVal_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      have hck : c ≠ k := fun e => hτ (huniq τ (e ▸ hcc))
      rw [hc, upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The publish of a new thread (pc 48): `u` appears parked with a copy
of the creator's area. -/
theorem abs_spawn (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 48) {s' : Sys n}
    (hs' : s' = { s with g := s.g.set "st" ((s.cpu k).l "u") 1, cpu := upd s.cpu k { s.cpu k with pc := 48 + 1, l := upd (s.cpu k).l "_" (s.g "st" ((s.cpu k).l "u")) } }) :
    abs s' = { abs s with area := Fpu.upd (abs s).area ((s.cpu k).l "u") ((abs s).area (run (s.cpu k))),
                          val := Fpu.upd (abs s).val ((s.cpu k).l "u") ((abs s).area (run (s.cpu k))),
                          phase := Fpu.upd (abs s).phase ((s.cpu k).l "u") (.kernel true none) } := by
  have hg : s'.g = s.g.set "st" ((s.cpu k).l "u") 1 := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := 48 + 1, l := upd (s.cpu k).l "_" (s.g "st" ((s.cpu k).l "u")) } := by rw [hs']
  obtain ⟨hw, hst, huniq⟩ := h.worker_at k ⟨by omega, by omega⟩
  have hcr : creating (s.cpu k) ((s.cpu k).l "u") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hstu := h.crS k _ hcr
  have hareaU := (h.cpu k).areaU ⟨by omega, by omega⟩
  have hvalU := (h.cpu k).valU ⟨by omega, by omega⟩
  have hst' : ∀ τ, s'.g "st" τ = if τ = (s.cpu k).l "u" then PARKED else s.g "st" τ := by
    intro τ; rw [hg]; simp [Store.set_def, PARKED]
  have hst2 : s'.g "st" ((s.cpu k).l "u") = PARKED := by rw [hst']; simp
  have hAr : (abs s).area (run (s.cpu k)) = s.g "area" (run (s.cpu k)) := absArea_held (on_not_free hst)
  rw [hAr]
  refine st_ext (funext fun c => by show s'.g "reg" c = s.g "reg" c; rw [hg]; simp [Store.set_def])
    (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show absArea s' τ = Fpu.upd (absArea s) ((s.cpu k).l "u") _ τ
    by_cases hτ : τ = (s.cpu k).l "u"
    · subst hτ; rw [Fpu.upd_same, absArea_held (parked_not_free hst2), hg]
      simp [Store.set_def, hareaU]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      exact absArea_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def])
  · show absPhase phaseAt s' τ = Fpu.upd (absPhase phaseAt s) ((s.cpu k).l "u") _ τ
    by_cases hτ : τ = (s.cpu k).l "u"
    · subst hτ; rw [Fpu.upd_same, absPhase_parked phaseAt hst2]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absPhase_other phaseAt τ (by rw [hst']; simp [hτ]) (fun c hcc => ?_)
      rw [hc]; by_cases hck : c = k
      · substk hck; simp [upd_same, hp, phaseAt, UNSAVED, LOADED, KSAVED]
      · rw [upd_ne _ _ _ _ hck]
  · show absVal s' τ = Fpu.upd (absVal s) ((s.cpu k).l "u") _ τ
    by_cases hτ : τ = (s.cpu k).l "u"
    · subst hτ; rw [Fpu.upd_same, absVal_parked hst2, hg]
      simp [Store.set_def, hvalU]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absVal_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      rw [hc]; by_cases hck : c = k
      · substk hck; simp [upd_same, W, hp]
      · rw [upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The claim of a free thread (pc 40): free before and after. -/
theorem abs_mk (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 40)
    (h0 : s.g "st" ((s.cpu k).l "u") = 0) {s' : Sys n}
    (hs' : s' = { s with g := s.g.set "st" ((s.cpu k).l "u") 2, cpu := upd s.cpu k { s.cpu k with pc := 40 + 1, l := upd (s.cpu k).l "old" 0 } }) :
    abs s' = abs s := by
  have hg : s'.g = s.g.set "st" ((s.cpu k).l "u") 2 := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := 40 + 1, l := upd (s.cpu k).l "old" 0 } := by rw [hs']
  obtain ⟨hw, hst, huniq⟩ := h.worker_at k ⟨by omega, by omega⟩
  have hst' : ∀ τ, s'.g "st" τ = if τ = (s.cpu k).l "u" then MAKING else s.g "st" τ := by
    intro τ; rw [hg]; simp [Store.set_def, MAKING]
  have hf1 : freeSt (s'.g "st" ((s.cpu k).l "u")) := by rw [hst']; simp [freeSt]
  have hf0 : freeSt (s.g "st" ((s.cpu k).l "u")) := by rw [h0]; simp [freeSt, FREE]
  refine st_ext (funext fun c => by show s'.g "reg" c = s.g "reg" c; rw [hg]; simp [Store.set_def])
    (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show absArea s' τ = absArea s τ
    by_cases hτ : τ = (s.cpu k).l "u"
    · subst hτ; rw [absArea_free hf1, absArea_free hf0]
    · exact absArea_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def])
  · show absPhase phaseAt s' τ = absPhase phaseAt s τ
    by_cases hτ : τ = (s.cpu k).l "u"
    · subst hτ; rw [absPhase_free phaseAt hf1, absPhase_free phaseAt hf0]
    · refine absPhase_other phaseAt τ (by rw [hst']; simp [hτ]) (fun c hcc => ?_)
      rw [hc]; by_cases hck : c = k
      · substk hck; simp [upd_same, hp, phaseAt, UNSAVED, LOADED, KSAVED]
      · rw [upd_ne _ _ _ _ hck]
  · show absVal s' τ = absVal s τ
    by_cases hτ : τ = (s.cpu k).l "u"
    · subst hτ; rw [absVal_free hf1, absVal_free hf0]
    · refine absVal_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      rw [hc]; by_cases hck : c = k
      · substk hck; simp [upd_same, W, hp]
      · rw [upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The copy into a thread being made (pc 43, 44): its area and ghost
read as 0 until it is published. -/
theorem abs_copy (k : Fin n) (h : Inv s) (p : Nat) (hp : (s.cpu k).pc = p) (hw : p = 43 ∨ p = 44)
    (name : String) (hn : name = "area" ∨ name = "val") {s' : Sys n}
    (hs' : s' = { s with g := s.g.set name ((s.cpu k).l "u") ((s.cpu k).l "a"),
                         cpu := upd s.cpu k { s.cpu k with pc := p + 1 } }) : abs s' = abs s := by
  have hg : s'.g = s.g.set name ((s.cpu k).l "u") ((s.cpu k).l "a") := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := p + 1 } := by rw [hs']
  obtain ⟨hwk, hst, huniq⟩ := h.worker_at k ⟨by omega, by omega⟩
  have hcr : creating (s.cpu k) ((s.cpu k).l "u") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
  have hstu := h.crS k _ hcr
  have hf0 : freeSt (s.g "st" ((s.cpu k).l "u")) := by rw [hstu]; simp [freeSt]
  have hst' : ∀ τ, s'.g "st" τ = s.g "st" τ := by
    intro τ; rw [hg]; rcases hn with hn | hn <;> subst hn <;> simp [Store.set_def]
  have hf1 : freeSt (s'.g "st" ((s.cpu k).l "u")) := by rw [hst']; exact hf0
  have hother : ∀ nm τ, τ ≠ (s.cpu k).l "u" → s'.g nm τ = s.g nm τ := by
    intro nm τ hτ; rw [hg]; simp [Store.set_def, hτ]
  refine st_ext (funext fun c => by show s'.g "reg" c = s.g "reg" c; rw [hg]; rcases hn with hn | hn <;> subst hn <;> simp [Store.set_def])
    (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show absArea s' τ = absArea s τ
    by_cases hτ : τ = (s.cpu k).l "u"
    · subst hτ; rw [absArea_free hf1, absArea_free hf0]
    · exact absArea_other τ (hst' τ) (hother _ τ hτ)
  · show absPhase phaseAt s' τ = absPhase phaseAt s τ
    refine absPhase_other phaseAt τ (hst' τ) (fun c hcc => ?_)
    rw [hc]; by_cases hck : c = k
    · substk hck; simp only [upd_same, hp]
      rcases hw with hw | hw <;> subst hw <;> simp [phaseAt, UNSAVED, LOADED, KSAVED]
    · rw [upd_ne _ _ _ _ hck]
  · show absVal s' τ = absVal s τ
    by_cases hτ : τ = (s.cpu k).l "u"
    · subst hτ; rw [absVal_free hf1, absVal_free hf0]
    · refine absVal_other τ (hst' τ) (hother _ τ hτ) (fun c hcc => ?_)
      rw [hc]; by_cases hck : c = k
      · substk hck; simp only [upd_same, hp]
        rcases hw with hw | hw <;> subst hw <;> simp [W]
      · rw [upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The reap (pc 57): a parked thread is free; the machine reads its
area and ghost as 0 from here. -/
theorem abs_reap (k : Fin n) (hp : (s.cpu k).pc = 57) {s' : Sys n}
    (hs' : s' = { s with g := s.g.set "st" ((s.cpu k).l "t") 0, cpu := upd s.cpu k { s.cpu k with pc := 57 + 1, l := upd (s.cpu k).l "old" 1 } }) :
    abs s' = { abs s with area := Fpu.upd (abs s).area ((s.cpu k).l "t") 0,
                          val := Fpu.upd (abs s).val ((s.cpu k).l "t") 0,
                          phase := Fpu.upd (abs s).phase ((s.cpu k).l "t") .free } := by
  have hg : s'.g = s.g.set "st" ((s.cpu k).l "t") 0 := by rw [hs']
  have hc : s'.cpu = upd s.cpu k { s.cpu k with pc := 57 + 1, l := upd (s.cpu k).l "old" 1 } := by rw [hs']
  have hst' : ∀ τ, s'.g "st" τ = if τ = (s.cpu k).l "t" then FREE else s.g "st" τ := by
    intro τ; rw [hg]; simp [Store.set_def, FREE]
  have hf1 : freeSt (s'.g "st" ((s.cpu k).l "t")) := by rw [hst']; simp [freeSt]
  refine st_ext (funext fun c => by show s'.g "reg" c = s.g "reg" c; rw [hg]; simp [Store.set_def])
    (funext fun τ => ?_) (funext fun τ => ?_) (funext fun τ => ?_)
  · show absArea s' τ = Fpu.upd (absArea s) ((s.cpu k).l "t") 0 τ
    by_cases hτ : τ = (s.cpu k).l "t"
    · subst hτ; rw [Fpu.upd_same, absArea_free hf1]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      exact absArea_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def])
  · show absPhase phaseAt s' τ = Fpu.upd (absPhase phaseAt s) ((s.cpu k).l "t") .free τ
    by_cases hτ : τ = (s.cpu k).l "t"
    · subst hτ; rw [Fpu.upd_same, absPhase_free phaseAt hf1]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absPhase_other phaseAt τ (by rw [hst']; simp [hτ]) (fun c hcc => ?_)
      rw [hc]; by_cases hck : c = k
      · substk hck; simp [upd_same, hp, phaseAt, UNSAVED, LOADED, KSAVED]
      · rw [upd_ne _ _ _ _ hck]
  · show absVal s' τ = Fpu.upd (absVal s) ((s.cpu k).l "t") 0 τ
    by_cases hτ : τ = (s.cpu k).l "t"
    · subst hτ; rw [Fpu.upd_same, absVal_free hf1]
    · rw [Fpu.upd_other _ _ _ _ hτ]
      refine absVal_other τ (by rw [hst']; simp [hτ]) (by rw [hg]; simp [Store.set_def]) (fun c hcc => ?_)
      rw [hc]; by_cases hck : c = k
      · substk hck; simp [upd_same, W, hp]
      · rw [upd_ne _ _ _ _ hck]; exact ⟨Iff.rfl, fun _ => rfl⟩

/-- The phase of `k`'s worker, at a worker pc. -/
theorem Inv.phase_at (h : Inv s) (k : Fin n) (hpc : 14 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 54) :
    (abs s).phase (run (s.cpu k)) = phaseAt (s.cpu k).pc k.val :=
  absPhase_on phaseAt (h.worker_at k hpc).2.1

set_option hygiene false in
macro "stutter " hp:ident : tactic =>
  `(tactic| (left; refine abs_local k _ rfl ?_ ?_ ?_ ?_ ?_ <;> first
      | (intro i; rfl)
      | (intro i; simp [Store.set_def]; done)
      | (intro _; simp [phaseAt, UNSAVED, LOADED, KSAVED, W, $hp:ident]; done)
      | (rintro ⟨τ, hτ⟩; exact absurd hτ (h.idle_none k ⟨by omega, by omega⟩ (by omega) (by omega) ⟨by omega, by omega⟩ τ))))

set_option hygiene false in
macro "sim_step " hp:ident : tactic =>
  `(tactic| step_simp $hp prog_eq)

set_option hygiene false in
macro "sim_local " hp:ident : tactic =>
  `(tactic| (sim_step $hp; stutter $hp))

set_option hygiene false in
macro "sim_branch " hp:ident hc:ident : tactic =>
  `(tactic| (sim_step $hp; simp only [$hc:ident, beq_iff_eq, beq_self_eq_true,
                                      ↓reduceIte, ite_true, ite_false]
             stutter $hp))

/-- Every step of the program is a step of the machine or a stutter. -/
theorem sim (k : Fin n) (v : Nat) (h : Inv s) :
    abs (step prog s k v) = abs s ∨ Fpu.Step False (abs s) (abs (step prog s k v)) := by
  pc_cases (s.cpu k).pc : 59 with hp
  · sim_local hp                                   -- 0
  · sim_local hp                                   -- 1
  · sim_local hp                                   -- 2
  · sim_local hp                                   -- 3
  · by_cases hd : (s.cpu k).l "self" = (s.cpu k).l "me" + 1   -- 4
    · sim_branch hp hd
    · sim_branch hp hd
  · sim_local hp                                   -- 5
  · sim_local hp                                   -- 6
  · by_cases h1 : s.g "st" ((s.cpu k).l "t") = 1   -- 7  claim
    · right; sim_step hp; simp only [h1, ite_true]; rw [abs_claim k h hp h1 rfl]
      have hkNone := h.idle_none k ⟨by omega, by omega⟩ (by omega) (by omega) ⟨by omega, by omega⟩
      refine Fpu.Step.switchIn _ k.val true (absPhase_parked phaseAt h1) (fun u hu => ?_)
      change (absPhase phaseAt s u).cpu = some k.val at hu
      unfold absPhase at hu
      split at hu
      · simp [Fpu.Phase.cpu] at hu
      · split at hu
        · rename_i c hc
          rw [phaseAt_cpu] at hu; simp at hu
          have hsc : s.g "st" u = ON + c.val := by
            unfold cpuOf at hc; split at hc
            · cases hc; simp; omega
            · cases hc
          rw [hu] at hsc; exact hkNone u hsc
        · simp [Fpu.Phase.cpu] at hu
    · sim_step hp; simp only [h1, ite_false]; stutter hp
  · by_cases hold : (s.cpu k).l "old" = 1           -- 8
    · sim_branch hp hold
    · left; sim_step hp; simp only [hold, beq_iff_eq, ite_false]
      refine abs_local k _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
      rintro ⟨τ, hτ⟩
      exact absurd hτ (h.idle_none k ⟨by omega, by omega⟩ (by rw [hp]; simp [PARKED, hold]) (by omega) ⟨by omega, by omega⟩ τ)
  · left; sim_step hp                              -- 9  switch
    have hcl : claiming (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr hp⟩
    have hpre := h.prepO k _ (Or.inl hcl)
    have hidle : (s.cpu k).l "self" = k.val + 1 := by
      have e := (h.cpu k).idlePc ⟨by omega, by omega⟩; unfold run at e; rw [h.ids] at e
      simpa [hp] using e
    have htw : isWorker ((s.cpu k).l "t") := (h.cpu k).tWorker ⟨by omega, by omega⟩
    have hne : (s.cpu k).l "t" ≠ (s.cpu k).l "self" := by rw [hidle]; exact h.worker_ne_idle k htw
    refine abs_local k _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    intro _; simp only [upd_ne _ _ _ _ hne, hpre.1, RESUME]
    simp [phaseAt, UNSAVED, LOADED, KSAVED, W, hp]
  · sim_local hp                                   -- 10
  · right; sim_step hp; rw [abs_publish k h hp rfl]   -- 11 publish
    have hrel : releasing s.g (s.cpu k) ((s.cpu k).l "p") := Or.inr ⟨hp, rfl⟩
    have hst := h.ownS k _ (Or.inr (Or.inr hrel))
    refine Fpu.Step.switchOut _ k.val true ?_ (Or.inl rfl)
    change absPhase phaseAt s _ = _
    rw [absPhase_on phaseAt hst]; simp [hp, phaseAt, UNSAVED, LOADED, KSAVED]
  · sim_local hp                                   -- 12
  · sim_local hp                                   -- 13
  · sim_local hp                                   -- 14
  · right; sim_step hp; rw [abs_compute k h hp rfl]   -- 15 compute
    refine Fpu.Step.compute _ k.val _ ?_
    rw [h.phase_at k ⟨by omega, by omega⟩]; simp [hp, phaseAt, UNSAVED, LOADED, KSAVED]
  · left; sim_step hp; exact abs_ghost k h 16 hp (Or.inl rfl) rfl   -- 16
  · right; sim_step hp                             -- 17 enter
    rw [abs_phase_step k h { s.cpu k with pc := 17 + 1 } rfl ⟨by omega, by omega⟩ (by simp [W, hp]) (by simp [W])]
    have e : phaseAt (17 + 1) k.val = .kernel false (some k.val) := by simp [phaseAt, UNSAVED]
    rw [e]
    refine Fpu.Step.enter _ k.val ?_
    rw [h.phase_at k ⟨by omega, by omega⟩]; simp [hp, phaseAt, UNSAVED, LOADED, KSAVED]
  · sim_local hp                                   -- 18
  · right; sim_step hp; rw [abs_save k h hp rfl]      -- 19 save
    refine Fpu.Step.save _ k.val ?_
    rw [h.phase_at k ⟨by omega, by omega⟩]; simp [hp, phaseAt, UNSAVED, LOADED, KSAVED]
  · sim_local hp                                   -- 20
  · sim_local hp                                   -- 21
  · by_cases hop : (s.cpu k).l "op" = 2             -- 22
    · sim_branch hp hop
    · sim_branch hp hop
  · sim_local hp                                   -- 23
  · left; sim_step hp                              -- 24 switch
    have hw : isWorker (run (s.cpu k)) := (h.cpu k).workPc ⟨by omega, by omega⟩
    have hidl := h.idle k hw
    have hme := (h.cpu k).me (by omega)
    rw [h.ids] at hme
    have hne : (s.cpu k).l "me" + 1 ≠ (s.cpu k).l "self" := by
      rw [hme]; unfold run at hw; simp [hp] at hw; exact (h.worker_ne_idle k hw).symm
    rw [hme] at hne
    refine abs_local k _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    intro _; simp only [hme]; simp only [upd_ne _ _ _ _ hne, hidl.1]
    simp [phaseAt, UNSAVED, LOADED, KSAVED, W, hp]
  · by_cases hf : (s.cpu k).l "fresh" = 1           -- 25
    · sim_branch hp hf
    · sim_branch hp hf
  · sim_local hp                                   -- 26
  · sim_local hp                                   -- 27
  · sim_local hp                                   -- 28
  · sim_local hp                                   -- 29
  · sim_local hp                                   -- 30
  · sim_local hp                                   -- 31
  · by_cases hop : (s.cpu k).l "op" = 1             -- 32
    · sim_branch hp hop
    · sim_branch hp hop
  · sim_local hp                                   -- 33
  · right; sim_step hp; rw [abs_store k h hp rfl]     -- 34 store
    refine Fpu.Step.store _ (some k.val) _ ?_
    rw [h.phase_at k ⟨by omega, by omega⟩]; simp [hp, phaseAt, UNSAVED, LOADED, KSAVED]
  · left; sim_step hp; exact abs_ghost k h 35 hp (Or.inr rfl) rfl   -- 35
  · sim_local hp                                   -- 36
  · by_cases hop : (s.cpu k).l "op" = 3             -- 37
    · sim_branch hp hop
    · sim_branch hp hop
  · sim_local hp                                   -- 38
  · sim_local hp                                   -- 39
  · by_cases h0 : s.g "st" ((s.cpu k).l "u") = 0   -- 40
    · left; sim_step hp; simp only [h0, ite_true]; exact abs_mk k h hp h0 rfl
    · sim_step hp; simp only [h0, ite_false]; stutter hp
  · by_cases hold : (s.cpu k).l "old" = 0           -- 41
    · sim_branch hp hold
    · sim_branch hp hold
  · sim_local hp                                   -- 42
  · left; sim_step hp; exact abs_copy k h 43 hp (Or.inl rfl) "area" (Or.inl rfl) rfl   -- 43
  · left; sim_step hp; exact abs_copy k h 44 hp (Or.inr rfl) "val" (Or.inr rfl) rfl    -- 44
  · sim_local hp                                   -- 45
  · sim_local hp                                   -- 46 ctxinit
  · sim_local hp                                   -- 47
  · right; sim_step hp; rw [abs_spawn k h hp rfl]     -- 48 spawn
    have hcr : creating (s.cpu k) ((s.cpu k).l "u") := ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
    have hstu := h.crS k _ hcr
    refine Fpu.Step.spawn _ _ (some k.val) ?_ ?_
    · rw [h.phase_at k ⟨by omega, by omega⟩]; simp [hp, phaseAt, UNSAVED, LOADED, KSAVED]
    · exact absPhase_free phaseAt (by rw [hstu]; simp [freeSt])
  · sim_local hp                                   -- 49
  · sim_local hp                                   -- 50
  · sim_local hp                                   -- 51
  · sim_local hp                                   -- 52
  · right; sim_step hp; rw [abs_load k h hp rfl]      -- 53 load
    refine Fpu.Step.load _ k.val ?_
    rw [h.phase_at k ⟨by omega, by omega⟩]; simp [hp, phaseAt, UNSAVED, LOADED, KSAVED]
  · right; sim_step hp                             -- 54 leave
    rw [abs_phase_step k h { s.cpu k with pc := 54 + 1 } rfl ⟨by omega, by omega⟩ (by simp [W, hp]) (by simp [W])]
    have e : phaseAt (54 + 1) k.val = .user k.val := by simp [phaseAt, UNSAVED, LOADED, KSAVED]
    rw [e]
    refine Fpu.Step.leave _ k.val ?_
    rw [h.phase_at k ⟨by omega, by omega⟩]; simp [hp, phaseAt, UNSAVED, LOADED, KSAVED]
  · sim_local hp                                   -- 55
  · sim_local hp                                   -- 56
  · by_cases h1 : s.g "st" ((s.cpu k).l "t") = 1   -- 57 reap
    · right; sim_step hp; simp only [h1, ite_true]; rw [abs_reap k hp rfl]
      exact Fpu.Step.exit _ true none 0 0 (absPhase_parked phaseAt h1)
    · sim_step hp; simp only [h1, ite_false]; stutter hp
  · sim_local hp                                   -- 58
  · left                                           -- off the end
    have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]

/-! ## The theorems -/

/-- The start is a start of the machine: every thread free, or parked
with its area its state. -/
theorem init_abs (n : Nat) : Fpu.Init (abs (init0 n)) := by
  intro τ
  by_cases hl : liveAtStart τ
  · right
    have hst : (init0 n).g "st" τ = PARKED := by simp [init0, initAt, hl]
    refine ⟨absPhase_parked phaseAt hst, ?_⟩
    show absArea _ τ = absVal _ τ
    rw [absArea_held (parked_not_free hst), absVal_parked hst]; simp [init0, initAt]
  · left
    exact absPhase_free phaseAt (by simp [init0, initAt, hl, freeSt, FREE])

/-- Every reachable state of the program is a reachable state of the
machine, and satisfies the program invariant. -/
theorem abs_reach (hn : n ≤ NCPU) (h : Reach prog (init0 n) s) : Inv s ∧ Fpu.Reach False (abs s) :=
  Reach.inv (P := fun s => Inv s ∧ Fpu.Reach False (abs s))
    ⟨inv_init hn, Fpu.Reach.init _ (init_abs n)⟩
    (fun s k v ⟨hI, hR⟩ => ⟨inv_step s k v hI, by
      rcases sim k v hI with e | st
      · rw [e]; exact hR
      · exact Fpu.Reach.step _ _ hR st⟩) h

/-- The pcs at which a worker is in ring 3 (3, 4, 14, 15, 17, 55: from
the leave to the enter, the compute's own two instructions apart) or
loaded (54: between the load and the leave). -/
def ring3 (pc : Nat) : Prop :=
  pc = 3 ∨ pc = 4 ∨ pc = 14 ∨ pc = 15 ∨ pc = 17 ∨ pc = 54 ∨ (55 ≤ pc ∧ pc ≤ 58)

/-- fpu.lean's `user_registers`, read off the program: a worker in
ring 3, or loaded and about to leave, has its own registers in its
CPU, on whichever CPU, whatever ran in between. -/
theorem user_registers_prog (hn : n ≤ NCPU) (h : Reach prog (init0 n) s) (c : Fin n)
    (hpc : ring3 (s.cpu c).pc) (hw : isWorker (run (s.cpu c))) :
    s.g "reg" c.val = s.g "val" (run (s.cpu c)) := by
  obtain ⟨hI, hR⟩ := abs_reach hn h
  have hst := hI.run_st c hw
  have hph : (abs s).phase (run (s.cpu c)) = phaseAt (s.cpu c).pc c.val := absPhase_on phaseAt hst
  have hv : (abs s).val (run (s.cpu c)) = s.g "val" (run (s.cpu c)) := by
    show absVal s _ = _; rw [absVal_on hst]
    have : ¬ W (s.cpu c).pc := by intro hW; unfold ring3 at hpc; unfold W at hW; omega
    simp only [this, ite_false]
  have key : (abs s).reg c.val = (abs s).val (run (s.cpu c)) := by
    by_cases h54 : (s.cpu c).pc = 54
    · exact Fpu.loaded_registers hR _ _ (by rw [hph, h54]; simp [phaseAt, UNSAVED, LOADED, KSAVED])
    · refine Fpu.user_registers hR _ _ ?_
      rw [hph]
      unfold ring3 at hpc
      have h1 : ¬ UNSAVED (s.cpu c).pc := by unfold UNSAVED; omega
      have h2 : ¬ LOADED (s.cpu c).pc := by unfold LOADED; omega
      have h3 : ¬ KSAVED (s.cpu c).pc := by unfold KSAVED; omega
      unfold phaseAt; simp only [h1, h2, h3, ite_false]
  rw [← hv]; exact key

/-- fpu.lean's `area_is_state`, read off the program: a worker in the
kernel after its save (from the unmask to the load, exec's own two
instructions apart) has its registers in its area. -/
theorem area_is_state_prog (hn : n ≤ NCPU) (h : Reach prog (init0 n) s) (c : Fin n)
    (hpc : 20 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 53 ∧ (s.cpu c).pc ≠ 35) :
    s.g "area" (run (s.cpu c)) = s.g "val" (run (s.cpu c)) := by
  obtain ⟨hI, hR⟩ := abs_reach hn h
  have hw : isWorker (run (s.cpu c)) := (hI.cpu c).workPc ⟨by omega, by omega⟩
  have hst := hI.run_st c hw
  have hph : (abs s).phase (run (s.cpu c)) = .kernel true (some c.val) := by
    show absPhase phaseAt s _ = _
    have hk : KSAVED (s.cpu c).pc := Or.inr ⟨hpc.1, hpc.2.1⟩
    have hu : ¬ UNSAVED (s.cpu c).pc := by unfold UNSAVED; omega
    have hl : ¬ LOADED (s.cpu c).pc := by unfold LOADED; omega
    rw [absPhase_on phaseAt hst]; unfold phaseAt; simp only [hu, hl, hk, ite_false, ite_true]
  have key := Fpu.area_is_state hR _ _ hph
  have ha : (abs s).area (run (s.cpu c)) = s.g "area" (run (s.cpu c)) := absArea_held (on_not_free hst)
  have hv : (abs s).val (run (s.cpu c)) = s.g "val" (run (s.cpu c)) := by
    show absVal s _ = _; rw [absVal_on hst]
    have : ¬ W (s.cpu c).pc := by intro hW; unfold W at hW; omega
    simp only [this, ite_false]
  rw [← ha, ← hv]; exact key

/-- A parked thread's area is its state: what the idle that claims it
will load, on whichever CPU. -/
theorem parked_area_is_state (hn : n ≤ NCPU) (h : Reach prog (init0 n) s) (τ : Nat)
    (hτ : s.g "st" τ = PARKED) : s.g "area" τ = s.g "val" τ := by
  obtain ⟨_, hR⟩ := abs_reach hn h
  have key := Fpu.area_is_state hR τ none (absPhase_parked phaseAt hτ)
  have ha : (abs s).area τ = s.g "area" τ := absArea_held (parked_not_free hτ)
  have hv : (abs s).val τ = s.g "val" τ := absVal_parked hτ
  rw [← ha, ← hv]; exact key

/-- info: 'Arch.FpuEntry.abs_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_reach

/-- info: 'Arch.FpuEntry.user_registers_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms user_registers_prog

/-- info: 'Arch.FpuEntry.area_is_state_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms area_is_state_prog

/-! ## The order the syscall path had

`progLax` is `prog` with the save after the unmask and the preemption
point. One CPU, workers 3 and 4 parked. Thread 3 is claimed, returns
to ring 3, computes 1, enters, unmasks and is switched out before its
save; thread 4 is claimed, resumes, and its save (now after the
resume) saves the registers 3 left in the CPU; it loads them back and
returns to ring 3 holding 3's registers. fpu.lean's `lax_breaks` is
the same run on the machine. -/

def RESUME_LAX : Nat := 23
def progLax : List Instr := compile (test true RESUME_LAX) 0

theorem progLax_landmarks :
    progLax[17]? = some (.label "enter") ∧ progLax[18]? = some (.label "sti") ∧
    progLax[22]? = some (.switch (.var "self") (.add (.var "me") (.lit 1))) ∧
    progLax[RESUME_LAX]? = some (.br (.eq (.var "fresh") (.lit 1)) 28) ∧
    progLax[30]? = some (.load "r" (regOf (.var "me"))) ∧
    progLax[31]? = some (.store (areaOf (.var "self")) (.var "r")) ∧
    progLax[14]? = some (.choose "v" (.lit VALS)) := by
  decide

/-- The environment's choices along the run: thread 3 at the first
claim, `v = 1` in ring 3, `op = 2` (switch out) in the kernel, thread
4 at the second claim; the rest are unread. -/
def laxTrace : List Nat :=
  [0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0, 0,0,0,0,1,0,0,0,0,2,
   0,0,0,0,0,0,0,0,0,0, 1,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0]

def steps (prog : List Instr) (vs : List Nat) (s : Sys 1) : Sys 1 :=
  vs.foldl (fun s v => step prog s 0 v) s

theorem reach_steps {prog : List Instr} {s0 : Sys 1} (vs : List Nat) :
    ∀ (s : Sys 1), Reach prog s0 s → Reach prog s0 (steps prog vs s) := by
  induction vs with
  | nil => intro s h; exact h
  | cons v vs ih => intro s h; exact ih _ (Reach.next 0 v h)

def laxBad : Sys 1 := steps progLax laxTrace (initAt RESUME_LAX 1)

/-- The bad state is reached: thread 4 in ring 3 on CPU 0 (its `st` is
`ON + 0`, the CPU is at the compute), the CPU holding thread 3's
registers and not thread 4's. -/
theorem lax_breaks_prog :
    ∃ s : Sys 1, Reach progLax (initAt RESUME_LAX 1) s ∧
      (s.cpu 0).pc = 14 ∧ run (s.cpu 0) = 4 ∧ s.g "st" 4 = ON + 0 ∧
      s.g "reg" 0 = s.g "val" 3 ∧ s.g "reg" 0 ≠ s.g "val" 4 :=
  ⟨laxBad, reach_steps _ _ Reach.refl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- No reading of the lax program's pcs that calls the compute ring 3
makes it a program of the machine under `Step False`: the bad state
would satisfy `user_registers`. -/
theorem lax_not_simulated (P : Nat → Nat → Fpu.Phase Nat) (hP : ∀ c, P 14 c = .user c) :
    ¬ ∀ s : Sys 1, Reach progLax (initAt RESUME_LAX 1) s → Fpu.Reach False (absP P s) := by
  intro hsim
  obtain ⟨s, hr, hpc, _, hst, _, hne⟩ := lax_breaks_prog
  have hR := hsim s hr
  have hst0 : s.g "st" 4 = ON + (0 : Fin 1).val := hst
  have hph : (absP P s).phase 4 = .user 0 := by
    show absPhase P s 4 = _; rw [absPhase_on P hst0, hpc]; exact hP 0
  have key := Fpu.user_registers hR 4 0 hph
  have hv : (absP P s).val 4 = s.g "val" 4 := by
    show absVal s 4 = _; rw [absVal_on hst0, hpc]; simp [W]
  exact hne (hv ▸ key)

/-- info: 'Arch.FpuEntry.lax_breaks_prog' depends on axioms: [propext] -/
#guard_msgs in #print axioms lax_breaks_prog

end Arch.FpuEntry
