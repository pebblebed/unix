-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.stub_post
import time.tick
import time.callout

/-!
# arch/x86_64/hal/timer_stub.lean

The timer's stub (hal/apic.c, `timer_handler`; PLAN.md X11a, X10's
row 10) as one program with its callees' bodies in it, and the
theorem that it ends within `STUB_TICK_MAX` of its own steps,
waiting on nobody.

    timer_handler
      tick_stub()                  time/tick.lean's `stub`, its text:
        fetch_add(&ticks, 1)
        sched_tick()               scheduler/sched.c, trusted
        callout_tick_stub()        time/callout_glue.c, trusted
          if (timer_thread && callout_due())
                                   time/callout.lean's `due`
            handoff_post(...)      stub_post.lean: the post, the wake
      apic_eoi()                   one wrmsr

The tick's text is tick.lean's own: `tickBody` is `Time.Tick.stub`
with its two primitives replaced by the bodies (`inl`), so the
fetch-and-add is the one tick.lean proves the count's only write.
`callout_due` is callout.lean's `due`, the statement its program
calls, and the post's wake is threads/thread.lean's CAS and
scheduler/wakelist.lean's push (stub_post.lean). sched_tick and
callout_tick_stub are trusted C, counted by reading: written here as
their text has them, a load, a store, a test or `me()` an
instruction, `&&` as nested tests, sched_tick's loop over the NPRIO
levels written out a trip a level. Their axiom line
is arch/x86_64/INVARIANTS.md's (the stubs' line under "Constants").

Why counted and not emitted: each is a few lines inside a trusted
file with other trusted functions beside it (sched.c, callout_glue.c,
apic.c's static handlers); emitting them as hal/trap.lean was would
split those files and change what C is compiled, for bodies whose
every path is in the statement below. The bound's claim is about the
text's paths; what is trusted is that the C has the paths written
here and that a model step is a bounded number of instructions.

The model's words are named as the modules they come from name them:
callout.lean's `ticks[c]` is the CPU's own count (`ccb.ticks`), and
tick.lean's `ticks` the shared one, a different word of the C that
the model's store keeps at index 0 of the same name. No value enters
the bound (stub_line.lean: the rank is a function of the pc alone),
so the aliasing changes nothing proved here.

What is proved: `prog_ok` (no loop, no switch: the text has no way
back) and `rank_zero` (the longest path from the first instruction
is `STUB_TICK_MAX` instructions), so `timer_stub_bounded`: from pc 0,
along any run in which the CPU takes `STUB_TICK_MAX` steps of its own,
with anything at all between them that leaves its own pc and locals,
it is at the program's end, the handler's return. Nothing in the
text waits: no spin, no lock, no loop.
-/

set_option warningAsError true

namespace Arch.Stub.Timer
open Model Arch.Stub

/-- The C's NPRIO (scheduler/ccb.h). -/
def NPRIO : Nat := 4

/-- One queue's head at level `p`: `if (c->Q[p] != THREAD_NONE) any = 1;`. -/
def tickHead (q : String) (p : Nat) : Stmt :=
  .seq (.load "h" (Ref.at q (.add (.mul (.var "c") (.lit NPRIO)) (.lit p))))
       (.ite (.ne (.var "h") (.sym "THREAD_NONE" 0)) (.assign "any" (.lit 1)) .skip)

/-- One trip of sched_tick's loop, at level `p`: the loop's own step
and test, the two heads, and which of the three the level is. -/
def tickTrip (p : Nat) : Stmt :=
  Time.Callout.seqs [
    .assign "p" (.lit p),
    .ite (.lt (.var "p") (.lit NPRIO))
      (Time.Callout.seqs [
        .assign "any" (.lit 0),
        tickHead "pin_head" p,
        tickHead "rq_head" p,
        .ite (.ne (.var "any") (.lit 0))
          (.ite (.lt (.var "p") (.var "lv")) (.assign "better" (.lit 1))
            (.ite (.eq (.var "p") (.var "lv")) (.assign "peer" (.lit 1))
              (.assign "worse" (.lit 1))))
          .skip])
      .skip]

/-- One trip of lend_epri's scan (concurrency/lend.c, emitted; called
by sched_tick for the runner's level now), at level `q`: the loop's
own test, the two counts, back before lent, and the answer if they
differ. The emitted scan returns from inside its loop; here a found
answer skips the trips after it (`fd`), which no path is longer
for. -/
def levelTrip (q : Nat) : Stmt :=
  Time.Callout.seqs [
    .assign "q" (.lit q),
    .ite (.and (.eq (.var "fd") (.lit 0)) (.lt (.var "q") (.var "bs")))
      (Time.Callout.seqs [
        .load "bk" (Ref.at "back" (.add (.mul (.var "cur") (.lit NPRIO)) (.lit q))),
        .load "ln" (Ref.at "lent" (.add (.mul (.var "cur") (.lit NPRIO)) (.lit q))),
        .ite (.ne (.var "bk") (.var "ln"))
          (Time.Callout.seqs [.assign "lv" (.lit q), .assign "fd" (.lit 1)])
          .skip])
      .skip]

/-- What the tick does with what it saw:

    if (better != 0) { c->below_ticks++; c->need_resched = 1; }
    else if (peer != 0) { if (sl == 0) c->need_resched = 1; }
    else if (worse != 0 && sl == 0) c->kept_ticks++;                 -/
def tickAsk : Stmt :=
  .ite (.ne (.var "better") (.lit 0))
    (Time.Callout.seqs [
      .load "bt" (Ref.at "below_ticks" (.var "c")),
      .store (Ref.at "below_ticks" (.var "c")) (.add (.var "bt") (.lit 1)),
      .store (Ref.at "need_resched" (.var "c")) (.lit 1)])
    (.ite (.ne (.var "peer") (.lit 0))
      (.ite (.eq (.var "sl") (.lit 0))
        (.store (Ref.at "need_resched" (.var "c")) (.lit 1)) .skip)
      (.ite (.ne (.var "worse") (.lit 0))
        (.ite (.eq (.var "sl") (.lit 0))
          (Time.Callout.seqs [
            .load "kt" (Ref.at "kept_ticks" (.var "c")),
            .store (Ref.at "kept_ticks" (.var "c")) (.add (.var "kt") (.lit 1))])
          .skip)
        .skip))

/-- `sched_tick()` (scheduler/sched.c):

    c = me(); c->ticks++;
    cur = c->current;
    if (cur == c->idle) return;
    sl = c->slice;
    if (sl > 0) c->slice = --sl;
    lv = lend_epri(cur, cur->prio);       (since PEB-1169: the runner's
                                           level now, not cur->qlv)
    better = 0, peer = 0, worse = 0;
    for (p = 0; p < NPRIO; p++) {
        any = 0;
        if (c->pin_head[p] != THREAD_NONE) any = 1;
        if (c->rq_head[p] != THREAD_NONE) any = 1;
        if (any != 0) {
            if (p < lv) better = 1;
            else if (p == lv) peer = 1;
            else worse = 1;
        }
    }
    (what it asks: `tickAsk`)

The loop is written out, a trip a level and the last step and test
after them: NPRIO is a constant of the C, so the text has NPRIO trips
and no way back. So is lend_epri's scan (`levelTrip`): its base is a
thread's prio, at most NPRIO (thread_fill's callers, read), so NPRIO
trips are every trip it can make. The heads are named as the C's
fields; the run queue's own modules call them one array, which no
bound reads. -/
def schedTick : Stmt :=
  Time.Callout.seqs [
    meS "c",
    .load "tk" (Time.Callout.ticksOf (.var "c")),
    .store (Time.Callout.ticksOf (.var "c")) (.add (.var "tk") (.lit 1)),
    .load "cur" (Ref.at "current" (.var "c")),
    .load "idl" (Ref.at "idle" (.var "c")),
    .ite (.ne (.var "cur") (.var "idl"))
      (Time.Callout.seqs ([
        .load "sl" (Ref.at "slice" (.var "c")),
        .ite (.lt (.lit 0) (.var "sl"))
          (Time.Callout.seqs [
            .assign "sl" (.sub (.var "sl") (.lit 1)),
            .store (Ref.at "slice" (.var "c")) (.var "sl")])
          .skip,
        .load "bs" (Ref.at "prio" (.var "cur")),
        .assign "fd" (.lit 0)] ++
        (List.range NPRIO).map levelTrip ++
        [.ite (.eq (.var "fd") (.lit 0)) (.assign "lv" (.var "bs")) .skip,
        .assign "better" (.lit 0),
        .assign "peer" (.lit 0),
        .assign "worse" (.lit 0)] ++
        (List.range NPRIO).map tickTrip ++
        [.assign "p" (.lit NPRIO),
         .ite (.lt (.var "p") (.lit NPRIO)) .skip tickAsk]))
      .skip]

/-- `callout_tick_stub()` (time/callout_glue.c):

    c = me();
    if (c->timer_thread != THREAD_NONE && callout_due())
        handoff_post(&c->timer_pending, c->timer_thread);            -/
def calloutTickStub : Stmt :=
  Time.Callout.seqs [
    meS "c",
    .load "tt" (Ref.at "timer_thread" (.var "c")),
    .ite (.ne (.var "tt") (.sym "THREAD_NONE" 0))
      (Time.Callout.seqs [
        .call "callout_due()" Time.Callout.due,
        .ite (.ne (.var "r") (.lit 0))
          (Time.Callout.seqs [
            .load "t" (Ref.at "timer_thread" (.var "c")),
            .call "handoff_post(&c->timer_pending, c->timer_thread)" post])
          .skip])
      .skip]

/-- tick.lean's text with its two primitives' bodies put in. -/
def inl : Stmt → Stmt
  | .prim "sched_tick" => .call "sched_tick()" schedTick
  | .prim "callout_tick_stub" => .call "callout_tick_stub()" calloutTickStub
  | .seq a b => .seq (inl a) (inl b)
  | s => s

/-- `tick_stub()`, from time/tick.lean's `stub`. -/
def tickBody : Stmt := inl Time.Tick.stub

/-- `timer_handler`: the tick, then the EOI. -/
def handler : Stmt := .seq (.call "tick_stub()" tickBody) eoi

def prog : List Instr := compile handler 0

/-- The calls, in the order of the text, each callee's inside it. -/
theorem calls_eq : callTexts handler =
    ["tick_stub()", "sched_tick()", "callout_tick_stub()", "callout_due()",
     "hm = callout_peek_min()",
     "handoff_post(&c->timer_pending, c->timer_thread)",
     "(void)sched_stub_wake(t, this_ccb())", "thread_wake(t)", "wakelist_push(t, d)",
     "smp_send_resched(d)", "apic_eoi()"] := by decide

/-- The primitives, each one step: the two `wrmsr`s, the ICR's on the
path not taken from a stub of this CPU's. -/
theorem prims_eq : prims handler = ["wrmsr(X2APIC_ICR)", "wrmsr(X2APIC_EOI)"] := by decide

/-- No way back: no loop and no switch. -/
theorem prog_ok : lineOK prog = true := by decide +kernel

/-- The most steps the timer's stub takes, from its first instruction
to its return: the longest path through its text. -/
def STUB_TICK_MAX : Nat := 167

theorem rank_zero : rank prog 0 = STUB_TICK_MAX := by decide +kernel

/-- **The timer's stub ends within `STUB_TICK_MAX` of its own steps,
waiting on nobody.** From the handler's first instruction, along any
run in which the CPU takes `STUB_TICK_MAX` steps of its own, and
anything at all happens between them that leaves its own pc and
locals (the other CPUs' steps, any memory), it is at the program's
end. -/
theorem timer_stub_bounded {n : Nat} {k : Fin n} {s s' : Sys n} {c : Nat}
    (hr : Run prog k s s' c) (h0 : (s.cpu k).pc = 0) (hc : STUB_TICK_MAX ≤ c) :
    (s'.cpu k).pc = prog.length :=
  ends_within prog_ok hr h0 (by rw [rank_zero]; exact hc)

/-- The ranking itself (recipe 11), for `Ranked.bound`. -/
theorem timer_stub_ranked {n : Nat} (s0 : Sys n) (k : Fin n) :
    Ranked prog s0 (Pend prog k) (fun _ j => j = k) (fun s m => m = rank prog (s.cpu k).pc) :=
  ranked prog_ok s0 k

/-- info: 'Arch.Stub.Timer.timer_stub_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms timer_stub_bounded

end Arch.Stub.Timer
