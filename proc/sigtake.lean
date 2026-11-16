-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import concurrency.adaptive_spec

/-!
# proc/sigtake.lean

The taking of a pending signal and the changing of an action
(proc/INVARIANTS.md, "Signals"), written in `model/Lang.lean`. This
module is the program; proc/sigtake_step.lean proves it and
proc/sigtake_gen.lean prints proc/sigtake.c; proc/sigtake_sim.py
runs it on random interleavings and checks what is proved there, and
that a send is matched by one take or one cancel.

The words. A pending set and a mask are sixty-four bits of one word
in the C. Here each bit is a cell, a word of its own: `gp[sig]` the
group's pending set, `tp[t * 65 + sig]` thread t's, `mk[t * 65 + sig]`
its mask (the stride exceeds every signal number, 1 to 64), and
`hd[sig]` the group's handler for the signal: SIG_DFL, SIG_IGN or an
address, and the senders' slots, `gf[sig]` the group's and
`tf[t * 65 + sig]` thread t's (who sent the pending signal: a
`struct sigsender` and a pid in the C, a word here). The C reaches
a cell through a primitive that reads or writes the one bit
(proc/sigtake_prims.h), named by a `call`'s text with the cell's
load or store as its body; that a word read and
written whole under proc_lock is sixty-four such cells is what is
read of them.

    sig_take(t, p, out)    the lowest signal pending for the thread
                           that it does not block, its own before the
                           group's; its sender's slot read and its
                           cell cleared, by one call (sig_thread_take,
                           sig_group_take: the slot loaded into `fr`,
                           which the C copies to out->from, then the
                           cell stored 0); and what the
                           group's action makes of it: dropped,
                           default, or a handler (SA_RESETHAND then
                           resets the handler); for the first
                           process (sig_is_init) a default is
                           dropped, SIGKILL's and SIGSTOP's excepted.
                           0 when there is none.
    sig_action_swap(p, sig, has_act, act, old)
                           rt_sigaction's change: refused for a
                           number that is no signal, and for a new
                           action for SIGKILL or SIGSTOP.
    sig_fault_action(t, p, sig, out)
                           a fault's signal (proc/signal.c's
                           proc_fault_signal): handled when the
                           handler is an address and the signal is not
                           blocked, SA_RESETHAND then resetting it.
    sig_post_group(p, sig, from), sig_post_thread(t, sig, pid)
                           a send (proc/proc.c's post_signal,
                           notify_parent, kill_thread): the cell
                           read; if it is clear, the sender's slot
                           written; the cell set. A second send while
                           the signal is pending keeps the first's
                           sender.

Each is called with proc_lock held, which is the caller's to do
(proc/signal.c and proc/sys.c, trusted): the test takes the lock
around each, by the adaptive lock's specification
(concurrency/adaptive_spec.lean).

The test program. Every CPU is a thread of one group and, forever,
one of: outside the lock, a change of one cell of its own mask, never
SIGKILL's or SIGSTOP's (proc/sigmask.lean proves that of the word);
under the lock, `sig_take`; `sig_action_swap` with any handler; a
send to the group or to any thread (`sig_post_group`,
`sig_post_thread`, from any sender); a cancel (the group's cell and a
thread's cleared: a stop and a continue cancel each other as they are
sent, proc/proc.c); a fault's action for any signal
(`sig_fault_action`; the faults' are SIGSEGV, SIGBUS, SIGFPE and
SIGILL). The cancel stands for proc/proc.c's, which is
trusted.

Assumptions beyond the model. One thread per CPU; the semantics is
sequentially consistent (the mask's cell is the thread's own word,
written outside the lock, which model/DRF.lean's discipline does not
cover: the x86-TSO form is owed). The primitives that carry the
signal and the action to the caller touch no modelled word; that
sig_is_init answers whether the group is the first process (pid 1)
is read, not proved: the model's answer is any of the two; that
sig_thread_take's and sig_group_take's copy to out->from is the
model's `fr`, and that sig_group_from's and sig_thread_from's store
of the sender is the model's store of a word to the slot, is read,
not proved.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Sigtake
open Model
open Concurrency.Adaptive (initCpu)
open Concurrency.Adaptive.Spec (absAcquire absRelease)

/-! ## Constants and words -/

def einval : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)
def nsig1 : Expr := .sym "NSIG + 1" 65
def sigKill : Expr := .sym "SIGKILL" 9
def sigStop : Expr := .sym "SIGSTOP" 19
def sigChld : Expr := .sym "SIGCHLD" 17
def sigCont : Expr := .sym "SIGCONT" 18
def sigUrg : Expr := .sym "SIGURG" 23
def sigWinch : Expr := .sym "SIGWINCH" 28
def sigDfl : Expr := .sym "SIG_DFL" 0
def sigIgn : Expr := .sym "SIG_IGN" 1
/-- What became of the signal taken. -/
def actNone : Expr := .sym "SIG_TAKE_NONE" 0
def actDrop : Expr := .sym "SIG_TAKE_DROP" 1
def actDefault : Expr := .sym "SIG_TAKE_DEFAULT" 2
def actHandler : Expr := .sym "SIG_TAKE_HANDLER" 3
/-- proc_lock, as the adaptive lock's specification names a lock. -/
def lockSym : Expr := .sym "&proc_lock" 1

/-- A signal's cell in a thread's row: the stride exceeds every
signal number. -/
def cell (thr sig : Expr) : Expr := .add (.mul thr (.lit 65)) sig

/-- The group's pending set, a cell per signal. -/
def gpOf (sig : Expr) : Ref := Ref.at "gp" sig
/-- A thread's pending set and its mask. -/
def tpOf (thr sig : Expr) : Ref := Ref.at "tp" (cell thr sig)
def mkOf (thr sig : Expr) : Ref := Ref.at "mk" (cell thr sig)
/-- The group's handler for a signal: SIG_DFL, SIG_IGN, or an address. -/
def hdOf (sig : Expr) : Ref := Ref.at "hd" sig
/-- Who sent a pending signal: the group's slot, and a thread's. -/
def gfOf (sig : Expr) : Ref := Ref.at "gf" sig
def tfOf (thr sig : Expr) : Ref := Ref.at "tf" (cell thr sig)

def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

/-! ## The sections -/

/-- `sig_take(t, p, out)`: the lowest signal pending for the thread
that it does not block, its own before the group's; the cell cleared;
what the group's disposition makes of it. The signal is `sg` (0:
none), the outcome `act`. -/
def takeS : Stmt := seqs
  [ .assign "sg" (.lit 0),
    .assign "own" (.lit 0),
    .assign "act" actNone,
    .assign "s" (.lit 1),
    .«while» (.and (.lt (.var "s") nsig1) (.eq (.var "sg") (.lit 0))) (seqs
      [ .call "pd = sig_thread_has(t, s)" (.load "pd" (tpOf .cpu (.var "s"))),
        .call "bl = sig_blocked(t, s)" (.load "bl" (mkOf .cpu (.var "s"))),
        .ite (.and (.ne (.var "pd") (.lit 0)) (.eq (.var "bl") (.lit 0)))
          (.seq (.assign "sg" (.var "s")) (.assign "own" (.lit 1)))
          (.assign "s" (.add (.var "s") (.lit 1))) ]),
    .ite (.eq (.var "sg") (.lit 0)) (seqs
      [ .assign "s" (.lit 1),
        .«while» (.and (.lt (.var "s") nsig1) (.eq (.var "sg") (.lit 0))) (seqs
          [ .call "pd = sig_group_has(p, s)" (.load "pd" (gpOf (.var "s"))),
            .call "bl = sig_blocked(t, s)" (.load "bl" (mkOf .cpu (.var "s"))),
            .ite (.and (.ne (.var "pd") (.lit 0)) (.eq (.var "bl") (.lit 0)))
              (.assign "sg" (.var "s"))
              (.assign "s" (.add (.var "s") (.lit 1))) ]) ])
      .skip,
    .ite (.ne (.var "sg") (.lit 0)) (seqs
      [ .prim "sig_take_sender(sg, out)",
        .ite (.ne (.var "own") (.lit 0))
          (.call "sig_thread_take(t, sg, out)"
            (.seq (.load "fr" (tfOf .cpu (.var "sg"))) (.store (tpOf .cpu (.var "sg")) (.lit 0))))
          (.call "sig_group_take(p, sg, out)"
            (.seq (.load "fr" (gfOf (.var "sg"))) (.store (gpOf (.var "sg")) (.lit 0)))),
        .prim "sig_take_action(p, sg, out)",
        .call "h = sig_handler(p, sg)" (.load "h" (hdOf (.var "sg"))),
        -- ignored: SIG_IGN, or SIG_DFL for a signal ignored by default;
        -- written as a conjunction of disjunctions, which the printer
        -- parenthesises (a conjunction under a disjunction it does not)
        .ite (.and (.ne (.var "sg") sigKill)
                (.and (.or (.eq (.var "h") sigIgn) (.eq (.var "h") sigDfl))
                  (.or (.eq (.var "h") sigIgn)
                    (.or (.or (.eq (.var "sg") sigChld) (.eq (.var "sg") sigCont))
                         (.or (.eq (.var "sg") sigUrg) (.eq (.var "sg") sigWinch))))))
          (.assign "act" actDrop)
          (.ite (.eq (.var "h") sigDfl)
            (.assign "act" actDefault)
            (seqs
              [ .call "rh = sig_resethand(p, sg)" (.choose "rh" (.lit 2)),
                .ite (.ne (.var "rh") (.lit 0))
                  (.call "sig_handler_reset(p, sg)" (.store (hdOf (.var "sg")) sigDfl))
                  .skip,
                .assign "act" actHandler ])),
        -- the first process takes no signal by its default action:
        -- dropped, SIGKILL and SIGSTOP excepted, which proc/proc.c
        -- drops for it as they are sent
        .call "ini = sig_is_init(p)" (.choose "ini" (.lit 2)),
        .ite (.and (.ne (.var "ini") (.lit 0))
                (.and (.eq (.var "act") actDefault)
                  (.and (.ne (.var "sg") sigKill) (.ne (.var "sg") sigStop))))
          (.assign "act" actDrop)
          .skip ])
      .skip ]

/-- `sig_action_swap(p, sig, has_act, act, old)`: rt_sigaction's
change, refused for a signal that is none, or for a new action for
SIGKILL or SIGSTOP. The result is `r`. The new action's handler is
any word. -/
def actionS : Stmt := seqs
  [ .assign "r" einval,
    .ite (.and (.lt (.lit 0) (.var "sig")) (.lt (.var "sig") nsig1))
      (.ite (.and (.ne (.var "has_act") (.lit 0))
              (.or (.eq (.var "sig") sigKill) (.eq (.var "sig") sigStop)))
        .skip
        (seqs
          [ .prim "sig_action_old(p, sig, old)",
            .ite (.ne (.var "has_act") (.lit 0))
              (.call "sig_action_put(p, sig, act)"
                (.seq (.choose "hv" (.lit (2 ^ 64))) (.store (hdOf (.var "sig")) (.var "hv"))))
              .skip,
            .assign "r" (.lit 0) ]))
      .skip ]

/-- `sig_post_group(p, sig, from)`: a send to the group (proc/proc.c's
post_signal and notify_parent). The cell read; if it is clear, the
sender's slot written (any word: who sent it); the cell set. A second
send while the signal is pending keeps the first's sender. -/
def postGroupS : Stmt := seqs
  [ .call "pd = sig_group_has(p, sig)" (.load "pd" (gpOf (.var "sig"))),
    .ite (.eq (.var "pd") (.lit 0))
      (.call "sig_group_from(p, sig, from)"
        (.seq (.choose "fv" (.lit (2 ^ 64))) (.store (gfOf (.var "sig")) (.var "fv"))))
      .skip,
    .call "sig_group_set(p, sig)" (.store (gpOf (.var "sig")) (.lit 1)) ]

/-- `sig_post_thread(t, sig, pid)`: a send to one thread (proc/proc.c's
kill_thread, for tkill and tgkill), the thread being `to`; as the
group's. -/
def postThreadS : Stmt := seqs
  [ .call "pd = sig_thread_has(t, sig)" (.load "pd" (tpOf (.var "to") (.var "sig"))),
    .ite (.eq (.var "pd") (.lit 0))
      (.call "sig_thread_from(t, sig, pid)"
        (.seq (.choose "fv" (.lit (2 ^ 64))) (.store (tfOf (.var "to") (.var "sig")) (.var "fv"))))
      .skip,
    .call "sig_thread_set(t, sig)" (.store (tpOf (.var "to") (.var "sig")) (.lit 1)) ]

/-- `sig_fault_action(t, p, sig, out)`: a fault's signal for the
faulting thread (proc/signal.c's proc_fault_signal; SIGSEGV, SIGBUS,
SIGFPE or SIGILL, arch/x86_64/hal/user.c). The action copied out; the
handler and the thread's mask read; handled (`hdl`) when the handler
is neither SIG_DFL nor SIG_IGN and the signal is not blocked, and
then SA_RESETHAND resets the handler, as `takeS`'s last branch does.
Not handled, the caller ends the group with the signal. -/
def faultS : Stmt := seqs
  [ .assign "hdl" (.lit 0),
    .prim "sig_action_old(p, sig, out)",
    .call "h = sig_handler(p, sig)" (.load "h" (hdOf (.var "sig"))),
    .call "bl = sig_blocked(t, sig)" (.load "bl" (mkOf .cpu (.var "sig"))),
    .ite (.and (.and (.ne (.var "h") sigDfl) (.ne (.var "h") sigIgn)) (.eq (.var "bl") (.lit 0)))
      (seqs
        [ .call "rh = sig_resethand(p, sig)" (.choose "rh" (.lit 2)),
          .ite (.ne (.var "rh") (.lit 0))
            (.call "sig_handler_reset(p, sig)" (.store (hdOf (.var "sig")) sigDfl))
            .skip,
          .assign "hdl" (.lit 1) ])
      .skip ]

/-! ## The test program -/

/-- What every CPU in the proof runs, forever: a thread of the group
changes its own mask (never SIGKILL's cell or SIGSTOP's:
proc/sigmask.lean), or under proc_lock takes a signal, sends one to
the group or to a thread (the sends emitted), cancels one (a stop and a continue cancel
each other as they are sent), changes an action, or acts on a fault's
signal. -/
def test (acq rel : Stmt) : Stmt :=
  let lock : Stmt := .seq (.assign "l" lockSym) (.call "adaptive_acquire(&proc_lock)" acq)
  let unlock : Stmt := .call "adaptive_release(&proc_lock)" rel
  .seq initCpu
  (.«while» .tt (seqs
    [ .choose "op" (.lit 7),
      .choose "sig" (.lit 66),
      .choose "to" (.lit 65536),
      .choose "has_act" (.lit 2),
      .ite (.eq (.var "op") (.lit 0))
        (.ite (.and (.and (.lt (.lit 0) (.var "sig")) (.lt (.var "sig") nsig1))
                (.and (.ne (.var "sig") sigKill) (.ne (.var "sig") sigStop)))
          (.seq (.choose "bv" (.lit 2)) (.store (mkOf .cpu (.var "sig")) (.var "bv")))
          .skip)
        (seqs
          [ lock,
            .ite (.eq (.var "op") (.lit 1)) (.call "sig_take(t, p, out)" takeS)
              (.ite (.eq (.var "op") (.lit 2))
                (.call "sig_action_swap(p, sig, has_act, act, old)" actionS)
                (.ite (.and (.lt (.lit 0) (.var "sig")) (.lt (.var "sig") nsig1))
                  (.ite (.eq (.var "op") (.lit 3)) (.call "sig_post_group(p, sig, from)" postGroupS)
                    (.ite (.eq (.var "op") (.lit 4)) (.call "sig_post_thread(t, sig, pid)" postThreadS)
                      (.ite (.eq (.var "op") (.lit 5))
                        (.seq (.store (gpOf (.var "sig")) (.lit 0))
                              (.store (tpOf (.var "to") (.var "sig")) (.lit 0)))
                        (.call "sig_fault_action(t, p, sig, out)" faultS))))
                  .skip)),
            unlock ]) ]))

/-- The program the proofs are of: the lock by its specification. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named. -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 122,   -- 2
      .choose "op" (.lit 7),   -- 3
      .choose "sig" (.lit 66),   -- 4
      .choose "to" (.lit 65536),   -- 5
      .choose "has_act" (.lit 2),   -- 6
      .br (.eq (.var "op") (.lit 0)) 13,   -- 7
      .br (.and (.and (.lt (.lit 0) (.var "sig")) (.lt (.var "sig") (.sym "NSIG + 1" 65))) (.and (.ne (.var "sig") (.sym "SIGKILL" 9)) (.ne (.var "sig") (.sym "SIGSTOP" 19)))) 12,   -- 8
      .choose "bv" (.lit 2),   -- 9
      .store (Ref.at "mk" (.add (.mul .cpu (.lit 65)) (.var "sig"))) (.var "bv"),   -- 10
      .jmp 12,   -- 11
      .jmp 121,   -- 12
      .assign "l" (.sym "&proc_lock" 1),   -- 13
      .assign "me" .cpu,   -- 14
      .load "self" (Ref.at "current" (.var "me")),   -- 15
      .br .tt 22,   -- 16
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 17
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 21,   -- 18
      .jmp 22,   -- 19
      .jmp 21,   -- 20
      .jmp 16,   -- 21
      .br (.eq (.var "op") (.lit 1)) 74,   -- 22
      .assign "sg" (.lit 0),   -- 23
      .assign "own" (.lit 0),   -- 24
      .assign "act" (.sym "SIG_TAKE_NONE" 0),   -- 25
      .assign "s" (.lit 1),   -- 26
      .br (.and (.lt (.var "s") (.sym "NSIG + 1" 65)) (.eq (.var "sg") (.lit 0))) 36,   -- 27
      .load "pd" (Ref.at "tp" (.add (.mul .cpu (.lit 65)) (.var "s"))),   -- 28
      .load "bl" (Ref.at "mk" (.add (.mul .cpu (.lit 65)) (.var "s"))),   -- 29
      .br (.and (.ne (.var "pd") (.lit 0)) (.eq (.var "bl") (.lit 0))) 34,   -- 30
      .assign "sg" (.var "s"),   -- 31
      .assign "own" (.lit 1),   -- 32
      .jmp 35,   -- 33
      .assign "s" (.add (.var "s") (.lit 1)),   -- 34
      .jmp 27,   -- 35
      .br (.eq (.var "sg") (.lit 0)) 47,   -- 36
      .assign "s" (.lit 1),   -- 37
      .br (.and (.lt (.var "s") (.sym "NSIG + 1" 65)) (.eq (.var "sg") (.lit 0))) 46,   -- 38
      .load "pd" (Ref.at "gp" (.var "s")),   -- 39
      .load "bl" (Ref.at "mk" (.add (.mul .cpu (.lit 65)) (.var "s"))),   -- 40
      .br (.and (.ne (.var "pd") (.lit 0)) (.eq (.var "bl") (.lit 0))) 44,   -- 41
      .assign "sg" (.var "s"),   -- 42
      .jmp 45,   -- 43
      .assign "s" (.add (.var "s") (.lit 1)),   -- 44
      .jmp 38,   -- 45
      .jmp 47,   -- 46
      .br (.ne (.var "sg") (.lit 0)) 73,   -- 47
      .prim "sig_take_sender(sg, out)",   -- 48
      .br (.ne (.var "own") (.lit 0)) 53,   -- 49
      .load "fr" (Ref.at "tf" (.add (.mul .cpu (.lit 65)) (.var "sg"))),   -- 50
      .store (Ref.at "tp" (.add (.mul .cpu (.lit 65)) (.var "sg"))) (.lit 0),   -- 51
      .jmp 55,   -- 52
      .load "fr" (Ref.at "gf" (.var "sg")),   -- 53
      .store (Ref.at "gp" (.var "sg")) (.lit 0),   -- 54
      .prim "sig_take_action(p, sg, out)",   -- 55
      .load "h" (Ref.at "hd" (.var "sg")),   -- 56
      .br (.and (.ne (.var "sg") (.sym "SIGKILL" 9)) (.and (.or (.eq (.var "h") (.sym "SIG_IGN" 1)) (.eq (.var "h") (.sym "SIG_DFL" 0))) (.or (.eq (.var "h") (.sym "SIG_IGN" 1)) (.or (.or (.eq (.var "sg") (.sym "SIGCHLD" 17)) (.eq (.var "sg") (.sym "SIGCONT" 18))) (.or (.eq (.var "sg") (.sym "SIGURG" 23)) (.eq (.var "sg") (.sym "SIGWINCH" 28))))))) 60,   -- 57
      .assign "act" (.sym "SIG_TAKE_DROP" 1),   -- 58
      .jmp 68,   -- 59
      .br (.eq (.var "h") (.sym "SIG_DFL" 0)) 63,   -- 60
      .assign "act" (.sym "SIG_TAKE_DEFAULT" 2),   -- 61
      .jmp 68,   -- 62
      .choose "rh" (.lit 2),   -- 63
      .br (.ne (.var "rh") (.lit 0)) 67,   -- 64
      .store (Ref.at "hd" (.var "sg")) (.sym "SIG_DFL" 0),   -- 65
      .jmp 67,   -- 66
      .assign "act" (.sym "SIG_TAKE_HANDLER" 3),   -- 67
      .choose "ini" (.lit 2),   -- 68
      .br (.and (.ne (.var "ini") (.lit 0)) (.and (.eq (.var "act") (.sym "SIG_TAKE_DEFAULT" 2)) (.and (.ne (.var "sg") (.sym "SIGKILL" 9)) (.ne (.var "sg") (.sym "SIGSTOP" 19))))) 72,   -- 69
      .assign "act" (.sym "SIG_TAKE_DROP" 1),   -- 70
      .jmp 72,   -- 71
      .jmp 73,   -- 72
      .jmp 120,   -- 73
      .br (.eq (.var "op") (.lit 2)) 87,   -- 74
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 75
      .br (.and (.lt (.lit 0) (.var "sig")) (.lt (.var "sig") (.sym "NSIG + 1" 65))) 86,   -- 76
      .br (.and (.ne (.var "has_act") (.lit 0)) (.or (.eq (.var "sig") (.sym "SIGKILL" 9)) (.eq (.var "sig") (.sym "SIGSTOP" 19)))) 79,   -- 77
      .jmp 85,   -- 78
      .prim "sig_action_old(p, sig, old)",   -- 79
      .br (.ne (.var "has_act") (.lit 0)) 84,   -- 80
      .choose "hv" (.lit 18446744073709551616),   -- 81
      .store (Ref.at "hd" (.var "sig")) (.var "hv"),   -- 82
      .jmp 84,   -- 83
      .assign "r" (.lit 0),   -- 84
      .jmp 86,   -- 85
      .jmp 120,   -- 86
      .br (.and (.lt (.lit 0) (.var "sig")) (.lt (.var "sig") (.sym "NSIG + 1" 65))) 120,   -- 87
      .br (.eq (.var "op") (.lit 3)) 96,   -- 88
      .load "pd" (Ref.at "gp" (.var "sig")),   -- 89
      .br (.eq (.var "pd") (.lit 0)) 94,   -- 90
      .choose "fv" (.lit 18446744073709551616),   -- 91
      .store (Ref.at "gf" (.var "sig")) (.var "fv"),   -- 92
      .jmp 94,   -- 93
      .store (Ref.at "gp" (.var "sig")) (.lit 1),   -- 94
      .jmp 119,   -- 95
      .br (.eq (.var "op") (.lit 4)) 104,   -- 96
      .load "pd" (Ref.at "tp" (.add (.mul (.var "to") (.lit 65)) (.var "sig"))),   -- 97
      .br (.eq (.var "pd") (.lit 0)) 102,   -- 98
      .choose "fv" (.lit 18446744073709551616),   -- 99
      .store (Ref.at "tf" (.add (.mul (.var "to") (.lit 65)) (.var "sig"))) (.var "fv"),   -- 100
      .jmp 102,   -- 101
      .store (Ref.at "tp" (.add (.mul (.var "to") (.lit 65)) (.var "sig"))) (.lit 1),   -- 102
      .jmp 119,   -- 103
      .br (.eq (.var "op") (.lit 5)) 108,   -- 104
      .store (Ref.at "gp" (.var "sig")) (.lit 0),   -- 105
      .store (Ref.at "tp" (.add (.mul (.var "to") (.lit 65)) (.var "sig"))) (.lit 0),   -- 106
      .jmp 119,   -- 107
      .assign "hdl" (.lit 0),   -- 108
      .prim "sig_action_old(p, sig, out)",   -- 109
      .load "h" (Ref.at "hd" (.var "sig")),   -- 110
      .load "bl" (Ref.at "mk" (.add (.mul .cpu (.lit 65)) (.var "sig"))),   -- 111
      .br (.and (.and (.ne (.var "h") (.sym "SIG_DFL" 0)) (.ne (.var "h") (.sym "SIG_IGN" 1))) (.eq (.var "bl") (.lit 0))) 119,   -- 112
      .choose "rh" (.lit 2),   -- 113
      .br (.ne (.var "rh") (.lit 0)) 117,   -- 114
      .store (Ref.at "hd" (.var "sig")) (.sym "SIG_DFL" 0),   -- 115
      .jmp 117,   -- 116
      .assign "hdl" (.lit 1),   -- 117
      .jmp 119,   -- 118
      .jmp 120,   -- 119
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 120
      .jmp 2   -- 121
    ] := by
  decide

end Proc.Sigtake
