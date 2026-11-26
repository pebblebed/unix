-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import devices.tty.ldisc_lock
import devices.tty.ldisc_latch
import devices.tty.tty_io
import devices.tty.tty_lockF
import model.Wait

/-!
# devices/tty/tty_rw.lean

The terminal's entries in one program: `tty_input` (tty_io.lean's
statement, unchanged), and `tty_read`, `tty_poll`, `tty_ioctl` and
`tty_write`, which were tty.c's (PLAN.md, the proof backlog, "The
terminal's line discipline", owed 1). tty_io_gen.lean prints the five
as tty_io.c.

`ttyRead`. A background reader is turned away by proc's check before
anything is taken. Then, for as long as the read is not answered: the
terminal's lock; on the first turn only, VMIN and VTIME loaded into
the call's own two locals (a read goes by the settings of its first
look, ldisc_latch.lean); VTIME's timer asked, in raw mode with VTIME
set; the discipline's call (`tty_ldisc_take`'s own body, ldisc.lean's,
and its result word, the caller's `rdo`); if it answered, the release
and the count; if the file is O_NONBLOCK, the release and EAGAIN; else
the sequence word read under the lock, the release, and the wait on
that word with the value read, after which a signal's kick is
ERESTARTSYS and anything else another turn.

`ttyPoll`: the lock, `tty_ldisc_readable`, the release, and POLLOUT
with POLLIN if it said so. `ttyIoctl`: proc's requests handed to proc;
proc's check before a request that changes the terminal; then under
the lock one of: the settings copied out; for the three forms of
TCSETS, the flush if it is TCSETSF, ICANON as it was, the new settings
stored (`tty_set_termios`, trusted: to the model the twenty-one words
the discipline reads, from the caller's argument, ldisc_lock.lean's
`storeTio`), ICANON as it is, and `tty_ldisc_mode` of the two; the
window size out or in; the count of queued bytes; TCFLSH's flush or
its EINVAL; ENOTTY. After the release, new settings are followed by
`tty_wake_readers`, always. The statement is a chain of tests where
tty.c had a switch with a fall-through; the requests' effects are the
same. `ttyWrite`: with TOSTOP, proc's check and its error; then
`tty_out` and the count. It takes no lock: the settings' word is read
outside it, as tty.c read it and the reference kernel does, and to
this program it is a load outside every region, so the theorems below
hold of it with no new argument (G5 owes its place under x86-TSO).

The test: every CPU, forever, is handed a byte and calls `tty_input`,
or calls `tty_read` with a count, or `tty_poll`, or `tty_ioctl` with
any request, argument and settings, or `tty_write` with a count. The lock is the adaptive lock's
specification, as in ldisc_lock.lean. Since the settings can be set,
every mode is reached and a read can wait.

What is proved, of every state reached from zeroed memory
(`reach_inv`), for any number of CPUs:

* `mutex`: at most one CPU has the terminal in hand, that is, is in a
  call of the discipline or anywhere between an acquire's return and a
  release (`heldT`); `free_good`, `held_good`: with none there, and at
  every one of the four locking functions' own lines under the lock, the
  terminal is well formed.
* `input_run`, `take_run`, `poll_run`, `call_run`: a CPU in a call,
  alone, reaches its end within the call's bound, every index in its
  array, with the terminal well formed and its results the
  specification's (`Io.Res`; `ResT`: whether the read is answered and
  with how many bytes are `Spec.take`'s for the count asked and the
  two locals the first turn loaded; `PollRes`: `Spec.readable`). A
  call's own text assigns none of the caller's locals that matter
  after it (`closed2`, `K2`), so the model's one namespace and C's
  by-value arguments agree. No other CPU's step moves a word a call
  reads (the `closed` checks; `tbl_ok`: an instruction outside the
  calls writes the lock's words and the sequence word only).
  `run_spec1`, `run_spec2` are the byte's and the read's of the exact
  state at the entry (`InPost`, `TakePostL`).
* `wake_called`, `sig_sent`: tty_io.lean's two, of this program.
* `read_answered`: tty_read is at the release that returns the count
  only after a call that answered the read.

How. Mutual exclusion is by refinement onto the lock alone
(tty_lockF.lean, a flat program with one idle pc; `sim_ok`). The calls
are closed regions, each the program cut at its end
(model/SeqRegion.lean), kept as a list (`regions`, `RegOK`): entered
with the terminal well formed, their runs the triples of
ldisc_input.lean, ldisc_latch.lean, ldisc_take.lean and
ldisc_lock.lean (`setTio_spec`). The instructions outside them are
not argued one by one: `tbl` says of an instruction and each pc it
can go to what the invariant needs (what it writes; that with nothing
in hand it goes to another such pc or returns from an acquire, and
with the lock in hand it stays so, enters a call at its first
instruction or has released; that the locals a result is kept in are
not assigned while the result is in use), `tbl_ok` checks the
program's text, and `step_out` is the one argument. Three branches
are read by name (`at_241`, `at_244`, `at_347`). A function added to
the test is its regions, its rows of `holdP`, `entryP`, `acqP` and
`phi`, and a new run of the checks: tty_poll and tty_ioctl cost no
new argument, nor tty_write, which has no region and whose `phi` rows
are all the idle pc (its branch's test moved tty_ioctl's pcs up by
one).

What it does not say. No lost wakeup is tty_rw_wait.lean's, of this
program, over this invariant. What `tty_ioctl` leaves for the
settings is, as in ldisc_lock.lean, `Spec.mode` between the settings
that were and whatever the twenty-one words then hold. The wait and
the wake are the sleep queue's specification to a client (`waitS`,
`Io.wakeS`). `proc_tty_check`, `proc_tty_ioctl`, `tty_now_ticks`,
`tty_vtime_left`, `tty_wait_readers`, tty_ioctl's five copies and `tty_out` are
primitives (tty_io_prims.h; arch/x86_64/INVARIANTS.md): to the model
the checks and the clock are any value, the timer any `expired` and
any ticks, and what the timer computes is trusted (PLAN.md, owed 4).
The open file's O_NONBLOCK is a word nobody here writes. `ResT` and
`PollRes` name a well-formed terminal and not the one the call found.
The lock's real bodies and x86-TSO are ldisc_real.lean's and
ldisc_tso.lean's arguments, not repeated for this program yet. The
invariant is also inductive from any well-formed terminal with the
lock free (`inv_from`, `reach_from`). Sequentially consistent; one
thread per CPU.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.RW
open Model Model.Seq Devices.Tty Concurrency.Adaptive

/-- The terminal's sequence word, as the reader loads it under the
lock. -/
def seqR : Ref := Ref.scalar "seq"
/-- The open file's O_NONBLOCK: a flag's word is whether its bit is
set, as the settings' are (ldisc.lean, "Memory"). files/'s word. -/
def nbR : Ref := Ref.at "ffl" (.sym "O_NONBLOCK" 0o4000)

/-- `proc_tty_check(t, SIGTTIN)` to a caller: 0, or the error a
background reader is answered with (its group has been stopped). -/
def checkS : Stmt := .choose "r" (.lit (2 ^ 64))
/-- `tty_now_ticks()`: the clock VTIME is kept on. -/
def nowS : Stmt := .choose "start" (.lit (2 ^ 64))
/-- `tty_vtime_left(...)`, trusted: the ticks still to wait, whether
the timer has run out, and its own two words of state. -/
def vtimeS : Stmt := seqs
  [ .choose "expired" (.lit 2), .choose "ticks" (.lit (2 ^ 64)), .choose "seen" (.lit (2 ^ 64)),
    .choose "mark" (.lit (2 ^ 64)) ]
/-- The call of the discipline: `tty_ldisc_take`'s body, and its
result word, which is the caller's `rdo`. -/
def takeCall : Stmt := .seq take (.load "rdo" readyR)
/-- `tty_wait_readers(t, sq, ticks)` to a caller: the sleep queue's
wait on the sequence word (devices/tty/ldisc_wait.lean, `waitS`), and
its reason. -/
def waitS : Stmt := seqs
  [ .load "cur" seqR, .choose "to" (.lit 2),
    .«while» (.and (.eq (v "cur") (v "sq")) (.eq (v "to") (.lit 0)))
      (seqs [ .load "cur" seqR, .choose "to" (.lit 2) ]),
    .choose "w" (.lit 4) ]

/-- `tty_read(t, f, buf, n)`. -/
def ttyRead (acq rel : Stmt) : Stmt := .block (seqs
  [ .call "r = proc_tty_check(t, SIGTTIN)" checkS,
    .ite (nz "r") .ret .skip,
    .call "start = tty_now_ticks()" nowS,
    .assign "seen" (.lit 0), .assign "mark" (v "start"),
    .assign "vmin" (.lit 0), .assign "vtime" (.lit 0), .assign "first" (.lit 1),
    .«while» .tt (seqs
      [ .ghost (.assign "l" (.lit 1)),
        .call "adaptive_acquire(&t->lock)" acq,
        .ite (nz "first")
          (seqs [ .load "vmin" (ccAt "VMIN" 6), .load "vtime" (ccAt "VTIME" 5),
                  .assign "first" (.lit 0) ]) .skip,
        .assign "expired" (.lit 0), .assign "ticks" (.lit 0),
        .load "canon" (lflag "ICANON" 0o2),
        .ite (.and (z "canon") (nz "vtime"))
          (.call "ticks = tty_vtime_left(t, vmin, vtime, start, &seen, &mark, &expired)" vtimeS)
          .skip,
        .call "got = tty_ldisc_take(t, buf, n, expired, vmin, vtime, &rdo)" takeCall,
        .ite (nz "rdo")
          (seqs [ .call "adaptive_release(&t->lock)" rel, .assign "r" (v "got"), .ret ]) .skip,
        .load "nb" nbR,
        .ite (nz "nb")
          (seqs [ .call "adaptive_release(&t->lock)" rel,
                  .assign "r" (.sym "ERR(EAGAIN)" (2 ^ 64 - 11)), .ret ]) .skip,
        .load "sq" seqR,
        .call "adaptive_release(&t->lock)" rel,
        .call "w = tty_wait_readers(t, sq, ticks)" waitS,
        .ite (.eq (v "w") (.sym "SLEEPQ_INTR" 3))
          (seqs [ .assign "r" (.sym "ERR(ERESTARTSYS)" (2 ^ 64 - 512)), .ret ]) .skip ]) ])

/-- `tty_poll(t)`: POLLOUT always, and POLLIN when a read would not
wait for input. -/
def ttyPoll (acq rel : Stmt) : Stmt := seqs
  [ .ghost (.assign "l" (.lit 1)),
    .call "adaptive_acquire(&t->lock)" acq,
    .call "rd = tty_ldisc_readable(t)" readable,
    .call "adaptive_release(&t->lock)" rel,
    .assign "ev" (.sym "POLLOUT" 4),
    .ite (nz "rd") (.assign "ev" (.sym "POLLIN | POLLOUT" 5)) .skip ]

def rq (name : String) (val : Nat) : Cond := .eq (v "req") (.sym name val)
/-- The three requests that set the terminal's settings. -/
def isSet : Cond := .or (rq "TCSETS" 0x5402) (.or (rq "TCSETSW" 0x5403) (rq "TCSETSF" 0x5404))
/-- The requests that are proc's: the foreground group and the session. -/
def isJob : Cond :=
  .or (rq "TIOCGPGRP" 0x540F) (.or (rq "TIOCSPGRP" 0x5410) (.or (rq "TIOCGSID" 0x5429)
    (.or (rq "TIOCSCTTY" 0x540E) (rq "TIOCNOTTY" 0x5422))))

/-- `tty_ioctl(t, req, arg, buf)`. The caller's `buf` holds the
argument (files/calls.c copies it in and out); the settings in it are
to the model the twenty-one locals `s0` to `s20`
(ldisc_lock.lean, `tioWords`), which `tty_set_termios`, trusted,
stores. -/
def ttyIoctl (acq rel : Stmt) : Stmt := .block (seqs
  [ .assign "r" (.lit 0),
    .ite isJob
      (seqs [ .call "r = proc_tty_ioctl(t, req, arg, buf)" checkS, .ret ]) .skip,
    .ite (.or isSet (rq "TCFLSH" 0x540B))
      (seqs [ .call "r = proc_tty_check(t, SIGTTOU)" checkS, .ite (nz "r") .ret .skip ]) .skip,
    .ghost (.assign "l" (.lit 1)),
    .call "adaptive_acquire(&t->lock)" acq,
    .ite (rq "TCGETS" 0x5401) (.prim "tty_get_termios")
      (.ite isSet
        (seqs [ .ite (rq "TCSETSF" 0x5404) (.call "tty_ldisc_flush(t)" flush) .skip,
                .load "was" (lflag "ICANON" 0o2),
                .call "tty_set_termios(t, buf)" Lock.storeTio,
                .load "now" (lflag "ICANON" 0o2),
                .call "tty_ldisc_mode(t, was, now)" mode ])
        (.ite (rq "TIOCGWINSZ" 0x5413) (.prim "tty_get_winsize")
          (.ite (rq "TIOCSWINSZ" 0x5414) (.prim "tty_set_winsize")
            (.ite (rq "FIONREAD" 0x541B) (.prim "tty_fionread")
              (.ite (rq "TCFLSH" 0x540B)
                (.ite (.or (.eq (v "arg") (.sym "TCIFLUSH" 0)) (.eq (v "arg") (.sym "TCIOFLUSH" 2)))
                  (.call "tty_ldisc_flush(t)" flush)
                  (.ite (.ne (v "arg") (.sym "TCOFLUSH" 1))
                    (.assign "r" (.sym "ERR(EINVAL)" (2 ^ 64 - 22))) .skip))
                (.assign "r" (.sym "ERR(ENOTTY)" (2 ^ 64 - 25)))))))),
    .call "adaptive_release(&t->lock)" rel,
    .ite isSet (.call "tty_wake_readers(t)" Io.wakeS) .skip,
    .ret ])

/-- `tty_write(t, buf, n)`: with TOSTOP, proc's check first, its error
returned; then the `n` bytes to the device (`tty_out`, trusted, no
word of the model's) and the count. No lock: the settings' word is
read as tty.c read it, outside the terminal's lock. -/
def ttyWrite : Stmt := .block (seqs
  [ .load "stop" (lflag "TOSTOP" 0o400),
    .ite (nz "stop")
      (seqs [ .call "r = proc_tty_check(t, SIGTTOU)" checkS, .ite (nz "r") .ret .skip ]) .skip,
    .prim "tty_out",
    .assign "r" (v "n") ])

/-- What `tty_ioctl` is called with: the request, its argument, and
for new settings the twenty-one words. -/
def chooseCtl : Stmt := seqs
  ([ .choose "req" (.lit (2 ^ 64)), .choose "arg" (.lit (2 ^ 64)) ] ++
    Lock.tioWords.map fun p => .choose p.2 (.lit 256))

/-- Every CPU, forever: a byte arrives, or a read of `n` is made, or a
poll, or an ioctl, or a write of `n`. -/
def clientR (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs
    [ .choose "f" (.lit 5), .choose "n" (.lit (2 ^ 64)),
      .ite (.eq (v "f") (.lit 0))
        (.seq (.choose "c" (.lit 256)) (Io.ttyInput acq rel))
        (.ite (.eq (v "f") (.lit 1)) (ttyRead acq rel)
          (.ite (.eq (v "f") (.lit 2)) (ttyPoll acq rel)
            (.ite (.eq (v "f") (.lit 3)) (.seq chooseCtl (ttyIoctl acq rel)) ttyWrite))) ]))

def progR : List Instr := compile (clientR Spec.absAcquire Spec.absRelease) 0

theorem progR_len : progR.length = 529 := by decide +kernel

/-! ## The lock: by refinement onto the lock alone -/

/-- The pc map onto tty_lockF.lean's program: holding nothing and not
asking is its pc 2, the acquires are its acquire, everything between
an acquire's return and a release is its release, and what follows a
release is its jump back. -/
def phi (p : Nat) : Nat :=
  if p ≤ 1 then p else if p ≤ 6 then 2 else if p ≤ 15 then p - 5 else if p ≤ 240 then 11
  else if p ≤ 247 then 12 else if p ≤ 259 then 2 else if p ≤ 268 then p - 258
  else if p ≤ 348 then 11 else if p ≤ 350 then 12 else if p ≤ 354 then 11
  else if p ≤ 356 then 12 else if p ≤ 359 then 11 else if p ≤ 371 then 12
  else if p ≤ 373 then 2 else if p ≤ 382 then p - 372 else if p ≤ 396 then 11
  else if p ≤ 401 then 12 else if p ≤ 436 then 2 else if p ≤ 445 then p - 435
  else if p ≤ 513 then 11 else if p ≤ 517 then 12 else 2

def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "state" || w == "owner"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old"
    φ := phi }

theorem respects_ok : respects rmap LockF.progF = true := by decide +kernel
theorem sim_ok : simOK rmap progR LockF.progF = true := by decide +kernel

/-! ## The pcs -/

/-- The calls of the discipline: for a byte, for a read, for a poll,
and tty_ioctl's three (the flush before new settings, the settings
with the mode's fix-up, the flush alone). -/
def inR1 (p : Nat) : Bool := 16 ≤ p && p < 239
def inR2 (p : Nat) : Bool := 283 ≤ p && p < 347
def inR3 (p : Nat) : Bool := 383 ≤ p && p < 396
def inR4 (p : Nat) : Bool := 451 ≤ p && p < 456
def inR5 (p : Nat) : Bool := 457 ≤ p && p < 490
def inR6 (p : Nat) : Bool := 502 ≤ p && p < 507
/-- The lock held, outside the calls: an acquire's return, the
foreground group's word and the releases, and tty_read's and
tty_ioctl's own lines around their calls. -/
def holdP (p : Nat) : Bool :=
  p == 13 || p == 239 || p == 240 || p == 266 || (269 ≤ p && p ≤ 282) || p == 347 || p == 348 ||
    (351 ≤ p && p ≤ 354) || (357 ≤ p && p ≤ 359) || p == 380 || p == 396 || p == 443 ||
    (446 ≤ p && p ≤ 450) || p == 456 || (490 ≤ p && p ≤ 501) || (507 ≤ p && p ≤ 513)
def inAny (p : Nat) : Bool := inR1 p || inR2 p || inR3 p || inR4 p || inR5 p || inR6 p
/-- The pcs at which the terminal is this CPU's. -/
def heldT (p : Nat) : Bool := holdP p || inAny p
/-- A call's first instruction, and an acquire's return. -/
def entryP (p : Nat) : Bool :=
  p == 16 || p == 283 || p == 383 || p == 451 || p == 457 || p == 502
def acqP (p : Nat) : Bool := p == 13 || p == 266 || p == 380 || p == 443

/-- The words CPUs outside the calls write. -/
def DW (x : String) : Bool := x == "current" || x == "state" || x == "owner" || x == "seq"
def K1 (x : String) : Bool := x == "l" || x == "self"
def K1b (x : String) : Bool := x == "l" || x == "self" || x == "c0"
def inR1b (p : Nat) : Bool := 17 ≤ p && p < 239
/-- What tty_read's call leaves alone: the lock's locals and the
caller's own, its arguments to the call among them. -/
def K2 (x : String) : Bool :=
  x == "l" || x == "self" || x == "n" || x == "vmin" || x == "vtime" || x == "expired" ||
    x == "first" || x == "ticks" || x == "start" || x == "seen" || x == "mark" || x == "r"

def progP1 : List Instr := progR.take 239
def progP2 : List Instr := progR.take 347

theorem closed1 : closed progP1 DW K1 inR1 239 = true := by decide +kernel
theorem closed1b : closed progP1 DW K1b inR1b 239 = true := by decide +kernel
theorem closed2 : closed progP2 DW K2 inR2 347 = true := by decide +kernel
theorem call1_emb : Emb progP1 17 (compileAt (.seq input (.load "sg" sigR)) 17 0) :=
  emb_of_eq (by decide +kernel)
theorem call1_len : (compileAt (.seq input (.load "sg" sigR)) 17 0).length = 222 := by
  decide +kernel
theorem call2_emb : Emb progP2 283 (compileAt takeCall 283 0) := emb_of_eq (by decide +kernel)
theorem call2_len : (compileAt takeCall 283 0).length = 64 := by decide +kernel
def progP3 : List Instr := progR.take 396
def progP4 : List Instr := progR.take 456
def progP5 : List Instr := progR.take 490
def progP6 : List Instr := progR.take 507
theorem closed3 : closed progP3 DW K1 inR3 396 = true := by decide +kernel
theorem closed4 : closed progP4 DW K1 inR4 456 = true := by decide +kernel
theorem closed5 : closed progP5 DW K1 inR5 490 = true := by decide +kernel
theorem closed6 : closed progP6 DW K1 inR6 507 = true := by decide +kernel
theorem call3_emb : Emb progP3 383 (compileAt readable 383 0) := emb_of_eq (by decide +kernel)
theorem call3_len : (compileAt readable 383 0).length = 13 := by decide +kernel
theorem call4_emb : Emb progP4 451 (compileAt flush 451 0) := emb_of_eq (by decide +kernel)
theorem call4_len : (compileAt flush 451 0).length = 5 := by decide +kernel
theorem call5_emb : Emb progP5 457 (compileAt Lock.setTio 457 0) := emb_of_eq (by decide +kernel)
theorem call5_len : (compileAt Lock.setTio 457 0).length = 33 := by decide +kernel
theorem call6_emb : Emb progP6 502 (compileAt flush 502 0) := emb_of_eq (by decide +kernel)
theorem call6_len : (compileAt flush 502 0).length = 5 := by decide +kernel
theorem at_16 : progP1[16]? = some (.assign "c0" (.var "c")) := by decide +kernel

/-- What an instruction outside the calls must be, by the pcs it can
go to: it writes only the lock's words and the sequence word; with
nothing in hand it goes to another such pc or returns from an acquire
with the lock; with the lock in hand it stays so, enters a call at
its first instruction, or has released; and it leaves alone the
locals a result is kept in while the result is in use. -/
def keeps (L : List String) (ins : Instr) : Bool :=
  match ins.def? with
  | some x => !L.contains x
  | none => true

def resL : List String := ["sg", "c0", "wake"]
def resTL : List String := ["rdo", "got", "n", "vmin", "vtime", "expired"]

def okNext (p q : Nat) : Bool :=
  if holdP p then holdP q || !heldT q || entryP q
  else !heldT q || acqP q

/-- Where an instruction at `p` can go: a `while (1)`'s test only on. -/
def succs (p : Nat) : Instr → List Nat
  | .br .tt _ => [p + 1]
  | ins => ins.nextPcs p

theorem exec_succs (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ succs c.pc ins := by
  cases ins with
  | br cnd t =>
    cases cnd with
    | tt => simp [execInstr, succs, Cond.eval]
    | _ => exact Wait.exec_pc_mem g c v _
  | _ => exact Wait.exec_pc_mem g c v _

def tbl (p : Nat) (ins : Instr) : Bool :=
  ins.plain && writesD DW (some ins) &&
  (succs p ins).all (fun q =>
    okNext p q &&
    (!(239 ≤ q && q ≤ 246) || (239 ≤ p && p ≤ 246 && keeps resL ins)) &&
    (!(347 ≤ q && q ≤ 350) || (347 ≤ p && p ≤ 350 && keeps resTL ins)) &&
    (!(q == 242) || p == 241) && (!(q == 245) || p == 244) && (!(q == 348) || p == 347))

theorem tbl_ok :
    (List.range 529).all (fun p => inAny p ||
      (match progR[p]? with
       | some ins => tbl p ins
       | none => false)) = true := by decide +kernel

theorem at_241 : progR[241]? = some (.br (.ne (.var "wake") (.lit 0)) 244) := by decide +kernel
theorem at_244 : progR[244]? =
    some (.br (.and (.ne (.var "sg") (.lit 0)) (.ne (.var "pg") (.lit 0))) 247) := by
  decide +kernel
theorem at_347 : progR[347]? = some (.br (.ne (.var "rdo") (.lit 0)) 352) := by decide +kernel

/-- A CPU with the terminal in hand is, to the lock, its owner. -/
theorem phi_held_tbl :
    (List.range 529).all (fun p => !heldT p || phi p == 8 || phi p == 11) = true := by
  decide +kernel

theorem held_lt {p : Nat} (h : heldT p = true) : p < 529 := by
  simp only [heldT, holdP, inAny, inR1, inR2, inR3, inR4, inR5, inR6, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  omega

theorem phi_held {p : Nat} (h : heldT p = true) : phi p = 8 ∨ phi p = 11 := by
  have := (List.all_eq_true.1 phi_held_tbl) p (List.mem_range.2 (held_lt h))
  simpa [h] using this

/-! ## The calls' runs -/

variable {N : Nat}

theorem tw_apart : ∀ x, x ∈ Real.tw → DW x = false := by decide

theorem good_agree {g g2 : Store} (ha : AgreeOff DW g g2) (hg : Good g) : Good g2 :=
  Real.good_words (fun x hx => funext fun i => ha x i (tw_apart x hx)) hg

/-- Bounds on the calls' instructions. -/
def SECT1 : Nat := INPUT_MAX + 2
def SECT2 : Nat := TAKE_MAX + 1

theorem exit1 (g : Store) (c : Cpu) (hp : c.pc = 239) : fstep bounds progP1 g c = none :=
  fstep_cut g c hp
theorem exit2 (g : Store) (c : Cpu) (hp : c.pc = 347) : fstep bounds progP2 g c = none :=
  fstep_cut g c hp

/-- The byte's call entered: the run to its end, and what it leaves,
of the memory and the byte at the entry. -/
theorem run_spec1 {g : Store} {c : Cpu} (hp : c.pc = 16) (hg : Good g) :
    ∃ m g' c', m ≤ SECT1 ∧ frun bounds progP1 m g c = some (g', c') ∧ c'.pc = 239 ∧
      InPost (absTio g) (absSt g) (logOf g) (c.l "c") g' c'.l ∧ c'.l "sg" = g' "sigout" 0 ∧
      c'.l "c0" = c.l "c" := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  have h2 : frun bounds progP1 1 g ⟨16, idn, l⟩ = some (g, ⟨17, idn, upd l "c0" (l "c")⟩) := by
    rw [frun_one (c := ⟨16, idn, l⟩) at_16 rfl]; rfl
  obtain ⟨g', l', m, hm, hr, hq, hsg⟩ :=
    (Io.call_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g) (c0 := l "c")).flat
      17 0 call1_emb g (upd l "c0" (l "c")) ⟨hg, rfl, rfl, rfl, by simp [upd_apply]⟩
  rw [call1_len] at hr
  have hk := frun_keep closed1b exit1 (Or.inl (show inR1b 17 = true by decide)) hr
  refine ⟨1 + m, g', ⟨239, idn, l'⟩, by unfold SECT1; omega, frun_add h2 hr, rfl, hq, hsg, ?_⟩
  have := hk "c0" (by decide)
  simpa [upd_apply] using this

/-- The read's call, as a triple: `Spec.take` at the call's VMIN and
VTIME, and the result word in `rdo`. -/
theorem call2_tr {id : Nat} {t : Tio} {s : St} {log : List Nat} {n ex vm vt : Nat} :
    Tr bounds id (TAKE_MAX + 1) (TakePreL t s log n ex vm vt) takeCall
      (fun g l => TakePostL t s log n ex vm vt g l ∧ l "rdo" = g "readyout" 0) := by
  refine Tr.seq take_latched ?_
  intro g l h
  refine ⟨g, upd l "rdo" (g "readyout" 0), 1, ?_, Nat.le_refl _, ?_, by simp [upd_apply]⟩
  · exact Exec.load (by simp [readyR, Ref.scalar, inB, bounds])
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1, h2, h3, h4, by simpa [upd_apply] using h5, h6⟩

/-- The read's call entered: the run to its end, and what it leaves,
of the memory and the caller's arguments at the entry. -/
theorem run_spec2 {g : Store} {c : Cpu} (hp : c.pc = 283) (hg : Good g) :
    ∃ m g' c', m ≤ SECT2 ∧ frun bounds progP2 m g c = some (g', c') ∧ c'.pc = 347 ∧
      TakePostL (absTio g) (absSt g) (logOf g) (c.l "n") (c.l "expired") (c.l "vmin")
        (c.l "vtime") g' c'.l ∧
      c'.l "rdo" = g' "readyout" 0 ∧ ∀ x, K2 x = true → c'.l x = c.l x := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq, hrd⟩ :=
    (call2_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g) (n := l "n")
      (ex := l "expired") (vm := l "vmin") (vt := l "vtime")).flat
      283 0 call2_emb g l ⟨hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [call2_len] at hr
  have hk := frun_keep closed2 exit2 (Or.inl (show inR2 283 = true by decide)) hr
  exact ⟨m, g', ⟨347, idn, l'⟩, by unfold SECT2; omega, hr, rfl, hq, hrd, hk⟩

/-- What tty_read holds after its call: whether the read is answered,
and with how many bytes, are the specification's for the count asked
and the VMIN and VTIME of the call, of some well-formed terminal. -/
def ResT (l : Loc) : Prop :=
  ∃ (t : Tio) (s : St), WF t s ∧
    (l "rdo" != 0) =
      (Spec.take (t.read (l "vmin") (l "vtime")) s (l "n") (l "expired" != 0)).2.2 ∧
    l "got" = (Spec.take (t.read (l "vmin") (l "vtime")) s (l "n") (l "expired" != 0)).2.1.length

theorem ResT.congr {l l' : Loc} (h : ResT l) (e : ∀ x, x ∈ resTL → l' x = l x) : ResT l' := by
  obtain ⟨t, s, hw, e1, e2⟩ := h
  refine ⟨t, s, hw, ?_, ?_⟩
  · rw [e "rdo" (by decide), e "vmin" (by decide), e "vtime" (by decide), e "n" (by decide),
      e "expired" (by decide)]; exact e1
  · rw [e "got" (by decide), e "vmin" (by decide), e "vtime" (by decide), e "n" (by decide),
      e "expired" (by decide)]; exact e2

theorem Res.congr' {l l' : Loc} (h : Io.Res l) (e : ∀ x, x ∈ resL → l' x = l x) : Io.Res l' :=
  h.congr (e "sg" (by decide)) (e "c0" (by decide)) (e "wake" (by decide))

/-- From here this CPU, alone, reaches the call's end `e` within the
bound, the terminal well formed there and its results `Post`. -/
def RunTo (e B : Nat) (Post : Loc → Prop) (g : Store) (c : Cpu) : Prop :=
  ∃ m g' c', m ≤ B ∧ frun bounds (progR.take e) m g c = some (g', c') ∧ c'.pc = e ∧ Good g' ∧
    Post c'.l

theorem RunTo.congr {e B : Nat} {Post : Loc → Prop} {K : String → Bool} {inS : Nat → Bool}
    (hc : closed (progR.take e) DW K inS e = true) {g g2 : Store} {c : Cpu}
    (hp : inS c.pc = true) (ha : AgreeOff DW g g2) (h : RunTo e B Post g c) :
    RunTo e B Post g2 c := by
  obtain ⟨m, g', c', hm, hr, hpc, hg, hres⟩ := h
  obtain ⟨g2', hr2, ha'⟩ := frun_congr hc (fun g c hp => fstep_cut g c hp) (Or.inl hp) ha hr
  exact ⟨m, g2', c', hm, hr2, hpc, good_agree ha' hg, hres⟩

/-- The holder's step is its run's first, and what is left of the run
is the run from where the step leaves it. -/
theorem RunTo.next {e B : Nat} {Post : Loc → Prop} {K : String → Bool} {inS : Nat → Bool}
    (hc : closed (progR.take e) DW K inS e = true) (hne : inS e = false) {g : Store} {c : Cpu}
    (hp : inS c.pc = true) (h : RunTo e B Post g c) :
    ∃ r, fstep bounds progR g c = some r ∧
      ((inS r.2.pc = true ∧ RunTo e B Post r.1 r.2) ∨ (r.2.pc = e ∧ Good r.1 ∧ Post r.2.l)) := by
  obtain ⟨m, g1, c1, hm, hr, hpc, hg, hres⟩ := h
  cases m with
  | zero =>
    simp only [frun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨_, rfl⟩ := hr
    rw [hpc, hne] at hp; cases hp
  | succ m =>
    obtain ⟨r1, hs1, hr1⟩ := frun_succ hr
    obtain ⟨hpc1, _, _, _⟩ := fstep_reg hc hp hs1
    refine ⟨r1, fstep_take hs1, ?_⟩
    rcases hpc1 with h1 | h1
    · exact Or.inl ⟨h1, m, g1, c1, by omega, hr1, hpc, hg, hres⟩
    · right
      have e' := frun_exit (fun g c hp => fstep_cut g c hp) h1 hr1
      simp only [Prod.mk.injEq] at e'
      refine ⟨h1, ?_, ?_⟩
      · rw [← e'.1]; exact hg
      · rw [← e'.2]; exact hres

theorem run_enter1 {g : Store} {c : Cpu} (hp : c.pc = 16) (hg : Good g) :
    RunTo 239 SECT1 Io.Res g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq, hsg, hc0⟩ := run_spec1 hp hg
  obtain ⟨hgd, _, _, _, hwk, hsig⟩ := hq
  exact ⟨m, g', c', hm, hr, hpc, hgd, absTio g, absSt g, hg.wf,
    by rw [hsg, hsig, hc0], by rw [hwk, hc0]⟩

theorem run_enter2 {g : Store} {c : Cpu} (hp : c.pc = 283) (hg : Good g) :
    RunTo 347 SECT2 ResT g c := by
  obtain ⟨m, g', c', hm, hr, hpc, hq, hrd, hk⟩ := run_spec2 hp hg
  obtain ⟨hgd, _, _, _, hbytes, hready⟩ := hq
  refine ⟨m, g', c', hm, hr, hpc, hgd, absTio g, absSt g, hg.wf, ?_, ?_⟩
  · rw [hrd, hk "vmin" (by decide), hk "vtime" (by decide), hk "n" (by decide),
      hk "expired" (by decide)]; exact hready
  · rw [hk "vmin" (by decide), hk "vtime" (by decide), hk "n" (by decide),
      hk "expired" (by decide), ← hbytes]; simp

/-- What tty_poll holds after its call: whether a read would not
wait, the specification's, of some well-formed terminal. -/
def PollRes (l : Loc) : Prop :=
  ∃ (t : Tio) (s : St), WF t s ∧ (l "rd" != 0) = Spec.readable t s

theorem run_enter3 {g : Store} {c : Cpu} (hp : c.pc = 383) (hg : Good g) :
    RunTo 396 readable.size PollRes g c := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (readable_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g)).flat
      383 0 call3_emb g l (Mem.ofGood hg)
  rw [call3_len] at hr
  exact ⟨m, g', ⟨396, idn, l'⟩, hm, hr, rfl, Mem.good hq.1 hg.wf, absTio g, absSt g, hg.wf, hq.2⟩

theorem run_enter4 {g : Store} {c : Cpu} (hp : c.pc = 451) (hg : Good g) :
    RunTo 456 flush.size (fun _ => True) g c := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (flush_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g)).flat
      451 0 call4_emb g l (Mem.ofGood hg)
  rw [call4_len] at hr
  exact ⟨m, g', ⟨456, idn, l'⟩, hm, hr, rfl, Mem.good hq flush_wf, trivial⟩

theorem run_enter5 {g : Store} {c : Cpu} (hp : c.pc = 457) (hg : Good g) :
    RunTo 490 (Lock.setPre.size + mode.size) (fun _ => True) g c := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (Lock.setTio_spec (id := idn) g).flat 457 0 call5_emb g l ⟨hg, rfl⟩
  rw [call5_len] at hr
  exact ⟨m, g', ⟨490, idn, l'⟩, hm, hr, rfl, hq.1, trivial⟩

theorem run_enter6 {g : Store} {c : Cpu} (hp : c.pc = 502) (hg : Good g) :
    RunTo 507 flush.size (fun _ => True) g c := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (flush_tr (id := idn) (t := absTio g) (s := absSt g) (log := logOf g)).flat
      502 0 call6_emb g l (Mem.ofGood hg)
  rw [call6_len] at hr
  exact ⟨m, g', ⟨507, idn, l'⟩, hm, hr, rfl, Mem.good hq flush_wf, trivial⟩

/-! ## The calls, as a list -/

/-- A call of the discipline under the lock: its pcs, from `lo` to its
end `hi`; its bound; what it leaves in the caller's locals; the locals
its text does not assign. -/
structure Region where
  lo : Nat
  hi : Nat
  B : Nat
  Post : Loc → Prop
  K : String → Bool

def Region.inS (r : Region) (p : Nat) : Bool := r.lo ≤ p && p < r.hi
/-- From here this CPU, alone, reaches the call's end within its
bound, the terminal well formed there and its results the call's. -/
def Region.Run (r : Region) (g : Store) (c : Cpu) : Prop := RunTo r.hi r.B r.Post g c

def reg1 : Region := ⟨16, 239, SECT1, Io.Res, K1⟩
def reg2 : Region := ⟨283, 347, SECT2, ResT, K2⟩
def reg3 : Region := ⟨383, 396, readable.size, PollRes, K1⟩
def reg4 : Region := ⟨451, 456, flush.size, fun _ => True, K1⟩
def reg5 : Region := ⟨457, 490, Lock.setPre.size + mode.size, fun _ => True, K1⟩
def reg6 : Region := ⟨502, 507, flush.size, fun _ => True, K1⟩
def regions : List Region := [reg1, reg2, reg3, reg4, reg5, reg6]

theorem holdP_iff {p : Nat} : holdP p = true ↔
    (p = 13 ∨ p = 239 ∨ p = 240 ∨ p = 266 ∨ (269 ≤ p ∧ p ≤ 282) ∨ p = 347 ∨ p = 348 ∨
      (351 ≤ p ∧ p ≤ 354) ∨ (357 ≤ p ∧ p ≤ 359) ∨ p = 380 ∨ p = 396 ∨ p = 443 ∨
      (446 ≤ p ∧ p ≤ 450) ∨ p = 456 ∨ (490 ≤ p ∧ p ≤ 501) ∨ (507 ≤ p ∧ p ≤ 513)) := by
  simp [holdP, or_assoc]
theorem heldT_iff {p : Nat} : heldT p = true ↔ (holdP p = true ∨ inAny p = true) := by
  simp [heldT]
theorem inS_iff {r : Region} {p : Nat} : r.inS p = true ↔ r.lo ≤ p ∧ p < r.hi := by
  simp [Region.inS]
theorem inAny_iff {p : Nat} : inAny p = true ↔
    ((16 ≤ p ∧ p < 239) ∨ (283 ≤ p ∧ p < 347) ∨ (383 ≤ p ∧ p < 396) ∨ (451 ≤ p ∧ p < 456) ∨
      (457 ≤ p ∧ p < 490) ∨ (502 ≤ p ∧ p < 507)) := by
  simp [inAny, inR1, inR2, inR3, inR4, inR5, inR6, or_assoc]

theorem mem_regions {r : Region} (h : r ∈ regions) :
    r = reg1 ∨ r = reg2 ∨ r = reg3 ∨ r = reg4 ∨ r = reg5 ∨ r = reg6 := by
  simpa [regions] using h

/-- A pc inside a call is in one. -/
theorem any_reg {p : Nat} (h : inAny p = true) : ∃ r, r ∈ regions ∧ r.inS p = true := by
  rcases inAny_iff.1 h with h1 | h1 | h1 | h1 | h1 | h1
  · exact ⟨reg1, by simp [regions], inS_iff.2 h1⟩
  · exact ⟨reg2, by simp [regions], inS_iff.2 h1⟩
  · exact ⟨reg3, by simp [regions], inS_iff.2 h1⟩
  · exact ⟨reg4, by simp [regions], inS_iff.2 h1⟩
  · exact ⟨reg5, by simp [regions], inS_iff.2 h1⟩
  · exact ⟨reg6, by simp [regions], inS_iff.2 h1⟩

/-- A pc inside a call is not one of the lines around the calls, nor
one at which a result is in use. -/
theorem any_plain {p : Nat} (h : inAny p = true) :
    holdP p = false ∧ ¬ (239 ≤ p ∧ p ≤ 246) ∧ ¬ (347 ≤ p ∧ p ≤ 350) := by
  have h' := inAny_iff.1 h
  refine ⟨?_, by omega, by omega⟩
  cases hh : holdP p with
  | false => rfl
  | true => have := holdP_iff.1 hh; omega

theorem acq_hold {p : Nat} (h : acqP p = true) : holdP p = true := by
  have : p = 13 ∨ p = 266 ∨ p = 380 ∨ p = 443 := by simpa [acqP, or_assoc] using h
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- What the invariant's argument asks of a call. -/
structure RegOK (r : Region) : Prop where
  closed : closed (progR.take r.hi) DW r.K r.inS r.hi = true
  ehold : holdP r.hi = true
  eout : inAny r.hi = false
  ebr : r.hi ≠ 242 ∧ r.hi ≠ 245 ∧ r.hi ≠ 348
  sub : ∀ q, r.inS q = true → inAny q = true
  enter : ∀ (g : Store) (c : Cpu), r.inS c.pc = true → entryP c.pc = true → Good g → r.Run g c
  res : 239 ≤ r.hi → r.hi ≤ 246 → ∀ l, r.Post l → Io.Res l
  rest : 347 ≤ r.hi → r.hi ≤ 350 → ∀ l, r.Post l → ResT l

theorem entry_lo {r : Region} {p : Nat} (hin : r.inS p = true) (he : entryP p = true)
    (hlo : ∀ q, r.lo < q → q < r.hi → entryP q = false) : p = r.lo := by
  have h1 := inS_iff.1 hin
  cases Nat.eq_or_lt_of_le h1.1 with
  | inl e => exact e.symm
  | inr lt => rw [hlo p lt h1.2] at he; cases he

theorem closedR1 : closed (progR.take reg1.hi) DW reg1.K reg1.inS reg1.hi = true := closed1
theorem closedR2 : closed (progR.take reg2.hi) DW reg2.K reg2.inS reg2.hi = true := closed2
theorem closedR3 : closed (progR.take reg3.hi) DW reg3.K reg3.inS reg3.hi = true := closed3
theorem closedR4 : closed (progR.take reg4.hi) DW reg4.K reg4.inS reg4.hi = true := closed4
theorem closedR5 : closed (progR.take reg5.hi) DW reg5.K reg5.inS reg5.hi = true := closed5
theorem closedR6 : closed (progR.take reg6.hi) DW reg6.K reg6.inS reg6.hi = true := closed6

set_option hygiene false in
/-- The facts of a call that are checks of its two numbers. -/
macro "reg_facts " cl:ident ent:ident rg:ident : tactic =>
  `(tactic| (
    refine ⟨$cl, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have := inS_iff.1 hq
      simp only [$rg:ident] at this
      exact inAny_iff.2 (by omega)
    · intro g c hc he hg
      refine $ent (entry_lo hc he ?_) hg
      intro q h1 h2
      simp only [$rg:ident] at h1 h2
      simp [entryP]; omega))

theorem reg_ok {r : Region} (h : r ∈ regions) : RegOK r := by
  rcases mem_regions h with rfl | rfl | rfl | rfl | rfl | rfl
  · reg_facts closedR1 run_enter1 reg1
    · exact fun _ _ _ hp => hp
    · exact fun ha _ => absurd ha (by decide)
  · reg_facts closedR2 run_enter2 reg2
    · exact fun _ hb => absurd hb (by decide)
    · exact fun _ _ _ hp => hp
  · reg_facts closedR3 run_enter3 reg3
    · exact fun _ hb => absurd hb (by decide)
    · exact fun _ hb => absurd hb (by decide)
  · reg_facts closedR4 run_enter4 reg4
    · exact fun _ hb => absurd hb (by decide)
    · exact fun _ hb => absurd hb (by decide)
  · reg_facts closedR5 run_enter5 reg5
    · exact fun _ hb => absurd hb (by decide)
    · exact fun _ hb => absurd hb (by decide)
  · reg_facts closedR6 run_enter6 reg6
    · exact fun _ hb => absurd hb (by decide)
    · exact fun _ hb => absurd hb (by decide)

/-- The calls do not overlap. -/
theorem reg_same {r r' : Region} (h : r ∈ regions) (h' : r' ∈ regions) {q : Nat}
    (hq : r.inS q = true) (hq' : r'.inS q = true) : r = r' := by
  have h1 := inS_iff.1 hq
  have h2 := inS_iff.1 hq'
  rcases mem_regions h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_regions h' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (simp only [reg1, reg2, reg3, reg4, reg5, reg6] at h1 h2; omega)

/-! ## The invariant -/

structure InvR (s : Sys N) : Prop where
  abs : ∃ s', Reach LockF.progF (init N) s' ∧ rmap.absS s = rmap.projS s'
  good : (∀ k : Fin N, heldT (s.cpu k).pc = false) → Good s.g
  hold : ∀ k : Fin N, holdP (s.cpu k).pc = true → Good s.g
  run : ∀ (k : Fin N) (r : Region), r ∈ regions → r.inS (s.cpu k).pc = true →
    r.Run s.g (s.cpu k)
  res : ∀ k : Fin N, 239 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 246 → Io.Res (s.cpu k).l
  rest : ∀ k : Fin N, 347 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 350 → ResT (s.cpu k).l
  br1 : ∀ k : Fin N, (s.cpu k).pc = 242 → (s.cpu k).l "wake" ≠ 0
  br2 : ∀ k : Fin N, (s.cpu k).pc = 245 → (s.cpu k).l "sg" ≠ 0 ∧ (s.cpu k).l "pg" ≠ 0
  brt : ∀ k : Fin N, (s.cpu k).pc = 348 → (s.cpu k).l "rdo" ≠ 0

/-- A CPU with the terminal in hand has the lock. -/
theorem excl {s : Sys N} (ha : ∃ s', Reach LockF.progF (init N) s' ∧ rmap.absS s = rmap.projS s')
    {j k : Fin N} (hj : heldT (s.cpu j).pc = true) (hk : heldT (s.cpu k).pc = true) : j = k := by
  obtain ⟨s', hr', he⟩ := ha
  have own : ∀ c : Fin N, heldT (s.cpu c).pc = true → LockF.owns (s'.cpu c) := by
    intro c hc
    have hpc : phi (s.cpu c).pc = (s'.cpu c).pc := refines_pc rmap he c
    rcases phi_held hc with h | h
    · exact Or.inr (Or.inl (by rw [← hpc]; exact h))
    · exact Or.inr (Or.inr (by rw [← hpc]; exact h))
  exact LockF.owns_unique (LockF.reach_inv hr') (own j hj) (own k hk)

/-- One CPU moves, to a pc and locals for which its own clauses hold;
memory changes at most in the words CPUs outside the calls write. -/
theorem InvR.move {s : Sys N} (h : InvR s) (j : Fin N) (g' : Store) (c' : Cpu)
    (habs : ∃ s'', Reach LockF.progF (init N) s'' ∧
      rmap.absS { s with g := g', cpu := upd s.cpu j c' } = rmap.projS s'')
    (hag : AgreeOff DW s.g g')
    (hG : heldT c'.pc = false → (∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false) → Good s.g)
    (hH : holdP c'.pc = true → Good s.g)
    (hrun : ∀ r : Region, r ∈ regions → r.inS c'.pc = true → r.Run g' c')
    (hres : 239 ≤ c'.pc → c'.pc ≤ 246 → Io.Res c'.l)
    (hrest : 347 ≤ c'.pc → c'.pc ≤ 350 → ResT c'.l)
    (hb1 : c'.pc = 242 → c'.l "wake" ≠ 0)
    (hb2 : c'.pc = 245 → c'.l "sg" ≠ 0 ∧ c'.l "pg" ≠ 0)
    (hbt : c'.pc = 348 → c'.l "rdo" ≠ 0) :
    InvR { s with g := g', cpu := upd s.cpu j c' } := by
  refine ⟨habs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    have hjq : heldT c'.pc = false := by have := hq j; simpa [upd_apply] using this
    refine good_agree hag (hG hjq (fun k hkj => ?_))
    have := hq k; simpa [upd_apply, hkj] using this
  · intro k (hk : holdP (upd s.cpu j c' k).pc = true)
    show Good g'
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk; exact good_agree hag (hH hk)
    · simp only [upd_apply, hkj, ite_false] at hk; exact good_agree hag (h.hold k hk)
  · intro k r hr (hk : r.inS (upd s.cpu j c' k).pc = true)
    show r.Run g' (upd s.cpu j c' k)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢; exact hrun r hr hk
    · simp only [upd_apply, hkj, ite_false] at hk ⊢
      exact (h.run k r hr hk).congr (reg_ok hr).closed hk hag
  · intro k (ha : 239 ≤ (upd s.cpu j c' k).pc) (hb : (upd s.cpu j c' k).pc ≤ 246)
    show Io.Res (upd s.cpu j c' k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha hb ⊢; exact hres ha hb
    · simp only [upd_apply, hkj, ite_false] at ha hb ⊢; exact h.res k ha hb
  · intro k (ha : 347 ≤ (upd s.cpu j c' k).pc) (hb : (upd s.cpu j c' k).pc ≤ 350)
    show ResT (upd s.cpu j c' k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha hb ⊢; exact hrest ha hb
    · simp only [upd_apply, hkj, ite_false] at ha hb ⊢; exact h.rest k ha hb
  · intro k (ha : (upd s.cpu j c' k).pc = 242)
    show (upd s.cpu j c' k).l "wake" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha ⊢; exact hb1 ha
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.br1 k ha
  · intro k (ha : (upd s.cpu j c' k).pc = 245)
    show (upd s.cpu j c' k).l "sg" ≠ 0 ∧ (upd s.cpu j c' k).l "pg" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha ⊢; exact hb2 ha
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.br2 k ha
  · intro k (ha : (upd s.cpu j c' k).pc = 348)
    show (upd s.cpu j c' k).l "rdo" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha ⊢; exact hbt ha
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.brt k ha

/-! ## Every step keeps it -/

/-- A step of the holder inside a call. -/
theorem step_region {s : Sys N} (h : InvR s) (j : Fin N) (v : Nat) {r : Region}
    (habs : ∃ s'', Reach LockF.progF (init N) s'' ∧
      rmap.absS (step progR s j v) = rmap.projS s'')
    (hr : r ∈ regions) (hS : r.inS (s.cpu j).pc = true) : InvR (step progR s j v) := by
  have ok := reg_ok hr
  have hne : r.inS r.hi = false := by simp [Region.inS]
  obtain ⟨r1, hs1, hnext⟩ := RunTo.next ok.closed hne hS (h.run j r hr hS)
  rw [fstep_step hs1 v] at habs ⊢
  have hheld' : heldT r1.2.pc = true := by
    rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact heldT_iff.2 (Or.inr (ok.sub _ h1))
    · rw [h1]; exact heldT_iff.2 (Or.inl ok.ehold)
  have hoth : ∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false := by
    intro k hkj
    cases hck : heldT (s.cpu k).pc with
    | false => rfl
    | true =>
      refine absurd (excl habs (j := k) (k := j) ?_ ?_) hkj
      · show heldT (upd s.cpu j r1.2 k).pc = true
        simpa [upd_apply, hkj] using hck
      · show heldT (upd s.cpu j r1.2 j).pc = true
        simpa [upd_apply] using hheld'
  have hothF : ∀ k : Fin N, k ≠ j → ∀ P : Prop, heldT (s.cpu k).pc = true → P := by
    intro k hkj P hk; rw [hoth k hkj] at hk; cases hk
  refine ⟨habs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    have := hq j
    simp only [upd_apply, ite_true] at this
    rw [hheld'] at this; cases this
  · intro k (hk : holdP (upd s.cpu j r1.2 k).pc = true)
    show Good r1.1
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk
      rcases hnext with ⟨h1, _⟩ | ⟨_, hg, _⟩
      · rw [(any_plain (ok.sub _ h1)).1] at hk; cases hk
      · exact hg
    · simp only [upd_apply, hkj, ite_false] at hk
      exact hothF k hkj _ (heldT_iff.2 (Or.inl hk))
  · intro k r' hr' (hk : r'.inS (upd s.cpu j r1.2 k).pc = true)
    show r'.Run r1.1 (upd s.cpu j r1.2 k)
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at hk ⊢
      rcases hnext with ⟨h1, hrn⟩ | ⟨h1, _⟩
      · rw [← reg_same hr hr' h1 hk]; exact hrn
      · have := (reg_ok hr').sub _ hk
        rw [h1, ok.eout] at this; cases this
    · simp only [upd_apply, hkj, ite_false] at hk
      exact hothF k hkj _ (heldT_iff.2 (Or.inr ((reg_ok hr').sub _ hk)))
  · intro k (ha : 239 ≤ (upd s.cpu j r1.2 k).pc) (hb : (upd s.cpu j r1.2 k).pc ≤ 246)
    show Io.Res (upd s.cpu j r1.2 k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha hb ⊢
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _, hp⟩
      · exact absurd ⟨ha, hb⟩ (any_plain (ok.sub _ h1)).2.1
      · rw [h1] at ha hb; exact ok.res ha hb _ hp
    · simp only [upd_apply, hkj, ite_false] at ha hb ⊢; exact h.res k ha hb
  · intro k (ha : 347 ≤ (upd s.cpu j r1.2 k).pc) (hb : (upd s.cpu j r1.2 k).pc ≤ 350)
    show ResT (upd s.cpu j r1.2 k).l
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha hb ⊢
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _, hp⟩
      · exact absurd ⟨ha, hb⟩ (any_plain (ok.sub _ h1)).2.2
      · rw [h1] at ha hb; exact ok.rest ha hb _ hp
    · simp only [upd_apply, hkj, ite_false] at ha hb ⊢; exact h.rest k ha hb
  · intro k (ha : (upd s.cpu j r1.2 k).pc = 242)
    show (upd s.cpu j r1.2 k).l "wake" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd ⟨by omega, by omega⟩ (any_plain (ok.sub _ h1)).2.1
      · exact absurd (h1.symm.trans ha) ok.ebr.1
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.br1 k ha
  · intro k (ha : (upd s.cpu j r1.2 k).pc = 245)
    show (upd s.cpu j r1.2 k).l "sg" ≠ 0 ∧ (upd s.cpu j r1.2 k).l "pg" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd ⟨by omega, by omega⟩ (any_plain (ok.sub _ h1)).2.1
      · exact absurd (h1.symm.trans ha) ok.ebr.2.1
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.br2 k ha
  · intro k (ha : (upd s.cpu j r1.2 k).pc = 348)
    show (upd s.cpu j r1.2 k).l "rdo" ≠ 0
    by_cases hkj : k = j
    · subst hkj; simp only [upd_apply, ite_true] at ha
      rcases hnext with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd ⟨by omega, by omega⟩ (any_plain (ok.sub _ h1)).2.2
      · exact absurd (h1.symm.trans ha) ok.ebr.2.2
    · simp only [upd_apply, hkj, ite_false] at ha ⊢; exact h.brt k ha

theorem inv_init : InvR (init N) :=
  ⟨Reach_refines rmap respects_ok sim_ok (by decide) Reach.refl,
    fun _ => Lock.good_zero,
    fun k h => by simp [init, holdP] at h,
    fun k r hr h => by
      rcases mem_regions hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [init, Region.inS, reg1, reg2, reg3, reg4, reg5, reg6] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k h => by simp [init] at h⟩

theorem tbl_at {p : Nat} (hlt : p < 529) (h1 : inAny p = false) :
    ∃ ins, progR[p]? = some ins ∧ tbl p ins = true := by
  have := (List.all_eq_true.1 tbl_ok) p (List.mem_range.2 hlt)
  rw [h1] at this
  cases hi : progR[p]? with
  | none => rw [hi] at this; simp at this
  | some ins => rw [hi] at this; exact ⟨ins, rfl, by simpa using this⟩

theorem keeps_def {L : List String} {ins : Instr} (h : keeps L ins = true) {x : String}
    (hx : x ∈ L) : ins.def? ≠ some x := by
  unfold keeps at h
  intro e
  rw [e] at h
  simp at h
  exact h hx

theorem imp_of_bor {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  cases a <;> simp_all

/-- A branch that went on found its condition true, and assigned
nothing. -/
theorem br_on (g : Store) (c : Cpu) (v : Nat) (cnd : Cond) (t : Nat)
    (h : (execInstr g c v (.br cnd t)).2.pc = c.pc + 1) (ht : t ≠ c.pc + 1) :
    cnd.eval c = true ∧ (execInstr g c v (.br cnd t)).2.l = c.l := by
  refine ⟨?_, rfl⟩
  simp only [execInstr] at h
  cases hc : cnd.eval c with
  | true => rfl
  | false => rw [hc] at h; simp at h; exact absurd h ht

/-- A step outside the calls, by what the table says of its
instruction. -/
theorem step_out {s : Sys N} (h : InvR s) (j : Fin N) (v : Nat)
    (habs : ∃ s'', Reach LockF.progF (init N) s'' ∧
      rmap.absS (step progR s j v) = rmap.projS s'')
    (hlt : (s.cpu j).pc < 529) (hn : inAny (s.cpu j).pc = false) :
    InvR (step progR s j v) := by
  obtain ⟨ins, hi, ht⟩ := tbl_at hlt hn
  simp only [tbl, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨⟨hplain, hw⟩, hnx⟩ := ht
  have hag0 : AgreeOff DW s.g (step progR s j v).g := step_writesD v (by rw [hi]; exact hw)
  rw [step_plain hi hplain] at habs hag0 ⊢
  have hq := hnx _ (exec_succs s.g (s.cpu j) v ins)
  have hkeep : ∀ {L : List String}, keeps L ins = true → ∀ x, x ∈ L →
      (execInstr s.g (s.cpu j) v ins).2.l x = (s.cpu j).l x :=
    fun hk x hx => Wait.exec_keeps s.g (s.cpu j) v (keeps_def hk hx)
  have hbr : ∀ {p : Nat} {cnd : Cond} {t : Nat}, (s.cpu j).pc = p →
      progR[p]? = some (.br cnd t) → (execInstr s.g (s.cpu j) v ins).2.pc = p + 1 → t ≠ p + 1 →
      cnd.eval (s.cpu j) = true ∧ (execInstr s.g (s.cpu j) v ins).2.l = (s.cpu j).l := by
    intro p cnd t hp hat hpc htn
    rw [hp, hat] at hi
    have e : ins = .br cnd t := (Option.some.inj hi).symm
    subst e
    exact br_on s.g (s.cpu j) v cnd t (by rw [hpc, hp]) (by rw [hp]; exact htn)
  generalize execInstr s.g (s.cpu j) v ins = r at habs hag0 hq hkeep hbr ⊢
  obtain ⟨⟨⟨⟨⟨hok, hres⟩, hrest⟩, hb1⟩, hb2⟩, hbt⟩ := hq
  have hnh : holdP (s.cpu j).pc = false → heldT (s.cpu j).pc = false := by
    intro hh; simp [heldT, hh, hn]
  -- the terminal is well formed whenever this CPU has it, or nobody has
  have hGood : (holdP (s.cpu j).pc = true ∨
      ∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false) → Good s.g := by
    intro hh
    cases hp : holdP (s.cpu j).pc with
    | true => exact h.hold j hp
    | false =>
      rcases hh with hh | hh
      · rw [hp] at hh; cases hh
      · exact h.good (fun k => by
          by_cases hkj : k = j
          · subst hkj; exact hnh hp
          · exact hh k hkj)
  have hoth : heldT r.2.pc = true → ∀ k : Fin N, k ≠ j → heldT (s.cpu k).pc = false := by
    intro hr k hkj
    cases hck : heldT (s.cpu k).pc with
    | false => rfl
    | true =>
      refine absurd (excl habs (j := k) (k := j) ?_ ?_) hkj
      · show heldT (upd s.cpu j r.2 k).pc = true
        simpa [upd_apply, hkj] using hck
      · show heldT (upd s.cpu j r.2 j).pc = true
        simpa [upd_apply] using hr
  refine InvR.move h j r.1 r.2 habs hag0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ ho; exact hGood (Or.inr ho)
  · intro hr; exact hGood (Or.inr (hoth (heldT_iff.2 (Or.inl hr))))
  · intro rg hrg hr
    have ok := reg_ok hrg
    have hany := ok.sub _ hr
    have hheld : heldT r.2.pc = true := heldT_iff.2 (Or.inr hany)
    cases hp : holdP (s.cpu j).pc with
    | true =>
      simp only [okNext, hp, ite_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
      rcases hok with (hq | hq) | hq
      · rw [(any_plain hany).1] at hq; cases hq
      · rw [hheld] at hq; cases hq
      · exact ok.enter _ _ hr hq (good_agree hag0 (h.hold j hp))
    | false =>
      simp only [okNext, hp, Bool.false_eq_true, ite_false, Bool.or_eq_true,
        Bool.not_eq_true'] at hok
      rcases hok with hq | hq
      · rw [hheld] at hq; cases hq
      · have := acq_hold hq
        rw [(any_plain hany).1] at this; cases this
  · intro ha hb
    have := imp_of_bor hres (by simp; omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact Res.congr' (h.res j this.1.1 this.1.2) (hkeep this.2)
  · intro ha hb
    have := imp_of_bor hrest (by simp; omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ResT.congr (h.rest j this.1.1 this.1.2) (hkeep this.2)
  · intro ha
    have hp : (s.cpu j).pc = 241 := by simpa using imp_of_bor hb1 (by simp [ha])
    obtain ⟨hc, hl⟩ := hbr hp at_241 ha (by decide)
    rw [hl]
    simpa [Cond.eval, Expr.eval] using hc
  · intro ha
    have hp : (s.cpu j).pc = 244 := by simpa using imp_of_bor hb2 (by simp [ha])
    obtain ⟨hc, hl⟩ := hbr hp at_244 ha (by decide)
    rw [hl]
    simpa [Cond.eval, Expr.eval] using hc
  · intro ha
    have hp : (s.cpu j).pc = 347 := by simpa using imp_of_bor hbt (by simp [ha])
    obtain ⟨hc, hl⟩ := hbr hp at_347 ha (by decide)
    rw [hl]
    simpa [Cond.eval, Expr.eval] using hc

theorem inv_step (s : Sys N) (j : Fin N) (v : Nat) (h : InvR s) : InvR (step progR s j v) := by
  obtain ⟨s', hr', he⟩ := h.abs
  have habs : ∃ s'', Reach LockF.progF (init N) s'' ∧
      rmap.absS (step progR s j v) = rmap.projS s'' := by
    rcases sim_step rmap sim_ok s j v with hs | hm
    · exact ⟨s', hr', hs.trans he⟩
    · exact ⟨step LockF.progF s' j v, Reach.next j v hr', by
        rw [hm, he]; exact (projS_step rmap respects_ok s' j v).symm⟩
  cases hany : inAny (s.cpu j).pc with
  | true =>
    obtain ⟨r, hr, hS⟩ := any_reg hany
    exact step_region h j v habs hr hS
  | false =>
    by_cases hlt : (s.cpu j).pc < 529
    · exact step_out h j v habs hlt hany
    · have hnone : progR[(s.cpu j).pc]? = none :=
        List.getElem?_eq_none (by rw [progR_len]; omega)
      simp only [step, hnone]; exact h

/-! ## The theorems -/

theorem reach_inv {s : Sys N} (h : Reach progR (init N) s) : InvR s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-- The invariant holds as well at a start with any well-formed
terminal in memory, the lock free: nothing here is of the zeroed
settings alone. -/
theorem inv_from {g : Store} (hg : Good g) (h0 : ∀ x i, rmap.keepW x = true → g x i = 0) :
    InvR ({ init N with g := g } : Sys N) := by
  refine ⟨⟨init N, Reach.refl, Sys.ext' ?_ rfl rfl⟩, fun _ => hg,
    fun k h => by simp [init, holdP] at h,
    fun k r hr h => by
      rcases mem_regions hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [init, Region.inS, reg1, reg2, reg3, reg4, reg5, reg6] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k h => by simp [init] at h, fun k h => by simp [init] at h,
    fun k h => by simp [init] at h⟩
  funext w i
  show rmap.store g w i = rmap.store (init N).g w i
  unfold RMap.store
  by_cases h : rmap.keepW w = true
  · simp [h, h0 w i h, init]
  · simp [h]

/-- And from any state it holds in, in every state reached. -/
theorem reach_from {s0 s : Sys N} (h0 : InvR s0) (h : Reach progR s0 s) : InvR s :=
  Reach.inv h0 (fun s k v hs => inv_step s k v hs) h

/-- At most one CPU has the terminal in hand: is in a call of the
discipline or anywhere between an acquire's return and a release. -/
theorem mutex {s : Sys N} (h : Reach progR (init N) s) {j k : Fin N}
    (hj : heldT (s.cpu j).pc = true) (hk : heldT (s.cpu k).pc = true) : j = k :=
  excl (reach_inv h).abs hj hk

/-- With the terminal in no CPU's hand it is well formed. -/
theorem free_good {s : Sys N} (h : Reach progR (init N) s)
    (hq : ∀ k : Fin N, heldT (s.cpu k).pc = false) : Good s.g :=
  (reach_inv h).good hq

/-- And whenever a CPU holds the lock outside the calls: tty_read's
own lines under the lock see a well-formed terminal. -/
theorem held_good {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hk : holdP (s.cpu k).pc = true) : Good s.g :=
  (reach_inv h).hold k hk

/-- A CPU in the byte's call, run alone from where it is, reaches the
call's end within the bound, every index in its array, the terminal
well formed there, holding the specification's signal and wake for
the byte it passed. -/
theorem input_run {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hS : inR1 (s.cpu k).pc = true) :
    ∃ m g' c', m ≤ SECT1 ∧ frun bounds progP1 m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 239 ∧
      Good g' ∧ Io.Res c'.l :=
  (reach_inv h).run k reg1 (by simp [regions]) hS

/-- A CPU in the read's call, likewise: it reaches the call's end
holding the specification's answer and count for the count asked and
the VMIN and VTIME of its call. -/
theorem take_run {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hS : inR2 (s.cpu k).pc = true) :
    ∃ m g' c', m ≤ SECT2 ∧ frun bounds progP2 m s.g (s.cpu k) = some (g', c') ∧ c'.pc = 347 ∧
      Good g' ∧ ResT c'.l :=
  (reach_inv h).run k reg2 (by simp [regions]) hS

/-- A CPU in tty_poll's call, likewise: its answer is the
specification's. -/
theorem poll_run {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hS : inR3 (s.cpu k).pc = true) : reg3.Run s.g (s.cpu k) :=
  (reach_inv h).run k reg3 (by simp [regions]) hS

/-- And a CPU in any call, tty_ioctl's three among them: alone it
reaches the call's end within the call's bound, in bounds, with the
terminal well formed. -/
theorem call_run {s : Sys N} (h : Reach progR (init N) s) (k : Fin N) {r : Region}
    (hr : r ∈ regions) (hS : r.inS (s.cpu k).pc = true) : r.Run s.g (s.cpu k) :=
  (reach_inv h).run k r hr hS

/-- `tty_wake_readers` is called only after a call that reported a
wake, which is the specification's for the byte. -/
theorem wake_called {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hp : (s.cpu k).pc = 242) : (s.cpu k).l "wake" ≠ 0 ∧ Io.Res (s.cpu k).l :=
  ⟨(reach_inv h).br1 k hp, (reach_inv h).res k (by omega) (by omega)⟩

/-- `proc_send_pgrp(pg, sg)` is called only with a signal the call
reported, the specification's for the byte, and a foreground group
that was not 0 when read under the lock. -/
theorem sig_sent {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hp : (s.cpu k).pc = 245) :
    (s.cpu k).l "sg" ≠ 0 ∧ (s.cpu k).l "pg" ≠ 0 ∧ Io.Res (s.cpu k).l :=
  ⟨((reach_inv h).br2 k hp).1, ((reach_inv h).br2 k hp).2,
    (reach_inv h).res k (by omega) (by omega)⟩

/-- tty_read releases the lock to return `got` only when the call
answered the read, and the answer and `got` are the specification's. -/
theorem read_answered {s : Sys N} (h : Reach progR (init N) s) (k : Fin N)
    (hp : (s.cpu k).pc = 348) : (s.cpu k).l "rdo" ≠ 0 ∧ ResT (s.cpu k).l :=
  ⟨(reach_inv h).brt k hp, (reach_inv h).rest k (by omega) (by omega)⟩

/-- info: 'Devices.Tty.RW.read_answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_answered

/-- info: 'Devices.Tty.RW.sig_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sig_sent

end Devices.Tty.RW
