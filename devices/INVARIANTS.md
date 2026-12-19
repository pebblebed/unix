Device invariants.

This directory is the console multiplexer (console/printk.c, its
write console/console_io.c emitted from printk.lean and proved) and the
terminal (tty/tty.c around the line discipline, tty/ldisc.c, and the
entries for a byte, a read, a poll and an ioctl, tty/tty_io.c, both
emitted from Lean and proved), fed by the device interrupt threads of the
serial port and the PS/2 keyboard (arch/x86_64/hal/serial.c,
keyboard.c; root INVARIANTS.md, "Interrupts are threads"). In
the three-part form of the root INVARIANTS.md. PLAN.md, item 13 and
decision 16.


Definitions
-----------

Console: the set of registered output devices (the serial port, the
text-mode display) that printk and the terminal write to, every
character to each in turn, under the console lock (class console,
concurrency/LOCKORDER), so lines from different CPUs do not
interleave.

Terminal (struct tty): a line discipline over an input queue and the
console: Linux's termios as its settings (the kernel's 36-byte
form), a ring of TTY_INPUT input bytes whose head is completed lines
and whose tail is the line being edited, a queue of completed lines'
lengths (a length of 0 marks an end of file), a window size, and
two words of proc's, under proc_lock: the foreground process group
and the session it is the controlling terminal of (proc/
INVARIANTS.md, "Groups and sessions"). The boot console and up to
64 Unix98 slave terminals share this discipline.

PTYs (tty/pty.c, trusted). Each master write checks space and
calls tty_ldisc_input under the tty lock, then sends any signal
after release. Echo and slave writes use the same output routine
under that lock. The 16384-byte ring reserves room for CR before
LF with OPOST and ONLCR. Slave writes wait for room or return a
short count or EAGAIN. Echo cannot sleep and may be dropped at
capacity. The console continues to use console_write. Slave reads
use tty_read. A hangup interrupts the wait primitive and the
wrapper reports EIO to a blocked read and EOF to a fresh read.
The master drains output before EIO on last slave close. The
first slave open ends the initial state without POLLHUP.

Canonical mode (ICANON): input is readable a completed line at a
time; the erase and kill characters edit the line being written, the
end-of-file character completes it without being kept, a newline
completes it and is kept. Raw mode: every byte is readable as it
arrives, once VMIN are there (or the count asked, if fewer). VTIME
times a raw read in tenths of a second: with VMIN 0, from the call
(a read with nothing by then returns 0); with VMIN above 0, between
bytes once the first has come (the read returns what has come).

Specification (devices/tty/ldisc.lean, `Spec`): the discipline as a
pure function on lists. A terminal's input is `St`: the queued bytes
oldest first, how many of the last of them are the line being edited,
the lengths of the completed lines; its settings `Tio`. `Spec.input t
s c` is the state after byte `c`, whether readers are woken, the
signal, and the echo as tokens (a byte; a rub-out; a control
character as ^X); `Spec.take t s n expired` the bytes a read of `n`
receives, the state after and whether the read is answered;
`Spec.flush`, `Spec.mode` and `Spec.readable` the rest. `WF`: the
rings within their sizes, the edited tail within the queue, and, in
canonical mode, the completed lines and the tail exactly the queue.

Echo (ECHO): each byte written back to the console as it is
processed: control characters as ^X (ECHOCTL), an erase as
backspace, space, backspace (ECHOE), the end-of-file character not at
all, a newline as itself.


Relies
------

The HAL delivers each received byte to the terminal in thread
context, through the serial interrupt thread (arch/x86_64/
INVARIANTS.md, "hal/serial.c"): the stub only posts to the thread and
acknowledges, the thread drains the device and calls tty_input for
each byte, so the discipline runs where a lock may be taken and a
reader may be woken (and the poll wait queue, scheduler/pollwait.h,
so a poll on the terminal re-scans).

time/ hands each post to its interrupt thread without loss, and
never wakes the thread out of a block inside its handler
(time/INVARIANTS.md, "No lost posts"); what of it the threads rely
on, theorem by theorem: Guarantees, "The interrupt side".

The sleep queue gives a wait on a kernel word with no lost wakeup
(scheduler/INVARIANTS.md; concurrency/INVARIANTS.md, "Sleep queue").

proc delivers a signal to every group of the process group a pgid
names (proc/INVARIANTS.md, proc_send_pgrp), and decides job control:
whether the caller may read or change the terminal (proc_tty_check:
0, EIO, or the caller's group stopped and ERESTARTSYS), the
foreground-group and session requests (proc_tty_ioctl), the
acquisition by an explicit TIOCSCTTY (proc_tty_ioctl) and the
hangup.

The file layer calls read, write and ioctl with kernel buffers and a
reference to the file, never a user pointer (files/INVARIANTS.md).


Guarantees
----------

Serialisation. Every change to a terminal's queue, lines or settings
is under its lock (class tty), held across no sleep and no wake; the
only lock taken under it is the console's, for the echo; no lock of
proc's is taken under it (a signal the discipline decides on is sent
after the release; a read's job-control question is asked before
the lock). The interrupt thread and the readers are the lock's
takers; no stub touches a terminal. The foreground group and the
session words are proc_lock's, read by the discipline as one word.

No lost wakeup (proved over the sleep queue's specification, of the
emitted entries: devices/tty/tty_rw_wait.lean, `no_lost_wakeup`; and
of the discipline's five under one lock, devices/tty/ldisc_wait.lean).
A reader that finds
nothing to take reads the terminal's sequence word under the tty
lock, drops it, and sleeps comparing the word under the sleep queue's
lock; a byte that makes a read possible, and every change of
settings, counts the word up under the sleep queue's lock and wakes
the channel, after the tty lock is released. In every state with no
CPU inside the discipline, a reader that was not answered, from its
reading of the word to the end of its wait, while the terminal holds
what a read of its size is answered with (`Spec.ready`: a line or an
end of file; VMIN bytes, or the count asked if fewer), finds the word
no longer the one it read, or a wake is on its way: a CPU between the
end of a section that reported a wake and its count of the word. The
discipline's half is devices/tty/ldisc_ready.lean: only an operation
that reports a wake makes a read possible (`input_keeps`,
`take_keeps`, `flush_keeps`, `take_unready`), new settings always
may (`mode_wakes`), and what poll reports readable a read takes
(`readable_ready`). Assumed: the sleep queue's wait returns once the
word differs from the value given, and the count is one step with
the wake (concurrency/INVARIANTS.md, "Sleep queue"; its proof over
scheduler/sleepq.lean is owed there); that tty_wait_readers and
tty_wake_readers, tty.c's two lines each, are that wait and that
wake; VTIME's part, below.

The discipline is its specification (proved: devices/tty/
ldisc_input.lean, `input_tr`; ldisc_take.lean, `take_tr`, `flush_tr`,
`mode_tr`, `readable_tr`). Each of tty_ldisc_input, tty_ldisc_take,
tty_ldisc_flush, tty_ldisc_mode and tty_ldisc_readable, run alone
from a terminal whose memory holds a well-formed state, ends with
memory holding exactly `Spec`'s state, well formed again, and with
`Spec`'s results: the wake, the signal, the echo's tokens appended in
order, the bytes in the reader's buffer and their count. So what a
reader receives and what is echoed are a stated function of the bytes
that arrived and the settings in force as each did: ICRNL, IGNCR and
INLCR; erase, kill and end of file; a read of at most one line; the
four cases of VMIN and VTIME given whether the timer has run out
(`expired`, tty.c's, on the callout's clock). Each runs a bounded
number of instructions: at most INPUT_MAX = 22 * TTY_INPUT + 136 for
a byte (the kill character on a full ring) and TAKE_MAX = 5 *
TTY_INPUT + 72 for a read, in model steps; TTY_MAX
(concurrency/LOCKORDER) is at least these, the console's section for
the echo apart. That one runs at a time is proved of the lock's
specification (devices/tty/ldisc_lock.lean: n CPUs each taking the
lock, doing one of the five and releasing; `mutex`, one holder;
`free_good`, the terminal well formed whenever the lock is free;
`section_run`, a holder alone reaches the release within SECT + 2 =
INPUT_MAX + 10 instructions; `others_keep`, no other CPU's step
changes a word the section reads), and of the program with the lock's
real bodies (devices/tty/ldisc_real.lean, `progC`: `mutex`,
`free_good`, `section_run`). What a call does on n CPUs is one
theorem there, `section_spec`: a CPU that has just taken the lock
finds the terminal well formed; its run alone from that state reaches
the release within the bound and leaves what `Spec` says of the
terminal as it then was (`SectPost`: the state, the wake, the signal,
the echo, the bytes); and in every state reached meanwhile, whatever
the other CPUs do, the CPU is at some step of that run with the
terminal's words what the run made them, until it leaves through the
run's last state. Under x86-TSO (devices/tty/ldisc_tso.lean,
`ldisc_tso`): the state with every store buffer drained is one the
sequentially consistent program reaches, and a CPU outside the
section has nothing buffered, so what a call did is in memory when
its release has returned. Assumed, not proved: that tty.c
takes and releases the lock around each call as that program does,
and tty_emit (arch/x86_64/INVARIANTS.md). Carried to the LENDING
bodies too (PEB-1099, S4b; devices/tty/ldisc_lend.lean, `mutex`,
`free_good`, `section_run`, `enter_good` and `section_spec` of the
program with the lending acquire and release inlined, in the same
statements), under sequential consistency only: the x86-TSO theorem
stays of the present bodies (PEB-1125, part 2). SINCE THE LENDING
SWITCH (PEB-1099, S5, 2026-12-04) THE LENDING BODIES ARE THE
KERNEL'S LOCK: ldisc_lend.lean's are the theorems of what the
kernel links, and ldisc_real.lean's and `ldisc_tso` are of the
previous lock's bodies, a model, so "what a call did is in memory
when its release has returned" is not a theorem of the kernel's
terminal under x86-TSO (concurrency/INVARIANTS.md, "The adaptive
lock's contract", WHAT THE SWITCH WEAKENS, (1)).
The simulator, devices/tty/ldisc_sim.lean, ran the program beside
the specification first.

The interrupt side. The serial and the keyboard interrupt threads are
two of the lock's takers and nothing else: each drains its device and
calls tty_input a byte at a time, in thread context with interrupts
on (time/handoff.c: the handler runs outside the mask), holding no
lock; the keyboard's decoder state is its thread's own. So they are
CPUs of the programs proved, each choosing a byte's arrival: bytes
from the two devices and the readers' and ioctls' sections are
serialised by the lock (`mutex`), and each byte's effect is
`Spec.input` of the terminal the previous taker left
(`section_spec`), in the order the lock was taken; a device's own
bytes are in arrival order because one thread hands them over. What
an interrupt finds: a stub may arrive at any instruction of the
section, on the holder's CPU or another; it posts to its thread and
acknowledges, and reads and writes no word of the terminal
(arch/x86_64/INVARIANTS.md, "hal/serial.c", "hal/keyboard.c"), so the
holder's run from where it stands is the same run afterwards
(`frun_congr`: the run reads only the terminal's words); the
interrupt thread it wakes may preempt the holder and then waits for
the lock as any taker. Stated, not proved as one theorem: the
terminal's state as the fold of `Spec` over the sections in lock
order (it wants a ghost history; `section_spec` is its step).

What the interrupt threads rely on of time/, each Relies with what
gives it (the fault this answers: PLAN.md, the proof backlog, "The
terminal's line discipline", FOUND there; mended in time/handoff).
(i) The handler is called with interrupts on and no lock held:
time/handoff.lean, `inv_reach` (`maskedOnly`: the mask is on only
from the mask before the re-read to the unmask, and the handler is
outside that); that handoff_loop takes no lock is read of its
program, which has no lock among its statements (`Stmt`) and is
emitted as time/handoff.c. (ii) A post never wakes its thread while
the thread is blocked inside its handler, on the terminal's lock or
the console's or proc's: `post_spares_handler`. So the lock's release
is alone in waking it, as the lock's proofs take of a thread on a
FIFO (concurrency/turnstile_wakers.lean, `queued_in_block`). The flag
that post sets is taken by the exchange after the handler returns
(`handler_then_exchange`, `flag_cleared_by_exchange`,
`exchange_then_handle`), so a byte that arrives meanwhile is drained
by the next pass. (iii) No post is lost while the thread waits in its
loop: `blocked_clean`, `block_clean`, `masked_before_block`,
`post_wakes_waiter` (time/INVARIANTS.md, "No lost posts"). (iv) A
tick that arrives inside a section writes no word of the terminal's:
the count is tick.c's only write (time/tick.lean, `write_where`;
emitted), and its two calls, sched_tick and callout_tick_stub, are
trusted C of which time/INVARIANTS.md says "Nothing else"; that they
touch no word of the terminal's is read, not proved. With (iv) and
the device stubs' lines above, `frun_congr` holds of every interrupt
a section meets. Read, not proved: that time/handoff.lean's block
inside the handler (`inH`) is the C's turnstile_block under
tty_input; and what that module lists as its assumptions beyond the
model: the wake, sched_stub_wake, is threads/thread.lean's
thread_wake; the thread switched to publishes the block before it
unmasks; each thread is pinned to its stub's CPU
(scheduler/INVARIANTS.md, "Pinned threads"; serial.c and keyboard.c
create it by thread_create_pinned), which (ii) and (iii) need. That
a woken thread then runs is scheduler/'s, not time/'s.

Bounded input (proved, the same theorems: a run exists only with
every index inside its array, model/Seq.lean). The ring holds
TTY_INPUT bytes and the line queue TTY_LINES lines; a byte that does
not fit is dropped; the discipline never reads or writes past
either, nor past the n bytes of a reader's buffer; no count wraps
(`WF` is kept: `input_wf`, `take_wf`, `mode_wf`).

Lines are whole (proved: `take_tr` with `Spec.take`). A canonical read returns bytes of one completed
line only, from its start, in order; a line longer than the buffer
asked for keeps its remainder first in the queue for the next read;
a zero-length line (an end of file) is returned as 0 once and then
gone.

Settings take effect at once for input; a read in progress keeps the
VMIN and VTIME of its call. TCSETS and its forms replace the termios
under the lock with the settings asked for (proved:
devices/tty/ldisc_set.lean, `section_set` of the lock's program on n
CPUs and `run_spec5` of tty_ioctl's: each of the twenty-one words the
discipline reads holds afterwards what the call's argument held, the
settings are that function of the argument, `tioOf`, and the input is
`Spec.mode`'s between ICANON as it was and as asked), and every byte that arrives after is handled by the
new settings (the mapping, the editing, the echo, the signals:
`Spec.input` reads the terminal's own). Leaving canonical mode makes
every queued byte readable as raw bytes, entering it makes the queued
bytes one line being edited; a waiting reader is woken to re-examine,
whether or not anything is queued, and re-examines by the ICANON now
in force and by the VMIN and VTIME that were in force when its call
began, as the reference kernel's read does (proved:
devices/tty/ldisc_latch.lean, `take_latched`: tty_ldisc_take is
handed the two and is `Spec.take` at the terminal's settings with
them, `Tio.read`; tty_read, emitted, loads the two on its first turn
under the lock and hands them to every call, devices/tty/tty_rw.lean,
`take_run`, `ResT`; `mode_wakes`, devices/tty/ldisc_ready.lean: a read
whose call began with VMIN and VTIME 0 in canonical mode is answered
once ICANON is cleared, with nothing queued). Ruling of the
coordinating session, 2026-11-12 (PLAN.md, Status).

Signals. With ISIG, the interrupt, quit and suspend characters flush
the input (unless NOFLSH) and send SIGINT, SIGQUIT or SIGTSTP to the
foreground process group; with none set, nothing is sent. Proved, of
what the discipline reports (devices/tty/ldisc_sig.lean, on `Spec`,
which tty_ldisc_input stores in its caller's result word:
`section_spec`): a byte reports a signal exactly when, mapped, it is
one of the three characters, not 0, under ISIG (`sig_iff`,
`sig_isig`); which signal (`sig_which`, `sig_cases`); and that the
byte is not queued, the input flushed or with NOFLSH untouched, and
no reader woken (`sig_state`). Trusted, tty.c's three lines over
proc's interface: the foreground group read as one word under the
lock and, the lock released, proc_send_pgrp(pgrp, sig) when neither
is 0; and of proc, that it delivers to every process of that group. A read by
a background group of the terminal's session is refused before any
byte moves: the group is stopped by SIGTTIN and the read restarts
after SIGCONT, or EIO when the group would not stop; a write with
TOSTOP, TCSETS and its forms, TCFLSH and TIOCSPGRP the same with
SIGTTOU.

The calls' results (proved: devices/tty/tty_rw_res.lean, of
tty_rw.lean's program, each call run alone, the lock free at its
entry). tty_ioctl takes each request to its arm and returns ENOTTY
for any other, EINVAL for TCFLSH with an argument not TCIFLUSH,
TCOFLUSH or TCIOFLUSH, proc's answer for proc's requests and for a
change proc refused, else 0 (`dispatch`, `ioctl_run`, `ioctl_sys`);
TCFLSH's flush and TCSETSF's leave `Spec.flush`'s input, the settings
and the echo as they were (`run_flush4`, `run_flush6`). tty_poll
returns POLLOUT, with POLLIN exactly when `Spec.readable` of the
terminal under the lock (`poll_run`). tty_write returns the count, or
proc's error when TOSTOP is set and proc refuses (`write_run`).
tty_read returns the count its take took when the take answered (0
for an end of file), EAGAIN when it did not and the file is
O_NONBLOCK, ERESTARTSYS after an interrupted wait, and proc's error
for a background reader, before anything is taken (`read_run`,
`read_woken`, `read_checked`). After a byte, proc_send_pgrp runs
exactly when the signal `Spec.input` gives and the foreground group's
word are both nonzero (`byte_run`, `byte_signal`).

The console's output. The terminal writes through the console
multiplexer; ONLCR is the serial driver's own CR before LF; the
display driver's newline is its own.

Owed: orphaned process groups (a stop signal to one should be
refused with EIO); the console's printk emitted (its write is,
console/console_io.c from console/printk.lean: one CPU at a time
between the console lock's calls, `mutex` and `mutex_tso`, each byte
inside the count, `emit_index`; printk's walk of the format is
trusted C), as tty_input,
tty_read, tty_poll, tty_ioctl and tty_write are (devices/tty/
tty_rw.lean -> tty_io.c, one program of every CPU doing any of the
five, tty_write under no lock, its TOSTOP read as tty.c's was: the
lock around each call of the discipline, the group's word,
the releases, the wake and the signal only as the discipline reported
them; for the read the VMIN and VTIME of the first turn, the sequence
word read under the lock and the wait on it after the release, a
count returned only from a call that answered; for new settings the
flush, the mode's fix-up and the wake after the release: `mutex`,
`free_good`, `held_good`, `input_run`, `take_run`, `poll_run`,
`call_run`, `wake_called`, `sig_sent`, `read_answered`, and
tty_rw_wait.lean's `no_lost_wakeup`); that program with the lock's
real bodies and under x86-TSO; tty_ioctl's copies are
trusted primitives (tty_set_termios and four more, tty.c); the signal's sending and the job-control checks
as theorems against proc's interface, once proc states one (proc/
INVARIANTS.md has it in prose: proc_send_pgrp, proc_tty_check);
VTIME's timer: `tty_vtime_left` is trusted (to tty_read's proof it
answers anything) and
the wait's timeout is the callout's (time/callout_thm.lean: `fn_due`,
not early; `cancel_sync`, none outlives its wait; that a due timer
fires within a bound is owed in time/).
