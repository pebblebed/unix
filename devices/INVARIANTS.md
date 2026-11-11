Device invariants.

This directory is the console multiplexer (console/printk.c) and the
terminal (tty/tty.c), fed by the device interrupt threads of the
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
INVARIANTS.md, "Groups and sessions"). One exists, the console's,
made at boot with the defaults the reference kernel gives a serial
console.

Canonical mode (ICANON): input is readable a completed line at a
time; the erase and kill characters edit the line being written, the
end-of-file character completes it without being kept, a newline
completes it and is kept. Raw mode: every byte is readable as it
arrives, once VMIN are there (or the count asked, if fewer). VTIME
times a raw read in tenths of a second: with VMIN 0, from the call
(a read with nothing by then returns 0); with VMIN above 0, between
bytes once the first has come (the read returns what has come).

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

No lost wakeup. A reader that finds nothing to take reads the
terminal's sequence word under the tty lock, drops it, and sleeps
comparing the word under the sleep queue's lock; input that makes a
read possible counts the word up under the sleep queue's lock and
wakes the channel, after the tty lock is released. So input between
a reader's test and its sleep is seen (the pipe's argument,
files/pipe.c; the sleep queue's theorem is the proof backlog's).

Bounded input. The ring holds TTY_INPUT bytes and the line queue
TTY_LINES lines; a byte that does not fit is dropped; the discipline
never writes past either.

Lines are whole. A canonical read returns bytes of one completed
line only, from its start, in order; a line longer than the buffer
asked for keeps its remainder first in the queue for the next read;
a zero-length line (an end of file) is returned as 0 once and then
gone.

Settings take effect at once. TCSETS and its forms replace the
termios under the lock; leaving canonical mode makes every queued
byte readable as raw bytes, entering it makes the queued bytes one
line being edited; a waiting reader is woken to re-examine.

Signals. With ISIG, the interrupt, quit and suspend characters flush
the input (unless NOFLSH) and send SIGINT, SIGQUIT or SIGTSTP to the
foreground process group; with none set, nothing is sent. A read by
a background group of the terminal's session is refused before any
byte moves: the group is stopped by SIGTTIN and the read restarts
after SIGCONT, or EIO when the group would not stop; a write with
TOSTOP, TCSETS and its forms, TCFLSH and TIOCSPGRP the same with
SIGTTOU.

The console's output. The terminal writes through the console
multiplexer; ONLCR is the serial driver's own CR before LF; the
display driver's newline is its own.

Owed: orphaned process groups (a stop signal to one should be
refused with EIO), the proofs over the discipline (a bounded queue
under one lock, in the pipe's and the sleep queue's shape).
