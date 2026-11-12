-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Seq

/-!
# devices/tty/ldisc.lean

The terminal's line discipline (devices/INVARIANTS.md; devices/tty/
tty.h): what happens to the input queue, the edited line, the queue of
completed lines and the echo when a byte arrives, when a read takes
bytes, when the input is flushed and when the mode changes. Written
in `model/Lang.lean`; this module is the program and its
specification, devices/tty/ldisc_ring.lean the lists a ring is,
ldisc_input.lean and ldisc_take.lean the proofs, ldisc_gen.lean the
printer of `ldisc.c`.

The functions are the halves of devices/tty/tty.c that run under the
terminal's lock from start to finish:

    tty_ldisc_input(t, c, sig)       one byte through the discipline;
                                     the answer is whether a read may
                                     now proceed, *sig the signal for
                                     the foreground group, 0 none
    tty_ldisc_take(t, buf, n, expired, ready)
                                     the bytes a read takes, or
                                     *ready 0 when it must wait
    tty_ldisc_flush(t)               the queue emptied
    tty_ldisc_mode(t, was, now)      the queue after ICANON changed
    tty_ldisc_readable(t)            whether a read would not wait

What stays in tty.c, trusted, is what surrounds them: the lock, the
sleep and the wake, the signal's sending, VTIME's clock, the ioctls'
copies of the settings.

The specification (`Spec`) is a pure function on lists. A terminal's
state is `St`: the queued bytes oldest first, how many of the last of
them are the line being edited, and the lengths of the completed
lines; its settings are `Tio`. `Spec.input t s c` is the state after
byte `c`, whether readers are woken, the signal, and the echo;
`Spec.take t s n expired` the bytes a read of `n` receives and the
state after. The theorems (ldisc_input.lean, ldisc_take.lean) say
that each function, run from a memory that holds a well-formed
`St`, ends with memory holding exactly the specification's, its
results the specification's, in a bounded number of instructions and
with every index inside its array. So the bytes a reader receives and
the bytes echoed are `Spec`'s, a stated function of the input bytes
and the settings in force as each arrived: erase, kill, end of file,
the newline mappings, a read of at most one line.

Memory. `in[i]` is the input ring (TTY_INPUT bytes), `head`, `len` and
`edit` its oldest byte, its count and the edited tail's; `ll[i]` the
ring of completed lines' lengths (TTY_LINES), `lh` and `nl` its head
and count. The settings are read through three arrays: `cc[i]` is
c_cc; `ifl[m]` and `lfl[m]`, indexed by a flag's mask, are whether the
flag is set in c_iflag and c_lflag (the C reads `(flags & m) != 0`;
the model has no bitwise operations and needs none: distinct masks
are distinct words, which is what distinct bits are). `sigout` and
`readyout` are the caller's two result words and `buf[i]` its buffer
of `n` bytes.

The echo. Each output is one call of the primitive `tty_emit` on a
token in the local `ob`: a byte below 256 is that byte, 256
(TTY_EMIT_ERASE) is backspace, space, backspace, and 512 + c
(TTY_EMIT_CARET) is the two characters ^ and c with bit 6 flipped
(devices/tty/ldisc_prims.h, trusted). The model records the tokens:
a ghost statement after each call appends `ob` to the array `olog`
(count `on`), which has no C. `Spec`'s echo is the tokens appended.

Assumptions beyond the model. Values are natural numbers; the C's
bytes are `uint8_t`, a line's length `uint16_t` and the counts
`uint64_t`. The theorems give what makes those the same: a stored
byte is the parameter `c`, below 256 by the precondition, or a byte
read from the ring; a stored length is at most TTY_INPUT; and every
subtraction is of a smaller from a larger (`WF`: the edited tail is
within the count, the completed lines and the tail are the count),
so no count wraps. One CPU runs a function at a time: the callers
hold the terminal's lock (class tty), which this module does not
model; the theorems are of a function run alone (model/Seq.lean),
and their composition with the lock is owed (PLAN.md, the proof
backlog). The semantics is sequentially consistent, which for code
run alone is every memory model.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty
open Model

/-! ## Constants -/

def cINPUT : Expr := .sym "TTY_INPUT" 4096
def cLINES : Expr := .sym "TTY_LINES" 256
def cERASE : Expr := .sym "TTY_EMIT_ERASE" 256
def cCARET : Expr := .sym "TTY_EMIT_CARET" 512

def headR : Ref := Ref.scalar "head"
def lenR : Ref := Ref.scalar "len"
def editR : Ref := Ref.scalar "edit"
def lhR : Ref := Ref.scalar "lh"
def nlR : Ref := Ref.scalar "nl"
def onR : Ref := Ref.scalar "on"
def sigR : Ref := Ref.scalar "sigout"
def readyR : Ref := Ref.scalar "readyout"
def inAt (e : Expr) : Ref := Ref.at "in" e
def llAt (e : Expr) : Ref := Ref.at "ll" e
def bufAt (e : Expr) : Ref := Ref.at "buf" e
def iflag (name : String) (mask : Nat) : Ref := Ref.at "ifl" (.sym name mask)
def lflag (name : String) (mask : Nat) : Ref := Ref.at "lfl" (.sym name mask)
def ccAt (name : String) (i : Nat) : Ref := Ref.at "cc" (.sym name i)

/-- The arrays and their sizes; `buf` is the caller's, of `n` bytes. -/
def bounds : Seq.Bounds := fun name l =>
  if name = "in" then some 4096 else if name = "ll" then some 256
  else if name = "cc" then some 19 else if name = "buf" then some (l "n") else none

/-- A sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

def v (x : String) : Expr := .var x
def nz (x : String) : Cond := .ne (.var x) (.lit 0)
def z (x : String) : Cond := .eq (.var x) (.lit 0)

/-! ## The program -/

/-- One output: the token `e` to the device, and to the model's log. -/
def emit (e : Expr) : Stmt := seqs
  [ .assign "ob" e,
    .prim "tty_emit",
    .ghost (seqs [ .load "gn" onR, .store (Ref.at "olog" (v "gn")) (v "ob"),
                   .store onR (.add (v "gn") (.lit 1)) ]) ]

/-- The settings a byte is judged by, read once. -/
def loadTio : Stmt := seqs
  [ .load "igncr" (iflag "IGNCR" 0o200),
    .load "icrnl" (iflag "ICRNL" 0o400),
    .load "inlcr" (iflag "INLCR" 0o100),
    .load "isig" (lflag "ISIG" 0o1),
    .load "icanon" (lflag "ICANON" 0o2),
    .load "echo" (lflag "ECHO" 0o10),
    .load "echoe" (lflag "ECHOE" 0o20),
    .load "echok" (lflag "ECHOK" 0o40),
    .load "echonl" (lflag "ECHONL" 0o100),
    .load "noflsh" (lflag "NOFLSH" 0o200),
    .load "echoctl" (lflag "ECHOCTL" 0o1000),
    .load "echoke" (lflag "ECHOKE" 0o4000),
    .load "vintr" (ccAt "VINTR" 0),
    .load "vquit" (ccAt "VQUIT" 1),
    .load "verase" (ccAt "VERASE" 2),
    .load "vkill" (ccAt "VKILL" 3),
    .load "veof" (ccAt "VEOF" 4),
    .load "vsusp" (ccAt "VSUSP" 10),
    .load "veol" (ccAt "VEOL" 11) ]

/-- The results' defaults, then ICRNL, IGNCR and INLCR: `go` is 0 for
a carriage return that is ignored. -/
def mapCr : Stmt := seqs
  [ .store sigR (.lit 0),
    .assign "wake" (.lit 0),
    .assign "eb" (.lit 0),
    .assign "nlo" (.lit 0),
    .assign "go" (.lit 1),
    .ite (.eq (v "c") (.lit 13))
      (.ite (nz "igncr") (.assign "go" (.lit 0))
        (.ite (nz "icrnl") (.assign "c" (.lit 10)) .skip))
      (.ite (.and (.eq (v "c") (.lit 10)) (nz "inlcr")) (.assign "c" (.lit 13)) .skip) ]

/-- The queue emptied. -/
def flushBody : Stmt := seqs
  [ .store headR (.lit 0), .store lenR (.lit 0), .store editR (.lit 0),
    .store lhR (.lit 0), .store nlR (.lit 0) ]

/-- `c` joins the ring's tail unless the ring is full; `pushed` says
which. -/
def push : Stmt := seqs
  [ .load "ln" lenR,
    .ite (.eq (v "ln") cINPUT)
      (.assign "pushed" (.lit 0))
      (seqs [ .load "hd" headR,
              .store (inAt (.mod (.add (v "hd") (v "ln")) cINPUT)) (v "c"),
              .store lenR (.add (v "ln") (.lit 1)),
              .assign "pushed" (.lit 1) ]) ]

/-- The edited line is completed: its length joins the line queue
(0 for an empty line the end-of-file character ended) unless that is
full, and readers are woken. -/
def complete : Stmt := seqs
  [ .load "nn" nlR,
    .ite (.eq (v "nn") cLINES) .skip
      (seqs [ .load "lhh" lhR,
              .load "ed" editR,
              .store (llAt (.mod (.add (v "lhh") (v "nn")) cLINES)) (v "ed"),
              .store nlR (.add (v "nn") (.lit 1)),
              .store editR (.lit 0),
              .assign "wake" (.lit 1) ]) ]

/-- The edited line's last byte is dropped; `last` is the byte. -/
def dropTail : Stmt := seqs
  [ .load "hd" headR,
    .load "ln" lenR,
    .load "last" (inAt (.mod (.sub (.add (v "hd") (v "ln")) (.lit 1)) cINPUT)),
    .store lenR (.sub (v "ln") (.lit 1)),
    .store editR (.sub (v "ed") (.lit 1)) ]

/-- A dropped byte rubbed out: once, and once more for the ^ of a
control character echoed as ^X. -/
def rubOut : Stmt := seqs
  [ emit cERASE,
    .ite (.and (.lt (v "last") (.lit 32)) (nz "echoctl")) (emit cERASE) .skip ]

/-- The interrupt, quit and suspend characters. -/
def sigBody : Stmt := seqs
  [ .ite (.eq (v "c") (v "vintr")) (.store sigR (.sym "SIGINT" 2))
      (.ite (.eq (v "c") (v "vquit")) (.store sigR (.sym "SIGQUIT" 3))
        (.store sigR (.sym "SIGTSTP" 20))),
    .ite (z "noflsh") flushBody .skip,
    .ite (nz "echo") (.assign "eb" (.lit 1)) .skip ]

/-- The erase character. -/
def eraseBody : Stmt := seqs
  [ .load "ed" editR,
    .ite (nz "ed")
      (seqs [ dropTail,
              .ite (nz "echo")
                (.ite (nz "echoe") rubOut (.assign "eb" (.lit 1)))
                .skip ])
      .skip ]

/-- The kill character: the edited line dropped a byte at a time, each
rubbed out under ECHOKE; without it the character itself is echoed,
and a newline under ECHOK. -/
def killStep : Stmt := seqs
  [ dropTail,
    .assign "ed" (.sub (v "ed") (.lit 1)),
    .ite (.and (nz "echo") (nz "echoke")) rubOut .skip ]

def killLoop : Stmt := .«while» (nz "ed") killStep

def killTail : Stmt :=
  .ite (.and (nz "echo") (z "echoke"))
    (seqs [ .assign "eb" (.lit 1), .ite (nz "echok") (.assign "nlo" (.lit 1)) .skip ])
    .skip

def killBody : Stmt := seqs [ .load "ed" editR, killLoop, killTail ]

/-- A newline or the end-of-line character: kept, echoed as a
newline, and the line completed. -/
def nlBody : Stmt := seqs
  [ push,
    .ite (nz "pushed")
      (seqs [ .load "ed" editR,
              .store editR (.add (v "ed") (.lit 1)),
              .ite (.or (nz "echo") (nz "echonl")) (emit (.lit 10)) .skip,
              complete ])
      .skip ]

/-- Any other byte in canonical mode: kept and echoed. -/
def ordBody : Stmt := seqs
  [ push,
    .ite (nz "pushed")
      (seqs [ .load "ed" editR,
              .store editR (.add (v "ed") (.lit 1)),
              .ite (nz "echo") (.assign "eb" (.lit 1)) .skip ])
      .skip ]

/-- A byte in raw mode: kept, echoed, readable at once. -/
def rawBody : Stmt := seqs
  [ push,
    .ite (nz "pushed")
      (seqs [ .ite (nz "echo") (.assign "eb" (.lit 1)) .skip, .assign "wake" (.lit 1) ])
      .skip ]

/-- Whether `c` ends a line. -/
def isNl : Stmt := seqs
  [ .assign "isnl" (.lit 0),
    .ite (.eq (v "c") (.lit 10)) (.assign "isnl" (.lit 1))
      (.ite (.and (.eq (v "c") (v "veol")) (.ne (v "c") (.lit 0))) (.assign "isnl" (.lit 1)) .skip) ]

def canonBody : Stmt :=
  .ite (.and (.eq (v "c") (v "verase")) (.ne (v "c") (.lit 0))) eraseBody
    (.ite (.and (.eq (v "c") (v "vkill")) (.ne (v "c") (.lit 0))) killBody
      (.ite (.and (.eq (v "c") (v "veof")) (.ne (v "c") (.lit 0))) complete
        (seqs [ isNl, .ite (nz "isnl") nlBody ordBody ])))

/-- The discipline proper, for a byte not ignored. -/
def discBody : Stmt :=
  .ite (.and (nz "isig") (.and (.ne (v "c") (.lit 0))
          (.or (.eq (v "c") (v "vintr")) (.or (.eq (v "c") (v "vquit")) (.eq (v "c") (v "vsusp"))))))
    sigBody
    (.ite (nz "icanon") canonBody rawBody)

/-- The byte's own echo, last: as itself, or as ^X when ECHOCTL is set
and it is a control character other than newline and tab; then a
newline, for a kill with ECHOK. -/
def echoTail : Stmt := seqs
  [ .ite (nz "eb")
      (seqs [ .assign "caret" (.lit 0),
              .ite (.eq (v "c") (.lit 127)) (.assign "caret" (.lit 1))
                (.ite (.and (.lt (v "c") (.lit 32)) (.and (.ne (v "c") (.lit 10)) (.ne (v "c") (.lit 9))))
                  (.assign "caret" (.lit 1)) .skip),
              .ite (.and (nz "echoctl") (nz "caret")) (emit (.add cCARET (v "c"))) (emit (v "c")) ])
      .skip,
    .ite (nz "nlo") (emit (.lit 10)) .skip ]

/-- `tty_ldisc_input(t, c, sig)`; the answer is `wake`. -/
def input : Stmt := seqs
  [ loadTio, mapCr, .ite (nz "go") discBody .skip, echoTail ]

/-- `got` bytes from the ring's head to the caller's buffer. -/
def copyInit : Stmt := seqs [ .load "hd" headR, .assign "i" (.lit 0) ]

def copyStep : Stmt := seqs
  [ .load "ch" (inAt (.mod (.add (v "hd") (v "i")) cINPUT)),
    .store (bufAt (v "i")) (v "ch"),
    .assign "i" (.add (v "i") (.lit 1)) ]

def copyLoop : Stmt := .«while» (.lt (v "i") (v "got")) copyStep

def copyOut : Stmt := seqs [ copyInit, copyLoop ]

/-- A canonical read: up to `n` bytes of the first completed line; a
line taken whole leaves the queue, the remainder of a longer one stays
first. -/
def canonPick : Stmt := seqs
  [ .load "lhh" lhR,
    .load "ll0" (llAt (v "lhh")),
    .ite (.lt (v "n") (v "ll0")) (.assign "got" (v "n")) (.assign "got" (v "ll0")) ]

def canonDone : Stmt := seqs
  [ .store headR (.mod (.add (v "hd") (v "got")) cINPUT),
    .load "ln" lenR,
    .store lenR (.sub (v "ln") (v "got")),
    .ite (.eq (v "got") (v "ll0"))
      (seqs [ .store lhR (.mod (.add (v "lhh") (.lit 1)) cLINES),
              .store nlR (.sub (v "nn") (.lit 1)) ])
      (.store (llAt (v "lhh")) (.sub (v "ll0") (v "got"))) ]

def takeCanon : Stmt := seqs
  [ .load "nn" nlR,
    .ite (z "nn") (.store readyR (.lit 0)) (seqs [ canonPick, copyOut, canonDone ]) ]

/-- A raw read: what is queued, up to `n`, once VMIN bytes (or `n`,
if fewer) are there, or once VTIME has run out with any; with VMIN 0
and no VTIME, or VTIME run out, an empty queue answers 0. -/
def rawTest : Stmt := seqs
  [ .load "avail" lenR,
    .ite (.lt (v "vmin") (v "n")) (.assign "min" (v "vmin")) (.assign "min" (v "n")),
    .assign "enough" (.lit 0),
    .ite (nz "avail")
      (.ite (.lt (v "avail") (v "min"))
        (.ite (nz "expired") (.assign "enough" (.lit 1)) .skip)
        (.assign "enough" (.lit 1)))
      .skip ]

def rawPick : Stmt :=
  .ite (.lt (v "n") (v "avail")) (.assign "got" (v "n")) (.assign "got" (v "avail"))

def rawDone : Stmt := seqs
  [ .store headR (.mod (.add (v "hd") (v "got")) cINPUT),
    .store lenR (.sub (v "avail") (v "got")),
    .store editR (.sub (v "avail") (v "got")) ]

def rawWait : Stmt :=
  .ite (.and (z "min") (.or (z "vtime") (nz "expired"))) .skip (.store readyR (.lit 0))

def takeRaw : Stmt := seqs
  [ rawTest, .ite (nz "enough") (seqs [ rawPick, copyOut, rawDone ]) rawWait ]

/-- `tty_ldisc_take(t, buf, n, expired, vmin, vtime, ready)`; the
answer is `got`. `vmin` and `vtime` are the caller's: the VMIN and
VTIME a read goes by are those in force when its call began, as on
the reference kernel, whatever the settings have become since (PLAN.md,
Status, the ruling of 2026-11-12); ICANON is read here, each time. -/
def takeInit : Stmt := seqs
  [ .store readyR (.lit 1), .assign "got" (.lit 0), .load "icanon" (lflag "ICANON" 0o2) ]

def take : Stmt := seqs [ takeInit, .ite (nz "icanon") takeCanon takeRaw ]

/-- `tty_ldisc_flush(t)`. -/
def flush : Stmt := flushBody

/-- `tty_ldisc_mode(t, was, now)`: ICANON was `was` and is `now`.
Leaving canonical mode the lines and the edited tail become bytes;
entering it the bytes are one line being edited. -/
def mode : Stmt :=
  .ite (.and (nz "was") (z "now"))
    (seqs [ .store nlR (.lit 0), .store lhR (.lit 0), .load "ln" lenR, .store editR (v "ln") ])
    (.ite (.and (z "was") (nz "now"))
      (seqs [ .load "ln" lenR, .store editR (v "ln") ])
      .skip)

/-- `tty_ldisc_readable(t)`: a completed line (canonical), or VMIN
bytes and at least one (raw); the answer is `rd`. -/
def readable : Stmt := seqs
  [ .assign "rd" (.lit 0),
    .load "icanon" (lflag "ICANON" 0o2),
    .ite (nz "icanon")
      (seqs [ .load "nn" nlR, .ite (nz "nn") (.assign "rd" (.lit 1)) .skip ])
      (seqs [ .load "ln" lenR,
              .load "vmin" (ccAt "VMIN" 6),
              .ite (.and (nz "ln") (.lt (v "vmin") (.add (v "ln") (.lit 1))))
                (.assign "rd" (.lit 1)) .skip ]) ]

/-- The functions one after another: the flat program the triples are
read of (model/Seq.lean, `Tr.flat`). -/
def whole : Stmt := seqs [ input, take, flush, mode, readable ]

def prog : List Instr := compile whole 0

/-! ## The specification -/

/-- The settings the discipline reads. -/
structure Tio where
  igncr : Bool
  icrnl : Bool
  inlcr : Bool
  isig : Bool
  icanon : Bool
  echo : Bool
  echoe : Bool
  echok : Bool
  echonl : Bool
  noflsh : Bool
  echoctl : Bool
  echoke : Bool
  vintr : Nat
  vquit : Nat
  verase : Nat
  vkill : Nat
  veof : Nat
  vsusp : Nat
  veol : Nat
  vmin : Nat
  vtime : Nat
  deriving DecidableEq, Repr

/-- The settings a read goes by: the terminal's, with the VMIN and
VTIME of the read's call. -/
def Tio.read (t : Tio) (vm vt : Nat) : Tio := { t with vmin := vm, vtime := vt }

/-- A terminal's input: the queued bytes, oldest first; how many of
the last of them are the line being edited; the lengths of the
completed lines, oldest first (0 is an end of file). -/
structure St where
  ring : List Nat
  edit : Nat
  lines : List Nat
  deriving DecidableEq, Repr

/-- What a byte's arrival gives besides the state: whether readers are
woken, the signal (0 none), the echo's tokens. -/
structure Res where
  wake : Bool
  sig : Nat
  out : List Nat
  deriving DecidableEq, Repr

namespace Spec

/-- ICRNL, IGNCR, INLCR; none for a carriage return ignored. -/
def mapc (t : Tio) (c : Nat) : Option Nat :=
  if c = 13 then (if t.igncr then none else if t.icrnl then some 10 else some 13)
  else if c = 10 ∧ t.inlcr = true then some 13 else some c

/-- A byte's echo: ^X for a control character under ECHOCTL. -/
def echoTok (t : Tio) (c : Nat) : Nat :=
  if t.echoctl = true ∧ (c = 127 ∨ (c < 32 ∧ c ≠ 10 ∧ c ≠ 9)) then 512 + c else c

/-- A dropped byte's rub-out. -/
def rub (t : Tio) (last : Nat) : List Nat :=
  if last < 32 ∧ t.echoctl = true then [256, 256] else [256]

/-- The state with `c` queued; none when the ring is full. -/
def push (s : St) (c : Nat) : Option St :=
  if s.ring.length = 4096 then none else some { s with ring := s.ring ++ [c] }

/-- The edited line completed, unless the line queue is full. -/
def complete (s : St) : St × Bool :=
  if s.lines.length = 256 then (s, false)
  else ({ s with lines := s.lines ++ [s.edit], edit := 0 }, true)

/-- The interrupt, quit and suspend characters under ISIG. -/
def isSig (t : Tio) (c : Nat) : Prop :=
  t.isig = true ∧ c ≠ 0 ∧ (c = t.vintr ∨ c = t.vquit ∨ c = t.vsusp)

instance (t : Tio) (c : Nat) : Decidable (isSig t c) := by unfold isSig; infer_instance

/-- The bytes of the edited line, last first: the order a kill rubs
them out in. -/
def editRev (s : St) : List Nat := (s.ring.drop (s.ring.length - s.edit)).reverse

/-- The state after the byte `c` (already mapped), the wake, the
signal, the echo before the byte's own, and whether the byte's own
echo and a newline follow. -/
def disc (t : Tio) (s : St) (c : Nat) : St × Res × Bool × Bool :=
  if isSig t c then
    (if t.noflsh then s else ⟨[], 0, []⟩,
     ⟨false, if c = t.vintr then 2 else if c = t.vquit then 3 else 20, []⟩, t.echo, false)
  else if t.icanon then
    if c = t.verase ∧ c ≠ 0 then
      if s.edit = 0 then (s, ⟨false, 0, []⟩, false, false)
      else ({ s with ring := s.ring.dropLast, edit := s.edit - 1 },
            ⟨false, 0, if t.echo ∧ t.echoe then rub t (s.ring.getLastD 0) else []⟩,
            t.echo && !t.echoe, false)
    else if c = t.vkill ∧ c ≠ 0 then
      ({ s with ring := s.ring.take (s.ring.length - s.edit), edit := 0 },
       ⟨false, 0, if t.echo ∧ t.echoke then (editRev s).flatMap (rub t) else []⟩,
       t.echo && !t.echoke, t.echo && !t.echoke && t.echok)
    else if c = t.veof ∧ c ≠ 0 then
      ((complete s).1, ⟨(complete s).2, 0, []⟩, false, false)
    else if c = 10 ∨ (c = t.veol ∧ c ≠ 0) then
      match push s c with
      | none => (s, ⟨false, 0, []⟩, false, false)
      | some s1 =>
        let s2 := { s1 with edit := s1.edit + 1 }
        ((complete s2).1, ⟨(complete s2).2, 0, if t.echo ∨ t.echonl then [10] else []⟩, false, false)
    else
      match push s c with
      | none => (s, ⟨false, 0, []⟩, false, false)
      | some s1 => ({ s1 with edit := s1.edit + 1 }, ⟨false, 0, []⟩, t.echo, false)
  else
    match push s c with
    | none => (s, ⟨false, 0, []⟩, false, false)
    | some s1 => (s1, ⟨true, 0, []⟩, t.echo, false)

/-- A byte arrives. -/
def input (t : Tio) (s : St) (c0 : Nat) : St × Res :=
  match mapc t c0 with
  | none => (s, ⟨false, 0, []⟩)
  | some c =>
    let d := disc t s c
    (d.1, { d.2.1 with out := d.2.1.out ++ (if d.2.2.1 then [echoTok t c] else [])
                                        ++ (if d.2.2.2 then [10] else []) })

/-- A read of `n` bytes: the state after, the bytes, and whether the
read is answered now (false: it must wait). -/
def take (t : Tio) (s : St) (n : Nat) (expired : Bool) : St × List Nat × Bool :=
  if t.icanon then
    match s.lines with
    | [] => (s, [], false)
    | L :: rest =>
      let got := min n L
      ({ s with ring := s.ring.drop got,
                lines := if got = L then rest else (L - got) :: rest },
       s.ring.take got, true)
  else
    let avail := s.ring.length
    let m := min t.vmin n
    if avail ≠ 0 ∧ (m ≤ avail ∨ expired) then
      let got := min n avail
      ({ s with ring := s.ring.drop got, edit := avail - got }, s.ring.take got, true)
    else (s, [], decide (m = 0 ∧ (t.vtime = 0 ∨ expired = true)))

def flush (_ : St) : St := ⟨[], 0, []⟩

/-- The state after ICANON goes from `was` to `now`. -/
def mode (s : St) (was now : Bool) : St :=
  if was ∧ ¬ now then { s with lines := [], edit := s.ring.length }
  else if ¬ was ∧ now then { s with edit := s.ring.length }
  else s

def readable (t : Tio) (s : St) : Bool :=
  if t.icanon then decide (s.lines.length ≠ 0)
  else decide (s.ring.length ≠ 0 ∧ t.vmin ≤ s.ring.length)

/-- The bytes a token is on the wire (devices/tty/ldisc_prims.h). -/
def bytesOf (tok : Nat) : List Nat :=
  if tok < 256 then [tok]
  else if tok = 256 then [8, 32, 8]
  else [94, if tok - 512 < 64 then tok - 512 + 64 else tok - 512 - 64]

end Spec

/-! ### The specification, checked on a line

The reference kernel's settings for a serial console (tty_init), and
what the specification says of a line typed, corrected and read. -/
namespace SpecCheck

def tio0 : Tio :=
  { igncr := false, icrnl := true, inlcr := false, isig := true, icanon := true, echo := true,
    echoe := true, echok := true, echonl := false, noflsh := false, echoctl := true,
    echoke := true, vintr := 3, vquit := 28, verase := 127, vkill := 21, veof := 4, vsusp := 26,
    veol := 0, vmin := 1, vtime := 0 }

/-- The bytes `bs` arrive one after another: the state and the echo. -/
def feed (t : Tio) (s : St) (bs : List Nat) : St × List Nat :=
  bs.foldl (fun acc c => ((Spec.input t acc.1 c).1, acc.2 ++ (Spec.input t acc.1 c).2.out)) (s, [])

/-- a, b, erase, c, carriage return: the line is "ac\n", three bytes;
the echo is a, b, a rub-out, c, newline. -/
example : feed tio0 ⟨[], 0, []⟩ [97, 98, 127, 99, 13] =
    (⟨[97, 99, 10], 0, [3]⟩, [97, 98, 256, 99, 10]) := by decide

/-- A read of two bytes takes "ac" and leaves the newline first. -/
example : Spec.take tio0 ⟨[97, 99, 10], 0, [3]⟩ 2 false = (⟨[10], 0, [1]⟩, [97, 99], true) := by
  decide

/-- The kill character drops the edited line, last byte first. -/
example : feed tio0 ⟨[], 0, []⟩ [97, 98, 21] = (⟨[], 0, []⟩, [97, 98, 256, 256]) := by decide

/-- The interrupt character: the input flushed, SIGINT, echoed ^C. -/
example : Spec.input tio0 ⟨[97], 1, []⟩ 3 = (⟨[], 0, []⟩, ⟨false, 2, [515]⟩) := by decide

/-- The end-of-file character on an empty line: a line of no bytes,
which a read answers with none, once. -/
example : (Spec.input tio0 ⟨[], 0, []⟩ 4).1 = ⟨[], 0, [0]⟩ ∧
    Spec.take tio0 ⟨[], 0, [0]⟩ 8 false = (⟨[], 0, []⟩, [], true) := by decide

/-- Raw, VMIN 1: a byte is readable at once; with none the read waits. -/
example : Spec.take { tio0 with icanon := false } ⟨[97], 0, []⟩ 8 false = (⟨[], 0, []⟩, [97], true) ∧
    (Spec.take { tio0 with icanon := false } ⟨[], 0, []⟩ 8 false).2.2 = false := by decide

end SpecCheck

/-- A state the discipline keeps: the rings within their sizes, the
edited tail within the queue; in canonical mode the completed lines
and the tail are the queue, in raw mode there are no lines. -/
structure WF (t : Tio) (s : St) : Prop where
  ring : s.ring.length ≤ 4096
  lines : s.lines.length ≤ 256
  edit : s.edit ≤ s.ring.length
  canon : t.icanon = true → s.lines.sum + s.edit = s.ring.length
  raw : t.icanon = false → s.lines = []

/-! ## Memory as a state -/

/-- The list a ring holds: `len` entries of `f` from `head`, wrapping
at `N`. -/
def ringOf (f : Nat → Nat) (N head len : Nat) : List Nat :=
  (List.range len).map fun i => f ((head + i) % N)

/-- The terminal's input as memory holds it. -/
def absSt (g : Store) : St :=
  ⟨ringOf (g "in") 4096 (g "head" 0) (g "len" 0), g "edit" 0,
   ringOf (g "ll") 256 (g "lh" 0) (g "nl" 0)⟩

/-- The settings as memory holds them. -/
def absTio (g : Store) : Tio :=
  { igncr := g "ifl" 0o200 != 0, icrnl := g "ifl" 0o400 != 0, inlcr := g "ifl" 0o100 != 0,
    isig := g "lfl" 0o1 != 0, icanon := g "lfl" 0o2 != 0, echo := g "lfl" 0o10 != 0,
    echoe := g "lfl" 0o20 != 0, echok := g "lfl" 0o40 != 0, echonl := g "lfl" 0o100 != 0,
    noflsh := g "lfl" 0o200 != 0, echoctl := g "lfl" 0o1000 != 0, echoke := g "lfl" 0o4000 != 0,
    vintr := g "cc" 0, vquit := g "cc" 1, verase := g "cc" 2, vkill := g "cc" 3,
    veof := g "cc" 4, vsusp := g "cc" 10, veol := g "cc" 11, vmin := g "cc" 6, vtime := g "cc" 5 }

/-- The echo so far. -/
def logOf (g : Store) : List Nat := (List.range (g "on" 0)).map (g "olog")

/-- Memory holds a well-formed state: the two heads inside their
rings, and `WF` of what the rings hold. -/
structure Good (g : Store) : Prop where
  head : g "head" 0 < 4096
  lh : g "lh" 0 < 256
  wf : WF (absTio g) (absSt g)

end Devices.Tty
