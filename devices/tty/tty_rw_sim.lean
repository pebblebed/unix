-- Copyright 2026 Pebblebed Management Company, LLC.
import Std.Data.HashMap
import devices.tty.tty_rw
import devices.tty.ldisc_ready
import devices.tty.ldisc_set
import devices.tty.tty_rw_res

/-!
# devices/tty/tty_rw_sim.lean

tty_rw.lean's program, the terminal's four entries, on random
schedules in which a CPU now and then stalls for hundreds of steps:
the statement of no lost wakeup checked at every state with no CPU
inside a call of the discipline, and the events it is about counted
(a reader finding the sequence word unchanged in its wait; a wake's
count after a byte and after new settings). Run by hand, before the
proof and after an edit to the program:

    lake build tty_rw_sim && .lake/build/bin/tty_rw_sim

The statement: a reader between its reading of the sequence word and
the end of its wait (pcs 359 to 365), while the terminal holds what a
read of its count with the VMIN and VTIME of its call is answered
with (`Spec.ready`), finds the word no longer the one it read, or a
wake is on its way: a CPU between the end of a byte's call that
reported one and its count (239 to 242), or between the end of new
settings and theirs (490, 513 to 515, the request one of TCSETS's
three). The run fails if a sleep, a wake of either kind or a check
of a read that could be answered never happens.

2026-11-12, 200000 steps each: three CPUs, 816 looks asleep, 318
wakes after a byte and 81 after settings, 7509 checks of which 95 of
a read that could be answered, no violation; four CPUs, 377, 304 and
46, 4452 of which 142, none. The check bites: with the settings'
window left out of `inWinB` the same runs violate it 4 and 4 times,
with the byte's 8 and 19. The statement is
devices/tty/tty_rw_wait.lean's `no_lost_wakeup`, proved since.

2026-11-13, with tty_write the fifth entry (`f` = 4; tty_ioctl's pcs
one up): three CPUs, 1326 looks asleep, 151 and 98 wakes, 12615
checks of which 263, none; four CPUs, 704, 196 and 71, 8214 of which
459, none; 181 writes reached `tty_out`. With the settings' window
left out the runs violate it 18 and 12 times.

2026-11-13, under tools/sim_mutate.py: the statement is of the wake
and holds whatever the calls leave in memory, so of 1405 mutants
1192 survived, most in the discipline's data. Two checks added, each
the postcondition tty_rw.lean proves of a call (`run_spec1`,
`run_spec2`), `Good` aside: a byte's call, entered at pc 16 and left
at 239, ends in `InPost` of what it was entered with (memory the
specification's state, the echo its tokens after those before, the
wake and the signal its), and a read's take, 283 to 347, in
`TakePostL`. And a carriage return among the bytes, and a control
character now and then set to a byte that arrives, without which
IGNCR, ICRNL, INLCR and the edit characters never mattered. Now:
three CPUs, 954 looks asleep, 205 and 77 wakes, 9630 checks of which
139, none; 454 bytes' calls and 656 reads' checked, none not as
specified; four CPUs, 798, 147 and 66, 11156 of which 318, none; 335
and 527, none. The run fails if no call of either is checked.
Memory is a hash map so that a long run stays fast.

2026-11-13, a third check (PLAN.md's G8): new settings, tty_ioctl's
copy and fix-up entered at pc 457 and left at 490, end in
ldisc_set.lean's `SetPost` (`run_spec5`) of what they were entered
with, `Good` aside: each of the twenty-one words of `tioWords` holds
what its local held, the settings are `tioOf` of the locals, the
input `Spec.mode`'s between ICANON as it was and as asked, the echo
as it was. Before it the settings' stores could be deleted,
reordered or given another value and nothing failed. Now: three CPUs,
77 new settings checked, four CPUs 66, none not as specified (the
other counts as above); tools/sim_mutate.py `tty_rw --deep`, 804
killed and 601 survived of 1405, where it was 712 and 693. The run
fails if no new settings are checked. VTIME stays 0 in the workload
(pc 422): with it nonzero one time in sixteen the check kills the
store of VTIME too, but the eighth deeper run then checks no read
that could be answered.

2026-11-13, the calls' results (PLAN.md's G9; devices/tty/
tty_rw_res.lean): tty_ioctl's dispatch, from the acquire's return
(446) to the release (513), leaves the terminal and `r` as `DispPost`
says of what they were at 446 (`dispPostB`: TCSETSF's flush and
TCFLSH's are `Spec.flush`'s, new settings `SetPost`'s, the rest
nothing; ENOTTY, EINVAL); tty_ioctl returns `ioctlRet` of its request,
argument and proc's answer (518); tty_poll `pollRet` of the terminal
under its lock (401); tty_write `writeRet` (528); tty_read the count
its take took when answered, EAGAIN, ERESTARTSYS or proc's error each
where `read_run`, `read_woken` and `read_checked` say, and no return
where they say another turn (372, 371); after a byte,
`proc_send_pgrp` (245) runs exactly when the signal `Spec.input`
gives and the group are nonzero (247). For these the workload asks
now and then for the window size, FIONREAD, a request of proc's and
one that is none (pc 403), a TCFLSH argument that is none (404),
proc refuses a change one time in thirty-two (432) and a reader one in
fifty-six (249), and the environment writes the three words the
program only reads (`envWords`: the group always, O_NONBLOCK and
TOSTOP in stretches). Now: three CPUs, 950 looks asleep, 188 and 91
wakes, 9654 checks of which 303; 118 dispatches and 125 results, 117
polls, 100 writes, 638 reads' returns, 430 bytes' signals (37 sent);
four CPUs, 738, 171 and 50, 12361 of which 352; 60, 63, 82, 71, 502,
330 (28); none not as specified. The run fails if any of them is
never checked. Which of those choices are rare moves which rare
paths the two runs reach: with a reader refused one time in
forty-eight the erase's and the kill's echo were reached in neither
run, and thirty-odd mutants of the byte's call that the take's and
the byte's checks kill survived; at fifty-six both are reached.

Compiled (the `tty_rw_sim` executable in lakefile.toml), since
tools/sim_mutate.py runs it once per mutant: `--prog` prints the
program, one instruction a line as `Instr.toLean` writes it, which is
what the harness reads and makes its mutants of; `--harness` reads a
mutant's edits on standard input (`del`, `swap`, `val`, `neg`, `jmp`,
each at a pc, echoed back as the instruction it made so the harness
can check it made the same one), runs the two runs above (`--deep`:
eight more on other seeds), and prints the first check to fail with
its run and step, or each run's end state as a hash; with `cover`
it also prints what each pc did in the runs, which the harness's
readings by rule go by.
-/

open Model Model.Seq Devices.Tty Devices.Tty.RW

structure M where
  mem : Std.HashMap (String × Nat) Nat := {}
  pcs : Array Nat
  loc : Array (Std.HashMap String Nat)

def M.g (m : M) : Store := fun x i => m.mem.getD (x, i) 0
def M.cpuOf (m : M) (k : Nat) : Cpu := ⟨m.pcs[k]!, k, fun x => (m.loc[k]!).getD x 0⟩

def lhsOf : Instr → Option String
  | .assign x _ | .load x _ | .fetchAdd x _ _ | .cas x _ _ _ | .xchg x _ _ | .choose x _ => some x
  | _ => none
def wrOf (c : Cpu) : Instr → Option (String × Nat)
  | .store r _ | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => some (r.name, r.eval c)
  | _ => none

def stepM (prog : Array Instr) (m : M) (k v : Nat) : M :=
  let c := m.cpuOf k
  match prog[c.pc]? with
  | none => m
  | some ins =>
    let r := execInstr m.g c v ins
    let mem := match wrOf c ins with
      | some (x, i) => m.mem.insert (x, i) (r.1 x i)
      | none => m.mem
    let loc := match lhsOf ins with
      | some x => m.loc.modify k (·.insert x (r.2.l x))
      | none => m.loc
    { mem := mem, pcs := m.pcs.set! k r.2.pc, loc := loc }

def isSetB (c : Cpu) : Bool := c.l "req" == 0x5402 || c.l "req" == 0x5403 || c.l "req" == 0x5404
def inWinB (c : Cpu) : Bool :=
  ((c.pc == 239 || c.pc == 240 || c.pc == 241) && c.l "wake" != 0) || c.pc == 242 ||
    (isSetB c && (c.pc == 490 || c.pc == 513 || c.pc == 514 || c.pc == 515))
def waitB (c : Cpu) : Bool := 359 ≤ c.pc && c.pc ≤ 365

def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)

/-- What a run counts, and the step of its first violation. -/
structure RunRes where
  sleeps : Nat := 0
  bumps : Nat := 0
  sets : Nat := 0
  checks : Nat := 0
  readyChecks : Nat := 0
  bad : Nat := 0
  firstBad : Nat := 0
  inputs : Nat := 0
  takes : Nat := 0
  badInput : Nat := 0
  badTake : Nat := 0
  setsChk : Nat := 0
  badSet : Nat := 0
  /-- tty_ioctl's dispatches and results checked, and how many wrong. -/
  disps : Nat := 0
  badDisp : Nat := 0
  ioctls : Nat := 0
  badIoctl : Nat := 0
  /-- Polls, writes, reads' returns and bytes' signals checked, and how
  many wrong. -/
  polls : Nat := 0
  badPoll : Nat := 0
  writes : Nat := 0
  badWrite : Nat := 0
  reads : Nat := 0
  badRead : Nat := 0
  sigs : Nat := 0
  sent : Nat := 0
  badSig : Nat := 0
  /-- The first check to fail, and its step. -/
  first : Option (String × Nat) := none
  steps : Nat := 0
  fp : UInt64 := 0

/-- What memory and the call's locals held at a call's entry: the
settings, the input, the echo, and the byte (`c`) or the read's
count, timer, VMIN and VTIME. -/
structure Snap where
  t : Tio
  s : St
  log : List Nat
  a : Nat
  ex : Nat := 0
  vm : Nat := 0
  vt : Nat := 0
  /-- New settings: the call's locals, `s0` to `s20` among them. -/
  lw : Loc := fun _ => 0

/-- tty_rw.lean's `run_spec1`: the byte's call, entered at pc 16 and
left at 239, ends in `InPost` (ldisc_input.lean) of what it was
entered with, `Good` aside. -/
def inPostB (e : Snap) (g : Store) (l : String → Nat) : Bool :=
  let r := Spec.input e.t e.s e.a
  absTio g == e.t && absSt g == r.1 && logOf g == e.log ++ r.2.out &&
    (l "wake" != 0) == r.2.wake && g "sigout" 0 == r.2.sig

/-- tty_rw.lean's `run_spec2`: the read's call, entered at pc 283 and
left at 347, ends in `TakePostL` (ldisc_latch.lean), `Good` aside. -/
def takePostB (e : Snap) (g : Store) (l : String → Nat) : Bool :=
  let r := Spec.take (e.t.read e.vm e.vt) e.s e.a (e.ex != 0)
  absTio g == e.t && absSt g == r.1 && logOf g == e.log &&
    (List.range (l "got")).map (g "buf") == r.2.1 && (g "readyout" 0 != 0) == r.2.2

/-- ldisc_set.lean's `run_spec5`: new settings, entered at pc 457 and
left at 490, end in `SetPost`, `Good` aside. -/
def setPostB (e : Snap) (g : Store) : Bool :=
  Lock.tioWords.all (fun p => g p.1.name (p.1.eval ⟨0, 0, e.lw⟩) == e.lw p.2) &&
    absTio g == Set.tioOf e.lw &&
    absSt g == Spec.mode e.s e.t.icanon (Set.tioOf e.lw).icanon && logOf g == e.log

/-- tty_rw_res.lean's `dispatch`: from the acquire's return (446) to
the release (513), the terminal and `r` are `DispPost`'s of what they
were at 446, `Good` aside. -/
def dispPostB (e : Snap) (g : Store) (l : String → Nat) : Bool :=
  let q := e.lw "req"
  let a := e.lw "arg"
  absTio g == Res.dispTio q e.t e.lw && absSt g == Res.dispSt q a e.t e.s e.lw &&
    logOf g == e.log && l "r" == Res.dispR q a (e.lw "r")

/-- tty_rw_res.lean's `ioctl_run`: what tty_ioctl returns, of its
request and argument at its entry (426) and proc's answer (`pv`). -/
def ioctlRetB (q a pv : Nat) (l : String → Nat) : Bool :=
  l "r" == Res.ioctlRet q a pv

/-- The words the program only reads, which the rest of the kernel
writes: the foreground group (proc's, after TIOCSPGRP), the open
file's O_NONBLOCK (files/', after fcntl) and TOSTOP (the settings'
word `tty_set_termios` stores and the twenty-one do not name). The
environment sets them: the group always, O_NONBLOCK one stretch of
5000 steps in sixteen, TOSTOP one in four. -/
def envWords (t : Nat) : List ((String × Nat) × Nat) :=
  [(("pgrp", 0), 7), (("ffl", 2048), if (t / 5000) % 16 == 15 then 1 else 0),
   (("lfl", 256), if (t / 5000) % 4 == 1 then 1 else 0)]

/-- What each pc did in a run, for the harness's readings: executed,
changed a word or a local, went elsewhere than the next pc; and for
each value mutant (number, pc, value) how often its value was not
the instruction's own. -/
structure Cov where
  n : Array Nat
  changed : Array Nat
  jumped : Array Nat
  alts : Std.HashMap Nat (List (Nat × Expr)) := {}
  differs : Std.HashMap (Nat × Nat) Nat := {}

/-- The value a store or an exchange writes. -/
def valOf : Instr → Option Expr
  | .store _ e | .xchg _ _ e => some e
  | _ => none

def Cov.record (cv : Cov) (ins : Instr) (c : Cpu) (m m' : M) (k : Nat) : Cov :=
  let pc := c.pc
  let ch := (match wrOf c ins with
      | some key => m.mem.getD key 0 != m'.mem.getD key 0
      | none => false) ||
    (match lhsOf ins with
      | some x => c.l x != (m'.cpuOf k).l x
      | none => false)
  let differs := match valOf ins with
    | some e => (cv.alts.getD pc []).foldl (fun d (q, a) =>
        if a.eval c != e.eval c then d.insert (pc, q) (d.getD (pc, q) 0 + 1) else d) cv.differs
    | none => cv.differs
  { cv with n := cv.n.modify pc (· + 1),
            changed := if ch then cv.changed.modify pc (· + 1) else cv.changed,
            jumped := if m'.pcs[k]! != pc + 1 then cv.jumped.modify pc (· + 1) else cv.jumped,
            differs := differs }

/-- The end state, as one hash: the nonzero words, the pcs, the
nonzero locals, in a fixed order. -/
def M.fingerprint (m : M) : UInt64 :=
  let ws := (m.mem.toArray.filter (·.2 != 0)).map (fun ((x, i), v) => s!"{x}[{i}]={v}")
  let ls := m.loc.map fun l =>
    let xs := (l.toArray.filter (·.2 != 0)).map (fun (x, v) => s!"{x}={v}")
    ",".intercalate (xs.qsort (· < ·)).toList
  hash (",".intercalate (ws.qsort (· < ·)).toList ++ "|" ++ toString m.pcs.toList ++ "|" ++
    "/".intercalate ls.toList)

/-- One run. With `stop`, it ends at the first violation, which is
all the harness needs of it. -/
def run (prog : Array Instr) (ncpu steps seed : Nat) (stop : Bool) (cov : Option Cov) :
    RunRes × Option Cov := Id.run do
  let mut m : M := { pcs := Array.replicate ncpu 0, loc := Array.replicate ncpu {} }
  let mut cov := cov
  let mut x := seed
  let mut res : RunRes := {}
  let mut stall := 0
  let mut who := 0
  let mut snaps : Array (Option Snap) := .replicate ncpu none
  -- tty_ioctl's: at its entry (request, argument, proc's answer) and at 446
  let mut ioIn : Array (Option (Nat × Nat × Nat)) := .replicate ncpu none
  let mut ioAt : Array (Option Snap) := .replicate ncpu none
  let mut ioDone : Array Bool := .replicate ncpu false
  -- tty_poll's at 383; tty_write's (TOSTOP's word, the count, proc's answer)
  let mut pollAt : Array (Option Snap) := .replicate ncpu none
  let mut wrIn : Array (Option (Nat × Nat × Nat)) := .replicate ncpu none
  -- tty_read's: what it must return, once that is settled
  let mut rdExp : Array (Option Nat) := .replicate ncpu none
  -- a byte's: the signal `Spec.input` gives, and whether 245 ran
  let mut sigExp : Array (Option Nat) := .replicate ncpu none
  let mut sentAt : Array Bool := .replicate ncpu false
  for t in [0:steps] do
    if stop && res.first.isSome then break
    res := { res with steps := t + 1 }
    if t % 5000 == 0 then
      for (k, w) in envWords t do m := { m with mem := m.mem.insert k w }
    x := lcg x
    if stall == 0 then
      who := (x / 65536) % ncpu
      x := lcg x
      if (x / 65536) % 50 == 0 then stall := (x / 1048576) % 400
    else stall := stall - 1
    x := lcg x
    let pc := m.pcs[who]!
    let raw := (x / 65536)
    -- bias the choices: which entry, the byte, the count, the request, the settings
    let v :=
      if pc == 3 then
        (if raw % 10 < 3 then 1 else if raw % 10 < 7 then 0 else if raw % 10 == 7 then 4
         else if raw % 10 == 8 then 3 else 2)
      else if pc == 4 then 1 + raw % 6
      else if pc == 6 then
        (if raw % 6 == 0 then 10 else if raw % 6 == 1 then 13 else 97 + raw % 3)
      -- proc's check of a reader: now and then a background reader's error
      else if pc == 249 then (if raw % 56 == 55 then 5 else 0)
      -- proc's answer: to its own requests any, to a change now and then a refusal
      else if pc == 428 then raw % 3
      else if pc == 432 then (if raw % 32 == 31 then 1 else 0)
      else if pc == 403 then
        (if raw % 8 < 5 then 0x5402 else if raw % 8 == 5 then 0x5404 else if raw % 8 == 6 then 0x540B
         -- TCGETS, and now and then the window size, FIONREAD, proc's, or no request at all
         else match (raw / 8) % 8 with
           | 4 => 0x5413 | 5 => 0x541B | 6 => 0x540F | 7 => 0x5499 | _ => 0x5401)
      else if pc == 404 then (if raw % 16 == 15 then 3 else raw % 3)
      else if 405 ≤ pc && pc ≤ 425 then
        (if pc == 409 then raw % 2 else if pc == 423 then raw % 3 else if pc == 422 then 0
         else if raw % 4 == 0 then 0
         -- a control character now and then one of the bytes that arrive
         else if 417 ≤ pc && raw % 4 == 1 then 97 + raw % 3 else raw % 256)
      else if pc == 366 then (if raw % 3 == 0 then 3 else raw % 3)
      else raw % 2
    if pc == 362 && (m.cpuOf who).l "cur" == (m.cpuOf who).l "sq" then
      res := { res with sleeps := res.sleeps + 1 }
    if pc == 242 then res := { res with bumps := res.bumps + 1 }
    if pc == 515 then res := { res with sets := res.sets + 1 }
    let m' := stepM prog m who v
    if let some cv := cov then
      if let some ins := prog[pc]? then
        cov := some (cv.record ins (m.cpuOf who) m m' who)
    -- the calls of the discipline against the specification
    let c := m.cpuOf who
    let c' := m'.cpuOf who
    if pc == 16 then
      snaps := snaps.set! who (some { t := absTio m.g, s := absSt m.g, log := logOf m.g, a := c.l "c" })
    if pc == 283 then
      snaps := snaps.set! who
        (some { t := absTio m.g, s := absSt m.g, log := logOf m.g, a := c.l "n",
                ex := c.l "expired", vm := c.l "vmin", vt := c.l "vtime" })
    if pc == 457 then
      snaps := snaps.set! who (some { t := absTio m.g, s := absSt m.g, log := logOf m.g, a := 0, lw := c.l })
    -- tty_poll: `poll_run`
    if pc == 383 then
      pollAt := pollAt.set! who (some { t := absTio m.g, s := absSt m.g, log := logOf m.g, a := 0 })
    if c'.pc == 401 && pc != 401 then
      if let some e := pollAt[who]! then
        res := { res with polls := res.polls + 1 }
        if c'.l "ev" != Res.pollRet e.t e.s then
          res := { res with badPoll := res.badPoll + 1,
                            first := res.first <|> some ("tty_poll's result is not pollRet", t + 1) }
      pollAt := pollAt.set! who none
    -- tty_write: `write_run`
    if pc == 519 then wrIn := wrIn.set! who (some (m.g "lfl" 256, c.l "n", 0))
    if pc == 521 then
      if let some (s, n, _) := wrIn[who]! then wrIn := wrIn.set! who (some (s, n, c'.l "r"))
    if c'.pc == 528 && pc != 528 then
      if let some (s, n, pv) := wrIn[who]! then
        res := { res with writes := res.writes + 1 }
        if c'.l "r" != Res.writeRet s n pv then
          res := { res with badWrite := res.badWrite + 1,
                            first := res.first <|> some ("tty_write's result is not writeRet", t + 1) }
      wrIn := wrIn.set! who none
    -- tty_read: `read_checked`, `read_run`, `read_woken`
    if pc == 249 && c'.l "r" != 0 then rdExp := rdExp.set! who (some (c'.l "r"))
    if c'.pc == 347 && pc != 347 then
      if let some e := snaps[who]! then
        let R := Spec.take (e.t.read e.vm e.vt) e.s e.a (e.ex != 0)
        if rdExp[who]!.isSome then
          -- a read that should have ended has taken
          res := { res with badRead := res.badRead + 1,
                            first := res.first <|> some ("tty_read's result is not read_run's", t + 1) }
        rdExp := rdExp.set! who (if R.2.2 then some R.2.1.length else none)
    if pc == 352 && rdExp[who]!.isNone && m.g "ffl" 2048 != 0 then
      rdExp := rdExp.set! who (some Res.EAGAIN)
    if pc == 366 && c'.l "w" == 3 then rdExp := rdExp.set! who (some Res.ERESTARTSYS)
    if (c'.pc == 372 && pc != 372) || (pc == 371 && c'.pc != 372) then
      res := { res with reads := res.reads + 1 }
      let ok := match rdExp[who]! with
        | some x => c'.pc == 372 && c'.l "r" == x
        | none => c'.pc != 372
      if !ok then
        res := { res with badRead := res.badRead + 1,
                          first := res.first <|> some ("tty_read's result is not read_run's", t + 1) }
      rdExp := rdExp.set! who none
    -- the signal after a byte: `byte_run`, `byte_signal`
    if pc == 16 then
      sigExp := sigExp.set! who (some (Spec.input (absTio m.g) (absSt m.g) (c.l "c")).2.sig)
      sentAt := sentAt.set! who false
    if pc == 245 then sentAt := sentAt.set! who true
    if c'.pc == 247 && pc != 247 then
      if let some sg := sigExp[who]! then
        let want := sg != 0 && c'.l "pg" != 0
        res := { res with sigs := res.sigs + 1, sent := res.sent + (if sentAt[who]! then 1 else 0) }
        if sentAt[who]! != want || (want && c'.l "sg" != sg) then
          res := { res with badSig := res.badSig + 1,
                            first := res.first <|> some ("the signal after a byte is not Spec.input's", t + 1) }
      sigExp := sigExp.set! who none
    if pc == 426 then
      ioIn := ioIn.set! who (some (c.l "req", c.l "arg", 0))
      ioDone := ioDone.set! who false
    if pc == 428 || pc == 432 then
      if let some (q, a, _) := ioIn[who]! then ioIn := ioIn.set! who (some (q, a, c'.l "r"))
    if pc == 446 then
      ioAt := ioAt.set! who (some { t := absTio m.g, s := absSt m.g, log := logOf m.g, a := 0, lw := c.l })
    if c'.pc == 513 && pc != 513 then
      if let some e := ioAt[who]! then
        res := { res with disps := res.disps + 1 }
        if !dispPostB e m'.g c'.l then
          res := { res with badDisp := res.badDisp + 1,
                            first := res.first <|> some ("tty_ioctl's dispatch is not DispPost", t + 1) }
      ioAt := ioAt.set! who none
      ioDone := ioDone.set! who true
    if c'.pc == 518 && pc != 518 then
      if let some (q, a, pv) := ioIn[who]! then
        res := { res with ioctls := res.ioctls + 1 }
        -- the result, and the dispatch run exactly when the call took the lock (`IoctlPost`)
        if !ioctlRetB q a pv c'.l || ioDone[who]! != Res.took q pv then
          res := { res with badIoctl := res.badIoctl + 1,
                            first := res.first <|> some ("tty_ioctl's result is not ioctlRet", t + 1) }
      ioIn := ioIn.set! who none
    if c'.pc == 490 && pc != 490 then
      if let some e := snaps[who]! then
        res := { res with setsChk := res.setsChk + 1 }
        if !setPostB e m'.g then
          res := { res with badSet := res.badSet + 1,
                            first := res.first <|> some ("new settings are not those asked for", t + 1) }
      snaps := snaps.set! who none
    if c'.pc == 239 && pc != 239 then
      if let some e := snaps[who]! then
        res := { res with inputs := res.inputs + 1 }
        if !inPostB e m'.g c'.l then
          res := { res with badInput := res.badInput + 1,
                            first := res.first <|> some ("a byte's call is not Spec.input", t + 1) }
      snaps := snaps.set! who none
    if c'.pc == 347 && pc != 347 then
      if let some e := snaps[who]! then
        res := { res with takes := res.takes + 1 }
        if !takePostB e m'.g c'.l then
          res := { res with badTake := res.badTake + 1,
                            first := res.first <|> some ("a read's call is not Spec.take", t + 1) }
      snaps := snaps.set! who none
    m := m'
    -- the statement, where no CPU is inside a call
    let cs := (List.range ncpu).map m.cpuOf
    if cs.all (fun c => !inAny c.pc) then
      let g := m.g
      for c in cs do
        if waitB c then
          res := { res with checks := res.checks + 1 }
          if Spec.ready ((absTio g).read (c.l "vmin") (c.l "vtime")) (absSt g) (c.l "n") then
            res := { res with readyChecks := res.readyChecks + 1 }
            if !(g "seq" 0 != c.l "sq" || cs.any inWinB) then
              if res.bad == 0 then
                res := { res with firstBad := t + 1,
                                  first := res.first <|> some ("no lost wakeup violated", t + 1) }
              res := { res with bad := res.bad + 1 }
  return ({ res with fp := m.fingerprint }, cov)

def eventsOK (r : RunRes) : Bool :=
  r.sleeps != 0 && r.bumps != 0 && r.sets != 0 && r.readyChecks != 0 && r.inputs != 0 &&
    r.takes != 0 && r.setsChk != 0 && r.disps != 0 && r.ioctls != 0 && r.polls != 0 &&
    r.writes != 0 && r.reads != 0 && r.sent != 0

/-- The runs: (CPUs, steps, seed). -/
def runs : List (Nat × Nat × Nat) := [(3, 200000, 1), (4, 200000, 7)]
def deepRuns : List (Nat × Nat × Nat) :=
  (List.range 8).map fun i => (3 + i % 2, 200000, 101 + i)

/-! ## The harness's mutants -/

/-- The negation sim_mutate.py's `negate` writes, with `.and` and
`.or` by De Morgan. -/
def negC : Cond → Cond
  | .tt => .ne (.lit 0) (.lit 0)
  | .eq a b => .ne a b
  | .ne a b => .eq a b
  | .lt a b => .lt b (.add a (.lit 1))
  | .and a b => .or (negC a) (negC b)
  | .or a b => .and (negC a) (negC b)

/-- One edit line; the pcs it changed. -/
def edit (p : Array Instr) (ws : List String) : Except String (Array Instr × List Nat) := do
  let at_ (i : Nat) := p.getD i .fence
  match ws with
  | ["del", i] => let i := i.toNat!; return (p.set! i (.prim "nop"), [i])
  | ["swap", i] =>
    let i := i.toNat!
    return ((p.set! i (at_ (i + 1))).set! (i + 1) (at_ i), [i, i + 1])
  | "val" :: i :: w =>
    let i := i.toNat!
    let e ← match w with
      | ["lit", n] => pure (Expr.lit n.toNat!)
      | ["var", x] => pure (Expr.var x)
      | _ => throw s!"bad value {w}"
    match at_ i with
    | .store r _ => return (p.set! i (.store r e), [i])
    | .xchg x r _ => return (p.set! i (.xchg x r e), [i])
    | _ => throw s!"pc {i} is not a store or an exchange"
  | ["neg", i] =>
    let i := i.toNat!
    match at_ i with
    | .br c t => return (p.set! i (.br (negC c) t), [i])
    | _ => throw s!"pc {i} is not a branch"
  | ["jmp", i, t] => let i := i.toNat!; return (p.set! i (.jmp t.toNat!), [i])
  | _ => throw s!"bad edit {ws}"

def harness (deep : Bool) : IO UInt32 := do
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  let mut prog := progR.toArray
  let mut cover := false
  let mut alts : Std.HashMap Nat (List (Nat × Expr)) := {}
  for line in lines do
    let ws := (line.splitOn " ").filter (· != "")
    match ws with
    | [] => pure ()
    | ["cover"] => cover := true
    | ["alt", q, pc, "lit", n] => alts := alts.insert pc.toNat! ((q.toNat!, .lit n.toNat!) :: alts.getD pc.toNat! [])
    | ["alt", q, pc, "var", x] => alts := alts.insert pc.toNat! ((q.toNat!, .var x) :: alts.getD pc.toNat! [])
    | _ =>
      match edit prog ws with
      | .ok (p, pcs) =>
        prog := p
        for i in pcs do IO.println s!"ins {i} {(prog.getD i .fence).toLean}"
      | .error e => IO.eprintln e; return 2
  let n := prog.size
  let mut cov : Option Cov :=
    if cover then some { n := .replicate n 0, changed := .replicate n 0, jumped := .replicate n 0,
                         alts := alts } else none
  let mut r := 0
  for (ncpu, steps, seed) in (if deep then deepRuns else runs) do
    let (res, cv) := run prog ncpu steps seed true cov
    cov := cv
    if let some (clause, t) := res.first then
      IO.println s!"kill {r} {t} {clause}"
      return 0
    if !eventsOK res then
      IO.println s!"kill {r} {res.steps} an event the statement is about never happened: sleeps {res.sleeps}, byte wakes {res.bumps}, settings wakes {res.sets}, answerable checks {res.readyChecks}, calls {res.inputs}, {res.takes} and {res.setsChk}, ioctls {res.disps} and {res.ioctls}, polls {res.polls}, writes {res.writes}, reads {res.reads}, signals {res.sent}"
      return 0
    IO.println s!"print {r} {res.fp}"
    r := r + 1
  if let some cv := cov then
    for pc in [0:n] do
      if cv.n[pc]! != 0 then
        IO.println s!"cover {pc} {cv.n[pc]!} {cv.changed[pc]!} {cv.jumped[pc]!}"
    for ((pc, q), d) in cv.differs.toList do
      IO.println s!"differs {pc} {q} {d}"
  IO.println "done"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--prog"] =>
    for ins in progR do IO.println ins.toLean
    return 0
  | ["--harness"] => harness false
  | ["--harness", "--deep"] => harness true
  | [] =>
    let mut ok := true
    for (ncpu, steps, seed) in runs do
      let (r, _) := run progR.toArray ncpu steps seed false none
      IO.println s!"cpus {ncpu} steps {steps}: looks asleep {r.sleeps}, wakes after a byte {r.bumps}, after settings {r.sets}, checks {r.checks} ({r.readyChecks} of a read that could be answered), violations {r.bad}; calls checked against the specification: {r.inputs} bytes, {r.takes} reads, {r.setsChk} new settings, {r.disps} ioctl dispatches and {r.ioctls} results, {r.polls} polls, {r.writes} writes, {r.reads} reads' returns, {r.sigs} bytes' signals ({r.sent} sent), {r.badInput + r.badTake + r.badSet + r.badDisp + r.badIoctl + r.badPoll + r.badWrite + r.badRead + r.badSig} not as specified"
      if !eventsOK r then
        IO.eprintln "an event the statement is about never happened"; ok := false
      if r.bad != 0 then
        IO.eprintln "no lost wakeup violated"; ok := false
      if r.badInput + r.badTake + r.badSet + r.badDisp + r.badIoctl + r.badPoll + r.badWrite +
          r.badRead + r.badSig != 0 then
        IO.eprintln "a call of the discipline not as specified"; ok := false
    return if ok then 0 else 1
  | _ =>
    IO.eprintln "usage: tty_rw_sim [--prog | --harness [--deep]]"
    return 2
