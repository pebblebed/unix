-- Copyright 2026 Pebblebed Management Company, LLC.
import Std.Data.HashMap
import devices.tty.tty_rw
import devices.tty.ldisc_ready

/-!
# devices/tty/tty_rw_sim.lean

tty_rw.lean's program, the terminal's four entries, on random
schedules in which a CPU now and then stalls for hundreds of steps:
the statement of no lost wakeup checked at every state with no CPU
inside a call of the discipline, and the events it is about counted
(a reader finding the sequence word unchanged in its wait; a wake's
count after a byte and after new settings). Run by hand, before the
proof and after an edit to the program:

    lake env lean devices/tty/tty_rw_sim.lean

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
Memory is a hash map so that a long run stays fast.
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

def stepM (m : M) (k v : Nat) : M :=
  let c := m.cpuOf k
  match progR[c.pc]? with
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

def run (ncpu steps seed : Nat) : IO Unit := do
  let mut m : M := { pcs := Array.replicate ncpu 0, loc := Array.replicate ncpu {} }
  let mut x := seed
  let mut sleeps := 0
  let mut bumps := 0
  let mut sets := 0
  let mut checks := 0
  let mut readyChecks := 0
  let mut bad := 0
  let mut stall := 0
  let mut who := 0
  for _ in [0:steps] do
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
      else if pc == 6 then (if raw % 3 == 0 then 10 else 97 + raw % 3)
      else if pc == 249 || pc == 428 || pc == 432 then 0
      else if pc == 403 then (if raw % 8 < 5 then 0x5402 else if raw % 8 == 5 then 0x5404 else if raw % 8 == 6 then 0x540B else 0x5401)
      else if pc == 404 then raw % 3
      else if 405 ≤ pc && pc ≤ 425 then
        (if pc == 409 then raw % 2 else if pc == 423 then raw % 3 else if pc == 422 then 0
         else if raw % 4 == 0 then 0 else raw % 256)
      else if pc == 366 then (if raw % 3 == 0 then 3 else raw % 3)
      else raw % 2
    if pc == 362 && (m.cpuOf who).l "cur" == (m.cpuOf who).l "sq" then sleeps := sleeps + 1
    if pc == 242 then bumps := bumps + 1
    if pc == 515 then sets := sets + 1
    m := stepM m who v
    -- the statement, where no CPU is inside a call
    let cs := (List.range ncpu).map m.cpuOf
    if cs.all (fun c => !inAny c.pc) then
      let g := m.g
      for c in cs do
        if waitB c then
          checks := checks + 1
          if Spec.ready ((absTio g).read (c.l "vmin") (c.l "vtime")) (absSt g) (c.l "n") then
            readyChecks := readyChecks + 1
            if !(g "seq" 0 != c.l "sq" || cs.any inWinB) then bad := bad + 1
  IO.println s!"cpus {ncpu} steps {steps}: looks asleep {sleeps}, wakes after a byte {bumps}, after settings {sets}, checks {checks} ({readyChecks} of a read that could be answered), violations {bad}"
  if sleeps == 0 || bumps == 0 || sets == 0 || readyChecks == 0 then
    throw (IO.userError "an event the statement is about never happened")
  if bad != 0 then throw (IO.userError "no lost wakeup violated")

#eval run 3 200000 1
#eval run 4 200000 7
