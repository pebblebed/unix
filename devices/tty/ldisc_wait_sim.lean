-- Copyright 2026 Pebblebed Management Company, LLC.
import Std.Data.HashMap
import devices.tty.ldisc_wait

/-!
# devices/tty/ldisc_wait_sim.lean

ldisc_wait.lean's program on random schedules, in which a CPU now and
then stalls for hundreds of steps: `no_lost_wakeup`'s statement
checked at every state with no CPU in the section, and the events it
is about counted (a reader finding the word unchanged in its wait; a
wake's count). Run by hand, before the proof and after an edit to the
program:

    lake env lean devices/tty/ldisc_wait_sim.lean

2026-11-12, 200000 steps each: three CPUs, 421 looks asleep, 329
wakes, 5544 checks, no violation; four CPUs, 342, 281, 3978, none.
Memory is a hash map so that a long run stays fast.
-/

set_option autoImplicit false

open Model Model.Seq Devices.Tty Devices.Tty.Wait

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
  match progW[c.pc]? with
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

def wakesB (c : Cpu) : Bool := (c.l "op" == 0 && c.l "wake" != 0) || c.l "op" == 3
def inWinB (c : Cpu) : Bool := wakesB c && (c.pc == 383 || c.pc == 384 || c.pc == 385 || c.pc == 386 || c.pc == 394 || c.pc == 395)
def waitB (c : Cpu) : Bool := c.l "op" == 1 && c.l "rdo" == 0 && 385 ≤ c.pc && c.pc ≤ 392

def lcg (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)

def run (ncpu steps seed : Nat) : IO Unit := do
  let mut m : M := { pcs := Array.replicate ncpu 0, loc := Array.replicate ncpu {} }
  let mut x := seed
  let mut sleeps := 0
  let mut bumps := 0
  let mut checks := 0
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
    -- bias the choices: op, the byte, the count, the settings
    let v := if pc == 3 then (if raw % 10 < 4 then 1 else if raw % 10 < 8 then 0 else if raw % 10 == 8 then 3 else raw % 5)
             else if pc == 4 then (if raw % 3 == 0 then 10 else 97 + raw % 3)
             else if pc == 5 then 1 + raw % 6
             else if pc == 6 then 0
             else if 7 ≤ pc && pc ≤ 27 then (if pc == 11 then raw % 2 else if pc == 25 then raw % 3 else if pc == 24 then 0 else if raw % 4 == 0 then 0 else raw % 256)
             else raw % 2
    if pc == 389 && (m.cpuOf who).l "cur" == (m.cpuOf who).l "sq" then sleeps := sleeps + 1
    if pc == 395 then bumps := bumps + 1
    m := stepM m who v
    -- the statement, where no CPU is in the section
    let cs := (List.range ncpu).map m.cpuOf
    if cs.all (fun c => !Lock.inS c.pc) then
      let g := m.g
      for c in cs do
        if waitB c then
          checks := checks + 1
          if Spec.ready ((absTio g).read (c.l "s18") (c.l "s17")) (absSt g) (c.l "n") then
            if !(g "seq" 0 != c.l "sq" || cs.any inWinB) then bad := bad + 1
  IO.println s!"cpus {ncpu} steps {steps}: spins asleep {sleeps}, bumps {bumps}, checks {checks}, violations {bad}"

#eval run 3 200000 1
#eval run 4 200000 7
