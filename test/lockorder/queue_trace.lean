-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_checked

/-! Replay whole4_sim.py's four-ticket case against the Lean program.
The second caller joins after the first picker has recorded its lock.
Each release finds its queue lock newest (lockorder_held.lean, rq_drop). -/
set_option warningAsError true
set_option autoImplicit false
namespace CheckedQueueTest
open Model Scheduler.Whole4 Concurrency.LockOrder

private def untilPC (k : Fin 4) (pc : Nat) (key : String) (s : Sys 4) :
    Nat → Option (Sys 4 × Trace 4)
  | 0 => none
  | fuel + 1 => do
    let c := s.cpu k
    if c.pc == pc && c.l key == 0 then return (s, [])
    let choice := if c.pc == 21 && k == 0 then 1 else if c.pc == 30 then 3
      else if c.pc == 142 then 4 else 0
    let (r, rest) ← untilPC k pc key (step prog s k choice) fuel
    return (r, (k, choice) :: rest)

private def sample (late : Bool) : Option (Nat × Nat × Nat) := do
  let mut s : Sys 4 := init 4
  for k in ([1, 2, 3] : List (Fin 4)) do
    let (after, _) ← untilPC k 155 "q" s 512
    s := after
  if late then
    let (after, _) ← untilPC 1 160 "q" s 8
    s := after
  let (entry, _) ← untilPC 0 40 "eq" s 64
  let (issued, _) ← untilPC 0 42 "eq" entry 4
  guard ((issued.cpu 0).l "ek" == 3 && issued.g "lk_owner" 0 == 0)
  s := issued
  let mut work : Trace 4 := []
  for k in ([1, 2, 3, 0] : List (Fin 4)) do
    let (after, part) ← untilPC k (if k == 0 then 74 else 183) (if k == 0 then "eq" else "q") s 64
    guard (part.length > 0 && s.g "lk_owner" 0 + 1 == after.g "lk_owner" 0)
    work := work ++ part
    s := after
  let extra := fullExtras 0 (fun _ _ _ => (1, 0)) issued work
  return (work.length, extra, admissionCost 1 [] + work.length + extra)

end CheckedQueueTest

def main : IO Unit := do
  for (late, expected) in [(false, (132, 160, 333)), (true, (130, 138, 309))] do
    let actual := CheckedQueueTest.sample late
    if actual != some expected then
      throw (IO.userError s!"checked queue (late={late}) expected {expected}, got {actual}")
    let (holder, checker, total) := expected
    IO.println s!"checked queue (late={late}): {holder} holder steps, {checker} checker steps, {total} in all"
