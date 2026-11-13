import LassoTrial.Encode

/-! Running one instance: the reachable states, then the check. -/

namespace LassoTrial
open Lasso

def showSt (s : St) : String :=
  let ms := s.mem.toList.map fun ((x, i), v) => if i == 0 then s!"{x}={v}" else s!"{x}[{i}]={v}"
  s!"pcs {s.pcs.toList} mem {ms}"

def check (I : Inst) (φ : Formula String) (limit : Nat) : IO UInt32 := do
  if !I.ok then
    IO.eprintln "the program has a switch or a ctxinit; contexts are not encoded"
    return 2
  IO.println s!"{I.name}: {I.n} CPUs, {I.prog.length} instructions"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  -- limit 0: no count first, the checker alone
  if limit != 0 then
    let (nreach, whole) ← countReach I limit
    let t1 ← IO.monoMsNow
    IO.println s!"reachable states {if whole then "" else "more than "}{nreach} ({t1 - t0} ms)"
    (← IO.getStdout).flush
    if !whole then
      IO.println "given up: the reachable states pass the limit"
      return 3
  let t1 ← IO.monoMsNow
  let r := modelCheckFairRoutedOfStep φ [I.norm (St.init I.n)] I.stepFn isStepAtom
  let t2 ← IO.monoMsNow
  match r with
  | .empty k =>
    IO.println s!"no violation: product states {k} ({t2 - t1} ms)"
    return 0
  | .nonEmpty stem loop =>
    IO.println s!"violation: stem {stem.length}, loop {loop.length} ({t2 - t1} ms)"
    IO.println "stem (the last 6):"
    for (s, q) in stem.drop (stem.length - 6) do IO.println s!"  {showSt s} @{q}"
    IO.println "loop:"
    for (s, q) in loop do IO.println s!"  {showSt s} @{q}"
    return 1

end LassoTrial
