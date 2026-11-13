import LassoTrial

open LassoTrial

def main (args : List String) : IO UInt32 := do
  let limit := 20000000
  match args with
  | ["example"] => Example.run; return 0
  | ["corelock", n] => check (CoreLock.inst n.toNat! false) (CoreLock.prop n.toNat!) limit
  | ["corelock", n, "unfair"] => check (CoreLock.inst n.toNat! false) (CoreLock.propUnfair n.toNat!) limit
  | ["corelock", n, "mutant"] => check (CoreLock.inst n.toNat! true) (CoreLock.prop n.toNat!) limit
  | _ =>
    IO.eprintln "usage: lasso_trial example | corelock N [mutant | unfair]"
    return 2
