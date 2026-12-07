-- Copyright 2026 Pebblebed Management Company, LLC.
import Lean

/-!
# tools/contractpin/Print.lean

Prints the statements tools/contractpin.py pins, from the built
.olean files: run by that script with LEAN_PATH set, never by lake.

Each argument names a module and what of it is pinned:

    M              every declaration written in M
    M=A,B          the declarations A and B of M and no other
    M+A,B          every declaration of M that is not a theorem, and
                   the theorems A and B

A declaration is printed as it elaborated, not as it was typed: a
theorem by its statement, a definition by its type and its value, a
structure or an inductive type by its constructors' types. Proofs are
not printed and not read. Each line ends with a hash of the terms
printed, so that what the printer abbreviates is pinned too; and the
last line is a hash of every declaration of this tree that the
printed ones are stated with, down to model/Lang.lean, each by its
type and, where it is a definition, its value: a change to the
meaning of a word the contract uses is a change of the pin.
-/

set_option autoImplicit false

open Lean Meta

def isProj (m : Name) : Bool :=
  match m.getRoot with
  | `Init | `Std | `Lean => false
  | _ => true

structure Want where
  mod : Name
  /-- `none`: every declaration. -/
  only : Option (List Name)
  /-- With `only`: every non-theorem besides. -/
  defsToo : Bool

def parseArg (a : String) : Want :=
  let names (s : String) : List Name := (s.splitOn ",").filter (· ≠ "") |>.map String.toName
  match a.splitOn "=" with
  | [m, l] => ⟨m.toName, some (names l), false⟩
  | _ =>
    match a.splitOn "+" with
    | [m, l] => ⟨m.toName, some (names l), true⟩
    | _ => ⟨a.toName, none, false⟩

/-- What a declaration is pinned by: the terms hashed. -/
def termsOf (ci : ConstantInfo) : List Expr :=
  match ci with
  | .thmInfo v => [v.type]
  | .defnInfo v => [v.type, v.value]
  | .opaqueInfo v => [v.type, v.value]
  | c => [c.type]

def hashOf (n : Name) (es : List Expr) : UInt64 :=
  es.foldl (fun h e => mixHash h e.hash) (hash n)

def hex (h : UInt64) : String :=
  let s := (Nat.toDigits 16 h.toNat)
  String.ofList (List.replicate (16 - s.length) '0' ++ s)

/-- A declaration a person wrote: it has a place in a file, and is
no constructor, recursor, projection or matcher, and no piece of
syntax (a module's own tactic). -/
def written (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM Bool := do
  if n.isInternalDetail then return false
  if isAuxRecursor env n || isNoConfusion env n then return false
  if env.isProjectionFn n then return false
  if (← isMatcher n) then return false
  match ci with
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => return false
  | _ => pure ()
  -- a tactic's syntax or macro is no statement
  if ci.type.getUsedConstants.any (fun c => c.getRoot == `Lean) then return false
  return (← findDeclarationRanges? n).isSome

def ppE (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty 100

def printDecl (env : Environment) (ci : ConstantInfo) : MetaM String := do
  let n := ci.name
  let h := hex (hashOf n (termsOf ci))
  match ci with
  | .thmInfo v =>
    -- a theorem's axioms are part of what is pinned: a proof that
    -- comes to rest on one more is a change of the contract
    let ax := ((← Lean.collectAxioms n).map (·.toString)).qsort (· < ·)
    return s!"theorem {n} :\n  {(← ppE v.type).replace "\n" "\n  "}\n  -- {h}; axioms {ax.toList}\n"
  | .defnInfo v =>
    return s!"def {n} :\n  {(← ppE v.type).replace "\n" "\n  "} :=\n  {(← ppE v.value).replace "\n" "\n  "}\n  -- {h}\n"
  | .opaqueInfo v =>
    return s!"opaque {n} :\n  {(← ppE v.type).replace "\n" "\n  "} :=\n  {(← ppE v.value).replace "\n" "\n  "}\n  -- {h}\n"
  | .inductInfo v =>
    let kind := if isStructure env n then "structure" else "inductive"
    let mut out := s!"{kind} {n} :\n  {(← ppE v.type).replace "\n" "\n  "}\n"
    let mut hh := hashOf n [v.type]
    for c in v.ctors do
      let some cc := env.find? c | continue
      out := out ++ s!"  {c} :\n    {(← ppE cc.type).replace "\n" "\n    "}\n"
      hh := mixHash hh (hashOf c [cc.type])
    return out ++ s!"  -- {hex hh}\n"
  | c => return s!"axiom {n} :\n  {(← ppE c.type).replace "\n" "\n  "}\n  -- {h}\n"

/-- Every declaration of this tree that `roots` are stated with. -/
partial def closure (env : Environment) (roots : List (Name × Bool)) : NameSet := Id.run do
  -- the Bool: a theorem pinned by its statement alone
  let mut seen : NameSet := {}
  let mut todo : List Name := []
  let add (seen : NameSet) (todo : List Name) (e : Expr) : NameSet × List Name :=
    e.getUsedConstants.foldl (fun (s, t) c =>
      if s.contains c then (s, t)
      else match env.getModuleIdxFor? c with
        | some j => if isProj env.header.moduleNames[j.toNat]! then (s.insert c, c :: t) else (s, t)
        | none => (s, t)) (seen, todo)
  for (n, _) in roots do
    if let some ci := env.find? n then
      for e in termsOf ci do
        (seen, todo) := add seen todo e
      if let .inductInfo v := ci then
        for c in v.ctors do
          if let some cc := env.find? c then (seen, todo) := add seen todo cc.type
  let mut fuel := 10000000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if let some ci := env.find? c then
        for e in termsOf ci do
          (seen, todo) := add seen todo e
  return seen

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let wants := args.map parseArg
  enableInitializersExecution
  let env ← importModules (wants.toArray.map fun w => { module := w.mod }) {} (trustLevel := 1024)
    (loadExts := true)
  let opts : Options := ({} : Options)
    |>.set `pp.fullNames true
    |>.set `pp.proofs true
    |>.set `pp.deepTerms true
    |>.set `pp.maxSteps (10000000 : Nat)
  let ctx : Core.Context := { fileName := "<contractpin>", fileMap := default, options := opts,
                              maxHeartbeats := 0, maxRecDepth := 100000 }
  let act : MetaM Unit := do
    let mut roots : List (Name × Bool) := []
    for w in wants do
      let some idx := env.getModuleIdx? w.mod | throwError "no module {w.mod}"
      let md := env.header.moduleData[idx.toNat]!
      let mut picked : Array ConstantInfo := #[]
      for ci in md.constants do
        let isThm := match ci with | .thmInfo _ => true | _ => false
        let take ← match w.only with
          | none => written env ci.name ci
          | some l =>
            if l.contains ci.name then pure true
            else if w.defsToo && !isThm then written env ci.name ci
            else pure false
        if take then picked := picked.push ci
      if let some l := w.only then
        for n in l do
          unless picked.any (·.name == n) do throwError "{w.mod} declares no {n}"
      let sorted := picked.qsort (fun a b => a.name.toString < b.name.toString)
      IO.println s!"## {w.mod}: {sorted.size} declarations\n"
      for ci in sorted do
        IO.println (← printDecl env ci)
        roots := (ci.name, true) :: roots
    let clo := closure env roots
    let names := (clo.toList.map (·.toString)).toArray.qsort (· < ·)
    let mut h : UInt64 := 7
    for s in names do
      if let some ci := env.find? s.toName then
        h := mixHash h (hashOf ci.name (termsOf ci))
    IO.println s!"## stated with {names.size} declarations of this tree, hashed together: {hex h}"
  let (_, _) ← (act.run' {}).toIO ctx { env }
  pure ()
