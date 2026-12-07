-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.ldisc

/-!
# devices/tty/ldisc_sim.lean

The line discipline's program run beside its specification, before
anything is proved of either (HACKING.md, "simulator before proof").
Run by hand:

    lake env lean --run devices/tty/ldisc_sim.lean

An interpreter for the sequential fragment of model/Lang.lean (the
statements model/Seq.lean's `Exec` gives a run to, with its bounds
check: an index outside its array stops the run) executes
ldisc.lean's `input`, `take`, `flush`, `mode` and `readable` on random
settings, bytes and counts, each from a memory built to hold the
specification's current state at a random place in its rings, and
compares memory afterwards with `Spec`: the state, the results, the
echo's tokens, and `WF`. It counts the events the theorems are about
(signals, erases, kills, lines completed, bytes dropped for a full
ring and lines for a full queue, reads short of a line, ends of file,
raw reads that wait and that time out) and fails if any is zero.
Not part of the build: nothing imports it.
-/

set_option autoImplicit false

namespace Devices.Tty.Sim
open Model Devices.Tty

/-- Run a statement of the sequential fragment; none at an index out
of bounds or a statement outside the fragment. -/
partial def run (id : Nat) : Stmt → Store → Seq.Loc → Option (Store × Seq.Loc)
  | .skip, g, l => some (g, l)
  | .seq a b, g, l => match run id a g l with
      | some (g1, l1) => run id b g1 l1
      | none => none
  | .assign x e, g, l => some (g, upd l x (e.eval ⟨0, id, l⟩))
  | .load x r, g, l =>
      if Seq.inB bounds r.name l (r.eval ⟨0, id, l⟩) then
        some (g, upd l x (g r.name (r.eval ⟨0, id, l⟩))) else none
  | .store r e, g, l =>
      if Seq.inB bounds r.name l (r.eval ⟨0, id, l⟩) then
        some (g.set r.name (r.eval ⟨0, id, l⟩) (e.eval ⟨0, id, l⟩), l) else none
  | .ite c t e, g, l => if c.eval ⟨0, id, l⟩ then run id t g l else run id e g l
  | .«while» c b, g, l =>
      if c.eval ⟨0, id, l⟩ then
        match run id b g l with
        | some (g1, l1) => run id (.«while» c b) g1 l1
        | none => none
      else some (g, l)
  | .label _, g, l | .prim _, g, l => some (g, l)
  | .call _ b, g, l | .ghost b, g, l | .block b, g, l => run id b g l
  | _, _, _ => none

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- A memory holding settings `t`, state `s` with its rings' heads at
`hd` and `lh`, and the echo log `log`. -/
def mkStore (t : Tio) (s : St) (hd lh : Nat) (log : List Nat) : Store :=
  let ring := s.ring.toArray
  let lines := s.lines.toArray
  let la := log.toArray
  fun name i =>
    if name = "in" then ring.getD ((i + 4096 - hd) % 4096) 77
    else if name = "ll" then lines.getD ((i + 256 - lh) % 256) 7
    else if name = "head" then hd else if name = "len" then ring.size
    else if name = "edit" then s.edit
    else if name = "lh" then lh else if name = "nl" then lines.size
    else if name = "on" then la.size else if name = "olog" then la.getD i 0
    else if name = "ifl" then
      (if i = 0o200 then b2n t.igncr else if i = 0o400 then b2n t.icrnl
       else if i = 0o100 then b2n t.inlcr else 0)
    else if name = "lfl" then
      (if i = 0o1 then b2n t.isig else if i = 0o2 then b2n t.icanon else if i = 0o10 then b2n t.echo
       else if i = 0o20 then b2n t.echoe else if i = 0o40 then b2n t.echok
       else if i = 0o100 then b2n t.echonl else if i = 0o200 then b2n t.noflsh
       else if i = 0o1000 then b2n t.echoctl else if i = 0o4000 then b2n t.echoke else 0)
    else if name = "cc" then
      (if i = 0 then t.vintr else if i = 1 then t.vquit else if i = 2 then t.verase
       else if i = 3 then t.vkill else if i = 4 then t.veof else if i = 10 then t.vsusp
       else if i = 11 then t.veol else if i = 6 then t.vmin else if i = 5 then t.vtime else 0)
    else if name = "sigout" then 99 else if name = "readyout" then 99 else 0

def wfB (t : Tio) (s : St) : Bool :=
  s.ring.length ≤ 4096 && s.lines.length ≤ 256 && s.edit ≤ s.ring.length &&
  (if t.icanon then s.lines.sum + s.edit == s.ring.length else s.lines.isEmpty)

def goodB (g : Store) : Bool :=
  g "head" 0 < 4096 && g "lh" 0 < 256 && wfB (absTio g) (absSt g)

/-- A linear congruential generator. -/
def next (r : Nat) : Nat := (r * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def pick (r : Nat) (n : Nat) : Nat := (r / 2 ^ 33) % n

def alphabet : Array Nat := #[0, 3, 4, 8, 9, 10, 13, 21, 26, 28, 65, 66, 97, 127, 200, 255, 31, 32]

def randTio (r : Nat) (canon : Bool) : Tio × Nat := Id.run do
  let mut r := r
  let mut bits : Array Bool := #[]
  for _ in [0:12] do
    r := next r
    bits := bits.push (pick r 3 != 0)
  let mut ccs : Array Nat := #[]
  for d in [3, 28, 127, 21, 4, 26, 0] do
    r := next r
    ccs := ccs.push (if pick r 8 == 0 then alphabet[pick (next r) alphabet.size]! else d)
  r := next r
  let vmin := if pick r 3 == 0 then 0 else pick r 5
  r := next r
  let vtime := pick r 3
  ({ igncr := !bits[0]!, icrnl := bits[1]!, inlcr := !bits[2]!, isig := bits[3]!, icanon := canon,
     echo := bits[4]!, echoe := bits[5]!, echok := bits[6]!, echonl := bits[7]!,
     noflsh := !bits[8]!, echoctl := bits[9]!, echoke := bits[10]!,
     vintr := ccs[0]!, vquit := ccs[1]!, verase := ccs[2]!, vkill := ccs[3]!, veof := ccs[4]!,
     vsusp := ccs[5]!, veol := ccs[6]!, vmin := vmin, vtime := vtime }, r)

structure Counts where
  sig : Nat := 0
  erase : Nat := 0
  kill : Nat := 0
  line : Nat := 0
  eof : Nat := 0
  dropRing : Nat := 0
  dropLine : Nat := 0
  short : Nat := 0
  whole : Nat := 0
  eofRead : Nat := 0
  rawWait : Nat := 0
  rawExpired : Nat := 0
  rawGot : Nat := 0
  modes : Nat := 0
  ops : Nat := 0
  deriving Repr

def fail (msg : String) : IO Unit := throw (IO.userError msg)

/-- One sequence of `len` operations from an empty terminal; `heavy`
starts nearly full and types without reading, to fill the ring and
the line queue. -/
def sequence (seed len : Nat) (heavy : Bool) (cnt : Counts) : IO Counts := do
  let mut r := next (seed * 7919 + 13)
  let (t0, r0) := randTio r (heavy || pick r 4 != 0)
  let mut t := t0
  r := r0
  -- heavy: nearly full, 255 lines of 15 bytes and 263 bytes being edited
  let mut s : St := if heavy then ⟨List.replicate 4088 97, 263, List.replicate 255 15⟩ else ⟨[], 0, []⟩
  let mut log : List Nat := []
  let mut cnt := cnt
  for step in [0:len] do
    r := next r
    let hd := pick r 4096
    r := next r
    let lh := pick r 256
    r := next r
    let op := if heavy then 0 else pick r 16
    let g := mkStore t s hd lh log
    unless goodB g do fail s!"seed {seed} step {step}: memory built is not Good"
    unless absSt g == s do fail s!"seed {seed} step {step}: mkStore is not the state"
    cnt := { cnt with ops := cnt.ops + 1 }
    if op < 9 then
      -- a byte arrives
      r := next r
      let c := if heavy then (if pick r 9 == 0 then 10 else 97) else alphabet[pick r alphabet.size]!
      let (s', res) := Spec.input t s c
      match run 0 input g (fun x => if x = "c" then c else 0) with
      | none => fail s!"seed {seed} step {step}: input stopped (index out of bounds?)"
      | some (g', l') =>
        unless absSt g' == s' do
          fail s!"seed {seed} step {step}: input c={c} state {repr (absSt g')} spec {repr s'} tio {repr t} from {repr s}"
        unless (l' "wake" != 0) == res.wake do fail s!"seed {seed} step {step}: wake"
        unless g' "sigout" 0 == res.sig do fail s!"seed {seed} step {step}: sig"
        unless logOf g' == log ++ res.out do
          fail s!"seed {seed} step {step}: echo c={c} {repr (logOf g')} spec {repr (log ++ res.out)} tio {repr t}"
        unless goodB g' do fail s!"seed {seed} step {step}: input left memory not Good"
        unless absTio g' == t do fail s!"seed {seed} step {step}: input changed the settings"
        if res.sig != 0 then cnt := { cnt with sig := cnt.sig + 1 }
        if t.icanon && s'.ring.length + 1 == s.ring.length then cnt := { cnt with erase := cnt.erase + 1 }
        if t.icanon && s'.ring.length + 1 < s.ring.length && res.sig == 0 then cnt := { cnt with kill := cnt.kill + 1 }
        if s'.lines.length > s.lines.length then cnt := { cnt with line := cnt.line + 1 }
        if s'.lines.length > s.lines.length && s'.ring.length == s.ring.length then cnt := { cnt with eof := cnt.eof + 1 }
        if s.ring.length == 4096 && s' == s then cnt := { cnt with dropRing := cnt.dropRing + 1 }
        if s.lines.length == 256 && c == 10 && s'.ring.length > s.ring.length && !res.wake then cnt := { cnt with dropLine := cnt.dropLine + 1 }
        s := s'
        log := if log.length > 64 then [] else log ++ res.out
    else if op < 14 then
      -- a read
      r := next r
      let n := if pick r 5 == 0 then 0 else pick r 12
      r := next r
      let expired := pick r 3 == 0
      let (s', bytes, ready) := Spec.take t s n expired
      match run 0 take g (fun x => if x = "n" then n else if x = "expired" then b2n expired
          else if x = "vmin" then t.vmin else if x = "vtime" then t.vtime else 0) with
      | none => fail s!"seed {seed} step {step}: take stopped (index out of bounds?)"
      | some (g', l') =>
        unless absSt g' == s' do
          fail s!"seed {seed} step {step}: take n={n} state {repr (absSt g')} spec {repr s'} from {repr s} tio {repr t}"
        unless (g' "readyout" 0 != 0) == ready do fail s!"seed {seed} step {step}: ready"
        unless l' "got" == bytes.length do fail s!"seed {seed} step {step}: got"
        unless (List.range bytes.length).map (g' "buf") == bytes do fail s!"seed {seed} step {step}: bytes"
        unless goodB g' do fail s!"seed {seed} step {step}: take left memory not Good"
        unless logOf g' == log do fail s!"seed {seed} step {step}: take echoed"
        if t.icanon then
          match s.lines with
          | [] => pure ()
          | L :: _ =>
            if L == 0 then cnt := { cnt with eofRead := cnt.eofRead + 1 }
            else if bytes.length < L then cnt := { cnt with short := cnt.short + 1 }
            else cnt := { cnt with whole := cnt.whole + 1 }
        else
          if !ready then cnt := { cnt with rawWait := cnt.rawWait + 1 }
          else if bytes.length > 0 && bytes.length < min t.vmin n then cnt := { cnt with rawExpired := cnt.rawExpired + 1 }
          else if bytes.length > 0 then cnt := { cnt with rawGot := cnt.rawGot + 1 }
        s := s'
    else if op == 14 then
      -- new settings; the mode's fix-up
      let (t', r') := randTio r (pick (next r) 2 == 0)
      r := r'
      let s' := Spec.mode s t.icanon t'.icanon
      let g1 := mkStore t' s hd lh log
      match run 0 mode g1 (fun x => if x = "was" then b2n t.icanon else if x = "now" then b2n t'.icanon else 0) with
      | none => fail s!"seed {seed} step {step}: mode stopped"
      | some (g', _) =>
        unless absSt g' == s' do fail s!"seed {seed} step {step}: mode state"
        unless goodB g' do fail s!"seed {seed} step {step}: mode left memory not Good"
        cnt := { cnt with modes := cnt.modes + 1 }
        s := s'
        t := t'
    else
      -- readable, then sometimes a flush
      match run 0 readable g (fun _ => 0) with
      | none => fail s!"seed {seed} step {step}: readable stopped"
      | some (_, l') =>
        unless (l' "rd" != 0) == Spec.readable t s do fail s!"seed {seed} step {step}: readable"
        -- a read that would not wait is what readable says, but for a raw read's VMIN 0 answer
        let (_, _, ready) := Spec.take t s 4096 false
        unless Spec.readable t s == false || ready do fail s!"seed {seed} step {step}: readable but a read waits"
      r := next r
      if pick r 4 == 0 then
        match run 0 flush g (fun _ => 0) with
        | none => fail s!"seed {seed} step {step}: flush stopped"
        | some (g', _) =>
          unless absSt g' == Spec.flush s do fail s!"seed {seed} step {step}: flush state"
          unless goodB g' do fail s!"seed {seed} step {step}: flush left memory not Good"
          s := Spec.flush s
  return cnt

def main : IO Unit := do
  let mut cnt : Counts := {}
  for seed in [0:400] do
    cnt ← sequence seed 60 false cnt
  for seed in [0:6] do
    cnt ← sequence (1000 + seed) 24 true cnt
  IO.println (repr cnt)
  let zeros := [("sig", cnt.sig), ("erase", cnt.erase), ("kill", cnt.kill), ("line", cnt.line),
    ("eof", cnt.eof), ("dropRing", cnt.dropRing), ("dropLine", cnt.dropLine), ("short", cnt.short),
    ("whole", cnt.whole), ("eofRead", cnt.eofRead), ("rawWait", cnt.rawWait),
    ("rawExpired", cnt.rawExpired), ("rawGot", cnt.rawGot), ("modes", cnt.modes)].filter (·.2 == 0)
  unless zeros.isEmpty do fail s!"events never seen: {zeros.map (·.1)}"
  IO.println "ldisc_sim: ok"

end Devices.Tty.Sim

def main : IO Unit := Devices.Tty.Sim.main
