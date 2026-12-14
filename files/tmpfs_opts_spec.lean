-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
A streaming grammar for tmpfs mount data. The alphabet is bytes, with
256 reserved for end of input. Each reader consumes one byte at a time.
Only the key determines which reader's acceptance matters. No memory,
locals, instructions or fuel enter the specification.
-/

set_option warningAsError true

namespace Files.TmpfsOpts

structure Answer where
  err : Nat := 0
  bk : Nat := 0
  bv : Nat := 0
  ino : Nat := 0
  ino_set : Nat := 0
  mode : Nat := 0
  mode_set : Nat := 0
  uid : Nat := 0
  uid_set : Nat := 0
  gid : Nat := 0
  gid_set : Nat := 0
  nsrc : Nat := 0
  sbro : Nat := 0
  sbsync : Nat := 0
  sbmand : Nat := 0

namespace Grammar

/-- Positions in this dictionary are the alternatives of `accept`.
A change to the program's key table must still implement these names. -/
def keyNames : List String := [
  "size", "nr_blocks", "nr_inodes", "mode", "uid", "gid", "huge",
  "inode32", "inode64", "noswap", "source", "dirsync", "lazytime",
  "mand", "ro", "sync", "async", "nolazytime", "nomand", "rw"]

def hugeNames : List String := ["never", "always", "within_size", "advise"]

def decimal (b : Nat) : Bool := decide (47 < b) && decide (b < 58)

def hex (b : Nat) : Nat :=
  if decide (64 < b) && decide (b < 71) then b - 55
  else if decide (96 < b) && decide (b < 103) then b - 87
  else if decimal b then b - 48 else 99

/-- Optional +, then octal for mode, otherwise 0x for hex, 0 for
octal, decimal by default. One final newline is allowed.
Phases 0 start, 1 unsigned part, 2 leading zero, 4 hex prefix,
3 digits, 5 newline. -/
structure UInt where
  phase : Nat := 0
  base : Nat := 0
  value : Nat := 0
  digits : Nat := 0
  bad : Nat := 0

def UInt.digit (u : UInt) (b d : Nat) : UInt :=
  if decide (d < u.base) then
    let x := u.value * u.base + d
    { u with value := x, digits := u.digits + 1, bad := if decide (4294967295 < x) then 1 else u.bad }
  else if b == 10 && decide (0 < u.digits) then { u with phase := 5 }
  else { u with bad := 1 }

def UInt.unsigned (u : UInt) (octal : Bool) (b d : Nat) : UInt :=
    if u.phase == 1 then
      if octal then { u with base := 8, phase := 3 : UInt }.digit b d
      else if b == 48 then { u with phase := 2, digits := 1 }
      else { u with base := 10, phase := 3 : UInt }.digit b d
    else if u.phase == 2 then
      if b == 120 || b == 88 then { u with phase := 4 }
      else { u with base := 8, phase := 3 : UInt }.digit b d
    else if u.phase == 4 then
      if decide (d < 16) then { u with base := 16, digits := 0, phase := 3 : UInt }.digit b d
      else { u with bad := 1 }
    else if u.phase == 5 then { u with bad := 1 }
    else if u.phase == 3 then u.digit b d else u

def UInt.read (u : UInt) (octal : Bool) (b d : Nat) : UInt :=
  if u.bad == 0 then
    if u.phase == 0 then
      let start := { u with phase := 1 }
      if b == 43 then start else start.unsigned octal b d
    else u.unsigned octal b d
  else u

def UInt.valid (u : UInt) : Nat :=
  if u.bad == 0 then
    if u.phase == 3 && decide (0 < u.digits) then 1
    else if u.phase == 2 || u.phase == 5 then 1 else 0
  else 0

/-- memparse. Phases 0 start, 1 leading zero, 2 hex prefix,
3 digits, 4 suffix, 5 percent. A suffix or % alone starts from
zero. A hex prefix needs a digit, and E in hex is a digit first. -/
structure Mem where
  phase : Nat := 0
  base : Nat := 10
  value : Nat := 0
  pct : Nat := 0
  bad : Nat := 0

def power (b : Nat) : Nat :=
  (["KMGTPE", "kmgtpe"].flatMap fun s => s.toList.zipIdx).foldl
    (fun r (c, i) => if b == c.toNat then i + 1 else r) 0

/-- The cap is inclusive at 2^52, both during the digit run and after each shift. -/
def Mem.checked (m : Mem) (x : Nat) : Mem :=
  { m with value := x, bad := if decide (4503599627370496 < x) then 1 else m.bad }

def Mem.scale (m : Mem) (p : Nat) : Mem :=
  (List.range 6).foldl (fun a j =>
    if decide (j < p) && a.bad == 0 then a.checked (a.value * 1024) else a) m

def Mem.percent (m : Mem) (b : Nat) : Mem :=
  if b == 37 then { m with pct := 1, phase := 5 } else { m with bad := 1 }

def Mem.rest (m : Mem) (b : Nat) : Mem :=
  if decide (0 < power b) then { m.scale (power b) with phase := 4 } else m.percent b

def Mem.read (m : Mem) (b d : Nat) : Mem :=
  if m.bad == 0 then
    if m.phase == 0 then
      if b == 48 then { m with phase := 1, base := 8 }
      else if decide (d < 10) then { m with base := 10, value := d, phase := 3 } else m.rest b
    else if m.phase == 1 then
      if b == 120 || b == 88 then { m with phase := 2 }
      else if decide (d < 8) then { m with value := d, phase := 3 } else m.rest b
    else if m.phase == 2 then
      if decide (d < 16) then { m with base := 16, value := d, phase := 3 } else { m with bad := 1 }
    else if m.phase == 3 then
      if decide (d < m.base) then m.checked (m.value * m.base + d) else m.rest b
    else if m.phase == 4 then m.percent b else { m with bad := 1 }
  else m

/-- Prefix recognition. Each candidate keeps a 1 until a mismatch.
For bytes, packing position and byte in base 256 is injective. -/
def matchesAt (s : String) (i b : Nat) : Bool :=
  let test := fun (c : Char × Nat) => i * 256 + b == c.2 * 256 + c.1.toNat
  match s.toList.zipIdx with
  | [] => false
  | a :: r => r.foldl (fun yes c => yes || test c) (test a)

def advance (names : List String) (alive : List Nat) (i b : Nat) : List Nat :=
  names.zipWith (fun s a => if matchesAt s i b then a else 0) alive

structure Token where
  klen : Nat := 0
  names : List Nat := List.replicate 20 1
  hasEq : Nat := 0
  key : Nat := 99
  len : Nat := 0
  huge : List Nat := List.replicate 4 1
  uint : UInt := {}
  mem : Mem := {}

def Token.identify (t : Token) : Nat :=
  keyNames.zipIdx.foldr (fun (k, i) r =>
    if t.names[i]?.getD 0 == 1 && t.klen == k.length then i else r) 99

def Token.hugeValid (t : Token) : Bool :=
  let one := fun (w : String × Nat) => t.huge[w.2]?.getD 0 == 1 && t.len == w.1.length
  match hugeNames.zipIdx with
  | [] => false
  | a :: r => r.foldl (fun yes w => yes || one w) (one a)

def Token.valueByte (t : Token) (b : Nat) : Token :=
  { t with len := t.len + 1, huge := advance hugeNames t.huge t.len b,
           uint := t.uint.read (t.key == 3) b (hex b), mem := t.mem.read b (hex b) }

def Token.byte (t : Token) (b : Nat) : Token :=
  if t.hasEq == 0 then
    if b == 61 then { t with hasEq := 1, key := t.identify }
    else { t with klen := t.klen + 1, names := advance keyNames t.names t.klen b }
  else t.valueByte b

/-- A literal comma rules out every fixed word and number. Strings
and generic flags still accept it. -/
def Token.comma (t : Token) : Token :=
  if t.hasEq == 0 then { t with klen := t.klen + 1, names := List.replicate 20 0 }
  else { t with len := t.len + 1, huge := List.replicate 4 0,
                uint := { t.uint with bad := 1 }, mem := { t.mem with bad := 1 } }

/-- In the order of the key dictionary. A refusal preserves the
earlier options. Zero limits mean unlimited. -/
def accept (a : Answer) (t : Token) (k : Nat) : Answer :=
  let fail := { a with err := 1 }
  let m := t.mem
  let memOK := t.hasEq == 1 && (decide (0 < t.len) && (m.bad == 0 && m.phase != 2))
  let numOK := t.hasEq == 1 && t.uint.valid == 1
  let x := t.uint.value
  if k == 0 then -- size
    if memOK && (m.pct == 0 || decide (m.value < 1048577)) then
      { a with bk := if m.pct == 0 then 1 else 2, bv := m.value } else fail
  else if k == 1 then -- nr_blocks
    if memOK && m.pct == 0 then { a with bk := 3, bv := m.value } else fail
  else if k == 2 then -- nr_inodes
    if memOK && m.pct == 0 then { a with ino := m.value, ino_set := 1 } else fail
  else if k == 3 then
    if numOK then { a with mode := x % 4096, mode_set := 1 } else fail
  else if k == 4 then
    if numOK && x != 4294967295 then { a with uid := x, uid_set := 1 } else fail
  else if k == 5 then
    if numOK && x != 4294967295 then { a with gid := x, gid_set := 1 } else fail
  else if k == 6 then
    if t.hasEq == 1 && t.hugeValid then a else fail
  else if k == 7 then if t.hasEq == 0 then a else fail -- inode32
  else if k == 8 then if t.hasEq == 0 then a else fail -- inode64
  else if k == 9 then if t.hasEq == 0 then a else fail -- noswap
  else if k == 10 then -- source
    if t.hasEq == 1 && (decide (0 < t.len) && a.nsrc == 0) then { a with nsrc := 1 } else fail
  else if k == 11 then a -- dirsync
  else if k == 12 then a -- lazytime
  else if k == 13 then { a with sbmand := 1 }
  else if k == 14 then { a with sbro := 1 }
  else if k == 15 then { a with sbsync := 1 }
  else if k == 16 then { a with sbsync := 2 }
  else if k == 17 then a -- nolazytime
  else if k == 18 then { a with sbmand := 2 }
  else if k == 19 then { a with sbro := 2 }
  else fail

structure Stream where
  ans : Answer
  token : Token := {}
  pending : Nat := 0

def Stream.finish (s : Stream) : Answer :=
  let t := s.token
  if t.klen == 0 && t.hasEq == 0 then s.ans
  else accept s.ans t (if t.hasEq == 0 then t.identify else t.key)

/-- Delay a comma until its successor is known. Only a decimal
digit keeps it in the preceding option. At end of input the pending
comma is a separator and the final empty option has no effect. -/
def Stream.next (s : Stream) (b : Nat) : Stream :=
  let s := if s.pending == 1 then
      if decimal b then { s with token := s.token.comma } else { ans := s.finish : Stream }
    else s
  if b == 44 then { s with pending := 1 }
  else { s with pending := 0, token := s.token.byte b }

def parse (s : Stream) : List Nat → Answer
  | [] => if s.ans.err == 0 then s.finish else s.ans
  | b :: bs => if s.ans.err == 0 then parse (s.next b) bs else s.ans

end Grammar

/-- The first refusal returns err = 1 (EINVAL). The source already
supplied by the caller counts toward the single allowed source. -/
def spec (src0 : Nat) (bs : List Nat) : Answer :=
  Grammar.parse { ans := { nsrc := src0 } } bs

-- Boundary cases where a missing digit and an empty value differ.
private def sample (s : String) := spec 0 (s.toList.map Char.toNat)
#guard (sample "size=k").bk == 1 && (sample "size=k").bv == 0
#guard (sample "nr_blocks=").err == 1 && (sample "nr_blocks=0").bk == 3
#guard (sample "size=4P").err == 0 && (sample "size=5P").err == 1
#guard (sample "size=1m%").err == 0 && (sample "size=1048577%").err == 1
#guard (sample "size=1,2").err == 1 && (sample "ro,2").err == 1
#guard (sample "source=a,2,rw").sbro == 2 && (sample "rw=,2").err == 0

end Files.TmpfsOpts
