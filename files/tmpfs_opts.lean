-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem

/-!
# files/tmpfs_opts.lean

The data string of mount(2) for the filesystem type "tmpfs" (PLAN.md,
w2g; doc/tmpfs-survey.md, section 4; syscall/ABI.md, mount): `size=,
nr_blocks=, nr_inodes=, mode=, uid=, gid=` and the rest the reference
kernel (Linux 6.12, mm/shmem.c's shmem_fs_parameters and
shmem_parse_options, fs/fs_context.c's superblock flags) takes, read
byte by byte and answered as that kernel answers it, measured on it
(user/t_tmpmount.c). Emitted as files/tmpfs_opts.c by
tmpfs_opts_gen.lean; files/mountcall.c calls it with the string the
dispatcher copied into the thread's scratch area and its length, and
the boot's mount of /tmp with the empty string. The proofs are
files/tmpfs_opts_run.lean's: what is read is inside the length
given, and the run ends within `(len + 2) * W + C` instructions.

What the reference kernel does, and so this program:

* The string is split at commas, but a comma followed by a digit is
  part of the option before it (shmem_parse_options: mpol's node
  lists hold commas): that option's key or value then has a ',' in
  it. An empty option is skipped; an empty key with a '=' ("=x") is
  refused. The key is what comes before the first '='; the value, if
  there is a '=', the rest.
* `size`: a size as memparse reads it: digits as simple_strtoull
  reads them with base 0 ("0x" and a hex digit, a leading "0" octal,
  else decimal; no sign, and no digit at all is 0), then one of
  K M G T P E in either case (a shift by 10 to 60), then a '%' (the
  number a percentage of memory's pages); nothing after. `nr_blocks`
  the same with no '%', in pages; `nr_inodes` the same, in nodes.
  Each refused with no value or an empty one. A number over
  2^52 (digits or shifted) is refused here, where the reference
  kernel keeps it modulo 2^64 (syscall/ABI.md), and a percentage
  over 2^20 (so the caller's arithmetic stays in 64 bits).
* `mode`: a 32-bit number as kstrtouint reads it with base 8 (an
  optional '+', octal digits, one '\n' after), kept to its low 12
  bits. `uid`, `gid`: kstrtouint with base 0 ("0x" hex, "0" octal,
  else decimal), 4294967295 refused (no such id).
* `huge`: one of never, always, within_size, advise; taken and
  ignored (no huge pages here).
* `inode32`, `inode64`, `noswap`: flags, refused with a value; taken
  and ignored.
* `source`: a string, refused when empty or with no value, and
  refused a second time (the call's own source, the caller's `src0`,
  counts as the first).
* The superblock's flags, taken by the generic layer before the
  filesystem sees them, with or without a value (its key alone is
  read): dirsync, lazytime, mand, ro, sync, async, nolazytime,
  nomand, rw. Three are kept (PLAN.md, x-tmpfs-rdonly), each the
  last of its pair given: `sbro` 1 for ro and 2 for rw, `sbsync` 1
  for sync and 2 for async, `sbmand` 1 for mand and 2 for nomand, 0
  where neither is given (the caller then has mount(2)'s flag); the
  other three are taken and ignored.
* Any other key is refused (mpol and the quota options among them:
  the reference kernel's configuration has neither). The last of a
  key given twice is the one kept; `size` and `nr_blocks` set one
  limit, the last given. Every refusal is EINVAL; the first ends the
  reading.

The answer is `err`, 0 or 1; the options are stored through `o`
(struct tmpfs_opts, files/tmpfs_opts.h) at the end: `bk` the limit's
kind (0 none given, 1 bytes, 2 a percentage, 3 pages) and `bv` its
number; `ino` and `ino_set`; `mode`, `uid`, `gid` with their `_set`
words; `nsrc`; `sbro`, `sbsync`, `sbmand`. The caller turns bytes and percentages into pages.

The model's words: `pbyte` at an address is the byte there (the
string, in the calling thread's scratch area); `o_*` at `o` the
caller's result fields. The program takes no lock and writes nothing
another CPU reads: one CPU runs it alone (files/tmpfs_opts_run.lean).
-/

set_option warningAsError true

namespace Files.TmpfsOpts
open Model

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def v (x : String) : Expr := .var x
def n (k : Nat) : Expr := .lit k
def set (x : String) (e : Expr) : Stmt := .assign x e
def eqv (x : String) (k : Nat) : Cond := .eq (v x) (n k)

/-- A character constant, printed as C's. -/
def ch (c : Char) : Expr :=
  if c = '\n' then .sym "'\\n'" 10 else .sym s!"'{c}'" c.toNat

/-- `UINT32_MAX`, the largest value a 32-bit option takes. -/
def u32Max : Expr := .sym "UINT32_MAX" 4294967295
/-- `TMPFS_OPT_MAX`, 2^52: the largest number a size, a page count or
a node count takes here. -/
def capMax : Expr := .sym "TMPFS_OPT_MAX" 4503599627370496
/-- `TMPFS_PCT_MAX`, 2^20: the largest percentage. -/
def pctMax : Expr := .sym "TMPFS_PCT_MAX" 1048576
/-- `TMPFS_END`: the byte past the string's end, which no byte is. -/
def endB : Expr := .sym "TMPFS_END" 256

/-! ## The keys -/

/-- What an option's key does at the option's end. -/
inductive Kind where
  | size                        -- memparse, a '%' allowed: the limit
  | blocks                      -- memparse in pages: the limit
  | inodes                      -- memparse in nodes
  | mode                        -- kstrtouint base 8, low 12 bits
  | id (slot : String)          -- kstrtouint base 0, not 4294967295
  | huge                        -- one of four words, ignored
  | flag                        -- no value; ignored
  | str                         -- a string, once
  | sb (keep : Option (String × Nat))  -- a superblock flag, anything
                                      -- after it; `keep` its word and
                                      -- value
  deriving Inhabited

structure Key where
  name : String
  kind : Kind

def keys : List Key := [
  ⟨"size", .size⟩,
  ⟨"nr_blocks", .blocks⟩,
  ⟨"nr_inodes", .inodes⟩,
  ⟨"mode", .mode⟩,
  ⟨"uid", .id "uid"⟩,
  ⟨"gid", .id "gid"⟩,
  ⟨"huge", .huge⟩,
  ⟨"inode32", .flag⟩, ⟨"inode64", .flag⟩, ⟨"noswap", .flag⟩,
  ⟨"source", .str⟩,
  ⟨"dirsync", .sb none⟩, ⟨"lazytime", .sb none⟩, ⟨"mand", .sb (some ("sbmand", 1))⟩,
  ⟨"ro", .sb (some ("sbro", 1))⟩, ⟨"sync", .sb (some ("sbsync", 1))⟩,
  ⟨"async", .sb (some ("sbsync", 2))⟩, ⟨"nolazytime", .sb none⟩,
  ⟨"nomand", .sb (some ("sbmand", 2))⟩, ⟨"rw", .sb (some ("sbro", 2))⟩]

/-- The values `huge` takes. -/
def hugeVals : List String := ["never", "always", "within_size", "advise"]

/-- `NOKEY`: no key matched. -/
def noKey : Nat := 99
/-- The key `mode`, read in base 8. -/
def modeId : Nat := 3

/-- Key j's match word: 1 while the key's bytes so far are key j's. -/
def mk (j : Nat) : String := s!"m{j}"
/-- Value j of `huge`'s match word. -/
def hk (j : Nat) : String := s!"h{j}"

/-- The byte `b` at position `pos` is `name`'s byte there, as one test
of `pos * 256 + b` (a byte is below 256) against each position and
byte of the name: an `||` of `==`s, which C reads as written. -/
def charAt (pos : String) (name : String) : Cond :=
  let at1 (c : Char) (p : Nat) : Cond := .eq (.add (.mul (v pos) (n 256)) (v "b")) (n (p * 256 + c.toNat))
  match name.toList.zipIdx with
  | [] => .eq (n 0) (n 1)
  | (c, p) :: r => r.foldl (fun acc (c, p) => .or acc (at1 c p)) (at1 c p)

/-- A key byte: each key whose byte here differs stops matching. -/
def keyChar : Stmt :=
  seqs ((keys.zipIdx.map fun (k, j) => .ite (charAt "klen" k.name) .skip (set (mk j) (n 0))) ++
        [set "klen" (.add (v "klen") (n 1))])

/-- `kid`: the key that matched whole, or NOKEY. -/
def keyId : Stmt :=
  keys.zipIdx.foldr (fun (k, j) acc =>
      .ite (.and (eqv (mk j) 1) (eqv "klen" k.name.length)) (set "kid" (n j)) acc)
    (set "kid" (n noKey))

/-! ## A value's bytes: three readers, each on every value byte -/

/-- The digit value of `b`, 99 for a byte that is no hex digit. -/
def digit : Stmt := seqs [
  set "d" (n 99),
  .ite (.and (.lt (n 47) (v "b")) (.lt (v "b") (n 58))) (set "d" (.sub (v "b") (n 48))) .skip,
  .ite (.and (.lt (n 96) (v "b")) (.lt (v "b") (n 103))) (set "d" (.sub (v "b") (n 87))) .skip,
  .ite (.and (.lt (n 64) (v "b")) (.lt (v "b") (n 71))) (set "d" (.sub (v "b") (n 55))) .skip]

/-- kstrtouint's digit, in base `base`: kept while the value is 32
bits; a '\n' after a digit ends it; anything else refuses it. -/
def digitStep : Stmt :=
  .ite (.lt (v "d") (v "base"))
    (seqs [set "val" (.add (.mul (v "val") (v "base")) (v "d")),
           set "nd" (.add (v "nd") (n 1)),
           .ite (.lt u32Max (v "val")) (set "vbad" (n 1)) .skip])
    (.ite (.and (.eq (v "b") (ch '\n')) (.lt (n 0) (v "nd")))
       (set "vph" (n 5))
       (set "vbad" (n 1)))

/-- kstrtouint's reading of a value byte (files/fuse_opts.lean's, with
`mode` in base 8). The phases: 0 the value's start, 1 past a '+', 2
past a leading '0' (base 0), 4 past "0x", 3 in the digits, 5 past
the '\n'. -/
def kChar : Stmt :=
  .ite (eqv "vbad" 0)
    (seqs [
      set "go" (n 1),
      .ite (eqv "vph" 0)
        (seqs [set "vph" (n 1), .ite (.eq (v "b") (ch '+')) (set "go" (n 0)) .skip]) .skip,
      .ite (.and (eqv "go" 1) (eqv "vph" 1))
        (.ite (eqv "kid" modeId)
           (seqs [set "base" (n 8), set "vph" (n 3)])
           (.ite (.eq (v "b") (ch '0'))
              (seqs [set "vph" (n 2), set "nd" (n 1), set "go" (n 0)])
              (seqs [set "base" (n 10), set "vph" (n 3)])))
        (.ite (.and (eqv "go" 1) (eqv "vph" 2))
           (.ite (.or (.eq (v "b") (ch 'x')) (.eq (v "b") (ch 'X')))
              (seqs [set "vph" (n 4), set "go" (n 0)])
              (seqs [set "base" (n 8), set "vph" (n 3)]))
           (.ite (.and (eqv "go" 1) (eqv "vph" 4))
              (.ite (.lt (v "d") (n 16))
                 (seqs [set "base" (n 16), set "nd" (n 0), set "vph" (n 3)])
                 (seqs [set "vbad" (n 1), set "go" (n 0)]))
              (.ite (.and (eqv "go" 1) (eqv "vph" 5))
                 (seqs [set "vbad" (n 1), set "go" (n 0)]) .skip))),
      .ite (.and (eqv "go" 1) (eqv "vph" 3)) digitStep .skip])
    .skip

/-- The shift a suffix letter asks for (K 1 to E 6), 0 for any other
byte. -/
def suffix : Stmt := seqs ([set "sh" (n 0)] ++
  (["KMGTPE", "kmgtpe"].map (fun s => s.toList.zipIdx)).flatten.map fun (c, j) =>
    .ite (.eq (v "b") (ch c)) (set "sh" (n (j + 1))) .skip)

/-- One shift by 10 of memparse's number, while it is in bounds. -/
def shift1 (j : Nat) : Stmt :=
  .ite (.and (.lt (n j) (v "sh")) (eqv "mbad" 0))
    (seqs [set "mval" (.mul (v "mval") (n 1024)), .ite (.lt capMax (v "mval")) (set "mbad" (n 1)) .skip])
    .skip

/-- memparse's first byte past the digits: a suffix, a '%', or a
refusal. -/
def mRest : Stmt := seqs [
  suffix,
  .ite (.lt (n 0) (v "sh"))
    (seqs ((List.range 6).map shift1 ++ [set "mph" (n 4)]))
    (.ite (.eq (v "b") (ch '%')) (seqs [set "mpct" (n 1), set "mph" (n 5)]) (set "mbad" (n 1)))]

/-- memparse's reading of a value byte. The phases: 0 the value's
start, 1 past a leading '0', 2 past "0x", 3 in the digits (base
`mb`), 4 past a suffix, 5 past a '%'. -/
def mChar : Stmt :=
  .ite (eqv "mbad" 0)
    (.ite (eqv "mph" 0)
       (.ite (.eq (v "b") (ch '0'))
          (seqs [set "mph" (n 1), set "mb" (n 8)])
          (.ite (.lt (v "d") (n 10)) (seqs [set "mb" (n 10), set "mval" (v "d"), set "mph" (n 3)]) mRest))
       (.ite (eqv "mph" 1)
          (.ite (.or (.eq (v "b") (ch 'x')) (.eq (v "b") (ch 'X')))
             (set "mph" (n 2))
             (.ite (.lt (v "d") (n 8)) (seqs [set "mval" (v "d"), set "mph" (n 3)]) mRest))
          (.ite (eqv "mph" 2)
             (.ite (.lt (v "d") (n 16)) (seqs [set "mb" (n 16), set "mval" (v "d"), set "mph" (n 3)])
                (set "mbad" (n 1)))
             (.ite (eqv "mph" 3)
                (.ite (.lt (v "d") (v "mb"))
                   (seqs [set "mval" (.add (.mul (v "mval") (v "mb")) (v "d")),
                          .ite (.lt capMax (v "mval")) (set "mbad" (n 1)) .skip])
                   mRest)
                (.ite (eqv "mph" 4)
                   (.ite (.eq (v "b") (ch '%')) (seqs [set "mpct" (n 1), set "mph" (n 5)]) (set "mbad" (n 1)))
                   (set "mbad" (n 1)))))))
    .skip

/-- `huge`'s words: each value whose byte at `vlen` differs stops
matching. -/
def hChar : Stmt :=
  seqs (hugeVals.zipIdx.map fun (w, j) => .ite (charAt "vlen" w) .skip (set (hk j) (n 0)))

/-- A value byte, read by all three. -/
def valChar : Stmt := seqs [digit, hChar, kChar, mChar, set "vlen" (.add (v "vlen") (n 1))]

/-- A comma taken into the option before it (a digit follows it): no
key and no value of this program holds a ',', so every reading but a
string's and a superblock flag's is refused by it. -/
def glue : Stmt :=
  .ite (eqv "st" 0)
    (seqs ((keys.zipIdx.map fun (_, j) => set (mk j) (n 0)) ++ [set "klen" (.add (v "klen") (n 1))]))
    (seqs ((hugeVals.zipIdx.map fun (_, j) => set (hk j) (n 0)) ++
           [set "vbad" (n 1), set "mbad" (n 1), set "vlen" (.add (v "vlen") (n 1))]))

/-! ## An option's end -/

def err1 : Stmt := set "err" (n 1)
def hasVal : Cond := eqv "st" 1
def numOk : Cond := .and hasVal (eqv "ok" 1)
/-- memparse's reading is a number: a value, not empty, read whole
and not stopped at "0x". -/
def memOk : Cond := .and hasVal (.and (.lt (n 0) (v "vlen")) (.and (eqv "mbad" 0) (.ne (v "mph") (n 2))))

def hugeOk : Cond :=
  let one (w : String) (j : Nat) : Cond := .and (eqv (hk j) 1) (eqv "vlen" w.length)
  match hugeVals.zipIdx with
  | [] => .eq (n 0) (n 1)
  | (w, j) :: r => r.foldl (fun acc (w, j) => .or acc (one w j)) (one w j)

def action : Kind → Stmt
  | .size =>
      .ite (.and memOk (.or (eqv "mpct" 0) (.lt (v "mval") (.add pctMax (n 1)))))
        (seqs [.ite (eqv "mpct" 0) (set "bk" (n 1)) (set "bk" (n 2)), set "bv" (v "mval")])
        err1
  | .blocks => .ite (.and memOk (eqv "mpct" 0)) (seqs [set "bk" (n 3), set "bv" (v "mval")]) err1
  | .inodes => .ite (.and memOk (eqv "mpct" 0)) (seqs [set "ino" (v "mval"), set "ino_set" (n 1)]) err1
  | .mode => .ite numOk (seqs [set "mode" (.mod (v "val") (n 4096)), set "mode_set" (n 1)]) err1
  | .id slot =>
      .ite (.and numOk (.ne (v "val") u32Max)) (seqs [set slot (v "val"), set s!"{slot}_set" (n 1)]) err1
  | .huge => .ite (.and hasVal hugeOk) .skip err1
  | .flag => .ite (eqv "st" 0) .skip err1
  | .str => .ite (.and hasVal (.and (.lt (n 0) (v "vlen")) (eqv "nsrc" 0))) (set "nsrc" (n 1)) err1
  | .sb none => .skip
  | .sb (some (w, k)) => set w (n k)

/-- The state of one option, set before the first and after each. -/
def reset : List Stmt :=
  [set "st" (n 0), set "klen" (n 0)] ++ keys.zipIdx.map (fun (_, j) => set (mk j) (n 1)) ++
  hugeVals.zipIdx.map (fun (_, j) => set (hk j) (n 1)) ++
  [set "kid" (n noKey), set "vph" (n 0), set "base" (n 0), set "val" (n 0), set "nd" (n 0),
   set "vbad" (n 0), set "vlen" (n 0), set "mph" (n 0), set "mb" (n 10), set "mval" (n 0),
   set "mpct" (n 0), set "mbad" (n 0)]

/-- An option's end: skipped when it is empty (no key and no '='),
else its key's action. -/
def endOpt : Stmt := seqs [
  .ite (.and (eqv "klen" 0) (eqv "st" 0)) .skip
    (seqs [
      .ite (eqv "st" 0) keyId .skip,
      set "ok" (n 0),
      .ite (.or (eqv "vph" 2) (eqv "vph" 5)) (set "ok" (n 1)) .skip,
      .ite (.and (eqv "vph" 3) (.lt (n 0) (v "nd"))) (set "ok" (n 1)) .skip,
      .ite (eqv "vbad" 0) .skip (set "ok" (n 0)),
      keys.zipIdx.foldr (fun (k, j) acc => .ite (eqv "kid" j) (action k.kind) acc) err1]),
  seqs reset]

/-! ## The program -/

def isDigit : Cond := .and (.lt (n 47) (v "b")) (.lt (v "b") (n 58))

/-- One byte, `b`: the string's byte at `s + i`, or TMPFS_END past its
end, which ends the last option. A comma is held (`cm`) until the
next byte says whether it splits: a digit takes it into the option,
anything else ends the option first. -/
def body : Stmt := seqs [
  .ite (.lt (v "i") (v "len")) (.load "b" (Ref.at "pbyte" (.add (v "s") (v "i")))) (set "b" endB),
  set "e" (n 0),
  set "g" (n 0),
  .ite (eqv "cm" 1) (.ite isDigit (set "g" (n 1)) (set "e" (n 1))) .skip,
  .ite (.eq (v "b") endB) (set "e" (n 1)) .skip,
  set "cm" (n 0),
  .ite (eqv "g" 1) glue .skip,
  .ite (eqv "e" 1) endOpt .skip,
  .ite (.eq (v "b") endB) .skip
    (.ite (.eq (v "b") (ch ','))
       (set "cm" (n 1))
       (.ite (eqv "st" 0)
          (.ite (.eq (v "b") (ch '=')) (seqs [keyId, set "st" (n 1)]) keyChar)
          valChar)),
  set "i" (.add (v "i") (n 1))]

/-- The options read, and stored. -/
def outs : List String :=
  ["bk", "bv", "ino", "ino_set", "mode", "mode_set", "uid", "uid_set", "gid", "gid_set", "nsrc",
   "sbro", "sbsync", "sbmand"]

def parseS : Stmt := seqs (
  [set "err" (n 0)] ++
  (outs.filter (fun x => x ≠ "nsrc")).map (fun x => set x (n 0)) ++
  [set "nsrc" (v "src0"), set "b" (n 0), set "d" (n 0), set "go" (n 0), set "ok" (n 0), set "sh" (n 0),
   set "cm" (n 0), set "e" (n 0), set "g" (n 0)] ++
  reset ++
  [set "i" (n 0),
   .«while» (.and (.lt (v "i") (.add (v "len") (n 1))) (eqv "err" 0)) body] ++
  outs.map (fun x => .store (Ref.at s!"o_{x}" (v "o")) (v x)))

end Files.TmpfsOpts
