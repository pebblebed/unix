-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem

/-!
# files/fuse_opts.lean

The data string of mount(2) for the filesystem type "fuse" (PLAN.md,
u1d; doc/fuse-survey.md, 1.1; syscall/ABI.md, mount): `fd=N,
rootmode=M,user_id=U,group_id=G` and the options the reference
kernel (Linux 6.12, fs/fuse/inode.c's fuse_fs_parameters and
fs/fs_context.c's generic option split) takes, read byte by byte and
answered as that kernel answers it, measured on it (user/
t_fusemount.c). Emitted as files/fuse_opts.c by fuse_opts_gen.lean;
files/mountcall.c calls it with the string the dispatcher copied
into the thread's scratch area and its length. The proofs are
files/fuse_opts_run.lean's: what is read is inside the length given,
and the run ends within `(len + 2) * W + R + H` instructions.

What the reference kernel does, and so this program:

* The string is split at commas; an empty option is skipped, and so
  is one whose key is empty ("=x"). The key is what comes before the
  first '='; the value, if there is a '=', the rest.
* `fd`, `user_id`, `group_id`, `max_read`: a 32-bit number as
  kstrtouint reads it with base 0: an optional '+', then "0x" and hex
  digits, or "0" and octal digits, or decimal digits; at least one
  digit; one '\n' may follow; anything else, or a value over
  4294967295, is refused. `rootmode` the same with base 8 (no "0x"),
  its file type one of the seven (fuse_valid_type). `user_id` and
  `group_id` of 4294967295 are refused (no such id). The last of a
  key given twice is the one kept.
* `default_permissions`, `allow_other`: flags, refused with a value.
* `subtype`, `source`: a string, refused when empty or with no
  value, and refused a second time (the call's own source, a type
  "fuse.NAME", count as the first: the caller's `src0`, `sub0`).
* `blksize`: refused (fuseblk's only).
* The superblock's flags, taken by the generic layer before the
  filesystem sees them, with or without a value: dirsync, lazytime,
  mand, ro, sync, async, nolazytime, nomand, rw. Taken and ignored.
* Any other key is refused. Every refusal is EINVAL; the first ends
  the reading.

The answer is `err`, 0 or 1; the options are stored through `o`
(struct fuse_opts, files/fuse_opts.h) at the end, the `_set` words
saying which were given.

The model's words: `pbyte` at an address is the byte there (as
files/path.lean has it: the string, in the calling thread's scratch
area); `o_*` at `o` the caller's result fields. The program takes no
lock and writes nothing another CPU reads: one CPU runs it alone
(files/fuse_opts_run.lean).
-/

set_option warningAsError true

namespace Files.FuseOpts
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

/-! ## The keys -/

/-- What an option's key does at the option's end. `st` is 1 when the
option had a '=', `ok` 1 when its value read as a number, `vlen` the
value's length. -/
inductive Kind where
  | num (slot : String)         -- a number kept in `slot`, `slot_set` 1
  | rootmode
  | id (slot : String)          -- a number, not 4294967295
  | maxRead
  | flag (slot : String)        -- no value; `slot` 1
  | str (count : String)        -- a string, once: `count` 0 to 1
  | refused                     -- blksize
  | sb                          -- a superblock flag: anything goes
  deriving Inhabited

structure Key where
  name : String
  kind : Kind

def keys : List Key := [
  ⟨"fd", .num "fd"⟩,
  ⟨"rootmode", .rootmode⟩,
  ⟨"user_id", .id "uid"⟩,
  ⟨"group_id", .id "gid"⟩,
  ⟨"max_read", .maxRead⟩,
  ⟨"blksize", .refused⟩,
  ⟨"default_permissions", .flag "dperm"⟩,
  ⟨"allow_other", .flag "aother"⟩,
  ⟨"subtype", .str "nsub"⟩,
  ⟨"source", .str "nsrc"⟩,
  ⟨"dirsync", .sb⟩, ⟨"lazytime", .sb⟩, ⟨"mand", .sb⟩, ⟨"ro", .sb⟩, ⟨"sync", .sb⟩,
  ⟨"async", .sb⟩, ⟨"nolazytime", .sb⟩, ⟨"nomand", .sb⟩, ⟨"rw", .sb⟩]

/-- `NOKEY`: no key matched. -/
def noKey : Nat := 99
/-- The key `rootmode`, read in base 8. -/
def rootmodeId : Nat := 1

/-- Key j's match word: 1 while the key's bytes so far are key j's. -/
def mk (j : Nat) : String := s!"m{j}"

/-- The byte `b` at key position `klen` is key j's byte there, as one
test of `klen * 256 + b` (a byte is below 256) against each position
and byte of the key: an `||` of `==`s, which C reads as written. -/
def charAt (name : String) : Cond :=
  let pos (c : Char) (p : Nat) : Cond := .eq (.add (.mul (v "klen") (n 256)) (v "b")) (n (p * 256 + c.toNat))
  match name.toList.zipIdx with
  | [] => .eq (n 0) (n 1)
  | (c, p) :: r => r.foldl (fun acc (c, p) => .or acc (pos c p)) (pos c p)

/-- A key byte: each key whose byte here differs stops matching. -/
def keyChar : Stmt :=
  seqs ((keys.zipIdx.map fun (k, j) => .ite (charAt k.name) .skip (set (mk j) (n 0))) ++
        [set "klen" (.add (v "klen") (n 1))])

/-- `kid`: the key that matched whole, or NOKEY. -/
def keyId : Stmt :=
  keys.zipIdx.foldr (fun (k, j) acc =>
      .ite (.and (eqv (mk j) 1) (eqv "klen" k.name.length)) (set "kid" (n j)) acc)
    (set "kid" (n noKey))

/-! ## A value's bytes -/

/-- The digit value of `b`, 99 for a byte that is no hex digit. -/
def digit : Stmt := seqs [
  set "d" (n 99),
  .ite (.and (.lt (n 47) (v "b")) (.lt (v "b") (n 58))) (set "d" (.sub (v "b") (n 48))) .skip,
  .ite (.and (.lt (n 96) (v "b")) (.lt (v "b") (n 103))) (set "d" (.sub (v "b") (n 87))) .skip,
  .ite (.and (.lt (n 64) (v "b")) (.lt (v "b") (n 71))) (set "d" (.sub (v "b") (n 55))) .skip]

/-- A digit of the number, in base `base`: kept while the value is
32 bits; a '\n' after a digit ends it; anything else refuses it. -/
def digitStep : Stmt :=
  .ite (.lt (v "d") (v "base"))
    (seqs [set "val" (.add (.mul (v "val") (v "base")) (v "d")),
           set "nd" (.add (v "nd") (n 1)),
           .ite (.lt u32Max (v "val")) (set "vbad" (n 1)) .skip])
    (.ite (.and (.eq (v "b") (ch '\n')) (.lt (n 0) (v "nd")))
       (set "vph" (n 5))
       (set "vbad" (n 1)))

/-- A value byte. The phases: 0 the value's start, 1 past a '+', 2
past a leading '0' (base 0), 4 past "0x", 3 in the digits, 5 past
the '\n'. Read for every key, used only by the numeric ones. -/
def valChar : Stmt := seqs [
  set "vlen" (.add (v "vlen") (n 1)),
  .ite (eqv "vbad" 0)
    (seqs [
      digit,
      set "go" (n 1),
      .ite (eqv "vph" 0)
        (seqs [set "vph" (n 1), .ite (.eq (v "b") (ch '+')) (set "go" (n 0)) .skip]) .skip,
      .ite (.and (eqv "go" 1) (eqv "vph" 1))
        (.ite (eqv "kid" rootmodeId)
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
    .skip]

/-! ## An option's end -/

def err1 : Stmt := set "err" (n 1)
def hasVal : Cond := eqv "st" 1
def numOk : Cond := .and hasVal (eqv "ok" 1)

/-- The file type bits of `val` (S_IFMT): its bits 12 to 15. -/
def ftype : Expr := .sub (.mod (v "val") (n 65536)) (.mod (v "val") (n 4096))
/-- fuse_valid_type: a regular file, directory, link, character or
block device, FIFO or socket. -/
def validType : Cond :=
  [32768, 16384, 40960, 8192, 24576, 4096].foldl (fun acc t => .or acc (eqv "ft" t)) (eqv "ft" 49152)

def action : Kind → Stmt
  | .num slot => .ite numOk (seqs [set slot (v "val"), set s!"{slot}_set" (n 1)]) err1
  | .rootmode =>
      .ite numOk
        (seqs [set "ft" ftype,
               .ite validType (seqs [set "rmode" (v "val"), set "rmode_set" (n 1)]) err1])
        err1
  | .id slot =>
      .ite (.and numOk (.ne (v "val") u32Max)) (seqs [set slot (v "val"), set s!"{slot}_set" (n 1)]) err1
  | .maxRead => .ite numOk (set "mread" (v "val")) err1
  | .flag slot => .ite (eqv "st" 0) (set slot (n 1)) err1
  | .str count =>
      .ite (.and hasVal (.and (.lt (n 0) (v "vlen")) (eqv count 0))) (set count (n 1)) err1
  | .refused => err1
  | .sb => .skip

/-- The state of one option, set before the first and after each. -/
def reset : List Stmt :=
  [set "st" (n 0), set "klen" (n 0)] ++ keys.zipIdx.map (fun (_, j) => set (mk j) (n 1)) ++
  [set "kid" (n noKey), set "vph" (n 0), set "base" (n 0), set "val" (n 0), set "nd" (n 0),
   set "vbad" (n 0), set "vlen" (n 0)]

def endOpt : Stmt := seqs [
  .ite (eqv "klen" 0) .skip
    (seqs [
      .ite (eqv "st" 0) keyId .skip,
      set "ok" (n 0),
      .ite (.or (eqv "vph" 2) (eqv "vph" 5)) (set "ok" (n 1)) .skip,
      .ite (.and (eqv "vph" 3) (.lt (n 0) (v "nd"))) (set "ok" (n 1)) .skip,
      .ite (eqv "vbad" 0) .skip (set "ok" (n 0)),
      keys.zipIdx.foldr (fun (k, j) acc => .ite (eqv "kid" j) (action k.kind) acc) err1]),
  seqs reset]

/-! ## The program -/

/-- One byte, `b`: the string's byte at `s + i`, or a comma past its
end, which ends the last option. -/
def body : Stmt := seqs [
  .ite (.lt (v "i") (v "len")) (.load "b" (Ref.at "pbyte" (.add (v "s") (v "i")))) (set "b" (ch ',')),
  .ite (.eq (v "b") (ch ','))
    endOpt
    (.ite (eqv "st" 0)
       (.ite (.eq (v "b") (ch '=')) (seqs [keyId, set "st" (n 1)]) keyChar)
       valChar),
  set "i" (.add (v "i") (n 1))]

/-- The options read, and stored. -/
def outs : List String :=
  ["fd", "fd_set", "rmode", "rmode_set", "uid", "uid_set", "gid", "gid_set", "mread", "dperm", "aother",
   "nsub", "nsrc"]

def parseS : Stmt := seqs (
  [set "err" (n 0)] ++
  (outs.filter (fun x => x ≠ "nsub" ∧ x ≠ "nsrc")).map (fun x => set x (n 0)) ++
  [set "nsub" (v "sub0"), set "nsrc" (v "src0"), set "b" (n 0), set "d" (n 0), set "go" (n 0),
   set "ok" (n 0), set "ft" (n 0)] ++
  reset ++
  [set "i" (n 0),
   .«while» (.and (.lt (v "i") (.add (v "len") (n 1))) (eqv "err" 0)) body] ++
  outs.map (fun x => .store (Ref.at s!"o_{x}" (v "o")) (v x)))

end Files.FuseOpts
