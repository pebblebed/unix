-- Copyright 2026 Pebblebed Management Company, LLC.
import files.vnode
import files.naming
import files.alone
import files.walk_last
import files.mtab
import files.mtabd
import files.ifs

/-!
# files/walk.lean

vnode.c's walk, the one that follows symbolic links, with the bodies
it calls: the program whose result files/walk_inv.lean proves is what
the path names.

`walkW` is files/vnode.lean's `walkLS`, the statement `vfs_walk`,
`vfs_walk_run` and `vfs_step` are printed from, with changes that the
printer does not see (walk_same.lean, `same_text`):

* each call of a reader of a text has files/path.lean's statement
  for its body, and each call of a reader of the mount table
  files/mtab.lean's, where vnode.lean's model takes any answer;
* the two crossings, `mount_up(m, dir)` and `mount_down(m, w)`
  (files/mtabd.c), have files/mtabd.lean's statements for their
  bodies (`upS`, `downS`, the ones the C is printed from): the mount
  lock taken through its specification, `x = NULL`, the record
  looked at again (`m->root == dir`, `m->covered == w`), the other
  word read and its reference taken, the lock released. A crossing
  that finds the record no longer the reader's answers NULL, and the
  walk goes on as vnode.c does, with no mount there. Until u1b3
  (PLAN.md) the bodies were one load each, with no lock and no
  second look; vnode.lean's model takes any vnode. The callee's
  locals `r0`, `c0`, `l`, `me`, `self` and `old` are no local of the
  walk's;
* the call of `vfs_step` loads its two arguments `ws.comp` and
  `ws.len` into the callee's `name` and `len`, and the call of
  `mount_covering(w)` its argument into the callee's `v`; and it
  keeps the walk's count of links, `nl`, in `nl0` over the callee and
  puts it back after: the lookup's body has a local of that name
  (the name's length in an inode), and a model's call shares its
  caller's locals where the C's two functions each have their own;
* the errors the walk itself answers have their values (vnode.lean's
  proof needs only that they are not zero);
* the call of the filesystem's lookup has the initramfs's
  (files/ifs.lean's `ifs_find`, then the reference and the answer as
  files/initramfs.c's `ifs_lookup` makes them): the one filesystem
  this kernel has;
* the walk's frames have bodies: files/vfs.c's `walk_init`,
  `walk_push`, `walk_pop`, `walk_drop`, `walk_link` and
  `walk_wants_dir`, hand-written C, transcribed here by reading
  (`initB`, `pushB`, `popB`, `dropB`, `linkB`, `wantsB`); vnode.lean's
  model has the links of the open frames and takes any answer.

The frames, as this model has them. The C keeps them in a `struct
walk_frames` on vfs_walk's stack. A CPU's locals are its stack, and
the language indexes no local (vnode.lean says the same of its
`stk`), so: `wfd` is `wf->depth`, `wfdir` is `wf->dir`, and the two
columns of `wf->fr[]` are two locals, `wfr` (where each text below
goes on) and `wfl` (the links), each the open frames' values folded
into one number by a pairing (`pairE`: newest outermost). A push is an
assignment. The language has no division, so a pop takes the newest
value and the rest from the environment until their pairing is the
local (`popF`): the pairing is one-to-one (`pair_inj`), so the loop
leaves with exactly what was pushed, and the choice has one outcome.
`walk_push`'s panic on a frame past SYMLINK_MAX is a loop the CPU
would stay in: walk_inv.lean proves the walk never enters it (the
count of links bounds the frames), so in this model of the frames
the bound is a clause and not a panic. Its other panic, a link with
no text, is the image's (files/vfs.h: the text is written before
the vnode is reachable).

`path_component`'s third argument is `walk_last(wf, want_last)`:
`want_last`, or a frame open. A call's body shares its caller's
locals, so the body here is path.lean's statement with that value
where its text reads its parameter (files/walk_last.lean, `wlS`: the
two conditions on `want_last == 0` are on `want_last == 0 && wfd ==
0`). Until g6 (PLAN.md, the walk's) the body read `want_last` itself,
which is the same on a walk to the last component and not on a walk
to the parent. Its `nmout` and `nlout` are the walk's `name` and
`namelen` (the C's arguments; `name` is also `vfs_step`'s parameter,
so the walk's own are kept under the callee's names).

The transcription differs from the C in two places. `walk_link`
reads the byte after the component before it tests `wk`, where the C
reads it only for a last component. The byte is the text's either
way. In C, `walk_push` calls the link's `readlink`, when present,
with zero capacity to update atime. `pushB` omits that call as the
model tracks no timestamps.

`walk_push`'s `path_begin(ws, w->link)` is files/path.lean's reader
again, its `path` loaded from the link's text address (`vlink`).
So the local `path` is the caller's only until the first link is
followed, and `test` is one walk and not a CPU walking forever (the
walk before links was that): the CPU stops past the last instruction.

`start`, `root`, `want_last`, `follow`, `nmout`, `nlout` and `ws`
are assigned by nothing, and `path` by nothing before it is read:
they are whatever the CPU began with, so a theorem of this program
is a theorem of every call.
-/

set_option warningAsError true

namespace Files.Walk
open Model

def ENOTDIR : Nat := 20
def ENAMETOOLONG : Nat := 36
def ENOENT : Nat := 2
def ELOOP : Nat := 40

def syE : Expr → Expr
  | .sym n v => if n = "ERR(ENOTDIR)" then .sym n ENOTDIR
                else if n = "ERR(ENAMETOOLONG)" then .sym n ENAMETOOLONG
                else if n = "ERR(ELOOP)" then .sym n ELOOP else .sym n v
  | e => e

/-! ## The frames -/

def v (x : String) : Expr := .var x

/-- Two numbers as one: twice Cantor's pairing. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b + 1) + 2 * b

def pairE (a b : Expr) : Expr := .add (.mul (.add a b) (.add (.add a b) (.lit 1))) (.mul (.lit 2) b)

theorem pair_inj {a b a' b' : Nat} (h : pair a b = pair a' b') : a = a' ∧ b = b' := by
  unfold pair at h
  have key : ∀ s t x y : Nat, x ≤ s → y ≤ t → s * (s + 1) + 2 * x = t * (t + 1) + 2 * y → ¬ s < t := by
    intro s t x y hx hy he hlt
    have h1 : (s + 1) * (s + 1 + 1) ≤ t * (t + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * s + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  have hs : a + b = a' + b' := by
    rcases Nat.lt_trichotomy (a + b) (a' + b') with hlt | he | hgt
    · exact absurd hlt (key _ _ b b' (by omega) (by omega) h)
    · exact he
    · exact absurd hgt (key _ _ b' b (by omega) (by omega) h.symm)
  rw [hs] at h
  omega

/-- A column of the frames: the newest value outermost. -/
def enc : List Nat → Nat
  | [] => 0
  | x :: xs => pair (enc xs) x

/-- A value onto a column. -/
def pushF (col : String) (x : Expr) : Stmt := .assign col (pairE (v col) x)

/-- The newest value off a column, into `out`. -/
def popF (col out : String) : Stmt := Path.seqs [
  .choose out (.add (v col) (.lit 1)),
  .choose "sq" (.add (v col) (.lit 1)),
  .«while» (.ne (pairE (v "sq") (v out)) (v col))
    (Path.seqs [.choose out (.add (v col) (.lit 1)), .choose "sq" (.add (v col) (.lit 1))]),
  .assign col (v "sq")]

/-- Whether a vnode is a symbolic link (its mode, written when the
filesystem makes the vnode and never again), and where its text is
(`vnode.link`, files/vfs.h). -/
def islnkOf (x : Expr) : Ref := Ref.at "islnk" x
def vlinkOf (x : Expr) : Ref := Ref.at "vlink" x

/-- `walk_init(wf, umount)`. The flag and `walk_link`'s update of the
expiry mark do not affect path resolution and are outside this model. -/
def initB : Stmt := Path.seqs [
  .assign "wfd" (.lit 0), .assign "wfdir" (.lit 0), .assign "wfr" (.lit 0), .assign "wfl" (.lit 0)]

/-- `lnk = walk_drop(wf)`. -/
def dropB : Stmt :=
  .ite (.eq (v "wfd") (.lit 0)) (.assign "lnk" Path.NONE)
    (Path.seqs [.assign "wfd" (.sub (v "wfd") (.lit 1)), popF "wfl" "lnk"])

/-- `lnk = walk_pop(wf, ws)`. -/
def popB : Stmt := Path.seqs [
  dropB,
  .ite (.ne (v "lnk") Path.NONE) (Path.seqs [popF "wfr" "pp", .store Path.wsP (v "pp")]) .skip]

/-- `nd = walk_wants_dir(wf, cur)`. -/
def wantsB : Stmt := Path.seqs [
  .load "pd" (Path.isdirOf (v "cur")),
  .ite (.and (.ne (v "wfdir") (.lit 0)) (.eq (v "pd") (.lit 0))) (.assign "nd" (.lit 1)) (.assign "nd" (.lit 0))]

/-- `fol = walk_link(wf, ws, w, wk, follow)`. -/
def linkB : Stmt := Path.seqs [
  .load "pq" Path.wsEnd,
  .load "pb" (Path.byteAt (v "pq")),
  .ite (.and (.eq (v "wk") Path.PATH_LAST) (.eq (v "pb") Path.SLASH)) (.assign "sl" (.lit 1))
    (.assign "sl" (.lit 0)),
  .ite (.and (.ne (v "wfdir") (.lit 0)) (.lt (.add (v "wfd") (.lit 1)) (v "wfdir"))) (.assign "wfdir" (.lit 0))
    .skip,
  .ite (.and (.ne (v "sl") (.lit 0)) (.eq (v "wfdir") (.lit 0))) (.assign "wfdir" (.add (v "wfd") (.lit 1)))
    .skip,
  .load "pl" (islnkOf (v "w")),
  .ite (.eq (v "pl") (.lit 0)) (.assign "fol" (.lit 0))
    (.ite (.ne (v "wk") Path.PATH_LAST) (.assign "fol" (.lit 1))
      (.ite (.or (.ne (v "follow") (.lit 0)) (.or (.ne (v "sl") (.lit 0)) (.ne (v "wfd") (.lit 0))))
        (.assign "fol" (.lit 1)) (.assign "fol" (.lit 0))))]

/-- `wk = walk_push(wf, ws, w)`. -/
def pushB : Stmt := Path.seqs [
  .«while» (.lt (.lit 39) (v "wfd")) .skip,
  .load "pp" Path.wsP,
  pushF "wfr" (v "pp"),
  pushF "wfl" (v "w"),
  .assign "wfd" (.add (v "wfd") (.lit 1)),
  .load "path" (vlinkOf (v "w")),
  Path.pathBeginS]

/-! ## The program -/

/-- The body a call's text names, where it is one of the readers or
of the frames. -/
def readerOf (txt : String) : Option Stmt :=
  if txt.startsWith "wk = path_begin(" then some Path.pathBeginS
  else if txt.startsWith "wk = path_component(" then some (Path.wlS Path.pathComponentS)
  else if txt.startsWith "sk = step_kind(" then some Path.stepKindS
  else if txt.startsWith "m = mount_rooted_at(" then some Mtab.rootedS
  else if txt.startsWith "m = mount_covering(" then some (.seq (.assign "v" (.var "w")) Mtab.coveringS)
  else if txt.startsWith "c = mount_up(" then
    some (.seq (Mtabd.upS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease)
      (.assign "c" (.var "x")))
  else if txt.startsWith "c = mount_down(" then
    some (.seq (Mtabd.downS Concurrency.Adaptive.Spec.absAcquire Concurrency.Adaptive.Spec.absRelease)
      (.assign "c" (.var "x")))
  else if txt.startsWith "walk_init(" then some initB
  else if txt.startsWith "lnk = walk_pop(" then some popB
  else if txt.startsWith "lnk = walk_drop(" then some dropB
  else if txt.startsWith "nd = walk_wants_dir(" then some wantsB
  else if txt.startsWith "fol = walk_link(" then some linkB
  else if txt.startsWith "wk = walk_push(" then some pushB
  else none

def relink : Stmt → Stmt
  | .seq a b => .seq (relink a) (relink b)
  | .assign x e => .assign x (syE e)
  | .ite c t e => .ite c (relink t) (relink e)
  | .«while» c b => .«while» c (relink b)
  | .call txt b =>
    match readerOf txt with
    | some s => .call txt s
    | none =>
      if txt.startsWith "r = vnode_lookup(" then
        .call txt (.seq Ifs.ifsFindS
          (.ite (.ne (.var "w") (.lit 0))
            (.seq (.fetchAdd "_" (Vn.vcntOf (.var "w")) (.lit 1)) (.assign "r" (.lit 0)))
            (.assign "r" (.sym "ERR(ENOENT)" ENOENT))))
      else if txt.startsWith "r = vfs_step(" then
        .call txt (.seq (.assign "nl0" (.var "nl"))
          (.seq (.load "name" Path.wsComp) (.seq (.load "len" Path.wsLen)
            (.seq (relink b) (.assign "nl" (.var "nl0"))))))
      else .call txt (relink b)
  | .ghost b => .ghost (relink b)
  | .block b => .block (relink b)
  | s => s

def walkW : Stmt := relink Vn.walkLS

def test : Stmt := .call "r = vfs_walk(start, root, path, want_last, follow, &w, name, namelen, false)" walkW

def prog : List Instr := compile test 0

/-- The program, as a list (the form the proofs open). -/
def progL : List Instr :=
    [
      .assign "wfd" (.lit 0),   -- 0
      .assign "wfdir" (.lit 0),   -- 1
      .assign "wfr" (.lit 0),   -- 2
      .assign "wfl" (.lit 0),   -- 3
      .assign "cur" (.var "start"),   -- 4
      .assign "nl" (.lit 0),   -- 5
      .store (Ref.at "ws_comp" (.var "ws")) (.var "path"),   -- 6
      .store (Ref.at "ws_len" (.var "ws")) (.lit 0),   -- 7
      .store (Ref.at "ws_end" (.var "ws")) (.var "path"),   -- 8
      .assign "pq" (.var "path"),   -- 9
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 10
      .br (.ne (.var "pb") (.sym "'/'" 47)) 16,   -- 11
      .store (Ref.at "ws_p" (.var "ws")) (.var "pq"),   -- 12
      .assign "wk" (.lit 0),   -- 13
      .jmp 22,   -- 14
      .jmp 16,   -- 15
      .br (.eq (.var "pb") (.sym "'/'" 47)) 20,   -- 16
      .assign "pq" (.add (.var "pq") (.lit 1)),   -- 17
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 18
      .jmp 16,   -- 19
      .store (Ref.at "ws_p" (.var "ws")) (.var "pq"),   -- 20
      .assign "wk" (.lit 1),   -- 21
      .br (.ne (.var "wk") (.lit 0)) 35,   -- 22
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 23
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 24
      .br (.ne (.var "sn") (.var "ov")) 29,   -- 25
      .assign "ov" (.var "sn"),   -- 26
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 27
      .jmp 25,   -- 28
      .br (.eq (.var "ov") (.lit 1)) 32,   -- 29
      .prim "vnode_release(cur)",   -- 30
      .jmp 32,   -- 31
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 32
      .assign "cur" (.var "root"),   -- 33
      .jmp 35,   -- 34
      .br .tt 467,   -- 35
      .load "pp" (Ref.at "ws_p" (.var "ws")),   -- 36
      .load "pb" (Ref.at "pbyte" (.var "pp")),   -- 37
      .br (.eq (.var "pb") (.lit 0)) 46,   -- 38
      .br (.and (.and (.eq (.var "want_last") (.lit 0)) (.eq (.var "wfd") (.lit 0))) (.ne (.var "nmout") (.sym "NULL" 0))) 43,   -- 39
      .store (Ref.at "nmout" (.var "nmout")) (.var "pp"),   -- 40
      .store (Ref.at "nlout" (.var "nlout")) (.lit 0),   -- 41
      .jmp 43,   -- 42
      .assign "wk" (.sym "PATH_END" 0),   -- 43
      .jmp 84,   -- 44
      .jmp 46,   -- 45
      .assign "pq" (.var "pp"),   -- 46
      .br (.and (.ne (.var "pb") (.lit 0)) (.ne (.var "pb") (.sym "'/'" 47))) 51,   -- 47
      .assign "pq" (.add (.var "pq") (.lit 1)),   -- 48
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 49
      .jmp 47,   -- 50
      .assign "plen" (.sub (.var "pq") (.var "pp")),   -- 51
      .br (.lt (.sym "NAME_MAX" 255) (.var "plen")) 60,   -- 52
      .load "pd" (Ref.at "isdir" (.var "cur")),   -- 53
      .br (.ne (.var "pd") (.lit 0)) 57,   -- 54
      .assign "wk" (.sym "PATH_TOOLONG" 1),   -- 55
      .jmp 58,   -- 56
      .assign "wk" (.sym "PATH_NOTDIR" 2),   -- 57
      .jmp 84,   -- 58
      .jmp 60,   -- 59
      .assign "pn" (.var "pq"),   -- 60
      .br (.eq (.var "pb") (.sym "'/'" 47)) 65,   -- 61
      .assign "pn" (.add (.var "pn") (.lit 1)),   -- 62
      .load "pb" (Ref.at "pbyte" (.var "pn")),   -- 63
      .jmp 61,   -- 64
      .br (.and (.eq (.var "pb") (.lit 0)) (.and (.eq (.var "want_last") (.lit 0)) (.eq (.var "wfd") (.lit 0)))) 76,   -- 65
      .load "pd" (Ref.at "isdir" (.var "cur")),   -- 66
      .br (.eq (.var "pd") (.lit 0)) 71,   -- 67
      .assign "wk" (.sym "PATH_NOTDIR" 2),   -- 68
      .jmp 84,   -- 69
      .jmp 71,   -- 70
      .store (Ref.at "nmout" (.var "nmout")) (.var "pp"),   -- 71
      .store (Ref.at "nlout" (.var "nlout")) (.var "plen"),   -- 72
      .assign "wk" (.sym "PATH_END" 0),   -- 73
      .jmp 84,   -- 74
      .jmp 76,   -- 75
      .store (Ref.at "ws_comp" (.var "ws")) (.var "pp"),   -- 76
      .store (Ref.at "ws_len" (.var "ws")) (.var "plen"),   -- 77
      .store (Ref.at "ws_end" (.var "ws")) (.var "pq"),   -- 78
      .store (Ref.at "ws_p" (.var "ws")) (.var "pn"),   -- 79
      .br (.eq (.var "pb") (.lit 0)) 83,   -- 80
      .assign "wk" (.sym "PATH_LAST" 3),   -- 81
      .jmp 84,   -- 82
      .assign "wk" (.sym "PATH_STEP" 4),   -- 83
      .br (.eq (.var "wk") (.sym "PATH_END" 0)) 139,   -- 84
      .br (.eq (.var "wfd") (.lit 0)) 88,   -- 85
      .assign "lnk" (.sym "NULL" 0),   -- 86
      .jmp 96,   -- 87
      .assign "wfd" (.sub (.var "wfd") (.lit 1)),   -- 88
      .choose "lnk" (.add (.var "wfl") (.lit 1)),   -- 89
      .choose "sq" (.add (.var "wfl") (.lit 1)),   -- 90
      .br (.ne (.add (.mul (.add (.var "sq") (.var "lnk")) (.add (.add (.var "sq") (.var "lnk")) (.lit 1))) (.mul (.lit 2) (.var "lnk"))) (.var "wfl")) 95,   -- 91
      .choose "lnk" (.add (.var "wfl") (.lit 1)),   -- 92
      .choose "sq" (.add (.var "wfl") (.lit 1)),   -- 93
      .jmp 91,   -- 94
      .assign "wfl" (.var "sq"),   -- 95
      .br (.ne (.var "lnk") (.sym "NULL" 0)) 106,   -- 96
      .choose "pp" (.add (.var "wfr") (.lit 1)),   -- 97
      .choose "sq" (.add (.var "wfr") (.lit 1)),   -- 98
      .br (.ne (.add (.mul (.add (.var "sq") (.var "pp")) (.add (.add (.var "sq") (.var "pp")) (.lit 1))) (.mul (.lit 2) (.var "pp"))) (.var "wfr")) 103,   -- 99
      .choose "pp" (.add (.var "wfr") (.lit 1)),   -- 100
      .choose "sq" (.add (.var "wfr") (.lit 1)),   -- 101
      .jmp 99,   -- 102
      .assign "wfr" (.var "sq"),   -- 103
      .store (Ref.at "ws_p" (.var "ws")) (.var "pp"),   -- 104
      .jmp 106,   -- 105
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 129,   -- 106
      .load "pd" (Ref.at "isdir" (.var "cur")),   -- 107
      .br (.and (.ne (.var "wfdir") (.lit 0)) (.eq (.var "pd") (.lit 0))) 111,   -- 108
      .assign "nd" (.lit 1),   -- 109
      .jmp 112,   -- 110
      .assign "nd" (.lit 0),   -- 111
      .br (.ne (.var "nd") (.lit 0)) 125,   -- 112
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 113
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 114
      .br (.ne (.var "sn") (.var "ov")) 119,   -- 115
      .assign "ov" (.var "sn"),   -- 116
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 117
      .jmp 115,   -- 118
      .br (.eq (.var "ov") (.lit 1)) 122,   -- 119
      .prim "vnode_release(cur)",   -- 120
      .jmp 122,   -- 121
      .assign "r" (.sym "ERR(ENOTDIR)" 20),   -- 122
      .jmp 467,   -- 123
      .jmp 128,   -- 124
      .assign "w" (.var "cur"),   -- 125
      .assign "r" (.lit 0),   -- 126
      .jmp 467,   -- 127
      .jmp 138,   -- 128
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 129
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 130
      .br (.ne (.var "sn") (.var "ov")) 135,   -- 131
      .assign "ov" (.var "sn"),   -- 132
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 133
      .jmp 131,   -- 134
      .br (.eq (.var "ov") (.lit 1)) 138,   -- 135
      .prim "vnode_release(lnk)",   -- 136
      .jmp 138,   -- 137
      .jmp 466,   -- 138
      .br (.eq (.var "wk") (.sym "PATH_TOOLONG" 1)) 152,   -- 139
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 140
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 141
      .br (.ne (.var "sn") (.var "ov")) 146,   -- 142
      .assign "ov" (.var "sn"),   -- 143
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 144
      .jmp 142,   -- 145
      .br (.eq (.var "ov") (.lit 1)) 149,   -- 146
      .prim "vnode_release(cur)",   -- 147
      .jmp 149,   -- 148
      .assign "r" (.sym "ERR(ENAMETOOLONG)" 36),   -- 149
      .jmp 467,   -- 150
      .jmp 152,   -- 151
      .br (.eq (.var "wk") (.sym "PATH_NOTDIR" 2)) 165,   -- 152
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 153
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 154
      .br (.ne (.var "sn") (.var "ov")) 159,   -- 155
      .assign "ov" (.var "sn"),   -- 156
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 157
      .jmp 155,   -- 158
      .br (.eq (.var "ov") (.lit 1)) 162,   -- 159
      .prim "vnode_release(cur)",   -- 160
      .jmp 162,   -- 161
      .assign "r" (.sym "ERR(ENOTDIR)" 20),   -- 162
      .jmp 467,   -- 163
      .jmp 165,   -- 164
      .assign "dir" (.var "cur"),   -- 165
      .fetchAdd "_" (Ref.at "vcnt" (.var "dir")) (.lit 1),   -- 166
      .assign "nl0" (.var "nl"),   -- 167
      .load "name" (Ref.at "ws_comp" (.var "ws")),   -- 168
      .load "len" (Ref.at "ws_len" (.var "ws")),   -- 169
      .load "pd" (Ref.at "isdir" (.var "dir")),   -- 170
      .br (.eq (.var "pd") (.lit 0)) 175,   -- 171
      .assign "sk" (.sym "STEP_NOTDIR" 0),   -- 172
      .jmp 196,   -- 173
      .jmp 175,   -- 174
      .br (.eq (.var "len") (.lit 1)) 182,   -- 175
      .load "pb" (Ref.at "pbyte" (.var "name")),   -- 176
      .br (.eq (.var "pb") (.sym "'.'" 46)) 181,   -- 177
      .assign "sk" (.sym "STEP_SELF" 1),   -- 178
      .jmp 196,   -- 179
      .jmp 181,   -- 180
      .jmp 182,   -- 181
      .br (.eq (.var "len") (.lit 2)) 195,   -- 182
      .load "pb" (Ref.at "pbyte" (.var "name")),   -- 183
      .br (.eq (.var "pb") (.sym "'.'" 46)) 194,   -- 184
      .load "pb" (Ref.at "pbyte" (.add (.var "name") (.lit 1))),   -- 185
      .br (.eq (.var "pb") (.sym "'.'" 46)) 193,   -- 186
      .br (.eq (.var "dir") (.var "root")) 190,   -- 187
      .assign "sk" (.sym "STEP_SELF" 1),   -- 188
      .jmp 191,   -- 189
      .assign "sk" (.sym "STEP_UP" 2),   -- 190
      .jmp 196,   -- 191
      .jmp 193,   -- 192
      .jmp 194,   -- 193
      .jmp 195,   -- 194
      .assign "sk" (.sym "STEP_DOWN" 3),   -- 195
      .br (.eq (.var "sk") (.sym "STEP_NOTDIR" 0)) 209,   -- 196
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 197
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 198
      .br (.ne (.var "sn") (.var "ov")) 203,   -- 199
      .assign "ov" (.var "sn"),   -- 200
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 201
      .jmp 199,   -- 202
      .br (.eq (.var "ov") (.lit 1)) 206,   -- 203
      .prim "vnode_release(dir)",   -- 204
      .jmp 206,   -- 205
      .assign "r" (.sym "ERR(ENOTDIR)" 20),   -- 206
      .jmp 359,   -- 207
      .jmp 209,   -- 208
      .br (.eq (.var "sk") (.sym "STEP_SELF" 1)) 214,   -- 209
      .assign "w" (.var "dir"),   -- 210
      .assign "r" (.lit 0),   -- 211
      .jmp 359,   -- 212
      .jmp 214,   -- 213
      .br (.eq (.var "sk") (.sym "STEP_UP" 2)) 264,   -- 214
      .load "m" (Ref.at "vmnt" (.var "dir")),   -- 215
      .br (.ne (.var "m") (.sym "NULL" 0)) 222,   -- 216
      .load "x" (Ref.at "mroot" (.var "m")),   -- 217
      .br (.ne (.var "x") (.var "dir")) 221,   -- 218
      .assign "m" (.sym "NULL" 0),   -- 219
      .jmp 221,   -- 220
      .jmp 222,   -- 221
      .br (.ne (.var "m") (.sym "NULL" 0)) 263,   -- 222
      .assign "l" (.lit 0),   -- 223
      .assign "me" .cpu,   -- 224
      .load "self" (Ref.at "current" (.var "me")),   -- 225
      .br .tt 232,   -- 226
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 227
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 231,   -- 228
      .jmp 232,   -- 229
      .jmp 231,   -- 230
      .jmp 226,   -- 231
      .assign "x" (.sym "NULL" 0),   -- 232
      .load "r0" (Ref.at "mroot" (.var "m")),   -- 233
      .br (.eq (.var "r0") (.var "dir")) 240,   -- 234
      .load "x" (Ref.at "mcov" (.var "m")),   -- 235
      .br (.ne (.var "x") (.sym "NULL" 0)) 239,   -- 236
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 237
      .jmp 239,   -- 238
      .jmp 240,   -- 239
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 240
      .assign "c" (.var "x"),   -- 241
      .br (.ne (.var "c") (.sym "NULL" 0)) 261,   -- 242
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 243
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 244
      .br (.ne (.var "sn") (.var "ov")) 249,   -- 245
      .assign "ov" (.var "sn"),   -- 246
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 247
      .jmp 245,   -- 248
      .br (.eq (.var "ov") (.lit 1)) 252,   -- 249
      .prim "vnode_release(dir)",   -- 250
      .jmp 252,   -- 251
      .assign "dir" (.var "c"),   -- 252
      .load "m" (Ref.at "vmnt" (.var "dir")),   -- 253
      .br (.ne (.var "m") (.sym "NULL" 0)) 260,   -- 254
      .load "x" (Ref.at "mroot" (.var "m")),   -- 255
      .br (.ne (.var "x") (.var "dir")) 259,   -- 256
      .assign "m" (.sym "NULL" 0),   -- 257
      .jmp 259,   -- 258
      .jmp 260,   -- 259
      .jmp 262,   -- 260
      .assign "m" (.sym "NULL" 0),   -- 261
      .jmp 222,   -- 262
      .jmp 264,   -- 263
      .assign "ok" (.lit 0),   -- 264
      .br (.eq (.var "len") (.lit 2)) 272,   -- 265
      .load "a" (Ref.at "pbyte" (.var "name")),   -- 266
      .load "b" (Ref.at "pbyte" (.add (.var "name") (.lit 1))),   -- 267
      .br (.and (.eq (.var "a") (.sym "'.'" 46)) (.eq (.var "b") (.sym "'.'" 46))) 271,   -- 268
      .assign "ok" (.lit 1),   -- 269
      .jmp 271,   -- 270
      .jmp 272,   -- 271
      .br (.ne (.var "ok") (.lit 0)) 278,   -- 272
      .load "w" (Ref.at "iparent" (.var "dir")),   -- 273
      .br (.eq (.var "w") (.sym "NULL" 0)) 277,   -- 274
      .assign "w" (.var "dir"),   -- 275
      .jmp 277,   -- 276
      .jmp 297,   -- 277
      .load "w" (Ref.at "ichild" (.var "dir")),   -- 278
      .br (.and (.ne (.var "w") (.sym "NULL" 0)) (.eq (.var "ok") (.lit 0))) 297,   -- 279
      .load "nl" (Ref.at "inlen" (.var "w")),   -- 280
      .br (.eq (.var "nl") (.var "len")) 293,   -- 281
      .assign "i" (.lit 0),   -- 282
      .assign "ok" (.lit 1),   -- 283
      .br (.and (.lt (.var "i") (.var "len")) (.ne (.var "ok") (.lit 0))) 292,   -- 284
      .load "a" (Ref.at "iname" (.add (.mul (.var "w") (.lit 256)) (.var "i"))),   -- 285
      .load "b" (Ref.at "pbyte" (.add (.var "name") (.var "i"))),   -- 286
      .br (.ne (.var "a") (.var "b")) 290,   -- 287
      .assign "ok" (.lit 0),   -- 288
      .jmp 291,   -- 289
      .assign "i" (.add (.var "i") (.lit 1)),   -- 290
      .jmp 284,   -- 291
      .jmp 293,   -- 292
      .br (.eq (.var "ok") (.lit 0)) 296,   -- 293
      .load "w" (Ref.at "inext" (.var "w")),   -- 294
      .jmp 296,   -- 295
      .jmp 279,   -- 296
      .br (.ne (.var "w") (.lit 0)) 301,   -- 297
      .fetchAdd "_" (Ref.at "vcnt" (.var "w")) (.lit 1),   -- 298
      .assign "r" (.lit 0),   -- 299
      .jmp 302,   -- 300
      .assign "r" (.sym "ERR(ENOENT)" 2),   -- 301
      .load "ov" (Ref.at "vcnt" (.var "dir")),   -- 302
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 303
      .br (.ne (.var "sn") (.var "ov")) 308,   -- 304
      .assign "ov" (.var "sn"),   -- 305
      .cas "sn" (Ref.at "vcnt" (.var "dir")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 306
      .jmp 304,   -- 307
      .br (.eq (.var "ov") (.lit 1)) 311,   -- 308
      .prim "vnode_release(dir)",   -- 309
      .jmp 311,   -- 310
      .br (.ne (.var "r") (.lit 0)) 314,   -- 311
      .jmp 359,   -- 312
      .jmp 314,   -- 313
      .assign "v" (.var "w"),   -- 314
      .assign "c" (.sym "NULL" 0),   -- 315
      .load "m" (Ref.scalar "mounts"),   -- 316
      .br (.ne (.var "m") (.sym "NULL" 0)) 320,   -- 317
      .load "c" (Ref.at "mcov" (.var "m")),   -- 318
      .jmp 320,   -- 319
      .br (.and (.ne (.var "m") (.sym "NULL" 0)) (.ne (.var "c") (.var "v"))) 326,   -- 320
      .load "m" (Ref.at "mnext" (.var "m")),   -- 321
      .br (.ne (.var "m") (.sym "NULL" 0)) 325,   -- 322
      .load "c" (Ref.at "mcov" (.var "m")),   -- 323
      .jmp 325,   -- 324
      .jmp 320,   -- 325
      .br (.ne (.var "m") (.sym "NULL" 0)) 359,   -- 326
      .assign "l" (.lit 0),   -- 327
      .assign "me" .cpu,   -- 328
      .load "self" (Ref.at "current" (.var "me")),   -- 329
      .br .tt 336,   -- 330
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 331
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 335,   -- 332
      .jmp 336,   -- 333
      .jmp 335,   -- 334
      .jmp 330,   -- 335
      .assign "x" (.sym "NULL" 0),   -- 336
      .load "c0" (Ref.at "mcov" (.var "m")),   -- 337
      .br (.eq (.var "c0") (.var "w")) 344,   -- 338
      .load "x" (Ref.at "mroot" (.var "m")),   -- 339
      .br (.ne (.var "x") (.sym "NULL" 0)) 343,   -- 340
      .fetchAdd "_" (Ref.at "vcnt" (.var "x")) (.lit 1),   -- 341
      .jmp 343,   -- 342
      .jmp 344,   -- 343
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 344
      .assign "c" (.var "x"),   -- 345
      .br (.ne (.var "c") (.sym "NULL" 0)) 358,   -- 346
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 347
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 348
      .br (.ne (.var "sn") (.var "ov")) 353,   -- 349
      .assign "ov" (.var "sn"),   -- 350
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 351
      .jmp 349,   -- 352
      .br (.eq (.var "ov") (.lit 1)) 356,   -- 353
      .prim "vnode_release(w)",   -- 354
      .jmp 356,   -- 355
      .assign "w" (.var "c"),   -- 356
      .jmp 358,   -- 357
      .jmp 359,   -- 358
      .assign "nl" (.var "nl0"),   -- 359
      .br (.ne (.var "r") (.lit 0)) 372,   -- 360
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 361
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 362
      .br (.ne (.var "sn") (.var "ov")) 367,   -- 363
      .assign "ov" (.var "sn"),   -- 364
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 365
      .jmp 363,   -- 366
      .br (.eq (.var "ov") (.lit 1)) 370,   -- 367
      .prim "vnode_release(cur)",   -- 368
      .jmp 370,   -- 369
      .jmp 467,   -- 370
      .jmp 372,   -- 371
      .load "pq" (Ref.at "ws_end" (.var "ws")),   -- 372
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 373
      .br (.and (.eq (.var "wk") (.sym "PATH_LAST" 3)) (.eq (.var "pb") (.sym "'/'" 47))) 377,   -- 374
      .assign "sl" (.lit 1),   -- 375
      .jmp 378,   -- 376
      .assign "sl" (.lit 0),   -- 377
      .br (.and (.ne (.var "wfdir") (.lit 0)) (.lt (.add (.var "wfd") (.lit 1)) (.var "wfdir"))) 381,   -- 378
      .assign "wfdir" (.lit 0),   -- 379
      .jmp 381,   -- 380
      .br (.and (.ne (.var "sl") (.lit 0)) (.eq (.var "wfdir") (.lit 0))) 384,   -- 381
      .assign "wfdir" (.add (.var "wfd") (.lit 1)),   -- 382
      .jmp 384,   -- 383
      .load "pl" (Ref.at "islnk" (.var "w")),   -- 384
      .br (.eq (.var "pl") (.lit 0)) 388,   -- 385
      .assign "fol" (.lit 0),   -- 386
      .jmp 395,   -- 387
      .br (.ne (.var "wk") (.sym "PATH_LAST" 3)) 391,   -- 388
      .assign "fol" (.lit 1),   -- 389
      .jmp 395,   -- 390
      .br (.or (.ne (.var "follow") (.lit 0)) (.or (.ne (.var "sl") (.lit 0)) (.ne (.var "wfd") (.lit 0)))) 394,   -- 391
      .assign "fol" (.lit 1),   -- 392
      .jmp 395,   -- 393
      .assign "fol" (.lit 0),   -- 394
      .br (.ne (.var "fol") (.lit 0)) 456,   -- 395
      .assign "nl" (.add (.var "nl") (.lit 1)),   -- 396
      .br (.lt (.sym "SYMLINK_MAX" 40) (.var "nl")) 419,   -- 397
      .load "ov" (Ref.at "vcnt" (.var "w")),   -- 398
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 399
      .br (.ne (.var "sn") (.var "ov")) 404,   -- 400
      .assign "ov" (.var "sn"),   -- 401
      .cas "sn" (Ref.at "vcnt" (.var "w")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 402
      .jmp 400,   -- 403
      .br (.eq (.var "ov") (.lit 1)) 407,   -- 404
      .prim "vnode_release(w)",   -- 405
      .jmp 407,   -- 406
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 407
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 408
      .br (.ne (.var "sn") (.var "ov")) 413,   -- 409
      .assign "ov" (.var "sn"),   -- 410
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 411
      .jmp 409,   -- 412
      .br (.eq (.var "ov") (.lit 1)) 416,   -- 413
      .prim "vnode_release(cur)",   -- 414
      .jmp 416,   -- 415
      .assign "r" (.sym "ERR(ELOOP)" 40),   -- 416
      .jmp 467,   -- 417
      .jmp 419,   -- 418
      .br (.lt (.lit 39) (.var "wfd")) 421,   -- 419
      .jmp 419,   -- 420
      .load "pp" (Ref.at "ws_p" (.var "ws")),   -- 421
      .assign "wfr" (.add (.mul (.add (.var "wfr") (.var "pp")) (.add (.add (.var "wfr") (.var "pp")) (.lit 1))) (.mul (.lit 2) (.var "pp"))),   -- 422
      .assign "wfl" (.add (.mul (.add (.var "wfl") (.var "w")) (.add (.add (.var "wfl") (.var "w")) (.lit 1))) (.mul (.lit 2) (.var "w"))),   -- 423
      .assign "wfd" (.add (.var "wfd") (.lit 1)),   -- 424
      .load "path" (Ref.at "vlink" (.var "w")),   -- 425
      .store (Ref.at "ws_comp" (.var "ws")) (.var "path"),   -- 426
      .store (Ref.at "ws_len" (.var "ws")) (.lit 0),   -- 427
      .store (Ref.at "ws_end" (.var "ws")) (.var "path"),   -- 428
      .assign "pq" (.var "path"),   -- 429
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 430
      .br (.ne (.var "pb") (.sym "'/'" 47)) 436,   -- 431
      .store (Ref.at "ws_p" (.var "ws")) (.var "pq"),   -- 432
      .assign "wk" (.lit 0),   -- 433
      .jmp 442,   -- 434
      .jmp 436,   -- 435
      .br (.eq (.var "pb") (.sym "'/'" 47)) 440,   -- 436
      .assign "pq" (.add (.var "pq") (.lit 1)),   -- 437
      .load "pb" (Ref.at "pbyte" (.var "pq")),   -- 438
      .jmp 436,   -- 439
      .store (Ref.at "ws_p" (.var "ws")) (.var "pq"),   -- 440
      .assign "wk" (.lit 1),   -- 441
      .br (.ne (.var "wk") (.lit 0)) 455,   -- 442
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 443
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 444
      .br (.ne (.var "sn") (.var "ov")) 449,   -- 445
      .assign "ov" (.var "sn"),   -- 446
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 447
      .jmp 445,   -- 448
      .br (.eq (.var "ov") (.lit 1)) 452,   -- 449
      .prim "vnode_release(cur)",   -- 450
      .jmp 452,   -- 451
      .fetchAdd "_" (Ref.at "vcnt" (.var "root")) (.lit 1),   -- 452
      .assign "cur" (.var "root"),   -- 453
      .jmp 455,   -- 454
      .jmp 466,   -- 455
      .load "ov" (Ref.at "vcnt" (.var "cur")),   -- 456
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 457
      .br (.ne (.var "sn") (.var "ov")) 462,   -- 458
      .assign "ov" (.var "sn"),   -- 459
      .cas "sn" (Ref.at "vcnt" (.var "cur")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 460
      .jmp 458,   -- 461
      .br (.eq (.var "ov") (.lit 1)) 465,   -- 462
      .prim "vnode_release(cur)",   -- 463
      .jmp 465,   -- 464
      .assign "cur" (.var "w"),   -- 465
      .jmp 35,   -- 466
      .br .tt 492,   -- 467
      .br (.eq (.var "wfd") (.lit 0)) 471,   -- 468
      .assign "lnk" (.sym "NULL" 0),   -- 469
      .jmp 479,   -- 470
      .assign "wfd" (.sub (.var "wfd") (.lit 1)),   -- 471
      .choose "lnk" (.add (.var "wfl") (.lit 1)),   -- 472
      .choose "sq" (.add (.var "wfl") (.lit 1)),   -- 473
      .br (.ne (.add (.mul (.add (.var "sq") (.var "lnk")) (.add (.add (.var "sq") (.var "lnk")) (.lit 1))) (.mul (.lit 2) (.var "lnk"))) (.var "wfl")) 478,   -- 474
      .choose "lnk" (.add (.var "wfl") (.lit 1)),   -- 475
      .choose "sq" (.add (.var "wfl") (.lit 1)),   -- 476
      .jmp 474,   -- 477
      .assign "wfl" (.var "sq"),   -- 478
      .br (.eq (.var "lnk") (.sym "NULL" 0)) 482,   -- 479
      .jmp 492,   -- 480
      .jmp 482,   -- 481
      .load "ov" (Ref.at "vcnt" (.var "lnk")),   -- 482
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 483
      .br (.ne (.var "sn") (.var "ov")) 488,   -- 484
      .assign "ov" (.var "sn"),   -- 485
      .cas "sn" (Ref.at "vcnt" (.var "lnk")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 486
      .jmp 484,   -- 487
      .br (.eq (.var "ov") (.lit 1)) 491,   -- 488
      .prim "vnode_release(lnk)",   -- 489
      .jmp 491,   -- 490
      .jmp 467   -- 491
    ]
set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide +kernel

end Files.Walk
