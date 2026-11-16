-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk
import files.walk_text

/-!
# files/walk_j.lean

What is true of a CPU at each pc of files/walk.lean's program: the
invariant of files/walk_inv.lean, one predicate per pc (`Jp`), of the
CPU's locals and its walk state's four words.

* `Env`: memory nobody writes (the texts, the vnodes' modes and
  links, the mount table, the tree), three answers: the filesystem's
  lookup (`lk`), which mount a vnode is the root of (`ra`) and which
  covers it (`cv`), and each link's text as a list (`lt`).
  files/walk_inv.lean takes the answers to be files/ifs.lean's and
  files/mtab.lean's functions of that memory, the ones the bodies in
  the program compute, and `lt v` to be the string at `vlink v`.
  `Env.W` is the files/naming.lean world they make.
* `Kc`: one call's constants: the caller's root, where it starts, the
  path and its text, the address of its walk state, whether it
  follows a last link, `A`, what files/naming.lean's walk says the
  path names, whether the walk is to the parent (`par`: `want_last`
  zero) and `tl`, the text such a walk hands out. The walk is
  `walkZ`: `walkL` when `par` is false (`walkZ_false`), and with the
  arm for the path's last component when it is true.
* `Gh`: one turn of the walk's loop: where it stood (`cur`), the text
  that remained at the cursor (`rem`) and its address (`p`), the open
  frames (`stk`: for each, the text that remained below, its address
  and the link whose text is read above it), the links followed
  (`nl`) and `wf->dir` (`dir`). Every predicate in the turn is a
  function of these: the component (`wd`), the kind of step it is
  (`SK`), the directory the lookup is in (`Dd`), the step's answer
  (`ST`). The same record, with `rem` a whole text and `p` where it
  begins, stands for a text about to be begun (`Be`, `Bq`): the path
  at the walk's start, a link's target at each push.
* `Fw`: the frames in the CPU's locals are `stk`: their count, the two
  columns (files/walk.lean's `enc`), each frame's text a string in
  memory and its link not NULL, and no more frames than links
  followed, no more of those than SYMLINK_MAX.
* `Post`: at the walk's end, `r` and `w` are `A`.

The table between the two marks is written by files/walk_regen.py.
A pc inside a reader of the text, or that nothing reaches, is False
here: files/walk_inv.lean says of a CPU in a reader that it is running
it alone (files/alone.lean).
-/

set_option warningAsError true

namespace Files.Walk
open Model Files.Naming

structure Env where
  g0 : Store
  lk : Nat → List Nat → Nat
  ra : Nat → Nat
  cv : Nat → Nat
  lt : Nat → List Nat

def Env.W (E : Env) : World where
  isdir v := E.g0 "isdir" v != 0
  child d nm := if E.lk d nm = 0 then .error (.fs 2) else .ok (E.lk d nm)
  link v := if E.g0 "islnk" v ≠ 0 then some (E.lt v) else none
  isroot v := E.ra v != 0
  up v := if E.ra v ≠ 0 ∧ E.g0 "mcov" (E.ra v) ≠ 0 then some (E.g0 "mcov" (E.ra v)) else none
  down v := if E.cv v ≠ 0 ∧ E.g0 "mroot" (E.cv v) ≠ 0 then some (E.g0 "mroot" (E.cv v)) else none

structure Kc where
  root : Nat
  start : Nat
  path : Nat
  X : Nat
  s : List Nat
  follow : Bool
  A : Res
  /-- The walk is to the parent (`want_last` zero). -/
  par : Bool
  /-- The text it hands out, from the path's last component on. -/
  tl : List Nat
  /-- The table is the world's for the whole walk: a reader's answer
  is the world's as it returns (files/walk_inv.lean). Where it is
  not (files/walk_env.lean), an answer that names a record says
  nothing of the world until the crossing has looked again. -/
  fix : Bool

/-- An open frame: the text that remains below, where it is, and the
link whose text is read above it. -/
structure Fr where
  text : List Nat
  addr : Nat
  link : Nat

structure Gh where
  cur : Nat
  rem : List Nat
  p : Nat
  stk : List Fr
  nl : Nat
  dir : Nat

def Gh.wd (G : Gh) : List Nat := word G.rem
def Gh.aw (G : Gh) : List Nat := afterWord G.rem
def Gh.rest (G : Gh) : List Nat := skip (afterWord G.rem)
def Gh.texts (G : Gh) : List (List Nat) := G.stk.map Fr.text
/-- `wf->dir` after `walk_link`. -/
def Gh.da (G : Gh) : Nat := dirAfter G.rem G.texts G.dir

abbrev L := String → Nat

/-- The locals nothing assigns. -/
def Fx (K : Kc) (l : L) : Prop :=
  l "root" = K.root ∧ l "start" = K.start ∧ l "ws" = K.X ∧ (K.par = true ↔ l "want_last" = 0) ∧
  (K.follow = true ↔ l "follow" ≠ 0)

/-- The errors' numbers. -/
def code : Err → Nat
  | .notdir => 20
  | .toolong => 36
  | .loop => 40
  | .fs e => e

def Post (K : Kc) (l : L) : Prop :=
  match K.A with
  | .ok v => l "r" = 0 ∧ l "w" = v
  | .error e => l "r" = code e

/-- The frames' texts and links, and the bounds. -/
def Fs (E : Env) (G : Gh) : Prop :=
  (∀ f ∈ G.stk, Str E.g0 f.addr f.text ∧ f.link ≠ 0) ∧ G.stk.length ≤ G.nl ∧ G.nl ≤ 40

/-- The frames in the locals. -/
def Fw (E : Env) (G : Gh) (l : L) : Prop :=
  l "wfd" = G.stk.length ∧ l "wfr" = enc (G.stk.map Fr.addr) ∧ l "wfl" = enc (G.stk.map Fr.link) ∧ Fs E G

/-- The turn's fact: the text at its cursor, and the loop from there
is the answer. -/
def It (E : Env) (K : Kc) (G : Gh) : Prop :=
  Str E.g0 G.p G.rem ∧ walkZ K.par E.W K.root K.follow G.cur G.rem G.texts G.nl G.dir = (K.A, K.tl)

/-- A text about to be begun: the loop from past its leading slashes,
at the root if it has any, is the answer. -/
def Ia (E : Env) (K : Kc) (G : Gh) : Prop :=
  walkZ K.par E.W K.root K.follow (if G.rem.head? = some 47 then K.root else G.cur) (skip G.rem) G.texts G.nl
    G.dir = (K.A, K.tl)

/-- The directory the lookup is in: up out of a mount for "..". -/
def Dd (E : Env) (G : Gh) : Nat :=
  if G.wd = DOTDOT ∧ E.W.isroot G.cur = true then (E.W.up G.cur).getD G.cur else G.cur

def ST (E : Env) (K : Kc) (G : Gh) : Res := stepL E.W K.root G.cur G.wd

def SK (E : Env) (K : Kc) (G : Gh) : Nat :=
  if E.g0 "isdir" G.cur = 0 then 0
  else if G.wd = DOT then 1
  else if G.wd = DOTDOT then (if G.cur = K.root then 1 else 2)
  else 3

/-- Whether a slash comes after a component that is its text's last. -/
def SL (G : Gh) : Nat := if G.rest = [] ∧ G.aw ≠ [] then 1 else 0

/-- `walk_link`'s answer for what the step found. -/
def FOL (E : Env) (K : Kc) (G : Gh) (w : Nat) : Nat :=
  if E.g0 "islnk" w ≠ 0 ∧ followsAt K.follow G.rem G.texts then 1 else 0

/-- What every pc of a turn has but the frames' `dir` and the count. -/
def Hd (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Fx K l ∧ l "cur" = G.cur ∧ It E K G ∧ Fw E G l

def Hc (E : Env) (K : Kc) (G : Gh) (l : L) : Prop := Hd E K G l ∧ l "wfdir" = G.dir

/-- Before `path_begin`: of the path, and of a link's text. -/
def Be (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Fx K l ∧ l "cur" = G.cur ∧ Fw E G l ∧ l "wfdir" = G.dir ∧ l "nl" = G.nl ∧ l "path" = G.p ∧
  Str E.g0 G.p G.rem ∧ Ia E K G

/-- After it. -/
def Bq (E : Env) (K : Kc) (G : Gh) (l : L) (P : Nat) : Prop :=
  Fx K l ∧ Fw E G l ∧ l "wfdir" = G.dir ∧ l "nl" = G.nl ∧ Str E.g0 P (skip G.rem) ∧ Ia E K G

def B18 (E : Env) (K : Kc) (G : Gh) (l : L) (P : Nat) : Prop :=
  Bq E K G l P ∧ l "cur" = G.cur ∧
  ((l "wk" = 0 ∧ G.rem.head? ≠ some 47) ∨ (l "wk" = 1 ∧ G.rem.head? = some 47))

def B19 (E : Env) (K : Kc) (G : Gh) (l : L) (P : Nat) : Prop := Bq E K G l P ∧ G.rem.head? = some 47

/-- The loop's head. -/
def H31 (E : Env) (K : Kc) (G : Gh) (l : L) (P : Nat) : Prop :=
  Hc E K G l ∧ l "nl" = G.nl ∧ P = G.p

/-- A component at the cursor that the walk steps by: not the path's
last on a walk to the parent. -/
def Rn (K : Kc) (G : Gh) : Prop := G.rem ≠ [] ∧ ¬ (K.par = true ∧ G.stk = [] ∧ G.rest = [])

/-- The walk to the parent at the path's last component, in a
directory: the walk's end. -/
def Tm (E : Env) (K : Kc) (G : Gh) : Prop :=
  G.rem ≠ [] ∧ ¬ 255 < G.wd.length ∧ K.par = true ∧ G.stk = [] ∧ G.rest = [] ∧ E.g0 "isdir" G.cur ≠ 0

/-- `path_component` found a component to step by. -/
def S0c (E : Env) (K : Kc) (G : Gh) (wk P C N En : Nat) : Prop :=
  Rn K G ∧ ¬ 255 < G.wd.length ∧ wk = (if G.rest = [] then 3 else 4) ∧ C = G.p ∧ N = G.wd.length ∧
  En = G.p + G.wd.length ∧ Str E.g0 P G.rest

/-- After `path_component`. -/
def K80 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Hc E K G l ∧ l "nl" = G.nl ∧
  (((G.rem = [] ∨ Tm E K G) ∧ l "wk" = 0) ∨
   (G.rem ≠ [] ∧ ((l "wk" = 1 ∧ K.A = .error .toolong) ∨ (l "wk" = 2 ∧ K.A = .error .notdir))) ∨
   S0c E K G (l "wk") P C N En)

/-- At a text's end, or where a walk to the parent ends. -/
def Ek (E : Env) (K : Kc) (G : Gh) (l : L) : Prop := Hc E K G l ∧ l "nl" = G.nl ∧ (G.rem = [] ∨ Tm E K G)

/-- At a text's end, a frame open: its closing. `wfd` is already
one less. -/
def Ep (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Fx K l ∧ l "cur" = G.cur ∧ It E K G ∧ G.rem = [] ∧ G.stk ≠ [] ∧ Fs E G ∧ l "wfd" + 1 = G.stk.length ∧
  l "wfdir" = G.dir ∧ l "nl" = G.nl

def Ep1 (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Ep E K G l ∧ l "wfr" = enc (G.stk.map Fr.addr) ∧ l "wfl" = enc (G.stk.map Fr.link)

/-- The link is out of its column. -/
def Eq1 (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Ep E K G l ∧ l "wfr" = enc (G.stk.map Fr.addr) ∧
  ∃ f tl, G.stk = f :: tl ∧ l "lnk" = f.link ∧ l "wfl" = enc (tl.map Fr.link)

/-- And where the text below goes on. -/
def Eq2 (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Ep E K G l ∧
  ∃ f tl, G.stk = f :: tl ∧ l "lnk" = f.link ∧ l "wfl" = enc (tl.map Fr.link) ∧ l "pp" = f.addr ∧
    l "wfr" = enc (tl.map Fr.addr)

/-- No frame open at the path's end, or one just closed. -/
def E96 (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  (Ek E K G l ∧ G.stk = [] ∧ l "lnk" = 0) ∨ Eq1 E K G l

def E106 (E : Env) (K : Kc) (G : Gh) (l : L) (P : Nat) : Prop :=
  (Ek E K G l ∧ G.stk = [] ∧ l "lnk" = 0) ∨ (H31 E K G l P ∧ l "lnk" ≠ 0)

/-- `walk_wants_dir` has answered. -/
def E112 (K : Kc) (G : Gh) (l : L) : Prop :=
  Fx K l ∧ l "cur" = G.cur ∧ ((l "nd" ≠ 0 ∧ K.A = .error .notdir) ∨ (l "nd" = 0 ∧ K.A = .ok G.cur))

/-- The frame closed: the turn that goes on below it. -/
def popG (G : Gh) : Gh :=
  match G.stk with
  | [] => G
  | f :: tl => ⟨G.cur, f.text, f.addr, tl, G.nl, G.dir⟩

/-- Before the step: the count is the walk's own still. -/
def Sp (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Hc E K G l ∧ S0c E K G (l "wk") P C N En ∧ l "nl" = G.nl

/-- In the step: the count is saved over the callee's locals. -/
def Sc (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Hc E K G l ∧ S0c E K G (l "wk") P C N En ∧ l "nl0" = G.nl

def Sn (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sc E K G l P C N En ∧ l "name" = G.p ∧ l "len" = G.wd.length

/-- In the climb. -/
def Uc (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sn E K G l P C N En ∧ E.g0 "isdir" G.cur ≠ 0 ∧ G.wd = DOTDOT ∧ G.cur ≠ K.root

def U161 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Uc E K G l P C N En ∧ l "dir" = G.cur ∧ l "m" = E.ra G.cur ∧ l "m" ≠ 0

/-- `mount_rooted_at` has answered, at either call: NULL is the
world's answer; a record's is not known to be until the crossing
looks again. -/
def U222 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Uc E K G l P C N En ∧
  ((l "dir" = G.cur ∧ (l "m" = 0 → E.ra G.cur = 0)) ∨ (l "dir" = Dd E G ∧ (l "m" ≠ 0 → E.ra (Dd E G) = 0))) ∧
  (K.fix = true → l "m" ≠ 0 → l "m" = E.ra (l "dir"))

/-- In `mount_up`, a record in hand, before the second look. -/
def Um (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Uc E K G l P C N En ∧ l "m" ≠ 0 ∧ (l "dir" = G.cur ∨ (l "dir" = Dd E G ∧ E.ra (Dd E G) = 0)) ∧
  (K.fix = true → l "m" = E.ra (l "dir"))

/-- The second look has read the record's root: the world's answer
is the record if it is still `dir`'s, and NULL if not. -/
def Ul (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Um E K G l P C N En ∧ l "x" = 0 ∧ E.ra (l "dir") = (if l "r0" = l "dir" then l "m" else 0)

/-- `mount_up`'s answer `y`: the record's covered word, or NULL of a
record that is no longer `dir`'s, which is then no mount's root. -/
def Ux (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) (y : Nat) : Prop :=
  (U161 E K G l P C N En ∧ y = E.g0 "mcov" (l "m")) ∨ (Uc E K G l P C N En ∧ l "dir" = Dd E G ∧ y = 0)

/-- The climb is over but for the loop's test. -/
def Uq (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Uc E K G l P C N En ∧ l "dir" = Dd E G ∧ (l "m" ≠ 0 → E.ra (Dd E G) = 0) ∧
  (K.fix = true → l "m" ≠ 0 → l "m" = E.ra (l "dir"))

/-- At the lookup. -/
def Lc (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sn E K G l P C N En ∧ E.g0 "isdir" G.cur ≠ 0 ∧ G.wd ≠ DOT ∧ ¬ (G.wd = DOTDOT ∧ G.cur = K.root)

def L183 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Lc E K G l P C N En ∧ l "w" = E.lk (Dd E G) G.wd

/-- At the mount over what was found. -/
def M201 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sc E K G l P C N En ∧ l "r" = 0 ∧ ST E K G = .ok ((E.W.down (l "w")).getD (l "w")) ∧ l "m" = E.cv (l "w")

/-- What was found, before the mount over it. -/
def Mb (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sc E K G l P C N En ∧ l "r" = 0 ∧ ST E K G = .ok ((E.W.down (l "w")).getD (l "w"))

/-- `mount_covering` has answered: NULL is the world's answer; a
record's is not known to be until the crossing looks again. -/
def M0 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Mb E K G l P C N En ∧ (l "m" = 0 → E.cv (l "w") = 0) ∧ (K.fix = true → l "m" = E.cv (l "w"))

/-- In `mount_down`, a record in hand, before the second look. -/
def Mm (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Mb E K G l P C N En ∧ l "m" ≠ 0 ∧ (K.fix = true → l "m" = E.cv (l "w"))

/-- The second look has read the record's covered word. -/
def Ml (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Mm E K G l P C N En ∧ l "x" = 0 ∧ E.cv (l "w") = (if l "c0" = l "w" then l "m" else 0)

/-- `mount_down`'s answer `y`: the record's root, or NULL of a record
that no longer covers `w`, which nothing then covers. -/
def Mx (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) (y : Nat) : Prop :=
  (M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ y = E.g0 "mroot" (l "m")) ∨
  (Mb E K G l P C N En ∧ E.cv (l "w") = 0 ∧ y = 0)

/-- The step's answer. -/
def SD (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sc E K G l P C N En ∧
  ((ST E K G = .ok (l "w") ∧ l "r" = 0) ∨ ∃ e, ST E K G = .error e ∧ l "r" = code e ∧ l "r" ≠ 0)

/-- After a step that found `w`, in `walk_link`: the frames' `dir` is
on its way to `Gh.da`. -/
def Td (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Hd E K G l ∧ S0c E K G (l "wk") P C N En ∧ ST E K G = .ok (l "w") ∧ l "r" = 0 ∧ l "nl" = G.nl

/-- `wf->dir` after `walk_link`'s first test. -/
def D1 (G : Gh) : Nat := if G.dir ≠ 0 ∧ G.stk.length + 1 < G.dir then 0 else G.dir

def Tl (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Td E K G l P C N En ∧ l "sl" = SL G ∧ l "wfdir" = G.da

/-- `walk_link` has answered. -/
def Tf (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Td E K G l P C N En ∧ l "wfdir" = G.da ∧ l "fol" = FOL E K G (l "w")

/-- A link to follow, the count not yet raised (`Tg`) and raised. -/
def Te (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Hd E K G l ∧ S0c E K G (l "wk") P C N En ∧ ST E K G = .ok (l "w") ∧ l "r" = 0 ∧ l "wfdir" = G.da ∧
  E.g0 "islnk" (l "w") ≠ 0 ∧ followsAt K.follow G.rem G.texts

/-- The turn that begins a link's text: the frame for it open. -/
def pushG (E : Env) (G : Gh) (w P : Nat) : Gh :=
  ⟨G.cur, E.lt w, E.g0 "vlink" w, ⟨G.rest, P, w⟩ :: G.stk, G.nl + 1, G.da⟩

/-- In `walk_push`, of the turn `pushG` makes: the frame's values in
hand. -/
def Pc (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Fx K l ∧ l "cur" = G.cur ∧ Fs E G ∧ l "wfdir" = G.dir ∧ l "nl" = G.nl ∧ Str E.g0 G.p G.rem ∧ Ia E K G

/-- The columns as far as they are written: neither, the first, both. -/
def Pq0 (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Pc E K G l ∧ ∃ f tl, G.stk = f :: tl ∧ l "w" = f.link ∧ l "pp" = f.addr ∧ G.p = E.g0 "vlink" f.link ∧
    l "wfd" = tl.length ∧ l "wfr" = enc (tl.map Fr.addr) ∧ l "wfl" = enc (tl.map Fr.link)

def Pq1 (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Pc E K G l ∧ ∃ f tl, G.stk = f :: tl ∧ l "w" = f.link ∧ G.p = E.g0 "vlink" f.link ∧
    l "wfd" = tl.length ∧ l "wfr" = enc (G.stk.map Fr.addr) ∧ l "wfl" = enc (tl.map Fr.link)

def Pq2 (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Pc E K G l ∧ ∃ f tl, G.stk = f :: tl ∧ l "w" = f.link ∧ G.p = E.g0 "vlink" f.link ∧
    l "wfd" = tl.length ∧ l "wfr" = enc (G.stk.map Fr.addr) ∧ l "wfl" = enc (G.stk.map Fr.link)

/-- The frame open; the link's text address still to load. -/
def Pr (E : Env) (K : Kc) (G : Gh) (l : L) : Prop :=
  Pc E K G l ∧ Fw E G l ∧ G.p = E.g0 "vlink" (l "w")

/-- No link to follow here: the walk goes on from what was found. -/
def N1 (E : Env) (K : Kc) (G : Gh) (l : L) (P : Nat) : Prop :=
  Fx K l ∧ Fw E G l ∧ l "wfdir" = G.da ∧ l "nl" = G.nl ∧ Str E.g0 P G.rest ∧
  walkZ K.par E.W K.root K.follow (l "w") G.rest G.texts G.nl G.da = (K.A, K.tl)

/-- The call's first instructions. -/
def I0 (K : Kc) (l : L) : Prop := Fx K l ∧ l "path" = K.path

/-- The predicate at a pc. -/
def Jp (E : Env) (K : Kc) (G : Gh) (pc : Nat) (l : L) (P C N En : Nat) : Prop :=
  match pc with
-- BEGIN TABLE
  | 0 => I0 K l
  | 1 => I0 K l ∧ l "wfd" = 0
  | 2 => I0 K l ∧ l "wfd" = 0 ∧ l "wfdir" = 0
  | 3 => I0 K l ∧ l "wfd" = 0 ∧ l "wfdir" = 0 ∧ l "wfr" = 0
  | 4 => I0 K l ∧ l "wfd" = 0 ∧ l "wfdir" = 0 ∧ l "wfr" = 0 ∧ l "wfl" = 0
  | 5 => I0 K l ∧ l "wfd" = 0 ∧ l "wfdir" = 0 ∧ l "wfr" = 0 ∧ l "wfl" = 0 ∧ l "cur" = K.start
  | 6 => Be E K G l
  | 22 => B18 E K G l P
  | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 => B19 E K G l P
  | 34 => B19 E K G l P ∧ l "cur" = K.root
  | 35 | 36 => H31 E K G l P
  | 84 => K80 E K G l P C N En
  | 85 => Ek E K G l
  | 86 => Ek E K G l ∧ G.stk = []
  | 87 => Ek E K G l ∧ G.stk = [] ∧ l "lnk" = 0
  | 88 => Ek E K G l ∧ G.stk ≠ []
  | 89 | 90 | 91 | 92 | 93 | 94 => Ep1 E K G l
  | 95 => Ep1 E K G l ∧ pair (l "sq") (l "lnk") = l "wfl"
  | 96 => E96 E K G l
  | 97 | 98 | 99 | 100 | 101 | 102 => Eq1 E K G l
  | 103 => Eq1 E K G l ∧ pair (l "sq") (l "pp") = l "wfr"
  | 104 => Eq2 E K G l
  | 105 => H31 E K G l P ∧ l "lnk" ≠ 0
  | 106 => E106 E K G l P
  | 107 => Ek E K G l ∧ G.stk = []
  | 108 => Ek E K G l ∧ G.stk = [] ∧ l "pd" = E.g0 "isdir" G.cur
  | 109 => Fx K l ∧ l "cur" = G.cur ∧ K.A = .error .notdir
  | 110 => Fx K l ∧ l "cur" = G.cur ∧ K.A = .error .notdir ∧ l "nd" = 1
  | 111 => Fx K l ∧ l "cur" = G.cur ∧ K.A = .ok G.cur
  | 112 => E112 K G l
  | 113 | 114 | 115 | 116 | 117 | 118 | 119 | 120 | 121 | 122 => Fx K l ∧ K.A = .error .notdir
  | 123 => Fx K l ∧ K.A = .error .notdir ∧ l "r" = 20
  | 125 => Fx K l ∧ l "cur" = G.cur ∧ K.A = .ok G.cur
  | 126 => Fx K l ∧ l "w" = G.cur ∧ K.A = .ok G.cur
  | 127 => Fx K l ∧ l "w" = G.cur ∧ K.A = .ok G.cur ∧ l "r" = 0
  | 129 | 130 | 131 | 132 | 133 | 134 | 135 | 136 | 137 | 138 => H31 E K G l P
  | 139 => K80 E K G l P C N En ∧ l "wk" ≠ 0
  | 140 | 141 | 142 | 143 | 144 | 145 | 146 | 147 | 148 | 149 => Fx K l ∧ K.A = .error .toolong
  | 150 => Fx K l ∧ K.A = .error .toolong ∧ l "r" = 36
  | 152 => K80 E K G l P C N En ∧ l "wk" ≠ 0 ∧ l "wk" ≠ 1
  | 153 | 154 | 155 | 156 | 157 | 158 | 159 | 160 | 161 | 162 => Fx K l ∧ K.A = .error .notdir
  | 163 => Fx K l ∧ K.A = .error .notdir ∧ l "r" = 20
  | 165 => Sp E K G l P C N En
  | 166 | 167 => Sp E K G l P C N En ∧ l "dir" = G.cur
  | 168 => Sc E K G l P C N En ∧ l "dir" = G.cur
  | 169 => Sc E K G l P C N En ∧ l "dir" = G.cur ∧ l "name" = G.p
  | 170 => Sn E K G l P C N En ∧ l "dir" = G.cur
  | 196 => Sn E K G l P C N En ∧ l "dir" = G.cur ∧ l "sk" = SK E K G
  | 197 | 198 | 199 | 200 | 201 | 202 | 203 | 204 | 205 | 206 => Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0
  | 207 => Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0 ∧ l "r" = 20
  | 209 => Sn E K G l P C N En ∧ l "dir" = G.cur ∧ l "sk" = SK E K G ∧ l "sk" ≠ 0
  | 210 => Sc E K G l P C N En ∧ l "dir" = G.cur ∧ ST E K G = .ok G.cur
  | 211 => Sc E K G l P C N En ∧ l "w" = G.cur ∧ ST E K G = .ok G.cur
  | 212 => Sc E K G l P C N En ∧ l "w" = G.cur ∧ ST E K G = .ok G.cur ∧ l "r" = 0
  | 214 => Sn E K G l P C N En ∧ l "dir" = G.cur ∧ l "sk" = SK E K G ∧ l "sk" ≠ 0 ∧ l "sk" ≠ 1
  | 215 => Uc E K G l P C N En ∧ l "dir" = G.cur
  | 222 => U222 E K G l P C N En
  | 223 | 224 | 225 | 226 | 227 | 228 | 229 | 230 | 231 | 232 => Um E K G l P C N En
  | 233 => Um E K G l P C N En ∧ l "x" = 0
  | 234 => Ul E K G l P C N En
  | 235 => U161 E K G l P C N En
  | 236 | 237 | 238 | 239 => U161 E K G l P C N En ∧ l "x" = E.g0 "mcov" (l "m")
  | 240 | 241 => Ux E K G l P C N En (l "x")
  | 242 => Ux E K G l P C N En (l "c")
  | 243 | 244 | 245 | 246 | 247 | 248 | 249 | 250 | 251 | 252 => U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0
  | 253 => Uc E K G l P C N En ∧ l "dir" = Dd E G ∧ E.ra (Dd E G) = 0
  | 260 => Uq E K G l P C N En
  | 261 => Ux E K G l P C N En (l "c") ∧ l "c" = 0
  | 262 => Uq E K G l P C N En
  | 263 => Uc E K G l P C N En ∧ l "dir" = Dd E G
  | 264 => Lc E K G l P C N En ∧ l "dir" = Dd E G
  | 297 => L183 E K G l P C N En
  | 298 | 299 => L183 E K G l P C N En ∧ l "w" ≠ 0
  | 300 => L183 E K G l P C N En ∧ l "w" ≠ 0 ∧ l "r" = 0
  | 301 => L183 E K G l P C N En ∧ l "w" = 0
  | 302 | 303 | 304 | 305 | 306 | 307 | 308 | 309 | 310 | 311 => L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 2))
  | 312 => L183 E K G l P C N En ∧ l "w" = 0 ∧ l "r" = 2
  | 314 => L183 E K G l P C N En ∧ l "w" ≠ 0 ∧ l "r" = 0
  | 315 => L183 E K G l P C N En ∧ l "w" ≠ 0 ∧ l "r" = 0 ∧ l "v" = l "w"
  | 326 => M0 E K G l P C N En
  | 327 | 328 | 329 | 330 | 331 | 332 | 333 | 334 | 335 | 336 => Mm E K G l P C N En
  | 337 => Mm E K G l P C N En ∧ l "x" = 0
  | 338 => Ml E K G l P C N En
  | 339 => M201 E K G l P C N En ∧ l "m" ≠ 0
  | 340 | 341 | 342 | 343 => M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "x" = E.g0 "mroot" (l "m")
  | 344 | 345 => Mx E K G l P C N En (l "x")
  | 346 => Mx E K G l P C N En (l "c")
  | 347 | 348 | 349 | 350 | 351 | 352 | 353 | 354 | 355 | 356 => M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0
  | 357 | 358 | 359 => SD E K G l P C N En
  | 360 => SD E K G l P C N En ∧ l "nl" = G.nl
  | 361 | 362 | 363 | 364 | 365 | 366 | 367 | 368 | 369 | 370 => Fx K l ∧ ∃ e, K.A = .error e ∧ l "r" = code e
  | 372 => Td E K G l P C N En ∧ l "wfdir" = G.dir
  | 373 => Td E K G l P C N En ∧ l "wfdir" = G.dir ∧ l "pq" = En
  | 374 => Td E K G l P C N En ∧ l "wfdir" = G.dir ∧ l "pb" = E.g0 "pbyte" (G.p + G.wd.length)
  | 375 => Td E K G l P C N En ∧ l "wfdir" = G.dir ∧ SL G = 1
  | 376 => Td E K G l P C N En ∧ l "wfdir" = G.dir ∧ l "sl" = SL G
  | 377 => Td E K G l P C N En ∧ l "wfdir" = G.dir ∧ SL G = 0
  | 378 => Td E K G l P C N En ∧ l "wfdir" = G.dir ∧ l "sl" = SL G
  | 379 => Td E K G l P C N En ∧ l "sl" = SL G ∧ D1 G = 0
  | 380 | 381 => Td E K G l P C N En ∧ l "sl" = SL G ∧ l "wfdir" = D1 G
  | 382 => Td E K G l P C N En ∧ l "sl" = SL G ∧ SL G ≠ 0 ∧ D1 G = 0
  | 383 | 384 => Tl E K G l P C N En
  | 385 => Tl E K G l P C N En ∧ l "pl" = E.g0 "islnk" (l "w")
  | 386 => Tl E K G l P C N En ∧ E.g0 "islnk" (l "w") = 0
  | 387 => Tf E K G l P C N En
  | 388 => Tl E K G l P C N En ∧ E.g0 "islnk" (l "w") ≠ 0
  | 389 => Tl E K G l P C N En ∧ E.g0 "islnk" (l "w") ≠ 0 ∧ l "wk" ≠ 3
  | 390 => Tf E K G l P C N En
  | 391 => Tl E K G l P C N En ∧ E.g0 "islnk" (l "w") ≠ 0 ∧ l "wk" = 3
  | 392 => Tl E K G l P C N En ∧ E.g0 "islnk" (l "w") ≠ 0 ∧ followsAt K.follow G.rem G.texts
  | 393 => Tf E K G l P C N En
  | 394 => Tl E K G l P C N En ∧ E.g0 "islnk" (l "w") ≠ 0 ∧ ¬ followsAt K.follow G.rem G.texts
  | 395 => Tf E K G l P C N En
  | 396 => Te E K G l P C N En ∧ l "nl" = G.nl
  | 397 => Te E K G l P C N En ∧ l "nl" = G.nl + 1
  | 398 | 399 | 400 | 401 | 402 | 403 | 404 | 405 | 406 | 407 | 408 | 409 | 410 | 411 | 412 | 413 | 414 | 415 | 416 => Fx K l ∧ K.A = .error .loop
  | 417 => Fx K l ∧ K.A = .error .loop ∧ l "r" = 40
  | 419 => Te E K G l P C N En ∧ l "nl" = G.nl + 1 ∧ G.nl < 40
  | 421 => Te E K G l P C N En ∧ l "nl" = G.nl + 1 ∧ G.nl < 40
  | 422 => Pq0 E K G l
  | 423 => Pq1 E K G l
  | 424 => Pq2 E K G l
  | 425 => Pr E K G l
  | 426 => Be E K G l
  | 442 => B18 E K G l P
  | 443 | 444 | 445 | 446 | 447 | 448 | 449 | 450 | 451 | 452 | 453 => B19 E K G l P
  | 454 => B19 E K G l P ∧ l "cur" = K.root
  | 455 => H31 E K G l P
  | 456 | 457 | 458 | 459 | 460 | 461 | 462 | 463 | 464 | 465 => N1 E K G l P
  | 466 => H31 E K G l P
  | 467 | 468 | 469 | 470 | 471 | 472 | 473 | 474 | 475 | 476 | 477 | 478 | 479 | 480 | 481 | 482 | 483 | 484 | 485 | 486 | 487 | 488 | 489 | 490 | 491 | 492 => Fx K l ∧ Post K l
  | _ => False
-- END TABLE

end Files.Walk
