-- Copyright 2026 Pebblebed Management Company, LLC.
import files.walk
import files.walk_text

/-!
# files/walk_j.lean

What is true of a CPU at each pc of files/walk.lean's program: the
invariant of files/walk_inv.lean, one predicate per pc (`Jp`), of the
CPU's locals and its walk state's four words.

* `Env`: memory nobody writes (the text, the directories' modes, the
  mount table) and three answers: the filesystem's lookup (`lk`), a
  choice in the program; which mount a vnode is the root of (`ra`)
  and which covers it (`cv`), which files/walk_inv.lean takes to be
  files/mtab.lean's functions of the table, the ones the readers'
  bodies in the program compute. `Env.W` is the files/naming.lean
  world they make.
* `Kc`: one call's constants: the caller's root, where it starts, the
  path and its text, the address of its walk state, and `A`, what
  files/naming.lean's `walkP` says the path names.
* `Gh`: one turn of the walk's loop: where it stood (`cur`), the text
  that remained (`rem`) and its address (`p`). Every predicate in the
  turn is a function of these: the component (`wd`), the kind of step
  it is (`SK`), the directory the lookup is in (`Dd`), the step's
  answer (`ST`).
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

def Env.W (E : Env) : World where
  isdir v := E.g0 "isdir" v != 0
  child d nm := if E.lk d nm = 0 then .error (.fs 1) else .ok (E.lk d nm)
  isroot v := E.ra v != 0
  up v := if E.ra v ≠ 0 ∧ E.g0 "mcov" (E.ra v) ≠ 0 then some (E.g0 "mcov" (E.ra v)) else none
  down v := if E.cv v ≠ 0 ∧ E.g0 "mroot" (E.cv v) ≠ 0 then some (E.g0 "mroot" (E.cv v)) else none

structure Kc where
  root : Nat
  start : Nat
  path : Nat
  X : Nat
  s : List Nat
  A : Res

structure Gh where
  cur : Nat
  rem : List Nat
  p : Nat

def Gh.wd (G : Gh) : List Nat := word G.rem
def Gh.aw (G : Gh) : List Nat := afterWord G.rem
def Gh.rest (G : Gh) : List Nat := skip (afterWord G.rem)

abbrev L := String → Nat

/-- The locals nothing assigns. -/
def Fx (K : Kc) (l : L) : Prop :=
  l "root" = K.root ∧ l "start" = K.start ∧ l "path" = K.path ∧ l "ws" = K.X ∧ l "want_last" ≠ 0

/-- The errors' numbers. -/
def code : Err → Nat
  | .notdir => 20
  | .toolong => 36
  | .fs e => e

def Post (K : Kc) (l : L) : Prop :=
  match K.A with
  | .ok v => l "r" = 0 ∧ l "w" = v
  | .error e => l "r" = code e

/-- The turn's fact: the text at its cursor, and the loop from there
is the answer. -/
def It (E : Env) (K : Kc) (G : Gh) : Prop := Str E.g0 G.p G.rem ∧ loopA E.W K.root G.cur G.rem = K.A

/-- The directory the lookup is in: up out of a mount for "..". -/
def Dd (E : Env) (G : Gh) : Nat :=
  if G.wd = DOTDOT ∧ E.W.isroot G.cur = true then (E.W.up G.cur).getD G.cur else G.cur

def ST (E : Env) (K : Kc) (G : Gh) : Res := stepL E.W K.root G.cur G.wd

def SK (E : Env) (K : Kc) (G : Gh) : Nat :=
  if E.g0 "isdir" G.cur = 0 then 0
  else if G.wd = DOT then 1
  else if G.wd = DOTDOT then (if G.cur = K.root then 1 else 2)
  else 3

/-- After `path_begin`. -/
def B18 (E : Env) (K : Kc) (l : L) (P : Nat) : Prop :=
  Fx K l ∧ l "cur" = K.start ∧ Str E.g0 P (skip K.s) ∧
  ((l "wk" = 0 ∧ K.s.head? ≠ some 47) ∨ (l "wk" = 1 ∧ K.s.head? = some 47))

def B19 (E : Env) (K : Kc) (l : L) (P : Nat) : Prop :=
  Fx K l ∧ Str E.g0 P (skip K.s) ∧ K.s.head? = some 47

/-- The loop's head. -/
def H31 (E : Env) (K : Kc) (G : Gh) (l : L) (P : Nat) : Prop :=
  Fx K l ∧ l "cur" = G.cur ∧ P = G.p ∧ It E K G

/-- `path_component` found a component to step by. -/
def S0c (E : Env) (G : Gh) (wk P C N En : Nat) : Prop :=
  G.rem ≠ [] ∧ ¬ 255 < G.wd.length ∧ wk = (if G.rest = [] then 3 else 4) ∧ C = G.p ∧ N = G.wd.length ∧
  En = G.p + G.wd.length ∧ Str E.g0 P G.rest

/-- After `path_component`. -/
def K80 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Fx K l ∧ l "cur" = G.cur ∧ It E K G ∧
  ((G.rem = [] ∧ l "wk" = 0) ∨
   (G.rem ≠ [] ∧ 255 < G.wd.length ∧ l "wk" = (if E.g0 "isdir" G.cur ≠ 0 then 1 else 2)) ∨
   S0c E G (l "wk") P C N En)

/-- In the step. -/
def Sc (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Fx K l ∧ It E K G ∧ S0c E G (l "wk") P C N En

def Sn (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sc E K G l P C N En ∧ l "name" = G.p ∧ l "len" = G.wd.length

/-- In the climb. -/
def Uc (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sn E K G l P C N En ∧ E.g0 "isdir" G.cur ≠ 0 ∧ G.wd = DOTDOT ∧ G.cur ≠ K.root

def U161 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Uc E K G l P C N En ∧ l "dir" = G.cur ∧ l "m" = E.ra G.cur ∧ l "m" ≠ 0

/-- At the lookup. -/
def Lc (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sn E K G l P C N En ∧ E.g0 "isdir" G.cur ≠ 0 ∧ G.wd ≠ DOT ∧ ¬ (G.wd = DOTDOT ∧ G.cur = K.root)

def L183 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Lc E K G l P C N En ∧ l "w" = E.lk (Dd E G) G.wd

/-- At the mount over what was found. -/
def M201 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sc E K G l P C N En ∧ l "r" = 0 ∧ ST E K G = .ok ((E.W.down (l "w")).getD (l "w")) ∧ l "m" = E.cv (l "w")

/-- The step's answer. -/
def SD (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sc E K G l P C N En ∧
  ((ST E K G = .ok (l "w") ∧ l "r" = 0) ∨ ∃ e, ST E K G = .error e ∧ l "r" = code e ∧ l "r" ≠ 0)

def T223 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  Sc E K G l P C N En ∧ ST E K G = .ok (l "w") ∧ l "r" = 0

def T231 (E : Env) (K : Kc) (G : Gh) (l : L) (P C N En : Nat) : Prop :=
  T223 E K G l P C N En ∧ G.rest = [] ∧
  l "nd" = (if G.aw ≠ [] ∧ E.g0 "isdir" (l "w") = 0 then 1 else 0)

/-- The predicate at a pc. -/
def Jp (E : Env) (K : Kc) (G : Gh) (pc : Nat) (l : L) (P C N En : Nat) : Prop :=
  match pc with
-- BEGIN TABLE
  | 0 | 1 => Fx K l
  | 2 => Fx K l ∧ l "cur" = K.start
  | 18 => B18 E K l P
  | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => B19 E K l P
  | 30 => B19 E K l P ∧ l "cur" = K.root
  | 31 | 32 => H31 E K G l P
  | 80 => K80 E K G l P C N En
  | 81 => Fx K l ∧ l "cur" = G.cur ∧ K.A = .ok G.cur
  | 82 => Fx K l ∧ l "w" = G.cur ∧ K.A = .ok G.cur
  | 83 => Fx K l ∧ l "w" = G.cur ∧ K.A = .ok G.cur ∧ l "r" = 0
  | 85 => K80 E K G l P C N En ∧ l "wk" ≠ 0
  | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 => Fx K l ∧ K.A = .error .toolong
  | 96 => Fx K l ∧ K.A = .error .toolong ∧ l "r" = 36
  | 98 => K80 E K G l P C N En ∧ l "wk" ≠ 0 ∧ l "wk" ≠ 1
  | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 => Fx K l ∧ K.A = .error .notdir
  | 109 => Fx K l ∧ K.A = .error .notdir ∧ l "r" = 20
  | 111 => Sc E K G l P C N En ∧ l "cur" = G.cur
  | 112 => Sc E K G l P C N En ∧ l "cur" = G.cur ∧ l "name" = G.p
  | 113 => Sn E K G l P C N En ∧ l "cur" = G.cur
  | 114 => Sn E K G l P C N En ∧ l "dir" = G.cur
  | 140 => Sn E K G l P C N En ∧ l "dir" = G.cur ∧ l "sk" = SK E K G
  | 141 | 142 | 143 | 144 | 145 | 146 | 147 | 148 | 149 | 150 => Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0
  | 151 => Sc E K G l P C N En ∧ E.g0 "isdir" G.cur = 0 ∧ l "r" = 20
  | 153 => Sn E K G l P C N En ∧ l "dir" = G.cur ∧ l "sk" = SK E K G ∧ l "sk" ≠ 0
  | 154 => Sc E K G l P C N En ∧ l "dir" = G.cur ∧ ST E K G = .ok G.cur
  | 155 => Sc E K G l P C N En ∧ l "w" = G.cur ∧ ST E K G = .ok G.cur
  | 156 => Sc E K G l P C N En ∧ l "w" = G.cur ∧ ST E K G = .ok G.cur ∧ l "r" = 0
  | 158 => Sn E K G l P C N En ∧ l "dir" = G.cur ∧ l "sk" = SK E K G ∧ l "sk" ≠ 0 ∧ l "sk" ≠ 1
  | 159 => Uc E K G l P C N En ∧ l "dir" = G.cur
  | 166 => Uc E K G l P C N En ∧ ((l "dir" = G.cur ∧ l "m" = E.ra G.cur) ∨ (l "dir" = Dd E G ∧ l "m" = 0))
  | 167 => U161 E K G l P C N En
  | 168 | 169 | 170 | 171 => U161 E K G l P C N En ∧ l "x" = E.g0 "mcov" (l "m")
  | 172 => U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m")
  | 173 | 174 | 175 | 176 | 177 | 178 | 179 | 180 | 181 | 182 => U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" ≠ 0
  | 183 => Uc E K G l P C N En ∧ l "dir" = Dd E G ∧ E.ra (Dd E G) = 0
  | 190 => Uc E K G l P C N En ∧ l "dir" = Dd E G ∧ l "m" = 0
  | 191 => U161 E K G l P C N En ∧ l "c" = E.g0 "mcov" (l "m") ∧ l "c" = 0
  | 192 => Uc E K G l P C N En ∧ l "dir" = Dd E G ∧ l "m" = 0
  | 193 => Uc E K G l P C N En ∧ l "dir" = Dd E G
  | 194 => Lc E K G l P C N En ∧ l "dir" = Dd E G
  | 195 => L183 E K G l P C N En
  | 196 | 197 => L183 E K G l P C N En ∧ l "w" ≠ 0
  | 198 => L183 E K G l P C N En ∧ l "w" ≠ 0 ∧ l "r" = 0
  | 199 => L183 E K G l P C N En ∧ l "w" = 0
  | 200 | 201 | 202 | 203 | 204 | 205 | 206 | 207 | 208 | 209 => L183 E K G l P C N En ∧ ((l "w" ≠ 0 ∧ l "r" = 0) ∨ (l "w" = 0 ∧ l "r" = 1))
  | 210 => L183 E K G l P C N En ∧ l "w" = 0 ∧ l "r" = 1
  | 212 => L183 E K G l P C N En ∧ l "w" ≠ 0 ∧ l "r" = 0
  | 224 => M201 E K G l P C N En
  | 225 => M201 E K G l P C N En ∧ l "m" ≠ 0
  | 226 | 227 | 228 | 229 => M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "x" = E.g0 "mroot" (l "m")
  | 230 => M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m")
  | 231 | 232 | 233 | 234 | 235 | 236 | 237 | 238 | 239 | 240 => M201 E K G l P C N En ∧ l "m" ≠ 0 ∧ l "c" = E.g0 "mroot" (l "m") ∧ l "c" ≠ 0
  | 241 | 242 | 243 => SD E K G l P C N En
  | 244 => Fx K l ∧ ∃ e, K.A = .error e ∧ l "r" = code e
  | 246 => T223 E K G l P C N En
  | 247 => T223 E K G l P C N En ∧ l "wk" = 3
  | 254 => T231 E K G l P C N En
  | 255 | 256 | 257 | 258 | 259 | 260 | 261 | 262 | 263 | 264 => Fx K l ∧ K.A = .error .notdir
  | 265 => Fx K l ∧ K.A = .error .notdir ∧ l "r" = 20
  | 267 => Fx K l ∧ K.A = .ok (l "w") ∧ l "r" = 0
  | 269 => T223 E K G l P C N En ∧ l "wk" = 4
  | 270 => Fx K l ∧ Str E.g0 P G.rest ∧ loopA E.W K.root (l "cur") G.rest = K.A
  | 271 => Fx K l ∧ Post K l
  | 213 => L183 E K G l P C N En ∧ l "w" ≠ 0 ∧ l "r" = 0 ∧ l "v" = l "w"
  | _ => False
-- END TABLE

end Files.Walk
