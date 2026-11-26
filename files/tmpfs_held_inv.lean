-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_held

/-!
# files/tmpfs_held_inv.lean

The invariant of files/tmpfs_held.lean's program, stated (PLAN.md,
x-tmpfs-held-emit; files/INVARIANTS.md, "A tmpfs's busy answer is a
count"). Definitions and the initial state;
files/tmpfs_held_step.lean proves it across a step and
files/tmpfs_held_thm.lean has the theorems.

## The shape

As proc/mm_inv.lean's (HACKING.md, recipe 17): everything that is
said of a shared word is an equation between the word and sums over
the CPUs of what each has of it, a role read off its pc and its
locals. The roles:

* of a node `x`: a reference to its vnode in the hand (`heldV`: in
  `hd`, in `hv`, to put in `pv`, had from a hand-out and not yet in
  `hv`, and the mount's own while its maker or its unmounter has
  it); a reference to the storage node in the hand (`ownH`: a
  lookup's, a maker's, an unlinked name's, a name's between its
  count and its record, a release's unit until its put, and what
  the teardown took off a node's names); a window in which the
  storage node is allocated with a count of zero (`win`: its
  allocation, and from the put that found one to the free);
* of the mount: a release in flight (`rel`: from the vnode's count
  down that found one to `held`'s count down); a hand-out between
  its add to `held` and its store of the count (`mid`); and the CPU
  that has the mount to itself (`spec`: its maker until the record
  is published; its unmounter from the record's unpublishing to the
  end of the teardown).

The clauses (`Inv`), for a node `x` that is not zero:

    vref   vcnt x = heldV, and one more for the root while the
           mount is published (the record's reference)
    unit   ocnt x = names x + ownH, and one more while vcnt x is
           not zero (the use's unit)
    live   with ocnt x zero, nlive x = win; else nlive x = 1 and
           win is zero

and for the mount:

    count  held = the nodes whose vcnt is not zero + rel + mid
    sole   spec is 1 while the mount is being made or torn down,
           else 0
    none   with no mount, held is zero and no node is allocated

and what a CPU keeps of words it alone holds still (`GlobOK`: by
its pc, `GlobPc`; with the mount to itself, `AloneOK`): its
`current`; the locks it holds; under the name lock, the names it
read (`nmS`) and a vnode's count read as zero (`zs`, `zs2`: under
the lock a zero stays zero); under the mount lock, the mount read
as published (`msON`); in busy, `held` read as 1 until the root's
count is read (`qH`) and both from a not-busy answer to the record's
unpublishing (`qA`); with the mount to itself, that every reference
to the root's vnode is in its own hands and every use counted in
`held` is its own (`alV`, `alH0`, `alH1`); in the teardown, that the
nodes behind its cursor are freed (`tdDone`, `tdCur`), the node at
it is allocated (`tdL`) and the names it took off it stay off
(`tdN`); making the mount, that the root's record is not allocated
until it allocates it (`mk0`).

Every clause of `LocPc`, `LinkOK`, `GlobPc` and `AloneOK` is `range of the pc → fact` or
a fact alone, one clause a line, and every role is a sum of
`(if condition then 1 else 0)`, one term a line (the teardown's
term is `tn`, the names it took off), so that
files/tmpfs_held_sim.py reads them from this text and runs them on
executions: a clause is run before it is proved, and the two
readings are of one text.
-/

set_option warningAsError true

namespace Files.TmpfsHeld
open Model

/-! ## Roles -/

/-- A reference to node `x`'s vnode in the hand. -/
def heldV (c : Cpu) (x : Nat) : Nat :=
  (if c.l "hd" = x ∧ c.pc ≠ 11 ∧ c.pc ≠ 86 then 1 else 0) +
  (if c.l "hv" = x ∧ c.pc ≠ 7 ∧ c.pc ≠ 87 ∧ c.pc ≠ 173 then 1 else 0) +
  (if c.l "pv" = x ∧ (c.pc ≤ 238 ∨ (c.pc = 239 ∧ c.l "sn" ≠ c.l "ov") ∨ c.pc = 240 ∨ c.pc = 241 ∨ (c.pc = 242 ∧ c.l "sn" ≠ c.l "ov") ∨ 264 ≤ c.pc) then 1 else 0) +
  (if c.l "ho" = x ∧ ((c.pc = 197 ∧ c.l "sn" = c.l "c") ∨ c.pc = 198 ∨ (c.l "got" ≠ 0 ∧ 194 ≤ c.pc ∧ c.pc ≤ 233) ∨ (c.l "got" = 0 ∧ 217 ≤ c.pc ∧ c.pc ≤ 233)) then 1 else 0) +
  (if c.l "hd" = x ∧ c.pc = 129 then 1 else 0) +
  (if x = 1 ∧ ((39 ≤ c.pc ∧ c.pc ≤ 41) ∨ c.pc = 43 ∨ c.pc = 60 ∨ c.pc = 161) then 1 else 0)

/-- A reference to storage node `x` in the hand. -/
def ownH (c : Cpu) (x : Nat) : Nat :=
  (if c.l "x" = x ∧ (c.pc = 80 ∨ c.pc = 105 ∨ c.pc = 115 ∨ (117 ≤ c.pc ∧ c.pc ≤ 122) ∨ c.pc = 124) then 1 else 0) +
  (if c.l "ho" = x ∧ (c.pc ≤ 216 ∨ (c.l "got" ≠ 0 ∧ (c.pc ≤ 223 ∨ (c.pc = 224 ∧ c.l "so" ≠ c.l "oo") ∨ c.pc = 225 ∨ c.pc = 226 ∨ (c.pc = 227 ∧ c.l "so" ≠ c.l "oo")))) then 1 else 0) +
  (if c.l "po" = x ∧ (c.pc ≤ 267 ∨ (c.pc = 268 ∧ c.l "so" ≠ c.l "oo") ∨ c.pc = 269 ∨ c.pc = 270 ∨ (c.pc = 271 ∧ c.l "so" ≠ c.l "oo")) then 1 else 0) +
  (if c.l "ins" = x ∧ c.pc = 185 then 1 else 0) +
  (if c.l "pv" = x ∧ (((c.pc = 239 ∨ c.pc = 242) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 243 ∧ c.l "ov" = 1) ∨ (244 ≤ c.pc ∧ c.pc ≤ 246) ∨ (c.pc = 247 ∧ c.l "so" ≠ c.l "oo") ∨ c.pc = 248 ∨ c.pc = 249 ∨ (c.pc = 250 ∧ c.l "so" ≠ c.l "oo")) then 1 else 0) +
  (if x = 1 ∧ 35 ≤ c.pc ∧ c.pc ≤ 38 then 1 else 0) +
  (if x = 1 ∧ c.pc = 36 then 1 else 0) +
  (if c.l "x" = x ∧ 19 ≤ c.pc ∧ c.pc ≤ 21 then c.l "tn" else 0)

/-- Storage node `x` allocated with a count of zero: being made, or
between the put that found one and the free. -/
def win (c : Cpu) (x : Nat) : Nat :=
  (if c.l "x" = x ∧ ((c.pc = 113 ∧ c.l "ok" = 0) ∨ c.pc = 114 ∨ c.pc = 22) then 1 else 0) +
  (if x = 1 ∧ c.pc = 34 then 1 else 0) +
  (if c.l "n" = x ∧ (((c.pc = 224 ∨ c.pc = 227) ∧ c.l "so" = c.l "oo" ∧ c.l "oo" = 1) ∨ (c.pc = 228 ∧ c.l "oo" = 1) ∨ c.pc = 229 ∨ c.pc = 230) then 1 else 0) +
  (if c.l "n" = x ∧ (((c.pc = 247 ∨ c.pc = 250) ∧ c.l "so" = c.l "oo" ∧ c.l "oo" = 1) ∨ (c.pc = 251 ∧ c.l "oo" = 1) ∨ c.pc = 252 ∨ c.pc = 253) then 1 else 0) +
  (if c.l "n" = x ∧ (((c.pc = 268 ∨ c.pc = 271) ∧ c.l "so" = c.l "oo" ∧ c.l "oo" = 1) ∨ (c.pc = 272 ∧ c.l "oo" = 1) ∨ c.pc = 273 ∨ c.pc = 274) then 1 else 0)

/-- A release in flight: from the vnode's count down that found one
to `held`'s count down. -/
def rel (c : Cpu) : Nat :=
  (if ((c.pc = 239 ∨ c.pc = 242) ∧ c.l "sn" = c.l "ov" ∧ c.l "ov" = 1) ∨ (c.pc = 243 ∧ c.l "ov" = 1) ∨ (244 ≤ c.pc ∧ c.pc ≤ 256) ∨ (c.pc = 257 ∧ c.l "sh" ≠ c.l "oh") ∨ c.pc = 258 ∨ c.pc = 259 ∨ (c.pc = 260 ∧ c.l "sh" ≠ c.l "oh") then 1 else 0)

/-- A hand-out between its add to `held` and its store of the count. -/
def mid (c : Cpu) : Nat :=
  (if c.pc = 38 ∨ c.pc = 216 then 1 else 0)

/-- The CPU that has the mount to itself: its maker, its unmounter. -/
def spec (c : Cpu) : Nat :=
  (if (c.pc = 32 ∧ c.l "ok" = 0) ∨ (33 ≤ c.pc ∧ c.pc ≤ 41) ∨ (43 ≤ c.pc ∧ c.pc ≤ 45) ∨ c.pc = 161 ∨ c.pc = 162 ∨ (c.l "um" ≠ 0 ∧ c.pc ≠ 27) then 1 else 0)

/-- This CPU's thread owns the name lock. -/
def holdsN (c : Cpu) : Prop :=
  (c.pc = 73 ∧ c.l "old" = 0) ∨ c.pc = 74 ∨ (77 ≤ c.pc ∧ c.pc ≤ 82) ∨ (c.pc = 98 ∧ c.l "old" = 0) ∨ c.pc = 99 ∨ (102 ≤ c.pc ∧ c.pc ≤ 107) ∨ (c.pc = 148 ∧ c.l "old" = 0) ∨ c.pc = 149 ∨ (152 ≤ c.pc ∧ c.pc ≤ 154) ∨ (c.pc = 180 ∧ c.l "old" = 0) ∨ c.pc = 181 ∨ (184 ≤ c.pc ∧ c.pc ≤ 186) ∨ (c.pc = 207 ∧ c.l "old" = 0) ∨ c.pc = 208 ∨ c.pc = 211 ∨ (c.l "lk" ≠ 0 ∧ ((194 ≤ c.pc ∧ c.pc ≤ 201) ∨ (212 ≤ c.pc ∧ c.pc ≤ 219)))

/-- This CPU's thread owns the mount lock. -/
def holdsM (c : Cpu) : Prop :=
  (c.pc = 53 ∧ c.l "old" = 0) ∨ c.pc = 54 ∨ (57 ≤ c.pc ∧ c.pc ≤ 63) ∨ (c.pc = 137 ∧ c.l "old" = 0) ∨ c.pc = 138 ∨ (141 ≤ c.pc ∧ c.pc ≤ 166)

/-! ## The invariant -/

/-- The per-CPU facts about locals, by the pc. -/
structure LocPc (c : Cpu) : Prop where
  hdLe : c.l "hd" ≤ NV
  hvLe : c.l "hv" ≤ NV
  pvLe : c.l "pv" ≤ NV
  hoLe : c.l "ho" ≤ NV
  poLe : c.l "po" ≤ NV
  insLe : c.l "ins" ≤ NV
  hdOut : (30 ≤ c.pc ∧ c.pc ≤ 43) ∨ (48 ≤ c.pc ∧ c.pc ≤ 60) → c.l "hd" = 0
  hdIn : (65 ≤ c.pc ∧ c.pc ≤ 86) ∨ (89 ≤ c.pc ∧ c.pc ≤ 173) → c.l "hd" ≠ 0
  hvZ : (9 ≤ c.pc ∧ c.pc ≤ 27) ∨ (90 ≤ c.pc ∧ c.pc ≤ 129) ∨ (131 ≤ c.pc ∧ c.pc ≤ 161) → c.l "hv" = 0
  hvNZ : c.pc = 6 ∨ (169 ≤ c.pc ∧ c.pc ≤ 172) → c.l "hv" ≠ 0
  umHd : (132 ≤ c.pc ∧ c.pc ≤ 167) → c.l "hd" = 1
  umZ : (29 ≤ c.pc ∧ c.pc ≤ 45) ∨ (48 ≤ c.pc ∧ c.pc ≤ 63) ∨ (65 ≤ c.pc ∧ c.pc ≤ 162) ∨ (169 ≤ c.pc ∧ c.pc ≤ 173) → c.l "um" = 0
  umNZ : (5 ≤ c.pc ∧ c.pc ≤ 27) ∨ c.pc = 163 → c.l "um" ≠ 0
  umTd : (13 ≤ c.pc ∧ c.pc ≤ 27) → c.l "hd" = 0
  pvZ : c.pc ≤ 6 ∨ c.pc = 9 ∨ c.pc = 10 ∨ (13 ≤ c.pc ∧ c.pc ≤ 27) ∨ (29 ≤ c.pc ∧ c.pc ≤ 85) ∨ (89 ≤ c.pc ∧ c.pc ≤ 172) ∨ 263 ≤ c.pc → c.l "pv" = 0
  pvNZ : (237 ≤ c.pc ∧ c.pc ≤ 262) → c.l "pv" ≠ 0
  hoZ : c.pc ≤ 105 ∨ (109 ≤ c.pc ∧ c.pc ≤ 122) ∨ (127 ≤ c.pc ∧ c.pc ≤ 167) ∨ (169 ≤ c.pc ∧ c.pc ≤ 173) ∨ 235 ≤ c.pc → c.l "ho" = 0
  hoNZ : (190 ≤ c.pc ∧ c.pc ≤ 234) → c.l "ho" ≠ 0
  poZ : c.pc ≤ 80 ∨ (84 ≤ c.pc ∧ c.pc ≤ 124) ∨ (127 ≤ c.pc ∧ c.pc ≤ 167) ∨ (169 ≤ c.pc ∧ c.pc ≤ 173) ∨ 277 ≤ c.pc → c.l "po" = 0
  poNZ : (265 ≤ c.pc ∧ c.pc ≤ 276) → c.l "po" ≠ 0
  insZ : c.pc ≤ 121 ∨ (127 ≤ c.pc ∧ c.pc ≤ 167) ∨ c.pc = 169 ∨ c.pc = 170 ∨ c.pc = 172 ∨ c.pc = 173 ∨ 188 ≤ c.pc → c.l "ins" = 0
  insNZ : (175 ≤ c.pc ∧ c.pc ≤ 187) → c.l "ins" ≠ 0
  insX : c.pc = 122 → c.l "ins" = c.l "x"
  nHo : (191 ≤ c.pc ∧ c.pc ≤ 233) → c.l "n" = c.l "ho"
  nPv : (245 ≤ c.pc ∧ c.pc ≤ 261) → c.l "n" = c.l "pv"
  nPo : (266 ≤ c.pc ∧ c.pc ≤ 275) → c.l "n" = c.l "po"
  xUn : (68 ≤ c.pc ∧ c.pc ≤ 82) → 2 ≤ c.l "x" ∧ c.l "x" ≤ NV
  xUnC : c.pc = 67 → c.l "x" < 2
  xLk : (93 ≤ c.pc ∧ c.pc ≤ 107) → 1 ≤ c.l "x" ∧ c.l "x" ≤ NV
  xLkC : c.pc = 92 → c.l "x" < NV
  xCr : (111 ≤ c.pc ∧ c.pc ≤ 125) → c.l "x" ≤ NV
  xCrNZ : (112 ≤ c.pc ∧ c.pc ≤ 115) ∨ (119 ≤ c.pc ∧ c.pc ≤ 124) → c.l "x" ≠ 0
  xTd : (16 ≤ c.pc ∧ c.pc ≤ 24) → 1 ≤ c.l "x" ∧ c.l "x" ≤ NV
  xTdB : c.pc = 15 ∨ c.pc = 25 → 1 ≤ c.l "x" ∧ c.l "x" ≤ NV + 1
  xTdE : c.pc = 26 → c.l "x" = NV + 1
  lN : (69 ≤ c.pc ∧ c.pc ≤ 82) ∨ (94 ≤ c.pc ∧ c.pc ≤ 107) ∨ (144 ≤ c.pc ∧ c.pc ≤ 154) ∨ (176 ≤ c.pc ∧ c.pc ≤ 186) ∨ (203 ≤ c.pc ∧ c.pc ≤ 211) → c.l "l" = 0
  lLk : (194 ≤ c.pc ∧ c.pc ≤ 201) ∨ (212 ≤ c.pc ∧ c.pc ≤ 219) → c.l "lk" ≠ 0 → c.l "l" = 0
  lM : (49 ≤ c.pc ∧ c.pc ≤ 61) ∨ c.pc = 63 ∨ (133 ≤ c.pc ∧ c.pc ≤ 142) ∨ c.pc = 166 → c.l "l" = 1
  me : c.pc = 50 ∨ c.pc = 70 ∨ c.pc = 95 ∨ c.pc = 134 ∨ c.pc = 145 ∨ c.pc = 177 ∨ c.pc = 204 → c.l "me" = c.id
  self : (51 ≤ c.pc ∧ c.pc ≤ 56) ∨ (71 ≤ c.pc ∧ c.pc ≤ 76) ∨ (96 ≤ c.pc ∧ c.pc ≤ 101) ∨ (135 ≤ c.pc ∧ c.pc ≤ 140) ∨ (146 ≤ c.pc ∧ c.pc ≤ 151) ∨ (178 ≤ c.pc ∧ c.pc ≤ 183) ∨ (205 ≤ c.pc ∧ c.pc ≤ 210) → c.l "self" = c.id + 1
  msOn : c.pc = 59 ∨ (143 ≤ c.pc ∧ c.pc ≤ 164) → c.l "ms" = 1
  nmNZ : c.pc = 79 ∨ c.pc = 104 → c.l "nm" ≠ 0
  bzA : c.pc = 156 ∨ c.pc = 157 → ¬ (c.l "h" = 1 ∧ c.l "r" = 2)
  bzB : c.pc = 158 ∨ c.pc = 160 → c.l "h" = 1 ∧ c.l "r" = 2
  bzC : c.pc = 159 → c.l "bz" = 0 → c.l "h" = 1 ∧ c.l "r" = 2
  bzD : c.pc = 157 → c.l "bz" ≠ 0
  gotZ : c.pc = 192 ∨ c.pc = 193 ∨ (195 ≤ c.pc ∧ c.pc ≤ 198) ∨ c.pc = 200 ∨ (202 ≤ c.pc ∧ c.pc ≤ 212) ∨ (215 ≤ c.pc ∧ c.pc ≤ 217) → c.l "got" = 0
  gotNZ : c.pc = 199 ∨ (222 ≤ c.pc ∧ c.pc ≤ 232) → c.l "got" ≠ 0
  lkZ : c.pc = 193 ∨ (202 ≤ c.pc ∧ c.pc ≤ 211) → c.l "lk" = 0
  lkNZ : c.pc = 212 ∨ c.pc = 215 ∨ c.pc = 216 ∨ c.pc = 217 ∨ c.pc = 219 → c.l "lk" ≠ 0
  cNZ : c.pc = 196 ∨ c.pc = 197 → c.l "c" ≠ 0
  inLoop : c.pc = 195 → c.l "c" ≠ 0 ∨ c.l "lk" = 0
  exitZ : c.pc = 214 → c.l "got" = 0 → c.l "c" = 0 ∧ c.l "lk" ≠ 0
  cZ : c.pc = 215 ∨ c.pc = 216 → c.l "c" = 0
  snGot : c.pc = 198 → c.l "sn" = c.l "c"
  snNe : c.pc = 200 → c.l "sn" ≠ c.l "c"

/-- The per-CPU facts about locals that hold at every pc: what a
hand that is not empty says of the others. -/
structure LinkOK (c : Cpu) : Prop where
  hvHd : c.l "hd" = 0 → c.l "hv" = 0
  hoHd : c.l "ho" ≠ 0 → c.l "hd" ≠ 0
  hoHv : c.pc ≤ 233 → c.l "ho" ≠ 0 → c.l "hv" = 0
  hoPv : c.l "ho" ≠ 0 → c.l "pv" = 0
  poHd : c.l "po" ≠ 0 → c.l "hd" ≠ 0
  poPv : c.l "po" ≠ 0 → c.l "pv" = 0
  insHd : c.l "ins" ≠ 0 → c.l "hd" ≠ 0
  insOK : c.pc ≠ 122 → c.l "ins" ≠ 0 → c.l "ins" = c.l "ho" ∨ c.l "ins" = c.l "hv"
  insPv : c.l "ins" ≠ 0 → c.l "pv" = 0
  umHo : c.l "ho" ≠ 0 → c.l "um" = 0
  umPo : c.l "po" ≠ 0 → c.l "um" = 0
  umIns : c.l "ins" ≠ 0 → c.l "um" = 0

/-- The per-CPU facts about locals. -/
structure LocOK (c : Cpu) : Prop extends LocPc c, LinkOK c

/-- The per-CPU facts about shared words the CPU alone keeps, by
its pc. -/
structure GlobPc (g : Store) (c : Cpu) : Prop where
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  hN : holdsN c → g "owner" 0 = c.id + 1
  hM : holdsM c → g "owner" 1 = c.id + 1
  nmS : c.pc = 78 ∨ c.pc = 79 ∨ c.pc = 103 ∨ c.pc = 104 → g "names" (c.l "x") = c.l "nm"
  zs : c.l "lk" ≠ 0 ∧ c.l "got" = 0 ∧ c.l "c" = 0 ∧ (c.pc = 194 ∨ c.pc = 195 ∨ c.pc = 201 ∨ (213 ≤ c.pc ∧ c.pc ≤ 216)) → g "vcnt" (c.l "n") = 0
  zs2 : c.l "lk" ≠ 0 ∧ c.l "sn" = 0 ∧ (c.pc = 197 ∨ c.pc = 200) → g "vcnt" (c.l "n") = 0
  msON : ((c.pc = 58 ∨ c.pc = 59 ∨ c.pc = 142) ∧ c.l "ms" = 1) ∨ (143 ≤ c.pc ∧ c.pc ≤ 160) → g "mst" 0 = 1
  qH : c.pc = 153 ∧ c.l "h" = 1 → g "held" 0 = 1
  qA : (154 ≤ c.pc ∧ c.pc ≤ 160) ∧ c.l "h" = 1 ∧ c.l "r" = 2 → g "held" 0 = 1 ∧ g "vcnt" 1 = 2
  tdDone : (15 ≤ c.pc ∧ c.pc ≤ 26) → ∀ y, 1 ≤ y → y < c.l "x" → g "nlive" y = 0
  tdCur : (c.pc = 17 ∧ c.l "tl" = 0) ∨ c.pc = 23 ∨ c.pc = 24 → g "nlive" (c.l "x") = 0
  tdN : (19 ≤ c.pc ∧ c.pc ≤ 22) → g "names" (c.l "x") = 0
  tdL : (c.pc = 17 ∧ c.l "tl" ≠ 0) ∨ (18 ≤ c.pc ∧ c.pc ≤ 22) → g "nlive" (c.l "x") = 1
  mk0 : (c.pc = 32 ∧ c.l "ok" = 0) ∨ c.pc = 33 → g "nlive" 1 = 0

/-- The CPU that has the mount to itself: every reference to the
root's vnode is in its own hands, and every use counted in `held` is
its own. -/
structure AloneOK (g : Store) (c : Cpu) : Prop where
  alV : spec c = 1 → g "vcnt" 1 = heldV c 1
  alH0 : spec c = 1 → g "vcnt" 1 = 0 → g "held" 0 = rel c + mid c
  alH1 : spec c = 1 → g "vcnt" 1 ≠ 0 → g "held" 0 = rel c + mid c + 1

/-- What a CPU keeps of words it alone holds still. -/
structure GlobOK (g : Store) (c : Cpu) : Prop extends GlobPc g c, AloneOK g c

variable {n : Nat}

/-- The sum over the CPUs of a role at `x`. -/
abbrev sumR (s : Sys n) (r : Cpu → Nat → Nat) (x : Nat) : Nat := cpuSum s.cpu (fun c => r c x)

/-- 1 if `a` is not zero. -/
def nz (a : Nat) : Nat := if a = 0 then 0 else 1

theorem nz_spec (a : Nat) : (a = 0 ∧ nz a = 0) ∨ (a ≠ 0 ∧ nz a = 1) := by
  unfold nz; by_cases h : a = 0 <;> simp [h]

/-- The nodes whose vnode is in use. -/
def inUse (g : Store) : Nat := nz (g "vcnt" 1) + nz (g "vcnt" 2) + nz (g "vcnt" 3)

/-- The clauses of a node `x`, over the sums of its three roles: the
references to its vnode in a hand (`V`), those to the storage node
(`O`), and the windows in which it is allocated with a count of zero
(`W`). -/
structure NodeOK (g : Store) (x V O W : Nat) : Prop where
  /-- A vnode's count is the references in a hand, and the mount's
  record's to the root. -/
  vref0 : ¬ (x = 1 ∧ g "mst" 0 = 1) → g "vcnt" x = V
  vref1 : x = 1 ∧ g "mst" 0 = 1 → g "vcnt" x = V + 1
  /-- A storage node's count is its names and the references in a
  hand, and a unit while its vnode is in use. -/
  unit0 : g "vcnt" x = 0 → g "ocnt" x = g "names" x + O
  unit1 : g "vcnt" x ≠ 0 → g "ocnt" x = g "names" x + O + 1
  /-- A storage node with a count of zero is allocated exactly in the
  windows; one with a count is allocated and in none. -/
  live0 : g "ocnt" x = 0 → g "nlive" x = W
  live1 : g "ocnt" x ≠ 0 → g "nlive" x = 1 ∧ W = 0

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  loc : ∀ c, LocOK (s.cpu c)
  glob : ∀ c, GlobOK s.g (s.cpu c)
  nd : ∀ x, 1 ≤ x → NodeOK s.g x (sumR s heldV x) (sumR s ownH x) (sumR s win x)
  nl1 : ∀ x, s.g "nlive" x ≤ 1
  /-- `held` is the nodes in use, the releases in flight and the
  hand-outs between their add and their store. -/
  count : s.g "held" 0 = inUse s.g + cpuSum s.cpu rel + cpuSum s.cpu mid
  /-- One CPU has a mount that is being made or torn down. -/
  sole0 : s.g "mst" 0 = 0 ∨ s.g "mst" 0 = 1 → cpuSum s.cpu spec = 0
  sole1 : s.g "mst" 0 = 2 ∨ s.g "mst" 0 = 3 → cpuSum s.cpu spec = 1
  mstB : s.g "mst" 0 ≤ 3
  /-- With no mount, nothing is counted and no node is allocated. -/
  none : s.g "mst" 0 = 0 → s.g "held" 0 = 0 ∧ ∀ x, 1 ≤ x → x ≤ NV → s.g "nlive" x = 0

/-! ## The initial state -/

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  loc := fun c => ⟨by constructor <;> simp [init, NV], by constructor <;> simp [init]⟩
  glob := fun c => by
    refine ⟨?_, ?_⟩
    · constructor <;> simp [init, holdsN, holdsM]
    · constructor <;> simp [init, spec]
  nd := fun x hx => by
    have h0 : (0 : Nat) ≠ x := by omega
    have e : ∀ r ∈ [heldV, ownH, win], sumR (init n) r x = 0 := by
      intro r hr
      apply cpuSum_eq_zero
      intro c
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with e | e | e <;> subst e <;> simp [init, heldV, ownH, win, h0]
    rw [e heldV (by simp), e ownH (by simp), e win (by simp)]
    constructor <;> simp [init]
  nl1 := fun _ => by simp [init]
  count := by
    have e1 : cpuSum (init n).cpu rel = 0 := cpuSum_eq_zero (fun c => by simp [init, rel])
    have e2 : cpuSum (init n).cpu mid = 0 := cpuSum_eq_zero (fun c => by simp [init, mid])
    rw [e1, e2]; simp [init, inUse, nz]
  sole0 := fun _ => cpuSum_eq_zero (fun c => by simp [init, spec])
  sole1 := fun hh => by simp [init] at hh
  mstB := by simp [init]
  none := fun _ => by simp [init]

end Files.TmpfsHeld
