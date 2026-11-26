-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_held_w1
import files.tmpfs_held_w2
import files.tmpfs_held_w3
import files.tmpfs_held_w4
import files.tmpfs_held_w5
import files.tmpfs_held_w6
import model.TSO
import model.Lag

/-!
# files/tmpfs_held_thm.lean

The lifetime of the vnode a tmpfs hands out, proved (PLAN.md,
x-tmpfs-held-emit; files/INVARIANTS.md, "A tmpfs's busy answer is a
count"): files/tmpfs_held_inv.lean's invariant of every reachable
state of files/tmpfs_held.lean's program, any number of CPUs, and
what it is for. files/tmpfs_held.c is emitted from that program
(files/tmpfs_held_gen.lean, which imports this module).

    held_is_uses       `held` is the nodes whose vnode is in use,
                       the releases in flight and the hand-outs
                       between their add and their store
    vnode_count        a vnode's count is the references in hands,
                       and the record's to the root while the
                       mount is published
    storage_count      a storage node's count is its names, the
                       references in hands, and a unit while its
                       vnode is in use
    in_use_live        a vnode in use has its storage node: counted,
                       allocated, in no window
    freed_clean        a storage node not allocated has no count of
                       either kind, no name, and is in no hand
    get_counts_live    the two gets of a vnode (a crossing's, a
                       duplicate's) are of a count that is not zero
    leaves_zero        a step that takes a vnode's count from zero
                       is tmpfs_hand_out's exchange, made by a CPU
                       that holds the name lock, or the root's by
                       the mount's maker; the instructions that
                       write a vnode's count are seven, checked
                       against the text
    zero_stays         under the name lock, a count tmpfs_hand_out
                       read as zero is zero until it stores
    handout_from_zero  THE CLASSICAL CASE. At tmpfs_hand_out's
                       exchange: the count is zero, the lock held,
                       the storage node allocated and counted (the
                       caller's reference), `held` already counts
                       this use; and if a release of that node is
                       still in flight, `held` counts it too (two),
                       and while its unit is not put the storage
                       count is two at least
    unit_beside        a use's unit is beside every storage
                       reference in a hand: with the vnode in use
                       the storage count is one more than the names
                       and the hands
    release_not_last   so a release's put of its unit, where the
                       vnode has been handed out again, is not the
                       last: the node is not freed under the new use
    handout_put_not_last  nor is tmpfs_hand_out's put of the
                       caller's reference, where it found the vnode
                       in use
    busy_exact         at the unpublishing after a not-busy answer
                       `held` is 1, the root's count 2, and no other
                       vnode has a count
    quiet              from a not-busy answer under the two locks to
                       the end of the teardown (and while the mount
                       is being made) no other CPU has anything of
                       the mount: no reference to a vnode or to a
                       storage node, no release in flight, no
                       hand-out midway, no window
    no_handout         so no other CPU is inside tmpfs_hand_out, or
                       inside any operation of the mount, or putting
    teardown_counts    the teardown reads `held` as zero, and of
                       each node a storage count that is exactly the
                       names it took off, a vnode count of zero and
                       no other hand on it: tmpfs_unmount's panics
                       cannot fire
    teardown_leaves_none  after it, no node is allocated
    freed_once         at each free of a storage node: both counts
                       zero, no name, no hand, allocated, and this
                       CPU's the one window: freed once
    release_reads_zero tmpfs_release's read of the vnode's count is
                       zero: its panic cannot fire
    name_lock_mutex, mount_lock_mutex
                       one holder to each lock
    name_lock_outlives a CPU inside a call of the name lock (an
                       instruction of an acquire, a release's
                       exchange, the pc after it) is at the lock of
                       a mount that is there, and has something of
                       it that is counted
    prog_storeFree, inv_tso, quiet_tso
                       the program has no plain store, so its
                       x86-TSO runs are its runs: the invariant and
                       quiet hold of every TSO-reachable state, with
                       every buffer empty

OF WHAT. A program of `model/Lang.lean`: the three functions that
are printed, and a test that stands for the callers
(files/tmpfs_held.lean's header says how and what is assumed). The
two locks are the adaptive lock's specification. What the callers
must keep for the test to be them is files/INVARIANTS.md's list,
read and not proved.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true

namespace Files.TmpfsHeld
open Model

variable {n : Nat} {s : Sys n}

/-! ## The step theorem -/

theorem inv_step_a (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 0 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 47) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 47 with hp
  · omega
  · exact st0 s k v h hp
  · exact st1 s k v h hp
  · exact st2 s k v h hp
  · exact st3 s k v h hp
  · exact st4 s k v h hp
  · exact st5 s k v h hp
  · exact st6 s k v h hp
  · exact st7 s k v h hp
  · exact st8 s k v h hp
  · exact st9 s k v h hp
  · exact st10 s k v h hp
  · exact st11 s k v h hp
  · exact st12 s k v h hp
  · exact st13 s k v h hp
  · exact st14 s k v h hp
  · exact st15 s k v h hp
  · exact st16 s k v h hp
  · exact st17 s k v h hp
  · exact st18 s k v h hp
  · exact st19 s k v h hp
  · exact st20 s k v h hp
  · exact st21 s k v h hp
  · exact st22 s k v h hp
  · exact st23 s k v h hp
  · exact st24 s k v h hp
  · exact st25 s k v h hp
  · exact st26 s k v h hp
  · exact st27 s k v h hp
  · exact st28 s k v h hp
  · exact st29 s k v h hp
  · exact st30 s k v h hp
  · exact st31 s k v h hp
  · exact st32 s k v h hp
  · exact st33 s k v h hp
  · exact st34 s k v h hp
  · exact st35 s k v h hp
  · exact st36 s k v h hp
  · exact st37 s k v h hp
  · exact st38 s k v h hp
  · exact st39 s k v h hp
  · exact st40 s k v h hp
  · exact st41 s k v h hp
  · exact st42 s k v h hp
  · exact st43 s k v h hp
  · exact st44 s k v h hp
  · exact st45 s k v h hp
  · exact st46 s k v h hp
  · omega

theorem inv_step_b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 47 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 94) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 47 .. 94 with hp
  · omega
  · exact st47 s k v h hp
  · exact st48 s k v h hp
  · exact st49 s k v h hp
  · exact st50 s k v h hp
  · exact st51 s k v h hp
  · exact st52 s k v h hp
  · exact st53 s k v h hp
  · exact st54 s k v h hp
  · exact st55 s k v h hp
  · exact st56 s k v h hp
  · exact st57 s k v h hp
  · exact st58 s k v h hp
  · exact st59 s k v h hp
  · exact st60 s k v h hp
  · exact st61 s k v h hp
  · exact st62 s k v h hp
  · exact st63 s k v h hp
  · exact st64 s k v h hp
  · exact st65 s k v h hp
  · exact st66 s k v h hp
  · exact st67 s k v h hp
  · exact st68 s k v h hp
  · exact st69 s k v h hp
  · exact st70 s k v h hp
  · exact st71 s k v h hp
  · exact st72 s k v h hp
  · exact st73 s k v h hp
  · exact st74 s k v h hp
  · exact st75 s k v h hp
  · exact st76 s k v h hp
  · exact st77 s k v h hp
  · exact st78 s k v h hp
  · exact st79 s k v h hp
  · exact st80 s k v h hp
  · exact st81 s k v h hp
  · exact st82 s k v h hp
  · exact st83 s k v h hp
  · exact st84 s k v h hp
  · exact st85 s k v h hp
  · exact st86 s k v h hp
  · exact st87 s k v h hp
  · exact st88 s k v h hp
  · exact st89 s k v h hp
  · exact st90 s k v h hp
  · exact st91 s k v h hp
  · exact st92 s k v h hp
  · exact st93 s k v h hp
  · omega

theorem inv_step_c (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 94 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 141) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 94 .. 141 with hp
  · omega
  · exact st94 s k v h hp
  · exact st95 s k v h hp
  · exact st96 s k v h hp
  · exact st97 s k v h hp
  · exact st98 s k v h hp
  · exact st99 s k v h hp
  · exact st100 s k v h hp
  · exact st101 s k v h hp
  · exact st102 s k v h hp
  · exact st103 s k v h hp
  · exact st104 s k v h hp
  · exact st105 s k v h hp
  · exact st106 s k v h hp
  · exact st107 s k v h hp
  · exact st108 s k v h hp
  · exact st109 s k v h hp
  · exact st110 s k v h hp
  · exact st111 s k v h hp
  · exact st112 s k v h hp
  · exact st113 s k v h hp
  · exact st114 s k v h hp
  · exact st115 s k v h hp
  · exact st116 s k v h hp
  · exact st117 s k v h hp
  · exact st118 s k v h hp
  · exact st119 s k v h hp
  · exact st120 s k v h hp
  · exact st121 s k v h hp
  · exact st122 s k v h hp
  · exact st123 s k v h hp
  · exact st124 s k v h hp
  · exact st125 s k v h hp
  · exact st126 s k v h hp
  · exact st127 s k v h hp
  · exact st128 s k v h hp
  · exact st129 s k v h hp
  · exact st130 s k v h hp
  · exact st131 s k v h hp
  · exact st132 s k v h hp
  · exact st133 s k v h hp
  · exact st134 s k v h hp
  · exact st135 s k v h hp
  · exact st136 s k v h hp
  · exact st137 s k v h hp
  · exact st138 s k v h hp
  · exact st139 s k v h hp
  · exact st140 s k v h hp
  · omega

theorem inv_step_d (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 141 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 188) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 141 .. 188 with hp
  · omega
  · exact st141 s k v h hp
  · exact st142 s k v h hp
  · exact st143 s k v h hp
  · exact st144 s k v h hp
  · exact st145 s k v h hp
  · exact st146 s k v h hp
  · exact st147 s k v h hp
  · exact st148 s k v h hp
  · exact st149 s k v h hp
  · exact st150 s k v h hp
  · exact st151 s k v h hp
  · exact st152 s k v h hp
  · exact st153 s k v h hp
  · exact st154 s k v h hp
  · exact st155 s k v h hp
  · exact st156 s k v h hp
  · exact st157 s k v h hp
  · exact st158 s k v h hp
  · exact st159 s k v h hp
  · exact st160 s k v h hp
  · exact st161 s k v h hp
  · exact st162 s k v h hp
  · exact st163 s k v h hp
  · exact st164 s k v h hp
  · exact st165 s k v h hp
  · exact st166 s k v h hp
  · exact st167 s k v h hp
  · exact st168 s k v h hp
  · exact st169 s k v h hp
  · exact st170 s k v h hp
  · exact st171 s k v h hp
  · exact st172 s k v h hp
  · exact st173 s k v h hp
  · exact st174 s k v h hp
  · exact st175 s k v h hp
  · exact st176 s k v h hp
  · exact st177 s k v h hp
  · exact st178 s k v h hp
  · exact st179 s k v h hp
  · exact st180 s k v h hp
  · exact st181 s k v h hp
  · exact st182 s k v h hp
  · exact st183 s k v h hp
  · exact st184 s k v h hp
  · exact st185 s k v h hp
  · exact st186 s k v h hp
  · exact st187 s k v h hp
  · omega

theorem inv_step_e (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 188 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 235) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 188 .. 235 with hp
  · omega
  · exact st188 s k v h hp
  · exact st189 s k v h hp
  · exact st190 s k v h hp
  · exact st191 s k v h hp
  · exact st192 s k v h hp
  · exact st193 s k v h hp
  · exact st194 s k v h hp
  · exact st195 s k v h hp
  · exact st196 s k v h hp
  · exact st197 s k v h hp
  · exact st198 s k v h hp
  · exact st199 s k v h hp
  · exact st200 s k v h hp
  · exact st201 s k v h hp
  · exact st202 s k v h hp
  · exact st203 s k v h hp
  · exact st204 s k v h hp
  · exact st205 s k v h hp
  · exact st206 s k v h hp
  · exact st207 s k v h hp
  · exact st208 s k v h hp
  · exact st209 s k v h hp
  · exact st210 s k v h hp
  · exact st211 s k v h hp
  · exact st212 s k v h hp
  · exact st213 s k v h hp
  · exact st214 s k v h hp
  · exact st215 s k v h hp
  · exact st216 s k v h hp
  · exact st217 s k v h hp
  · exact st218 s k v h hp
  · exact st219 s k v h hp
  · exact st220 s k v h hp
  · exact st221 s k v h hp
  · exact st222 s k v h hp
  · exact st223 s k v h hp
  · exact st224 s k v h hp
  · exact st225 s k v h hp
  · exact st226 s k v h hp
  · exact st227 s k v h hp
  · exact st228 s k v h hp
  · exact st229 s k v h hp
  · exact st230 s k v h hp
  · exact st231 s k v h hp
  · exact st232 s k v h hp
  · exact st233 s k v h hp
  · exact st234 s k v h hp
  · omega

theorem inv_step_f (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 235 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 279) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 235 .. 279 with hp
  · omega
  · exact st235 s k v h hp
  · exact st236 s k v h hp
  · exact st237 s k v h hp
  · exact st238 s k v h hp
  · exact st239 s k v h hp
  · exact st240 s k v h hp
  · exact st241 s k v h hp
  · exact st242 s k v h hp
  · exact st243 s k v h hp
  · exact st244 s k v h hp
  · exact st245 s k v h hp
  · exact st246 s k v h hp
  · exact st247 s k v h hp
  · exact st248 s k v h hp
  · exact st249 s k v h hp
  · exact st250 s k v h hp
  · exact st251 s k v h hp
  · exact st252 s k v h hp
  · exact st253 s k v h hp
  · exact st254 s k v h hp
  · exact st255 s k v h hp
  · exact st256 s k v h hp
  · exact st257 s k v h hp
  · exact st258 s k v h hp
  · exact st259 s k v h hp
  · exact st260 s k v h hp
  · exact st261 s k v h hp
  · exact st262 s k v h hp
  · exact st263 s k v h hp
  · exact st264 s k v h hp
  · exact st265 s k v h hp
  · exact st266 s k v h hp
  · exact st267 s k v h hp
  · exact st268 s k v h hp
  · exact st269 s k v h hp
  · exact st270 s k v h hp
  · exact st271 s k v h hp
  · exact st272 s k v h hp
  · exact st273 s k v h hp
  · exact st274 s k v h hp
  · exact st275 s k v h hp
  · exact st276 s k v h hp
  · exact st277 s k v h hp
  · exact st278 s k v h hp
  · omega

set_option maxRecDepth 100000 in
/-- **The step theorem**: the invariant across a step of any CPU. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases ha : (s.cpu k).pc < 47
  · exact inv_step_a s k v h (by omega) ha
  by_cases hb : (s.cpu k).pc < 94
  · exact inv_step_b s k v h (by omega) hb
  by_cases hc : (s.cpu k).pc < 141
  · exact inv_step_c s k v h (by omega) hc
  by_cases hd : (s.cpu k).pc < 188
  · exact inv_step_d s k v h (by omega) hd
  by_cases he : (s.cpu k).pc < 235
  · exact inv_step_e s k v h (by omega) he
  by_cases hf : (s.cpu k).pc < 279
  · exact inv_step_f s k v h (by omega) hf
  step_halted prog prog_eq h (s.cpu k).pc

/-- The invariant holds of every reachable state. -/
theorem inv_reach (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The counts -/

/-- **`held` is the nodes in use plus the releases in flight**, and
the hand-outs between their add to it and their store of the count. -/
theorem held_is_uses (h : Reach prog (init n) s) :
    s.g "held" 0 = inUse s.g + cpuSum s.cpu rel + cpuSum s.cpu mid :=
  (inv_reach h).count

/-- A vnode's count is the references to it in hands, and the mount's
record's to the root while it is published. -/
theorem vnode_count (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) :
    (¬ (x = 1 ∧ s.g "mst" 0 = 1) → s.g "vcnt" x = sumR s heldV x) ∧
    (x = 1 ∧ s.g "mst" 0 = 1 → s.g "vcnt" x = sumR s heldV x + 1) :=
  ⟨((inv_reach h).nd x hx).vref0, ((inv_reach h).nd x hx).vref1⟩

/-- A storage node's count is its names, the references to it in
hands, and a unit while its vnode is in use. -/
theorem storage_count (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) :
    s.g "ocnt" x = s.g "names" x + sumR s ownH x + nz (s.g "vcnt" x) := by
  have o := (inv_reach h).nd x hx
  have := o.unit0; have := o.unit1
  have := nz_spec (s.g "vcnt" x)
  omega

/-- A use's unit is beside every storage reference in a hand. -/
theorem unit_beside (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) (hv : s.g "vcnt" x ≠ 0) :
    s.g "ocnt" x = s.g "names" x + sumR s ownH x + 1 :=
  ((inv_reach h).nd x hx).unit1 hv

/-- A vnode in use has its storage node: counted, allocated, and in
no window (not being made, not being freed). -/
theorem in_use_live (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) (hv : s.g "vcnt" x ≠ 0) :
    1 ≤ s.g "ocnt" x ∧ s.g "nlive" x = 1 ∧ sumR s win x = 0 := by
  have hi := inv_reach h
  have ho := unit_pos hi hx hv
  exact ⟨by omega, live_of hi hx ho⟩

/-- A storage node that is not allocated has no count of either kind,
no name, and is in no hand. -/
theorem freed_clean (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) (hf : s.g "nlive" x = 0) :
    s.g "ocnt" x = 0 ∧ s.g "vcnt" x = 0 ∧ s.g "names" x = 0 ∧ sumR s ownH x = 0 ∧ sumR s win x = 0 := by
  obtain ⟨ov0, ov1, ou0, ou1, ol0, ol1⟩ := (inv_reach h).nd x hx
  omega

/-- The two gets of a vnode's count, a crossing's of the root's and a
duplicate's, are of a count that is not zero. -/
theorem get_counts_live (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = 59 → s.g "vcnt" 1 ≠ 0) ∧
    ((s.cpu c).pc = 128 → s.g "vcnt" ((s.cpu c).l "hd") ≠ 0) := by
  have hi := inv_reach h
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hm := (hi.glob c).msON (Or.inl ⟨by omega, (hi.loc c).msOn (Or.inl hp)⟩)
    have := (hi.nd 1 (Nat.le_refl 1)).vref1 ⟨rfl, hm⟩
    omega
  · have h0 := (hi.loc c).hdIn (by omega)
    exact vn_pos hi c (by omega) (by simp only [heldV, hp]; simp; omega)

/-! ## A vnode's count leaves zero only under the name lock -/

/-- The instructions that write a vnode's count. -/
def vcntWriters : List Nat := [38, 59, 128, 196, 216, 238, 241]

set_option maxRecDepth 100000 in
/-- They are the program's writes of a vnode's count, and all of them. -/
theorem vcntWriters_ok :
    ((List.range prog.length).all fun pc =>
      match prog[pc]? with
      | some ins =>
        (match ins.wref? with
         | some r => r.name != "vcnt" || vcntWriters.contains pc
         | none => true)
      | none => true) = true := by decide +kernel

/-- Under the name lock, a vnode's count that tmpfs_hand_out read as
zero is zero until its store. -/
theorem zero_stays (h : Reach prog (init n) s) (c : Fin n)
    (hc : (s.cpu c).l "lk" ≠ 0 ∧ (s.cpu c).l "got" = 0 ∧ (s.cpu c).l "c" = 0 ∧
      ((s.cpu c).pc = 194 ∨ (s.cpu c).pc = 195 ∨ (s.cpu c).pc = 201 ∨
        (213 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 216))) :
    s.g "vcnt" ((s.cpu c).l "n") = 0 ∧ holdsN (s.cpu c) :=
  ⟨((inv_reach h).glob c).zs hc, holdsN_lk hc.1 (by omega)⟩

/-- A compare-and-swap that finds what it expects stores. -/
theorem cas_hit {prog : List Instr} (s : Sys n) (k : Fin n) (v : Nat) {y : String} {r : Ref} {a b : Expr}
    (hins : prog[(s.cpu k).pc]? = some (Instr.cas y r a b))
    (hq : s.g r.name (r.eval (s.cpu k)) = a.eval (s.cpu k)) :
    (step prog s k v).g = s.g.set r.name (r.eval (s.cpu k)) (b.eval (s.cpu k)) := by
  unfold step; rw [hins]; simp [execInstr, hq]

/-- One that does not leaves memory as it was. -/
theorem cas_miss {prog : List Instr} (s : Sys n) (k : Fin n) (v : Nat) {y : String} {r : Ref} {a b : Expr}
    (hins : prog[(s.cpu k).pc]? = some (Instr.cas y r a b))
    (hq : ¬ s.g r.name (r.eval (s.cpu k)) = a.eval (s.cpu k)) :
    (step prog s k v).g = s.g := by
  unfold step; rw [hins]; simp [execInstr, hq]

set_option maxRecDepth 100000 in
/-- **A vnode's count leaves zero only under the name lock.** A step
that takes a vnode's count from zero is tmpfs_hand_out's exchange,
by a CPU that holds the name lock, or the mount's maker's store of
the root's, before the record is published. -/
theorem leaves_zero (h : Reach prog (init n) s) (k : Fin n) (v : Nat) {x : Nat}
    (h0 : s.g "vcnt" x = 0) (h1 : (step prog s k v).g "vcnt" x ≠ 0) :
    ((s.cpu k).pc = 216 ∧ holdsN (s.cpu k)) ∨ ((s.cpu k).pc = 38 ∧ spec (s.cpu k) = 1 ∧ x = 1) := by
  have hi := inv_reach h
  have hw : (s.cpu k).pc ∈ vcntWriters := by
    cases hins : prog[(s.cpu k).pc]? with
    | none => simp only [step, hins] at h1; exact absurd h0 h1
    | some ins =>
      have hlt : (s.cpu k).pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
      have hok := List.all_eq_true.1 vcntWriters_ok _ (List.mem_range.2 hlt)
      simp only [hins] at hok
      by_cases hm : (s.cpu k).pc ∈ vcntWriters
      · exact hm
      · exfalso
        apply h1
        rw [step_g_frame prog s k v hins (w := "vcnt") (x := x)]
        · exact h0
        · intro r hr ⟨e1, _⟩
          rw [hr] at hok
          have : vcntWriters.contains (s.cpu k).pc = false := by simpa using hm
          simp only [this, Bool.or_false, bne_iff_ne, ne_eq] at hok
          exact hok e1.symm
  simp only [vcntWriters, List.mem_cons, List.mem_nil_iff, or_false] at hw
  have rd : ∀ (i u : Nat), (s.g.set "vcnt" i u) "vcnt" x ≠ 0 → i = x ∧ u ≠ 0 := by
    intro i u hne
    by_cases e : x = i
    · subst e; simp [Store.set_def] at hne; exact ⟨rfl, hne⟩
    · simp [Store.set_def, e] at hne; exact absurd h0 hne
  rcases hw with hp | hp | hp | hp | hp | hp | hp
  · right
    have key : (step prog s k v).g "vcnt" x = (s.g.set "vcnt" 1 1) "vcnt" x := by
      step_simp hp prog_eq
    rw [key] at h1
    exact ⟨hp, by simp [spec, hp], (rd _ _ h1).1.symm⟩
  · exfalso
    have key : (step prog s k v).g "vcnt" x = (s.g.set "vcnt" 1 (s.g "vcnt" 1 + 1)) "vcnt" x := by
      step_simp hp prog_eq
    rw [key] at h1
    have e := (rd _ _ h1).1
    have := (get_counts_live h k).1 hp
    rw [← e] at h0; exact this h0
  · exfalso
    have key : (step prog s k v).g "vcnt" x =
        (s.g.set "vcnt" ((s.cpu k).l "hd") (s.g "vcnt" ((s.cpu k).l "hd") + 1)) "vcnt" x := by
      step_simp hp prog_eq
    rw [key] at h1
    have e := (rd _ _ h1).1
    have := (get_counts_live h k).2 hp
    rw [← e] at h0; exact this h0
  · exfalso
    have hc := (hi.loc k).cNZ (Or.inl hp)
    have hins : prog[(s.cpu k).pc]? = some (Instr.cas "sn" (Ref.at "vcnt" (.var "n")) (.var "c") (.add (.var "c") (.lit 1))) := by
      rw [hp, prog_eq]; rfl
    by_cases hq : s.g "vcnt" ((s.cpu k).l "n") = (s.cpu k).l "c"
    · rw [cas_hit s k v hins hq] at h1
      have e := rd _ _ h1
      have e1 : (s.cpu k).l "n" = x := e.1
      have e2 : (s.cpu k).l "c" + 1 ≠ 0 := e.2
      rw [← e1] at h0; omega
    · rw [cas_miss s k v hins hq] at h1
      exact h1 h0
  · left
    have hl := (hi.loc k).lkNZ (by omega)
    exact ⟨hp, holdsN_lk hl (by omega)⟩
  · exfalso
    have hins : prog[(s.cpu k).pc]? = some (Instr.cas "sn" (Ref.at "vcnt" (.var "pv")) (.var "ov") (.sub (.var "ov") (.lit 1))) := by
      rw [hp, prog_eq]; rfl
    by_cases hq : s.g "vcnt" ((s.cpu k).l "pv") = (s.cpu k).l "ov"
    · rw [cas_hit s k v hins hq] at h1
      have e := rd _ _ h1
      have e1 : (s.cpu k).l "pv" = x := e.1
      have e2 : (s.cpu k).l "ov" - 1 ≠ 0 := e.2
      rw [← e1] at h0; omega
    · rw [cas_miss s k v hins hq] at h1
      exact h1 h0
  · exfalso
    have hins : prog[(s.cpu k).pc]? = some (Instr.cas "sn" (Ref.at "vcnt" (.var "pv")) (.var "ov") (.sub (.var "ov") (.lit 1))) := by
      rw [hp, prog_eq]; rfl
    by_cases hq : s.g "vcnt" ((s.cpu k).l "pv") = (s.cpu k).l "ov"
    · rw [cas_hit s k v hins hq] at h1
      have e := rd _ _ h1
      have e1 : (s.cpu k).l "pv" = x := e.1
      have e2 : (s.cpu k).l "ov" - 1 ≠ 0 := e.2
      rw [← e1] at h0; omega
    · rw [cas_miss s k v hins hq] at h1
      exact h1 h0

/-! ## A hand-out that meets a count of zero -/

/-- **The classical case.** At tmpfs_hand_out's exchange of the count
for 1 (pc 216): the count is zero and this CPU holds the name lock;
the storage node is allocated and counted (the caller's reference,
which becomes the new use's unit); `held` already counts this use.
If a release of that node has not ended (another CPU's, from its
count down of the vnode to its count down of `held`), `held` counts
it too, so it is two at least; and while that release has not put
its unit, the storage count is two at least. So the new use and the
release in flight share neither a unit nor a count. -/
theorem handout_from_zero (h : Reach prog (init n) s) (k : Fin n) (hp : (s.cpu k).pc = 216) :
    s.g "vcnt" ((s.cpu k).l "n") = 0 ∧ holdsN (s.cpu k) ∧
    s.g "nlive" ((s.cpu k).l "n") = 1 ∧ 1 ≤ s.g "ocnt" ((s.cpu k).l "n") ∧ 1 ≤ s.g "held" 0 ∧
    ∀ j, j ≠ k → (1 ≤ rel (s.cpu j) → 2 ≤ s.g "held" 0) ∧
      (1 ≤ ownH (s.cpu j) ((s.cpu k).l "n") → 2 ≤ s.g "ocnt" ((s.cpu k).l "n")) := by
  have hi := inv_reach h
  have hl := hi.loc k
  have hlk := hl.lkNZ (by omega)
  have hz := (hi.glob k).zs ⟨hlk, hl.gotZ (by omega), hl.cZ (by omega), by omega⟩
  have hn := hl.nHo (by omega)
  have hnz := hl.hoNZ (by omega)
  have hn1 : 1 ≤ (s.cpu k).l "n" := by omega
  have hown : 1 ≤ ownH (s.cpu k) ((s.cpu k).l "n") := by
    simp only [ownH, hp, hn]; simp <;> omega
  have hpos := own_pos hi k hn1 hown
  have hmid : mid (s.cpu k) = 1 := by simp [mid, hp]
  have hcn := hi.count
  have gm := cpuSum_ge s.cpu mid k
  refine ⟨hz, holdsN_lk hlk (by omega), (live_of hi hn1 hpos).1, by omega, by omega, fun j hj => ⟨fun hr => ?_, fun ho => ?_⟩⟩
  · have := cpuSum_ge s.cpu rel j; omega
  · have o := hi.nd _ hn1
    have := sum_ge2 s hj ownH ((s.cpu k).l "n")
    have := o.unit0 hz
    omega

/-- A release's put of its unit, where the vnode has been handed out
again meanwhile, is not the last: at its count down of the storage
node the count is two at least, so the node is not freed under the
new use. -/
theorem release_not_last (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 246 ∨ (s.cpu k).pc = 249) (hv : s.g "vcnt" ((s.cpu k).l "n") ≠ 0) :
    2 ≤ s.g "ocnt" ((s.cpu k).l "n") := by
  have hi := inv_reach h
  have hl := hi.loc k
  have hn := hl.nPv (by omega)
  have hnz := hl.pvNZ (by omega)
  have hn1 : 1 ≤ (s.cpu k).l "n" := by omega
  have hown : 1 ≤ ownH (s.cpu k) ((s.cpu k).l "n") := by
    rcases hp with hp | hp <;> (simp only [ownH, hp, hn]; simp <;> omega)
  have := unit_beside h hn1 hv
  have := sum_ge s k ownH ((s.cpu k).l "n")
  omega

/-- tmpfs_hand_out's put of the caller's storage reference, where it
found the vnode in use, is not the last: the use's unit is another. -/
theorem handout_put_not_last (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 223 ∨ (s.cpu k).pc = 226) : 2 ≤ s.g "ocnt" ((s.cpu k).l "n") := by
  have hi := inv_reach h
  have hl := hi.loc k
  have hn := hl.nHo (by omega)
  have hnz := hl.hoNZ (by omega)
  have hg := hl.gotNZ (by omega)
  have hn1 : 1 ≤ (s.cpu k).l "n" := by omega
  have hown : 1 ≤ ownH (s.cpu k) ((s.cpu k).l "n") := by
    rcases hp with hp | hp <;> (simp only [ownH, hp, hn]; simp [hg] <;> omega)
  have hheld : 1 ≤ heldV (s.cpu k) ((s.cpu k).l "n") := by
    rcases hp with hp | hp <;> (simp only [heldV, hp, hn]; simp [hg] <;> omega)
  have hv := vn_pos hi k hn1 hheld
  have := unit_beside h hn1 hv
  have := sum_ge s k ownH ((s.cpu k).l "n")
  omega

/-! ## Busy, and quiet -/

/-- A CPU from its not-busy answer under the two locks to the
record's unpublishing, or with the mount to itself (its maker until
the record is published; its unmounter from the unpublishing to the
end of the teardown). -/
def quietP (c : Cpu) : Prop :=
  ((154 ≤ c.pc ∧ c.pc ≤ 160) ∧ c.l "h" = 1 ∧ c.l "r" = 2) ∨ spec c = 1

/-- **Quiet.** From a not-busy answer under the two locks to the end
of the teardown no other CPU has anything of the mount: no
reference to a vnode, no release in flight, no hand-out midway, no
reference to a storage node, no window. -/
theorem quiet (h : Reach prog (init n) s) {u j : Fin n} (hju : j ≠ u) (hq : quietP (s.cpu u)) :
    ¬ standing (s.cpu j) ∧ ∀ y, 1 ≤ y → ownH (s.cpu j) y = 0 ∧ win (s.cpu j) y = 0 := by
  have hi := inv_reach h
  have ns : ¬ standing (s.cpu j) := by
    intro hst
    rcases hq with hq | hq
    · exact quietA_excl hi hju hq hst
    · exact alone_excl hi hju hq hst
  refine ⟨ns, fun y hy => ⟨?_, ?_⟩⟩
  · by_cases e : ownH (s.cpu j) y = 0
    · exact e
    · exact (ns (own_standing (hi.loc j) hy (by omega))).elim
  · by_cases e : win (s.cpu j) y = 0
    · exact e
    · exact (ns (win_standing (hi.loc j) (y := y) (by omega))).elim

/-- **After busy answers "not busy" no hand-out can happen before
the teardown**: no other CPU is inside tmpfs_hand_out, inside an
operation of the mount, naming a node or putting a storage
reference, in a release, or holding the name lock. -/
theorem no_handout (h : Reach prog (init n) s) {u j : Fin n} (hju : j ≠ u) (hq : quietP (s.cpu u)) :
    ¬ ((65 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 85) ∨ (89 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 173) ∨
      (175 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 187) ∨ (190 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 234) ∨
      (265 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 276)) ∧ rel (s.cpu j) = 0 ∧ mid (s.cpu j) = 0 := by
  have hi := inv_reach h
  have ns := (quiet h hju hq).1
  refine ⟨fun hp => ns (st_in (hi.loc j) hp), ?_, ?_⟩
  · by_cases e : rel (s.cpu j) = 0
    · exact e
    · exact (ns (st_rel (by omega))).elim
  · by_cases e : mid (s.cpu j) = 0
    · exact e
    · exact (ns (Or.inr (Or.inr (Or.inl (by omega))))).elim

/-- At the record's unpublishing after a not-busy answer: `held` is
1, the root vnode's count is 2 (the record's reference and the
unmounter's), and no other vnode has a count. -/
theorem busy_exact (h : Reach prog (init n) s) (u : Fin n) (hp : (s.cpu u).pc = 160) :
    s.g "held" 0 = 1 ∧ s.g "vcnt" 1 = 2 ∧ ∀ y, 2 ≤ y → y ≤ NV → s.g "vcnt" y = 0 := by
  have hi := inv_reach h
  have hb := (hi.loc u).bzB (Or.inr hp)
  obtain ⟨qh, qv⟩ := (hi.glob u).qA ⟨by omega, hb⟩
  refine ⟨qh, qv, fun y hy1 hy2 => ?_⟩
  by_cases e : s.g "vcnt" y = 0
  · exact e
  · have := inUse_two s.g y 1 (by omega) (by omega) hy2 (Nat.le_refl 1) (by decide) e (by omega)
    have := hi.count
    omega

/-! ## The teardown, and a free -/

/-- **The teardown's assertions hold.** Its read of `held` is of
zero (13); of each node it frees, after the names' references are
taken off (19 to 21), the storage count is exactly the names it
took, the vnode's count is zero, and no other CPU has a hand on the
node: what tmpfs_unmount's two panics test. -/
theorem teardown_counts (h : Reach prog (init n) s) (u : Fin n) :
    ((s.cpu u).pc = 13 → s.g "held" 0 = 0 ∧ ∀ y, 1 ≤ y → y ≤ NV → s.g "vcnt" y = 0) ∧
    ((19 ≤ (s.cpu u).pc ∧ (s.cpu u).pc ≤ 21) →
      s.g "ocnt" ((s.cpu u).l "x") = (s.cpu u).l "tn" ∧ s.g "vcnt" ((s.cpu u).l "x") = 0 ∧
      s.g "names" ((s.cpu u).l "x") = 0 ∧ s.g "nlive" ((s.cpu u).l "x") = 1 ∧
      sumR s ownH ((s.cpu u).l "x") = (s.cpu u).l "tn") := by
  have hi := inv_reach h
  have hl := hi.loc u
  have key : (13 ≤ (s.cpu u).pc ∧ (s.cpu u).pc ≤ 26) → spec (s.cpu u) = 1 ∧ s.g "held" 0 = 0 ∧
      ∀ y, 1 ≤ y → y ≤ NV → s.g "vcnt" y = 0 := by
    intro hp
    have hu := hl.umNZ (Or.inl (by omega))
    have hsp : spec (s.cpu u) = 1 := by
      have e : (s.cpu u).pc ≠ 27 := by omega
      simp [spec, hu, e]
    have hd := hl.umTd (by omega)
    have hv := hl.hvZ (Or.inl (by omega))
    have hpv := hl.pvZ (by omega)
    have hho := hl.hoZ (by omega)
    have hv0 : heldV (s.cpu u) 1 = 0 := by
      have e1 : ¬ (39 ≤ (s.cpu u).pc ∧ (s.cpu u).pc ≤ 41) := by omega
      have e2 : (s.cpu u).pc ≠ 43 ∧ (s.cpu u).pc ≠ 60 ∧ (s.cpu u).pc ≠ 161 ∧ (s.cpu u).pc ≠ 129 := by omega
      simp [heldV, hd, hv, hpv, hho, e1, e2]
    have hr0 : rel (s.cpu u) = 0 := by
      unfold rel; split
      · omega
      · rfl
    have hm0 : mid (s.cpu u) = 0 := by
      unfold mid; split
      · omega
      · rfl
    have vz := alone_vz hi hsp hv0 hr0 hm0
    have a1 := (hi.glob u).alV hsp
    have a2 := (hi.glob u).alH0 hsp (by omega)
    exact ⟨hsp, by omega, vz⟩
  refine ⟨fun hp => (key (by omega)).2, fun hp => ?_⟩
  obtain ⟨hsp, _, vz⟩ := key (by omega)
  have hx := hl.xTd (by omega)
  have hn := (hi.glob u).tdN (by omega)
  have hlv := (hi.glob u).tdL (Or.inr (by omega))
  have ao := alone_own hi hsp (y := (s.cpu u).l "x") hx.1
  have hz := vz _ hx.1 hx.2
  have o := hi.nd _ hx.1
  have hown : ownH (s.cpu u) ((s.cpu u).l "x") = (s.cpu u).l "tn" := by
    have hho := hl.hoZ (by omega)
    have hpo := hl.poZ (by omega)
    have hpv := hl.pvZ (by omega)
    have hin := hl.insZ (by omega)
    have e0 : ¬ (0 = (s.cpu u).l "x") := by omega
    have e1 : ¬ ((s.cpu u).pc = 80 ∨ (s.cpu u).pc = 105 ∨ (s.cpu u).pc = 115 ∨
        (117 ≤ (s.cpu u).pc ∧ (s.cpu u).pc ≤ 122) ∨ (s.cpu u).pc = 124) := by omega
    have e2 : ¬ ((s.cpu u).l "x" = 1 ∧ 35 ≤ (s.cpu u).pc ∧ (s.cpu u).pc ≤ 38) := by omega
    have e3 : ¬ ((s.cpu u).l "x" = 1 ∧ (s.cpu u).pc = 36) := by omega
    have e4 : (s.cpu u).pc ≠ 185 := by omega
    simp [ownH, hho, hpo, hpv, hin, e0, e1, e2, e3, e4, hp]
  have := o.unit0 hz
  exact ⟨by omega, hz, hn, hlv, by omega⟩

/-- After the teardown no node is allocated and nothing is counted. -/
theorem teardown_leaves_none (h : Reach prog (init n) s) (hm : s.g "mst" 0 = 0) :
    s.g "held" 0 = 0 ∧ ∀ x, 1 ≤ x → x ≤ NV → s.g "nlive" x = 0 :=
  (inv_reach h).none hm

/-- **A storage node is freed once, with both counts at zero.** At
each free (tmpfs_release's, at 230, 253 and 274; the teardown's, at
22): the node is allocated, its storage count and its vnode's count
are zero, it has no name and is in no hand, and this CPU's is the
one window on it. -/
theorem freed_once (h : Reach prog (init n) s) (k : Fin n) {y : Nat} (hy : 1 ≤ y)
    (hw : ((s.cpu k).pc = 230 ∨ (s.cpu k).pc = 253 ∨ (s.cpu k).pc = 274) ∧ (s.cpu k).l "n" = y ∨
      (s.cpu k).pc = 22 ∧ (s.cpu k).l "x" = y) :
    s.g "nlive" y = 1 ∧ s.g "ocnt" y = 0 ∧ s.g "vcnt" y = 0 ∧ s.g "names" y = 0 ∧ sumR s ownH y = 0 ∧
    sumR s win y = 1 := by
  have hi := inv_reach h
  have hwin : 1 ≤ win (s.cpu k) y := by
    rcases hw with ⟨hp | hp | hp, e⟩ | ⟨hp, e⟩ <;> (simp only [win, hp, e]; simp)
  obtain ⟨ov0, ov1, ou0, ou1, ol0, ol1⟩ := hi.nd y hy
  have := hi.nl1 y
  have := sum_ge s k win y
  omega

/-- tmpfs_release's read of the vnode's count (229, 252, 273) is of
zero: its panic cannot fire. -/
theorem release_reads_zero (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 229 ∨ (s.cpu k).pc = 252 ∨ (s.cpu k).pc = 273) :
    s.g "vcnt" ((s.cpu k).l "n") = 0 ∧ s.g "ocnt" ((s.cpu k).l "n") = 0 := by
  have hi := inv_reach h
  have hl := hi.loc k
  have hn1 : 1 ≤ (s.cpu k).l "n" := by
    rcases hp with hp | hp | hp
    · have := hl.nHo (by omega); have := hl.hoNZ (by omega); omega
    · have := hl.nPv (by omega); have := hl.pvNZ (by omega); omega
    · have := hl.nPo (by omega); have := hl.poNZ (by omega); omega
  have hwin : 1 ≤ win (s.cpu k) ((s.cpu k).l "n") := by
    rcases hp with hp | hp | hp <;> (simp only [win, hp]; simp)
  obtain ⟨ov0, ov1, ou0, ou1, ol0, ol1⟩ := hi.nd _ hn1
  have := sum_ge s k win ((s.cpu k).l "n")
  omega

/-! ## The locks -/

/-- One holder to the name lock. -/
theorem name_lock_mutex (h : Reach prog (init n) s) (c c' : Fin n) (hc : holdsN (s.cpu c))
    (hc' : holdsN (s.cpu c')) : c = c' := by
  by_cases e : c = c'
  · exact e
  · exact (excl_N (inv_reach h) e hc hc').elim

/-- One holder to the mount lock. -/
theorem mount_lock_mutex (h : Reach prog (init n) s) (c c' : Fin n) (hc : holdsM (s.cpu c))
    (hc' : holdsM (s.cpu c')) : c = c' := by
  by_cases e : c = c'
  · exact e
  · exact (excl_M (inv_reach h) e hc hc').elim

/-- A pc inside a call of the name lock: an instruction of one of the
five acquires, a release's exchange, or the pc after it (where the
real release's other instructions stand). -/
def inNameLock (p : Nat) : Prop :=
  (69 ≤ p ∧ p ≤ 76) ∨ p = 82 ∨ p = 83 ∨ (94 ≤ p ∧ p ≤ 101) ∨ p = 107 ∨ p = 108 ∨ (144 ≤ p ∧ p ≤ 151) ∨
  p = 154 ∨ p = 155 ∨ (176 ≤ p ∧ p ≤ 183) ∨ p = 186 ∨ p = 187 ∨ (203 ≤ p ∧ p ≤ 210) ∨ p = 219 ∨ p = 220

/-- **The name lock outlives its holders and waiters.** A CPU inside
a call of the name lock is at the lock of a mount that is there, and
has something of the mount that is counted: so (`quiet`) it is not
inside one from a not-busy answer to the end of the teardown, unless
it is the unmounter, whose own call (busy's) has ended by then. -/
theorem name_lock_outlives (h : Reach prog (init n) s) (c : Fin n) (hc : inNameLock (s.cpu c).pc) :
    s.g "mst" 0 ≠ 0 ∧ standing (s.cpu c) := by
  have hi := inv_reach h
  have hst : standing (s.cpu c) := st_in (hi.loc c) (by unfold inNameLock at hc; omega)
  exact ⟨mst_nz hi hst, hst⟩

/-! ## x86-TSO -/

set_option maxRecDepth 100000 in
/-- The program stores to no shared word but by a read-modify-write. -/
theorem prog_storeFree : storeFree prog = true := by decide +kernel

/-- The invariant of every state reached under x86 total store
order, with every store buffer empty: with no plain store there is
nothing to buffer. -/
theorem inv_tso {T : SysT n} (h : ReachT prog (initT n) T) : Inv T.toSC ∧ ∀ j, T.buf j = [] :=
  ⟨inv_reach (ReachT_storeFree prog_storeFree h).1, (ReachT_storeFree prog_storeFree h).2⟩

/-- Quiet under x86-TSO. -/
theorem quiet_tso {T : SysT n} (h : ReachT prog (initT n) T) {u j : Fin n} (hju : j ≠ u)
    (hq : quietP (T.toSC.cpu u)) :
    ¬ standing (T.toSC.cpu j) ∧ ∀ y, 1 ≤ y → ownH (T.toSC.cpu j) y = 0 ∧ win (T.toSC.cpu j) y = 0 :=
  quiet (ReachT_storeFree prog_storeFree h).1 hju hq

/-- `held` under x86-TSO. -/
theorem held_is_uses_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    T.toSC.g "held" 0 = inUse T.toSC.g + cpuSum T.toSC.cpu rel + cpuSum T.toSC.cpu mid :=
  held_is_uses (ReachT_storeFree prog_storeFree h).1

/-- info: 'Files.TmpfsHeld.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach
/-- info: 'Files.TmpfsHeld.leaves_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_zero
/-- info: 'Files.TmpfsHeld.handout_from_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handout_from_zero
/-- info: 'Files.TmpfsHeld.release_not_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms release_not_last
/-- info: 'Files.TmpfsHeld.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quiet
/-- info: 'Files.TmpfsHeld.no_handout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_handout
/-- info: 'Files.TmpfsHeld.busy_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms busy_exact
/-- info: 'Files.TmpfsHeld.teardown_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_counts
/-- info: 'Files.TmpfsHeld.freed_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_once
/-- info: 'Files.TmpfsHeld.name_lock_outlives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms name_lock_outlives
/-- info: 'Files.TmpfsHeld.quiet_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quiet_tso

end Files.TmpfsHeld
