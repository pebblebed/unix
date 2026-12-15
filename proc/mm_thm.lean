-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_w1
import proc.mm_w2
import proc.mm_w3
import proc.mm_w4
import model.TSO
import concurrency.adaptive_outlive

/-!
# proc/mm_thm.lean

The mm's reference count, proved (PLAN.md, p7 and PEB-1121;
proc/INVARIANTS.md, "One mm a space"): proc/mm_inv.lean's invariant
of every reachable state of proc/mm.lean's program, any number of
CPUs, and what it is for. proc/mm.c is emitted from that program
(proc/mm_gen.lean, which imports this module).

    count_is_holders   an mm's count is the groups whose mm word
                       names it and the references in a hand
    counted_live       an mm with a count is allocated, and in no
                       allocation, teardown or free
    freed_clean        an mm not allocated has no count, is no
                       group's, in no hand, and names no space
    get_counts_live    mm_get counts up a count that is not zero
    put_counts_live    mm_put counts down a count that is not zero
    last_put_alone     from the count down that found one to the
                       free: the count is zero, no group names the
                       mm, no hand has it, and no other CPU is
                       allocating, tearing down or freeing it:
                       freed once, at zero
    fork_free_alone    the same of mm_fork's free of a copy that
                       got no space
    space_in_hand      a space in a hand has its reference, no mm
                       names it and no other hand has it
    space_put_once     so at the last put's space_put: put once,
                       then
    exe_count          a vnode's count is the mms whose `exe` word
                       names it, the references in a hand, and
                       external holders' references
    exe_get_live       mm_fork's vnode_get is of a non-NULL vnode
                       whose count is at least 1
    exe_put_live       mm_put's vnode_put is of a non-NULL vnode
                       whose count is at least 1
    exe_put_once       at mm_put's vnode_put, `mm->exe` is already
                       NULL and this CPU is alone tearing down `mm`
    exe_freed_clean    an mm not allocated names no executable vnode
    group_mm_live      a group's mm has a count, is allocated, has
                       a space, and the space has its reference
    one_mm_a_space     at most one mm names a space, and then no
                       hand has it
    call_holds_groups  a thread from its read of its group's mm
                       word to the end of its call (a memory call,
                       mm_get, mm_fork): the word still names that
                       mm, which is counted and allocated
    lock_outlives      concurrency/adaptive_outlive.lean's
                       hypothesis, of the mm's lock: a CPU inside a
                       call of the lock (an instruction of an
                       acquire, a release's exchange, the pc after
                       it, where the real release's other
                       instructions stand) is at the lock of an mm
                       that is allocated
    lock_mutex         one holder to an mm's lock
    fork_excludes_call so mm_fork's copy of the bookkeeping and a
                       memory call's section are never of one mm at
                       once
    sole_thread        at exec's switch the group's count is one
                       and no other CPU is a thread counted in it
    exec_marked, one_exec
                       a thread from its taking of its group's mark
                       to its clearing of it, exec's wait between
                       them: the mark is set, and no other thread
                       of the group is there
    prog_storeFree, inv_tso, lock_outlives_tso
                       the program has no plain store, so its
                       x86-TSO runs are its runs: the invariant and
                       the lifetime hold of every TSO-reachable
                       state, with every buffer empty

OF WHAT. A program of `model/Lang.lean`: the four functions that
are printed, and a test that stands for the callers
(proc/mm.lean's header says how and what is assumed). The lock is
the adaptive lock's specification; `lock_outlives` is of the
abstract program, at the pcs concurrency/adaptive_spec.lean's map
sends the real bodies' instructions to, as files/pipe2_safe.lean's
is. What the callers must keep for the test to be them is
proc/INVARIANTS.md's list, read and not proved.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true

namespace Proc.Mm
open Model Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

set_option linter.unusedSimpArgs false in
/-- A failed header walk, VMA splice or stack build can bypass the
mark CAS. The caller still owns the unpublished mm and transfers
it to the same put path as a lost exec race. -/
theorem exec_abort (s : Sys n) (k : Fin n) (h : Inv s)
    (hp : (s.cpu k).pc = 125) :
    Inv { s with cpu := upd s.cpu k { s.cpu k with pc := 134 } } := by
  mm_facts hp
  mm_loc1 hp

/-- info: 'Proc.Mm.exec_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exec_abort

/-! ## The step theorem -/

theorem inv_step_a (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 0 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 55) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 55 with hp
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
  · exact st47 s k v h hp
  · exact st48 s k v h hp
  · exact st49 s k v h hp
  · exact st50 s k v h hp
  · exact st51 s k v h hp
  · exact st52 s k v h hp
  · exact st53 s k v h hp
  · exact st54 s k v h hp
  · omega

theorem inv_step_b (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 55 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 110) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 55 .. 110 with hp
  · omega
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
  · omega

theorem inv_step_c (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 110 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 165) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 110 .. 165 with hp
  · omega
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
  · omega

theorem inv_step_d (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 165 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 220) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 165 .. 220 with hp
  · omega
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
  · omega

theorem inv_step_e (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 220 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 271) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 220 .. 271 with hp
  · omega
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
  · omega

set_option maxRecDepth 100000 in
/-- Every step of every CPU keeps the invariant. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h1 : (s.cpu k).pc < 55
  · exact inv_step_a s k v h (by omega) h1
  by_cases h2 : (s.cpu k).pc < 110
  · exact inv_step_b s k v h (by omega) h2
  by_cases h3 : (s.cpu k).pc < 165
  · exact inv_step_c s k v h (by omega) h3
  by_cases h4 : (s.cpu k).pc < 220
  · exact inv_step_d s k v h (by omega) h4
  by_cases h5 : (s.cpu k).pc < 271
  · exact inv_step_e s k v h (by omega) h5
  step_halted prog prog_eq h (s.cpu k).pc

/-- The invariant holds of every reachable state. -/
theorem inv_reach (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The count -/

/-- **The count is its holders**: the groups whose mm word names the
mm, and the references in a hand, complete or filling. -/
theorem count_is_holders (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) :
    s.g "refs" x = grpOf s.g x + sumR s heldM x + sumR s fillM x :=
  ((inv_reach h).mm x hx).count

/-- An mm with a count is allocated, and nobody is allocating it,
tearing it down or freeing it. -/
theorem counted_live (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) (hr : s.g "refs" x ≠ 0) :
    s.g "mlive" x = 1 ∧ sumR s alM x + sumR s tdA x + sumR s tdB x + sumR s ffM x = 0 :=
  ((inv_reach h).mm x hx).alive1 hr

/-- An mm that is not allocated has no count, is no group's, is in
no hand and names no space. -/
theorem freed_clean (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) (hf : s.g "mlive" x = 0) :
    s.g "refs" x = 0 ∧ grpOf s.g x = 0 ∧ sumR s heldM x = 0 ∧ sumR s fillM x = 0 ∧ s.g "mspace" x = 0 := by
  obtain ⟨oc, oa0, oa1, on, os, ot, oex⟩ := (inv_reach h).mm x hx
  omega

/-- mm_get counts up a count that is not zero. -/
theorem get_counts_live (h : Reach prog (init n) s) (c : Fin n) (hc : (s.cpu c).pc = 181) :
    1 ≤ s.g "refs" ((s.cpu c).l "mm") := by
  have hi := inv_reach h
  have ht := thr_at hi c (Or.inl (by simp [usesP, hc]))
  have hu := (hi.glob c).uses (by simp [usesP, hc])
  have hz := thr_gmm hi c ht.1 ht.2.1 ht.2.2
  have g2 := grpOf_pos s.g _ _ ht.2.1 hu
  have := (hi.mm ((s.cpu c).l "mm") (by omega)).count
  omega

/-- mm_put counts down a count that is not zero: at each of its two
compare-and-swaps the reference it puts is still counted. -/
theorem put_counts_live (h : Reach prog (init n) s) (c : Fin n)
    (hc : (s.cpu c).pc = 247 ∨ (s.cpu c).pc = 250) : 1 ≤ s.g "refs" ((s.cpu c).l "mm") := by
  have hi := inv_reach h
  have e := (hi.loc c).ptMm (by omega)
  have hz := (hi.loc c).ptNZ (by omega)
  have g1 := sum_ge s c heldM ((s.cpu c).l "mm")
  have hh : 1 ≤ heldM (s.cpu c) ((s.cpu c).l "mm") := by
    have hr : (s.cpu c).pc ≤ 247 ∨ ((s.cpu c).pc = 248 ∧ (s.cpu c).l "sn" ≠ (s.cpu c).l "ov") ∨
        (s.cpu c).pc = 249 ∨ (s.cpu c).pc = 250 ∨
        ((s.cpu c).pc = 251 ∧ (s.cpu c).l "sn" ≠ (s.cpu c).l "ov") ∨ 269 ≤ (s.cpu c).pc := by omega
    unfold heldM
    simp only [eq_true hr, e, and_self, ↓reduceIte]
    omega
  have := (hi.mm ((s.cpu c).l "mm") (by omega)).count
  omega

/-- **Freed once, at zero.** From the count down that found one to
the free, the mm's count is zero and it is allocated; no group's mm
word names it and no hand has a reference to it; and this CPU's is
the one allocation, teardown or free of it. -/
theorem last_put_alone (h : Reach prog (init n) s) (c : Fin n)
    (hc : 255 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 267) :
    s.g "refs" ((s.cpu c).l "mm") = 0 ∧ s.g "mlive" ((s.cpu c).l "mm") = 1 ∧
    grpOf s.g ((s.cpu c).l "mm") = 0 ∧ sumR s heldM ((s.cpu c).l "mm") = 0 ∧
    sumR s fillM ((s.cpu c).l "mm") = 0 ∧
    sumR s alM ((s.cpu c).l "mm") + sumR s tdA ((s.cpu c).l "mm") + sumR s tdB ((s.cpu c).l "mm") +
      sumR s ffM ((s.cpu c).l "mm") = 1 := by
  have hi := inv_reach h
  have e := (hi.loc c).ptMm (by omega)
  have hz := (hi.loc c).ptNZ (by omega)
  obtain ⟨oc, oa0, oa1, on, os, ot, oex⟩ := hi.mm ((s.cpu c).l "mm") (by omega)
  have om := hi.mlive1 ((s.cpu c).l "mm")
  have g1 := sum_ge s c tdA ((s.cpu c).l "mm")
  have g2 := sum_ge s c tdB ((s.cpu c).l "mm")
  have hh : 1 ≤ tdA (s.cpu c) ((s.cpu c).l "mm") + tdB (s.cpu c) ((s.cpu c).l "mm") := by
    unfold tdA tdB
    by_cases h9 : (s.cpu c).pc ≤ 256
    · have hr : 255 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 256 := by omega
      simp only [eq_true hr, or_true, and_self, ↓reduceIte]
      omega
    · have hr : 257 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 267 := by omega
      simp only [eq_true hr, and_self, ↓reduceIte]
      omega
  omega

/-- The same of mm_fork's free of a copy that got no space. -/
theorem fork_free_alone (h : Reach prog (init n) s) (c : Fin n) (hc : (s.cpu c).pc = 224) :
    s.g "refs" ((s.cpu c).l "n") = 0 ∧ s.g "mlive" ((s.cpu c).l "n") = 1 ∧
    grpOf s.g ((s.cpu c).l "n") = 0 ∧ sumR s heldM ((s.cpu c).l "n") = 0 ∧
    sumR s fillM ((s.cpu c).l "n") = 0 ∧ s.g "mspace" ((s.cpu c).l "n") = 0 := by
  have hi := inv_reach h
  have hz := (hi.loc c).nNZ (by omega)
  obtain ⟨oc, oa0, oa1, on, os, ot, oex⟩ := hi.mm ((s.cpu c).l "n") (by omega)
  have om := hi.mlive1 ((s.cpu c).l "n")
  have g1 := sum_ge s c ffM ((s.cpu c).l "n")
  have hh : 1 ≤ ffM (s.cpu c) ((s.cpu c).l "n") := by simp [ffM, hc]
  omega

/-! ## The space -/

/-- A space in a hand has its reference; no mm names it and no other
hand has it. -/
theorem space_in_hand (h : Reach prog (init n) s) (c : Fin n) {x : Nat} (hx : 1 ≤ x)
    (hh : 1 ≤ heldS (s.cpu c) x) : s.g "slive" x = 1 ∧ mmOf s.g x = 0 ∧ sumR s heldS x = 1 := by
  have hi := inv_reach h
  have := hi.space x hx
  have := hi.slive1 x
  have := sum_ge s c heldS x
  omega

/-- **The space is put once.** At the last put's space_put the space
is one, it has its reference, no mm names it any more and no other
hand has it. -/
theorem space_put_once (h : Reach prog (init n) s) (c : Fin n) (hc : (s.cpu c).pc = 257) :
    (s.cpu c).l "sp" ≠ 0 ∧ s.g "slive" ((s.cpu c).l "sp") = 1 ∧ mmOf s.g ((s.cpu c).l "sp") = 0 ∧
    sumR s heldS ((s.cpu c).l "sp") = 1 := by
  have hz := ((inv_reach h).loc c).spNZ hc
  exact ⟨hz, space_in_hand h c (by omega) (by simp [heldS, hc])⟩

/-- At most one mm names a space, and then no hand has it. -/
theorem one_mm_a_space (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) :
    mmOf s.g x + sumR s heldS x ≤ 1 := by
  have hi := inv_reach h
  have := hi.space x hx
  have := hi.slive1 x
  omega

/-- **A live mm's space is live.** The mm a group's word names has a
count and is allocated; it has a space, and the space has its
reference. -/
theorem group_mm_live (h : Reach prog (init n) s) {j : Nat} (hj : j ≤ NG) (hm : s.g "gmm" j ≠ 0) :
    1 ≤ s.g "refs" (s.g "gmm" j) ∧ s.g "mlive" (s.g "gmm" j) = 1 ∧ s.g "mspace" (s.g "gmm" j) ≠ 0 ∧
    s.g "slive" (s.g "mspace" (s.g "gmm" j)) = 1 := by
  have hi := inv_reach h
  obtain ⟨oc, oa0, oa1, on, os, ot, oex⟩ := hi.mm (s.g "gmm" j) (by omega)
  have g2 := grpOf_pos s.g j _ hj rfl
  have hr : 1 ≤ s.g "refs" (s.g "gmm" j) := by omega
  have hl : s.g "mlive" (s.g "gmm" j) = 1 := by omega
  have hsp : s.g "mspace" (s.g "gmm" j) ≠ 0 := by omega
  have hB : s.g "gmm" j ≤ NM := by
    have hB := hi.mliveB (s.g "gmm" j)
    simp only [NM] at hB ⊢; omega
  have g3 := mmOf_pos s.g _ _ hB rfl
  have := hi.space (s.g "mspace" (s.g "gmm" j)) (by omega)
  have := hi.slive1 (s.g "mspace" (s.g "gmm" j))
  exact ⟨hr, hl, hsp, by omega⟩

/-! ## The callers' reads, and the lock -/

/-- From a thread's read of its group's mm word to the end of its
call on that mm, the word still names it; the mm is one, it has a
count and it is allocated. -/
theorem call_holds_groups (h : Reach prog (init n) s) (c : Fin n) (hc : usesP (s.cpu c).pc) :
    s.g "gmm" ((s.cpu c).l "g") = (s.cpu c).l "mm" ∧ (s.cpu c).l "mm" ≠ 0 ∧
    1 ≤ s.g "refs" ((s.cpu c).l "mm") ∧ s.g "mlive" ((s.cpu c).l "mm") = 1 := by
  have hi := inv_reach h
  have ht := thr_at hi c (Or.inl hc)
  have hu := (hi.glob c).uses hc
  have hz := thr_gmm hi c ht.1 ht.2.1 ht.2.2
  have hl := group_mm_live h ht.2.1 hz
  rw [hu] at hl hz
  exact ⟨hu, hz, hl.1, hl.2.1⟩

/-! ## The executable vnode -/

/-- **The executable vnode's count is its holders**: the mms whose
`exe` word names it, the references in a hand, and external holders'
references (who never take `vcnt` below what they hold). -/
theorem exe_count (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x) :
    s.g "vcnt" x = exOf s.g x + sumR s heldV x + s.g "vext" x :=
  (inv_reach h).vnode x hx

/-- **mm_fork's vnode_get is of a live vnode**: at `vnode_get(ex)`
(215), `ex` is non-NULL, still named by `mm->exe`, and its count is
at least 1. -/
theorem exe_get_live (h : Reach prog (init n) s) (c : Fin n) (hc : (s.cpu c).pc = 215) :
    (s.cpu c).l "ex" ≠ 0 ∧ s.g "mexe" ((s.cpu c).l "mm") = (s.cpu c).l "ex" ∧
    1 ≤ s.g "vcnt" ((s.cpu c).l "ex") := by
  have hi := inv_reach h
  have hz := (hi.loc c).exNZ (by omega)
  have he := (hi.glob c).usesE (by simp [forkUsesE, hc])
  have hlive := call_holds_groups h c (by simp [usesP, hc])
  have hB : (s.cpu c).l "mm" ≤ NM := by
    have hB := hi.mliveB ((s.cpu c).l "mm")
    simp only [NM] at hB ⊢; omega
  have g2 := exOf_pos s.g _ _ hB he
  have hv := hi.vnode ((s.cpu c).l "ex") (by omega)
  exact ⟨hz, he, by omega⟩

/-- **mm_put's vnode_put is of a live vnode**: at each of
`vnode_put(ex)`'s compare-and-swaps (260, 263), `ex` is non-NULL and
its count is at least 1 (the reference taken off `mm->exe` is still
counted). -/
theorem exe_put_live (h : Reach prog (init n) s) (c : Fin n)
    (hc : (s.cpu c).pc = 260 ∨ (s.cpu c).pc = 263) :
    (s.cpu c).l "ex" ≠ 0 ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "ex") := by
  have hi := inv_reach h
  have hz := (hi.loc c).exNZ (by omega)
  have g1 := sum_ge s c heldV ((s.cpu c).l "ex")
  have hh : 1 ≤ heldV (s.cpu c) ((s.cpu c).l "ex") := by
    unfold heldV
    rcases hc with hc | hc <;> simp [hc]
  have hv := hi.vnode ((s.cpu c).l "ex") (by omega)
  exact ⟨hz, by omega⟩

/-- **The executable vnode is put once per mm freed**: at `mm_put`'s
`vnode_put(ex)` (259..264), `mm->exe` is already NULL, `mm`'s count
is zero, no group or hand names `mm`, and this CPU is the sole CPU
tearing down `mm`. -/
theorem exe_put_once (h : Reach prog (init n) s) (c : Fin n)
    (hc : 259 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 264) :
    s.g "mexe" ((s.cpu c).l "mm") = 0 ∧ s.g "refs" ((s.cpu c).l "mm") = 0 ∧
    s.g "mlive" ((s.cpu c).l "mm") = 1 ∧ grpOf s.g ((s.cpu c).l "mm") = 0 ∧
    sumR s heldM ((s.cpu c).l "mm") = 0 ∧ sumR s fillM ((s.cpu c).l "mm") = 0 ∧
    sumR s alM ((s.cpu c).l "mm") + sumR s tdA ((s.cpu c).l "mm") +
      sumR s tdB ((s.cpu c).l "mm") + sumR s ffM ((s.cpu c).l "mm") = 1 := by
  have hi := inv_reach h
  have hz : s.g "mexe" ((s.cpu c).l "mm") = 0 := by
    have hm := (hi.loc c).ptMm (by omega)
    have hn := (hi.loc c).ptNZ (by omega)
    have hx := (hi.mm ((s.cpu c).l "mm") (by omega)).exClean
    have hg := sum_ge s c tdB ((s.cpu c).l "mm")
    have hr : 257 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 267 := by omega
    simp [tdB, hr.1, hr.2] at hg
    omega
  have ha := last_put_alone h c (by omega)
  exact ⟨hz, ha⟩

/-- An mm that is not allocated names no executable vnode. -/
theorem exe_freed_clean (h : Reach prog (init n) s) {x : Nat} (hx : 1 ≤ x)
    (hf : s.g "mlive" x = 0) : s.g "mexe" x = 0 := by
  have := ((inv_reach h).mm x hx).exClean
  omega

/-- The program's calls of the mm's lock: the memory call's acquire
and release, and mm_fork's. -/
def mmSites : Sites := ⟨[72, 196], [81, 221]⟩

set_option maxRecDepth 100000 in
/-- They are the program's calls of the lock, and all of them. -/
theorem mmSites_ok : mmSites.ok prog = true := by decide +kernel

theorem inCall_pcs {p : Nat} (hp : mmSites.inCall p = true) :
    (72 ≤ p ∧ p ≤ 79) ∨ p = 81 ∨ p = 82 ∨ (196 ≤ p ∧ p ≤ 203) ∨ p = 221 ∨ p = 222 := by
  simp only [Sites.inCall, mmSites, acqLen_eq, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  omega

/-- **The lock outlives its holders and waiters**
(concurrency/adaptive_outlive.lean's `LockOutlives`): every CPU
inside a call of an mm's lock is at the lock of an mm that is
allocated. -/
theorem lock_outlives (h : Reach prog (init n) s) :
    LockOutlives mmSites (fun g l => g "mlive" l = 1) s := by
  intro c hc
  have hp := inCall_pcs hc
  have hl := ((inv_reach h).loc c).lMm (by omega)
  have := call_holds_groups h c (by unfold usesP; omega)
  rw [hl]; exact this.2.2.2

/-- One holder to an mm's lock. -/
theorem lock_mutex (h : Reach prog (init n) s) (c c' : Fin n) (hc : holdsL (s.cpu c))
    (hc' : holdsL (s.cpu c')) (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  have hi := inv_reach h
  have h1 := (hi.glob c).holds hc
  have h2 := (hi.glob c').holds hc'
  rw [hl, h2, hi.ids, hi.ids] at h1
  exact Fin.ext (by omega)

/-- mm_fork's copy of the bookkeeping (219) and a memory call's
section (80) are never of one mm at once. -/
theorem fork_excludes_call (h : Reach prog (init n) s) (c c' : Fin n) (hc : (s.cpu c).pc = 219)
    (hc' : (s.cpu c').pc = 80) : (s.cpu c).l "mm" ≠ (s.cpu c').l "mm" := by
  intro e
  have hi := inv_reach h
  have l1 := (hi.loc c).lMm (by omega)
  have l2 := (hi.loc c').lMm (by omega)
  have := lock_mutex h c c' (by unfold holdsL; omega) (by unfold holdsL; omega) (by rw [l1, l2, e])
  subst this; omega

/-- At exec's switch the group's count of threads is one, and no
other CPU is a thread counted in the group. -/
theorem sole_thread (h : Reach prog (init n) s) (c c' : Fin n) (hc : (s.cpu c).pc = 132) (hne : c' ≠ c) :
    s.g "gnt" ((s.cpu c).l "g") = 1 ∧ thrT (s.cpu c') ((s.cpu c).l "g") = 0 := by
  have hi := inv_reach h
  have h1 := (hi.glob c).sole (Or.inr (Or.inr hc))
  have ht := thr_at hi c (Or.inr (by omega))
  refine ⟨h1, ?_⟩
  have o := hi.gr _ ht.1 ht.2.1
  have := sum_ge2 s hne thrT ((s.cpu c).l "g")
  have := o.thrB; have := o.thrN
  omega

/-- A thread past its exec's mark, from the compare-and-swap that
took it to the exchange that clears it, the wait between them: its
group's mark is set, and it is the one thread of the group there. -/
theorem exec_marked (h : Reach prog (init n) s) (c : Fin n)
    (hc : 127 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 131) :
    s.g "gex" ((s.cpu c).l "g") = 1 ∧ sumR s exT ((s.cpu c).l "g") = 1 := by
  have hi := inv_reach h
  have hz := (hi.loc c).gNZ (by omega)
  have e := hi.ex ((s.cpu c).l "g") (by omega)
  have e1 := hi.ex1 ((s.cpu c).l "g")
  have g1 := sum_ge s c exT ((s.cpu c).l "g")
  have hh : 1 ≤ exT (s.cpu c) ((s.cpu c).l "g") := by
    unfold exT
    simp only [eq_true hc, or_true, and_self, ↓reduceIte]
    omega
  omega

/-- **One exec a group.** Two CPUs in exec's wait, or anywhere from
the mark's taking to its clearing, are not threads of one group: of
the threads of a group that exec at once, one waits, and the wait
is not one that two can be in. -/
theorem one_exec (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : 127 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 131) (hc' : 127 ≤ (s.cpu c').pc ∧ (s.cpu c').pc ≤ 131)
    (hg : (s.cpu c).l "g" = (s.cpu c').l "g") : c = c' := by
  refine Classical.byContradiction (fun hne => ?_)
  have hi := inv_reach h
  have m := exec_marked h c hc
  have g2 := sum_ge2 s hne exT ((s.cpu c).l "g")
  have h1 : 1 ≤ exT (s.cpu c) ((s.cpu c).l "g") := by
    unfold exT
    simp only [eq_true hc, or_true, and_self, ↓reduceIte]
    omega
  have h2 : 1 ≤ exT (s.cpu c') ((s.cpu c).l "g") := by
    unfold exT
    simp only [eq_true hc', hg, or_true, and_self, ↓reduceIte]
    omega
  omega

/-! ## x86-TSO -/

set_option maxRecDepth 100000 in
/-- The program stores to no shared word but by a read-modify-write. -/
theorem prog_storeFree : storeFree prog = true := by decide +kernel

/-- The invariant of every state reached under x86 total store
order, with every store buffer empty: with no plain store there is
nothing to buffer. -/
theorem inv_tso {T : SysT n} (h : ReachT prog (initT n) T) : Inv T.toSC ∧ ∀ j, T.buf j = [] :=
  ⟨inv_reach (ReachT_storeFree prog_storeFree h).1, (ReachT_storeFree prog_storeFree h).2⟩

/-- The lock's lifetime under x86-TSO. -/
theorem lock_outlives_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    LockOutlives mmSites (fun g l => g "mlive" l = 1) T.toSC :=
  lock_outlives (ReachT_storeFree prog_storeFree h).1

/-- info: 'Proc.Mm.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach
/-- info: 'Proc.Mm.last_put_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last_put_alone
/-- info: 'Proc.Mm.space_put_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms space_put_once
/-- info: 'Proc.Mm.exe_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exe_count
/-- info: 'Proc.Mm.exe_get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exe_get_live
/-- info: 'Proc.Mm.exe_put_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exe_put_live
/-- info: 'Proc.Mm.exe_put_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exe_put_once
/-- info: 'Proc.Mm.exe_freed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exe_freed_clean
/-- info: 'Proc.Mm.group_mm_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms group_mm_live
/-- info: 'Proc.Mm.lock_outlives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_outlives
/-- info: 'Proc.Mm.fork_excludes_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fork_excludes_call
/-- info: 'Proc.Mm.sole_thread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sole_thread
/-- info: 'Proc.Mm.one_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_exec
/-- info: 'Proc.Mm.lock_outlives_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_outlives_tso

end Proc.Mm
