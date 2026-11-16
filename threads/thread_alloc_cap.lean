-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import model.Count
import model.Progress
import threads.thread_alloc_step
import threads.thread_alloc_tso

/-!
# threads/thread_alloc_cap.lean

The cap on live threads (PLAN.md, X11c; threads/INVARIANTS.md,
"Threads are capped"): of threads/thread_alloc.lean's program, in
every state any number of CPUs reach, the live threads are at most
the cap, whatever number the cap is: `cap`, the program's parameter,
the C's word `thread_cap` that the boot stores once (PLAN.md, t2;
thread_alloc.lean, "The cap"). With the boot's check that the word
is at most THREADS_MAX (threads/threads_max.lean, the compile-time
maximum), they are at most THREADS_MAX, as the statements were
until 2026-11-16.

The program. `thread_alloc` begins with `thread_live_take()`: under
the thread cache's lock it reads the count `thread_live` (`clive`)
and, below the cap, stores it one higher; the count read is its
answer, and at the cap or above `thread_alloc` answers
THREAD_NONE with nothing else done. A caller that has its place and
then finds no unit (the cache empty, and no memory or no leave to
block) gives the place back, `thread_live_drop()`, and answers
THREAD_NONE too. `thread_free` drops after its push.

What is live. The test's CPU in its second arm is a thread's life as
the cache sees it (thread_alloc.lean), and `n` is any number, so the
CPUs with a place are the live threads: `cnt c` is 1 from the take's
store to a drop's store, read off the pc, and at the few pcs where
the pc does not say, off the local that does (`nl` below the cap
just after the take; `t` not THREAD_NONE where the failed paths
join the path with a record).

The invariant (`Cap`): the count is the sum of `cnt` over the CPUs,
and is at most the cap; a CPU between a section's load of the
count and its store has the count in `nl`, which holds because the
count's three stores are inside the lock's sections and no two CPUs
are inside one (thread_alloc_step.lean, `LockInv.mutex`; the old
invariant is carried beside this one and not proved again). The
take's and the drops' sections are not sequential runs here
(thread_alloc_inv.lean, `critBody`): each of their pcs is a case.

Theorems, for any number of CPUs and every cap: `live_capped` (the
count is the CPUs with a place, at most the cap), `threads_capped`
(the CPUs holding a record `thread_alloc` returned, to their
`thread_free`'s drop, are at most the cap), `threads_capped_max`
(at most THREADS_MAX, for a cap that is), `capped_none` (a `thread_alloc`
that read the count at the cap answers THREAD_NONE), `drop_real`
(a drop's subtraction is from a count of at least one, so the C's
does not wrap), and the first two of the drained state under x86-TSO
(`live_capped_tso`, `threads_capped_tso`, over
thread_alloc_tso.lean's `cache_tso`: the count is a plain store
under the lock, in the footprint with the cache's words).

No proof here reads the cap: it is a variable, and the theorems are
of each of its values. THREADS_MAX is named in `threads_capped_max`
alone, and not read.

Assumptions beyond the model: thread_alloc.lean's. The addition does
not wrap: the count is at most the cap, a 64-bit word. What the
model does not have: that `thread_cap` is stored once before the
first `thread_alloc` and never after, and is at most THREADS_MAX
(threads/thread_alloc_unit.c, thread_cap_init, trusted); that every
thread but the idle threads is made by
`thread_alloc` and ends in `thread_free` (scheduler/sched.c,
`thread_new`, trusted; threads/thread_life.lean's reaper, which
calls `thread_free` once a zombie: `recycle_unlisted`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace Threads.Alloc
open Model

variable {n cap : Nat}

/-- 1 where the CPU has a place among the live threads: from the
take's store (36) to a drop's (79, 113). At 38 to 40 the take has
returned and `nl` says whether it stored; at 83 and 85 to 87 the
paths with no record have joined, and `t` says. -/
def cnt (cap : Nat) (c : Cpu) : Nat :=
  if 38 ≤ c.pc ∧ c.pc ≤ 40 then (if c.l "nl" < cap then 1 else 0)
  else if c.pc = 83 ∨ (85 ≤ c.pc ∧ c.pc ≤ 87) then (if c.l "t" = 0 then 0 else 1)
  else if c.pc = 37 ∨ (41 ≤ c.pc ∧ c.pc ≤ 79) ∨ (88 ≤ c.pc ∧ c.pc ≤ 113) then 1 else 0

/-- What a CPU's locals say of the count: inside a count's section,
past its load, `nl` is the count; the take stores only below the
cap; the path that gives a place back has no record. -/
def CapCpu (cap : Nat) (g : Store) (c : Cpu) : Prop :=
  ((c.pc = 35 ∨ c.pc = 36 ∨ c.pc = 79 ∨ c.pc = 113) → c.l "nl" = g "clive" 0) ∧
  ((c.pc = 36 ∨ c.pc = 37) → c.l "nl" < cap) ∧
  ((71 ≤ c.pc ∧ c.pc ≤ 82) → c.l "t" = 0)

/-- The cap's invariant. -/
structure Cap (cap : Nat) (s : Sys n) : Prop where
  sum  : s.g "clive" 0 = cpuSum s.cpu (cnt cap)
  le   : s.g "clive" 0 ≤ cap
  cpus : ∀ c, (CapCpu cap) s.g (s.cpu c)

/-- A step that leaves the count and its CPU's place as they were. -/
theorem Cap.frame {s : Sys n} (h : Cap cap s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hg : g' "clive" 0 = s.g "clive" 0) (hc : (cnt cap) c' = (cnt cap) (s.cpu k)) (hk : (CapCpu cap) g' c') :
    Cap cap { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨?_, ?_, fun c => ?_⟩
  · have := cpuSum_upd s.cpu k c' (cnt cap)
    have := h.sum
    show g' "clive" 0 = cpuSum (upd s.cpu k c') (cnt cap)
    omega
  · show g' "clive" 0 ≤ cap
    rw [hg]; exact h.le
  · by_cases hck : c = k
    · subst hck; simpa using hk
    · have := h.cpus c
      simpa [CapCpu, hg, upd_apply, hck] using this

/-- A store of the count, by the one CPU inside a section. -/
theorem Cap.write {s : Sys n} (h : Cap cap s) (k : Fin n)
    (hmx : ∀ j, j ≠ k → ¬ inCrit (s.cpu j).pc) (g' : Store) (c' : Cpu)
    (hsum : g' "clive" 0 + (cnt cap) (s.cpu k) = s.g "clive" 0 + (cnt cap) c')
    (hle : g' "clive" 0 ≤ cap) (hk : (CapCpu cap) g' c') :
    Cap cap { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨?_, hle, fun c => ?_⟩
  · have := cpuSum_upd s.cpu k c' (cnt cap)
    have := h.sum
    show g' "clive" 0 = cpuSum (upd s.cpu k c') (cnt cap)
    omega
  · by_cases hck : c = k
    · subst hck; simpa using hk
    · have hc := h.cpus c
      have hn := hmx c hck
      simp only [upd_apply, hck, ite_false]
      exact ⟨fun hp => absurd (by unfold inCrit; omega) hn, hc.2.1, hc.2.2⟩

/-- The simp set that evaluates one step at a known pc. -/
macro "qstep" hp:ident : tactic =>
  `(tactic| simp [step, $hp:ident, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at])

set_option hygiene false in
/-- A step that writes no count: the place and the facts, at the new
pc. -/
macro "cframe" hp:ident : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (try simp [CapCpu, $hp:ident] at hk)
      refine Cap.frame h k _ _ ?_ ?_ ?_
      · first | rfl | simp [Store.set_def]
      · (simp [cnt, $hp:ident, upd_apply]) <;> first | omega | grind
      · (simp [CapCpu, upd_apply, Store.set_def]) <;> first | omega | grind))

set_option hygiene false in
/-- A branch, both ways. -/
macro "cbr" hp:ident : tactic =>
  `(tactic| (
      simp [step, $hp:ident, execInstr]
      split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc <;> cframe $hp))

/-- Every step of every CPU keeps the cap's invariant, where the
cache's holds. -/
theorem cap_step (s : Sys n) (k : Fin n) (v : Nat) (hI : Inv s) (h : Cap cap s) :
    Cap cap (step (prog cap) s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 119 with hp
  · omega
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · -- unit_new's claim of a record
    by_cases hc : s.g "born" ((s.cpu k).l "u") = 0 <;>
      simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc] <;> cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · -- 36: the take's store: one more, below the cap
    have hk := h.cpus k
    simp [CapCpu, hp] at hk
    qstep hp
    refine Cap.write h k (fun j hj hin => hI.lock.mutex hj hin (by simp [inCrit, hp])) _ _ ?_ ?_ ?_
    · simp [Store.set_def, cnt, hp]; omega
    · simp [Store.set_def]; omega
    · (simp [CapCpu]) <;> omega
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · -- unit_new's claim of a record
    by_cases hc : s.g "born" ((s.cpu k).l "u") = 0 <;>
      simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc] <;> cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · -- 79: a drop's store: one fewer
    have hk := h.cpus k
    simp [CapCpu, hp] at hk
    have h1 : (cnt cap) (s.cpu k) = 1 := by simp [cnt, hp]
    have hge := cpuSum_ge s.cpu (cnt cap) k
    have hsum := h.sum
    qstep hp
    refine Cap.write h k (fun j hj hin => hI.lock.mutex hj hin (by simp [inCrit, hp])) _ _ ?_ ?_ ?_
    · simp [Store.set_def, cnt, hp]; omega
    · have := h.le; simp [Store.set_def]; omega
    · (simp [CapCpu]) <;> omega
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · cbr hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · -- 113: a drop's store: one fewer
    have hk := h.cpus k
    simp [CapCpu, hp] at hk
    have h1 : (cnt cap) (s.cpu k) = 1 := by simp [cnt, hp]
    have hge := cpuSum_ge s.cpu (cnt cap) k
    have hsum := h.sum
    qstep hp
    refine Cap.write h k (fun j hj hin => hI.lock.mutex hj hin (by simp [inCrit, hp])) _ _ ?_ ?_ ?_
    · simp [Store.set_def, cnt, hp]; omega
    · have := h.le; simp [Store.set_def]; omega
    · (simp [CapCpu]) <;> omega
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · qstep hp; cframe hp
  · have : step (prog cap) s k v = s := by
      unfold step
      have : (prog cap)[(s.cpu k).pc]? = none := by
        rw [List.getElem?_eq_none_iff, prog_eq]; simpa using hp
      rw [this]
    rw [this]; exact h

theorem cap_init (n : Nat) : Cap cap (init n) where
  sum := by
    have : cpuSum (init n).cpu (cnt cap) = 0 := cpuSum_eq_zero fun c => by simp [init, cnt]
    rw [this]; rfl
  le := Nat.zero_le _
  cpus := fun c => by simp [init, CapCpu]

/-- The cap's invariant, of every reachable state. -/
theorem cap_reach {s : Sys n} (h : Reach (prog cap) (init n) s) : Cap cap s :=
  (Reach.inv (P := fun s => Inv s ∧ Cap cap s) ⟨inv_init n, cap_init n⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, cap_step s k v hs.1 hs.2⟩) h).2

/-! ## The theorems -/

/-- The count is the CPUs with a place among the live threads, and
they are at most the cap. -/
theorem live_capped {s : Sys n} (h : Reach (prog cap) (init n) s) :
    s.g "clive" 0 = cpuSum s.cpu (cnt cap) ∧ cpuSum s.cpu (cnt cap) ≤ cap := by
  have hc := cap_reach h
  exact ⟨hc.sum, hc.sum ▸ hc.le⟩

/-- 1 where the CPU holds a record `thread_alloc` returned and has
not dropped its place: the test's thread, from `live` to its
`thread_free`'s drop. -/
def alive (c : Cpu) : Nat := if 88 ≤ c.pc ∧ c.pc ≤ 113 then 1 else 0

theorem alive_le (c : Cpu) : alive c ≤ (cnt cap) c := by
  unfold alive
  split
  · have : (cnt cap) c = 1 := by
      unfold cnt
      simp [show ¬ (38 ≤ c.pc ∧ c.pc ≤ 40) by omega,
        show ¬ (c.pc = 83 ∨ (85 ≤ c.pc ∧ c.pc ≤ 87)) by omega,
        show c.pc = 37 ∨ (41 ≤ c.pc ∧ c.pc ≤ 79) ∨ (88 ≤ c.pc ∧ c.pc ≤ 113) by omega]
    omega
  · exact Nat.zero_le _

/-- The live threads are at most the cap. -/
theorem threads_capped {s : Sys n} (h : Reach (prog cap) (init n) s) :
    cpuSum s.cpu alive ≤ cap :=
  Nat.le_trans (cpuSum_mono fun c => alive_le (s.cpu c)) (live_capped h).2

/-- The live threads are at most THREADS_MAX, the compile-time
maximum, where the boot's cap is: the statement other modules cite
(scheduler/INVARIANTS.md, "What the cap on threads bounds"). -/
theorem threads_capped_max (hcap : cap ≤ THREADS_MAX) {s : Sys n}
    (h : Reach (prog cap) (init n) s) : cpuSum s.cpu alive ≤ THREADS_MAX :=
  Nat.le_trans (threads_capped h) hcap

/-- A `thread_alloc` that read the count at the cap goes to 84, the
assignment of THREAD_NONE to its answer, and to nothing else of its
body. -/
theorem capped_none (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 40)
    (hcap : ¬ (s.cpu k).l "nl" < cap) : ((step (prog cap) s k v).cpu k).pc = 84 := by
  simp [step, hp, execInstr, Cond.eval, Expr.eval, hcap]

/-- A drop subtracts from a count of at least one. -/
theorem drop_real {s : Sys n} (h : Reach (prog cap) (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 79 ∨ (s.cpu k).pc = 113) : 1 ≤ (s.cpu k).l "nl" := by
  have hc := cap_reach h
  have hk := (hc.cpus k).1 (by omega)
  have h1 : (cnt cap) (s.cpu k) = 1 := by rcases hp with hp | hp <;> simp [cnt, hp]
  have := cpuSum_ge s.cpu (cnt cap) k
  have := hc.sum
  omega

/-! ## Under x86-TSO -/

section tso
variable {T : SysT n}

/-- The count of the drained state is the CPUs with a place, at most
cap, under TSO. -/
theorem live_capped_tso (h : ReachT (prog cap) (initT n) T) :
    T.view.g "clive" 0 = cpuSum T.view.cpu (cnt cap) ∧ cpuSum T.view.cpu (cnt cap) ≤ cap :=
  live_capped (cache_tso h).1

/-- The live threads are at most the cap, under TSO. -/
theorem threads_capped_tso (h : ReachT (prog cap) (initT n) T) :
    cpuSum T.view.cpu alive ≤ cap :=
  threads_capped (cache_tso h).1

/-- At most THREADS_MAX where the boot's cap is, under TSO. -/
theorem threads_capped_max_tso (hcap : cap ≤ THREADS_MAX) (h : ReachT (prog cap) (initT n) T) :
    cpuSum T.view.cpu alive ≤ THREADS_MAX :=
  Nat.le_trans (threads_capped_tso h) hcap

end tso

/-- info: 'Threads.Alloc.live_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms live_capped

/-- info: 'Threads.Alloc.threads_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms threads_capped

/-- info: 'Threads.Alloc.threads_capped_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms threads_capped_max

/-- info: 'Threads.Alloc.capped_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms capped_none

/-- info: 'Threads.Alloc.drop_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drop_real

/-- info: 'Threads.Alloc.live_capped_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms live_capped_tso

/-- info: 'Threads.Alloc.threads_capped_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms threads_capped_tso

end Threads.Alloc
