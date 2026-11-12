-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue2_h
import model.Lag

/-!
# scheduler/runqueue2_tso.lean

The run queue's second family under x86-TSO (PLAN.md, "Memory
model"), as scheduler/runqueue_tso.lean is the first's. The theorems
of scheduler/runqueue2_thm.lean are proved under the sequentially
consistent semantics; this module carries them to every x86-TSO
state the program reaches, read of `T.view`, the state with every
store buffer drained, with `T`'s own pcs and locals.

Three kinds of read of shared words are in the program. The lists'
words (`qhead`, `qtail`, `qnext`, `qprev`, `qof`, `qlv`) are read
and stored under the queue's core lock, with one exception. The
thread state word is stored plainly (RUNNABLE under the lock, BLOCKED
under none) and compare-and-swapped by any CPU: model/Lag.lean's
theorem covers both of these at once. The exception is the requeue's
first read of `qof[t]`, unlocked by design and made with the
caller's stores possibly pending: scheduler/runqueue2_h.lean reads
it as any value, which model/Havoc.lean makes exact (every TSO run
of the program is a TSO run of `progH`, the program with that load a
`choose`), and model/Lag.lean is applied to `progH`.

The windows `Wq` are the pcs from a plain store to the next
read-modify-write. Four plain loads are inside one: the insert's
reads of its list's head (pcs 48, 127) and tail (53, 132), after
the insert, or in the requeue the removal before it, has stored. So
the stable set of a CPU from its section's first store to its last
(pcs 38 to 58, 126 to 138) is the heads and tails of its queue, the
words at `q * NPRIO + level`; its own steps keep `q`, and what keeps
another CPU's write off them is the lock: a write to a head or a
tail is the pop's, the removal's or the insert's, inside a section
and at its own queue's index, and `lock_exclusive` says two CPUs are
not in one queue's section.

What is proved, for every x86-TSO state `T` the program reaches:

* `runqueue2_tso`: `T.view` satisfies the invariant, so every
  theorem of scheduler/runqueue2_thm.lean holds of it:
  `queues_separate_tso`, `runnable_iff_tso`, `active_owned_tso`,
  `owned_off_fifo_tso`, `blocked_nowhere_tso`, `take_is_best_tso`,
  `claim_wins_tso`, `lock_exclusive_tso`, `requeue_moves_tso`.
* `queues_separate_mem_tso`: memory itself, with the buffers as they
  are, is the memory of a state that satisfies the invariant, so the
  lists in memory are duplicate-free and pairwise disjoint at every
  moment, not only once the buffers drain.
* `runqueue2_buffers_tso`: a CPU outside the windows, in particular
  one that has released a queue's lock or is spinning for one, has
  nothing pending.

What it does not cover: the section bound, which counts SC steps of
the holder and wants a trace form; the scheduler loop's use of the
queue around a `switch` (scheduler/loop_tso2.lean); one thread per
CPU, no interrupt inside a section, and the C compiler, as in
model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.RunQueue2
open Model

variable {n : Nat}

/-! ## The windows and the per-instruction check -/

/-- The windows: from a plain store to the next read-modify-write (and
the pc off the program's end, which the loop's test names). -/
def Wq (pc : Nat) : Bool :=
  decide (pc ≤ 9 ∨ (11 ≤ pc ∧ pc ≤ 13) ∨ (38 ≤ pc ∧ pc ≤ 59) ∨ (62 ≤ pc ∧ pc ≤ 67) ∨
          (73 ≤ pc ∧ pc ≤ 75) ∨ (94 ≤ pc ∧ pc ≤ 101) ∨ pc = 103 ∨ (111 ≤ pc ∧ pc ≤ 113) ∨
          (115 ≤ pc ∧ pc ≤ 119) ∨ (126 ≤ pc ∧ pc ≤ 139) ∨ 142 ≤ pc)

set_option maxRecDepth 100000 in
theorem windows_check : windowsCheck progH Wq = true := by decide +kernel

theorem windows : Windows progH (fun pc => Wq pc = true) := Windows.of_check windows_check

/-- From a section's first list store to its last. -/
def inIns (pc : Nat) : Bool := decide ((38 ≤ pc ∧ pc ≤ 58) ∨ (126 ≤ pc ∧ pc ≤ 138))

/-- A store to a head or a tail. -/
def wrPc (pc : Nat) : Bool :=
  pc == 38 || pc == 42 || pc == 51 || pc == 56 || pc == 94 || pc == 130 || pc == 135

/-- The per-instruction facts: a plain load in a window is the
insert's of its head (48, 127) or its tail (53, 132), at index `i`; a
write to a head or a tail is at one of seven pcs, at index `i`; a
non-draining instruction of a window that can step into a section's
stores is itself among them and does not assign `q`; and there is no
`switch`. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
   | .load _ r => !Wq pc || ((pc == 48 || pc == 127) && r == qheadAt (.var "i")) ||
       ((pc == 53 || pc == 132) && r == qtailAt (.var "i"))
   | _ => true) &&
  (match ins.wref? with
   | some r => !(r.name == "qhead" || r.name == "qtail") ||
       (wrPc pc && r.idx == some (.var "i"))
   | none => true) &&
  (!Wq pc || ins.drains || !((ins.nextPcs pc).any inIns) ||
     (inIns pc && ins.def? != some "q")) &&
  (match ins with | .switch .. => false | _ => true)

def progCheck : Bool :=
  (List.range progH.length).all fun pc =>
    match progH[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem prog_check : progCheck = true := by decide +kernel

theorem key (pc : Nat) (ins : Instr) (hins : progH[pc]? = some ins) : insCheck pc ins = true := by
  have hlt : pc < progH.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_check pc (List.mem_range.2 hlt)
  simpa [hins] using this

theorem no_switch {pc : Nat} {a b : Expr} (hins : progH[pc]? = some (Instr.switch a b)) :
    False := by
  have := key pc _ hins
  simp [insCheck] at this

/-- A plain load in a window: the head or the tail of index `i`, in
an insert. -/
theorem load_where {pc : Nat} {x : String} {r : Ref} (hins : progH[pc]? = some (Instr.load x r))
    (hW : Wq pc = true) :
    ((pc = 48 ∨ pc = 127) ∧ r = qheadAt (.var "i")) ∨
    ((pc = 53 ∨ pc = 132) ∧ r = qtailAt (.var "i")) := by
  have := key pc _ hins
  simp only [insCheck, hW, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at this
  exact this.1.1.1

/-- A write to a head or a tail: at one of the seven pcs, at index
`i`. -/
theorem write_where {pc : Nat} {ins : Instr} {r : Ref} (hins : progH[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : r.name = "qhead" ∨ r.name = "qtail") :
    wrPc pc = true ∧ r.idx = some (.var "i") := by
  have := key pc ins hins
  simp only [insCheck, hrf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne, ne_eq] at this
  rcases this.1.1.2 with h | h
  · rcases hn with hn | hn <;> simp [hn] at h
  · exact h

/-- A non-draining instruction of a window whose step lands among a
section's stores is among them, and keeps `q`. -/
theorem into_ins {pc pc' : Nat} {ins : Instr} (hins : progH[pc]? = some ins) (hW : Wq pc = true)
    (hdr : ins.drains = false) (hmem : pc' ∈ ins.nextPcs pc) (hin : inIns pc' = true) :
    inIns pc = true ∧ ins.def? ≠ some "q" := by
  have := key pc ins hins
  simp only [insCheck, hW, hdr, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne, ne_eq] at this
  rcases this.1.2 with h | h
  · have hany : (ins.nextPcs pc).any inIns = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
    rw [hany] at h; cases h
  · exact h

/-! ## The stable set -/

/-- What a CPU among its section's stores may load before it drains:
the heads and the tails of its queue. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  inIns (s.cpu j).pc = true ∧ (w = "qhead" ∨ w = "qtail") ∧
  ∃ lev, lev < NPRIO ∧ x = (s.cpu j).l "q" * NPRIO + lev

theorem inIns_inCrit {c : Cpu} (h : inIns c.pc = true) : inCrit c := by
  simp only [inIns, decide_eq_true_eq] at h
  unfold inCrit; omega

/-- A CPU writing a head or a tail is in a section, at an index of its
queue. -/
theorem write_index {s : Sys n} (hr : Reach progH (init n) s) (i : Fin n)
    (hp : wrPc (s.cpu i).pc = true) :
    inCrit (s.cpu i) ∧ ∃ p, p < NPRIO ∧ (s.cpu i).l "i" = (s.cpu i).l "q" * NPRIO + p := by
  obtain ⟨Q, hQ⟩ := (inv_reachH hr).q
  have hc := hQ.cpus i
  simp only [wrPc, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
  · exact ⟨by unfold inCrit; omega, _, (hc.iRm (by omega)).2, (hc.iRm (by omega)).1⟩
  · exact ⟨by unfold inCrit; omega, _, (hc.iRm (by omega)).2, (hc.iRm (by omega)).1⟩
  · exact ⟨by unfold inCrit; omega, _, hc.pRq (by omega), hc.iIns (by omega)⟩
  · exact ⟨by unfold inCrit; omega, _, hc.pRq (by omega), hc.iIns (by omega)⟩
  · obtain ⟨-, -, hlvl, hidx, -, -⟩ := (hc.s32 hp).1
    exact ⟨by unfold inCrit; omega, _, hlvl, hidx⟩
  · exact ⟨by unfold inCrit; omega, _, hc.pIns (by omega), hc.iIns (by omega)⟩
  · exact ⟨by unfold inCrit; omega, _, hc.pIns (by omega), hc.iIns (by omega)⟩

theorem stable : Stable (n := n) progH (fun pc => Wq pc = true) Stab where
  load := by
    intro s hr k x r hins hW
    obtain ⟨Q, hQ⟩ := (inv_reachH hr).q
    have hc := hQ.cpus k
    rcases load_where hins hW with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · rcases hp with hp | hp
      · exact ⟨by rw [hp]; decide, Or.inl rfl, _, hc.pRq (by omega), hc.iIns (by omega)⟩
      · exact ⟨by rw [hp]; decide, Or.inl rfl, _, hc.pIns (by omega), hc.iIns (by omega)⟩
    · rcases hp with hp | hp
      · exact ⟨by rw [hp]; decide, Or.inr rfl, _, hc.pRq (by omega), hc.iIns (by omega)⟩
      · exact ⟨by rw [hp]; decide, Or.inr rfl, _, hc.pIns (by omega), hc.iIns (by omega)⟩
  own := by
    intro s _ k v ins hins hW hdr w x hst
    obtain ⟨hin, hw, lev, hlev, hx⟩ := hst
    have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => no_switch (hh ▸ hins)
    obtain ⟨hpc, hdef⟩ := into_ins hins hW hdr (step_pc_mem s k v hins hs) hin
    refine ⟨hpc, hw, lev, hlev, ?_⟩
    rw [hx, step_keeps_local progH s k v hins hs hdef]
  other := by
    intro s _ k j v hjk w x hst
    unfold Stab at hst ⊢
    rw [step_cpu_ne (prog := progH) s k j v hjk]
    exact hst
  apart := by
    intro s hr i j hij ins r hins hrf hst
    obtain ⟨hin, hw, lev, hlev, hx⟩ := hst
    obtain ⟨hp, hidx⟩ := write_where hins hrf hw
    have hev : r.eval (s.cpu i) = (s.cpu i).l "i" := by
      unfold Ref.eval; rw [hidx]; rfl
    rw [hev] at hx
    obtain ⟨hci, pi, hpi, hii⟩ := write_index hr i hp
    have hq : (s.cpu i).l "q" = (s.cpu j).l "q" := (idx_inj hpi hlev (hii ▸ hx)).1
    exact hij ((inv_reachH hr).lock.mutex i j hci (inIns_inCrit hin) hq)

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every x86-TSO state the program reaches has, as its drained view,
a state `progH` reaches under SC. -/
theorem runqueue2_view (h : ReachT prog (initT n) T) : Reach progH (init n) T.view :=
  lag_view windows stable (reachT_havoc h)

/-- The invariant holds of the drained view of every x86-TSO state
the program reaches. -/
theorem runqueue2_tso (h : ReachT prog (initT n) T) : Inv T.view :=
  inv_reachH (runqueue2_view h)

/-- A CPU outside the windows has nothing pending. -/
theorem runqueue2_buffers_tso (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : Wq (T.cpu j).pc = false) : T.buf j = [] :=
  lag_tso_empty windows stable (reachT_havoc h) j (by simp [hj])

/-- The lists are duplicate-free and pairwise disjoint, with the
buffers drained. -/
theorem queues_separate_tso (h : ReachT prog (initT n) T) : Separate T.view :=
  (runqueue2_tso h).queues_separate

/-- The lists in memory, with the buffers as they are, are
duplicate-free and pairwise disjoint: memory is always the memory of
a state that satisfies the invariant. -/
theorem queues_separate_mem_tso (h : ReachT prog (initT n) T) :
    (∀ i L, Chain (Nxt T.toSC) (T.g "qhead" i) L → L.Nodup) ∧
    (∀ i i' τ, onFifo T.toSC i τ → onFifo T.toSC i' τ → i = i') := by
  obtain ⟨s, hr, hg, -, -⟩ := lag_tso_mem windows stable (reachT_havoc h)
  have hN : Nxt s = Nxt T.toSC := by
    funext a b; simp only [Nxt, hg, SysT.toSC]
  have hF : ∀ i τ, onFifo T.toSC i τ → onFifo s i τ := by
    intro i τ ⟨L, hc, hm⟩
    exact ⟨L, by rw [hN, hg]; exact hc, hm⟩
  obtain ⟨h1, h2⟩ := (inv_reachH hr).queues_separate
  refine ⟨fun i L hc => h1 i L (by rw [hN, hg]; exact hc), fun i i' τ ha hb => ?_⟩
  exact h2 i i' τ (hF i τ ha) (hF i' τ hb)

/-- RUNNABLE, with the buffers drained, is exactly: on a list with no
CPU in the middle of enqueueing it, or just popped and not yet
claimed, or being moved by a requeue. -/
theorem runnable_iff_tso (h : ReachT prog (initT n) T) : RunnableIff T.view :=
  (runqueue2_tso h).runnable_iff

/-- A WAKING or RUNNING thread is owned by exactly one CPU. -/
theorem active_owned_tso (h : ReachT prog (initT n) T) : ActiveOwned T.view :=
  (runqueue2_tso h).active_owned

/-- An owned thread is on no list, except inside the section that is
enqueueing it. -/
theorem owned_off_fifo_tso (h : ReachT prog (initT n) T) : OwnedOffFifo T.view :=
  (runqueue2_tso h).owned_off_fifo

/-- A BLOCKED thread is owned by nobody, moved by nobody and on no
list. -/
theorem blocked_nowhere_tso (h : ReachT prog (initT n) T) : BlockedNowhere T.view :=
  (runqueue2_tso h).blocked_nowhere

/-- At the pop, `t` is the head of level `lvl` of queue `q` and every
level above it is empty. -/
theorem take_is_best_tso (h : ReachT prog (initT n) T) : TakeIsBest T.view :=
  (runqueue2_tso h).take_is_best

/-- The claim after a pop never fails. -/
theorem claim_wins_tso (h : ReachT prog (initT n) T) : ClaimWins T.view :=
  (runqueue2_tso h).claim_wins

/-- No two CPUs are inside the same queue's lock section, under TSO. -/
theorem lock_exclusive_tso (h : ReachT prog (initT n) T) : LockExclusive T.view :=
  (runqueue2_tso h).lock_exclusive

/-- A requeue about to release with 1 has its thread RUNNABLE on the
list of the level asked, with the buffers drained. -/
theorem requeue_moves_tso (h : ReachT prog (initT n) T) : Requeued T.view :=
  (runqueue2_tso h).requeue_moves

end tso

/-- info: 'Scheduler.RunQueue2.runqueue2_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runqueue2_tso

/-- info: 'Scheduler.RunQueue2.queues_separate_mem_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queues_separate_mem_tso

/-- info: 'Scheduler.RunQueue2.runqueue2_buffers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runqueue2_buffers_tso

end Scheduler.RunQueue2
