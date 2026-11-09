-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue
import model.Lag

/-!
# scheduler/runqueue_tso.lean

The run queue under x86-TSO (PLAN.md, "Memory model"). runqueue.lean
proves its theorems under the sequentially consistent semantics. Two
kinds of plain store are in the program. The FIFO's words (`qhead`,
`qtail`, `qnext`) are stored under the queue's core lock, the case of
the data-race-freedom theorem. The thread state word is not: the
enqueue stores RUNNABLE under the lock and the test's block stores
BLOCKED under none, and any CPU compare-and-swaps the state of any
thread (the arrival's wake, the pick's claim), so a swap can read the
old state with the store still in its owner's buffer. That race is by
design and model/DRF.lean's discipline excludes it; model/Lag.lean's
theorem covers both kinds at once.

The windows `Wq` are the pcs from a plain store to the next
read-modify-write: the pop's head store to the claim or the release,
the block's store round the loop to the next wake or acquire, and the
insert's stores to its release. Two plain loads are inside a window,
the insert's reads of the head (pc 61) and the tail (pc 65) of its
FIFO after it has cleared the thread's link. So the stable set of a
CPU in the insert (pcs 60 to 68) is the head and the tail word of
index `i`, which the instructions of the insert keep, and what keeps
another CPU's write off them is the lock: a write to a head or a tail
is the pop's at pc 32 or the insert's at 63 or 67, each inside a
section and to its own index `q * NPRIO + level`, so the same index
is the same queue, and `lock_exclusive` says two CPUs are not in one
queue's section.

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `runqueue_tso`: `T.view`, the state with every store buffer drained,
  is reachable under SC, so every theorem of runqueue.lean holds of
  it, with `T`'s own pcs and locals: `queues_separate_tso`,
  `runnable_iff_tso`, `active_owned_tso`, `owned_off_fifo_tso`,
  `blocked_nowhere_tso`, `take_is_best_tso`, `claim_wins_tso`,
  `lock_exclusive_tso`.
* `queues_separate_mem_tso`: memory itself, with the buffers as they
  are, is the memory of an SC-reachable state, so the FIFOs in memory
  are duplicate-free and pairwise disjoint at every moment, not only
  once the buffers drain.
* `runqueue_buffers_tso`: a CPU outside the windows, in particular one
  that has released a queue's lock or is spinning for one, has nothing
  pending.

What it does not cover.

* The section bound (`section_bounded`) counts SC steps of the holder;
  under TSO the holder's steps are the same instructions, and the
  bound's transfer needs a trace form of the theorem, not a state
  form. Owed with CORE_MAX's binding.
* The scheduler loop's use of the queue around a `switch`
  (scheduler/loop.lean), which model/Lag.lean's theorem excludes.
* One thread per CPU, no interrupt inside a section, and the C
  compiler, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.RunQueue
open Model

variable {n : Nat}

/-! ## The windows and the per-instruction check -/

/-- The windows: from a plain store to the next read-modify-write (and
the pc off the program's end, which the loop's test names). -/
def Wq (pc : Nat) : Bool :=
  decide (pc ≤ 5 ∨ (11 ≤ pc ∧ pc ≤ 13) ∨ (32 ≤ pc ∧ pc ≤ 35) ∨ pc = 37 ∨ (45 ≤ pc ∧ pc ≤ 47) ∨
          (49 ≤ pc ∧ pc ≤ 53) ∨ (60 ≤ pc ∧ pc ≤ 69) ∨ 72 ≤ pc)

set_option maxRecDepth 100000 in
theorem windows_check : windowsCheck prog Wq = true := by decide +kernel

theorem windows : Windows prog (fun pc => Wq pc = true) := Windows.of_check windows_check

/-- Inside the insert's stores. -/
def inIns (pc : Nat) : Bool := decide (60 ≤ pc ∧ pc ≤ 68)

/-- The per-instruction facts: a plain load in a window is the
insert's of its head (61) or its tail (65), at index `i`; a write to
a head or a tail is the pop's (32) or the insert's (63, 67), at index
`i`; a non-draining instruction of a window that can step into the
insert's stores is itself in the insert and does not assign `i`; and
there is no `switch`. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
   | .load _ r => !Wq pc || (pc == 61 && r == qheadAt (.var "i")) || (pc == 65 && r == qtailAt (.var "i"))
   | _ => true) &&
  (match ins.wref? with
   | some r => !(r.name == "qhead" || r.name == "qtail") ||
       ((pc == 32 || pc == 63 || pc == 67) && r.idx == some (.var "i"))
   | none => true) &&
  (!Wq pc || ins.drains || !((ins.nextPcs pc).any inIns) ||
     (decide (60 ≤ pc ∧ pc ≤ 67) && ins.def? != some "i")) &&
  (match ins with | .switch .. => false | _ => true)

def progCheck : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem prog_check : progCheck = true := by decide +kernel

theorem key (pc : Nat) (ins : Instr) (hins : prog[pc]? = some ins) : insCheck pc ins = true := by
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_check pc (List.mem_range.2 hlt)
  simpa [hins] using this

theorem no_switch {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) : False := by
  have := key pc _ hins
  simp [insCheck] at this

/-- A plain load in a window: the head or the tail of index `i`. -/
theorem load_where {pc : Nat} {x : String} {r : Ref} (hins : prog[pc]? = some (Instr.load x r))
    (hW : Wq pc = true) :
    (pc = 61 ∧ r = qheadAt (.var "i")) ∨ (pc = 65 ∧ r = qtailAt (.var "i")) := by
  have := key pc _ hins
  simp only [insCheck, hW, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at this
  exact this.1.1.1

/-- A write to a head or a tail: at 32, 63 or 67, at index `i`. -/
theorem write_where {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : r.name = "qhead" ∨ r.name = "qtail") :
    (pc = 32 ∨ pc = 63 ∨ pc = 67) ∧ r.idx = some (.var "i") := by
  have := key pc ins hins
  simp only [insCheck, hrf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne, ne_eq] at this
  rcases this.1.1.2 with h | h
  · rcases hn with hn | hn <;> simp [hn] at h
  · refine ⟨?_, h.2⟩
    rcases h.1 with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)

/-- A non-draining instruction of a window whose step lands in the
insert's stores is in the insert, and keeps `i`. -/
theorem into_ins {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wq pc = true)
    (hdr : ins.drains = false) (hmem : pc' ∈ ins.nextPcs pc) (hin : inIns pc' = true) :
    (60 ≤ pc ∧ pc ≤ 67) ∧ ins.def? ≠ some "i" := by
  have := key pc ins hins
  simp only [insCheck, hW, hdr, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  rcases this.1.2 with h | h
  · have hany : (ins.nextPcs pc).any inIns = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
    rw [hany] at h; cases h
  · exact h

/-! ## The stable set -/

/-- What a CPU in the insert may load before it drains: the head and
the tail word of its index. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  inIns (s.cpu j).pc = true ∧ (w = "qhead" ∨ w = "qtail") ∧ x = (s.cpu j).l "i"

/-- A CPU in the insert's stores is in a section, at the index of its
queue and a level. -/
theorem ins_index {s : Sys n} (hr : Reach prog (init n) s) (j : Fin n)
    (hj : inIns (s.cpu j).pc = true) :
    inCrit (s.cpu j) ∧ ∃ p, p < NPRIO ∧ (s.cpu j).l "i" = (s.cpu j).l "q" * NPRIO + p := by
  simp only [inIns, decide_eq_true_eq] at hj
  obtain ⟨Q, hQ⟩ := (inv_reach hr).q
  have hc := hQ.cpus j
  exact ⟨Or.inr ⟨by omega, by omega⟩, (s.cpu j).l "p", hc.pIns (by omega), hc.iIns (by omega)⟩

/-- A CPU writing a head or a tail is in a section, at the index of its
queue and a level. -/
theorem write_index {s : Sys n} (hr : Reach prog (init n) s) (i : Fin n)
    (hp : (s.cpu i).pc = 32 ∨ (s.cpu i).pc = 63 ∨ (s.cpu i).pc = 67) :
    inCrit (s.cpu i) ∧ ∃ p, p < NPRIO ∧ (s.cpu i).l "i" = (s.cpu i).l "q" * NPRIO + p := by
  obtain ⟨Q, hQ⟩ := (inv_reach hr).q
  have hc := hQ.cpus i
  rcases hp with hp | hp | hp
  · obtain ⟨-, -, hlvl, hidx, -, -⟩ := (hc.s32 hp).1
    exact ⟨Or.inl ⟨by omega, by omega⟩, (s.cpu i).l "lvl", hlvl, hidx⟩
  · exact ⟨Or.inr ⟨by omega, by omega⟩, (s.cpu i).l "p", hc.pIns (by omega), hc.iIns (by omega)⟩
  · exact ⟨Or.inr ⟨by omega, by omega⟩, (s.cpu i).l "p", hc.pIns (by omega), hc.iIns (by omega)⟩

theorem stable : Stable (n := n) prog (fun pc => Wq pc = true) Stab where
  load := by
    intro s _ k x r hins hW
    rcases load_where hins hW with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · exact ⟨by rw [hp]; decide, Or.inl rfl, rfl⟩
    · exact ⟨by rw [hp]; decide, Or.inr rfl, rfl⟩
  own := by
    intro s _ k v ins hins hW hdr w x hst
    obtain ⟨hin, hw, hx⟩ := hst
    have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => no_switch (hh ▸ hins)
    obtain ⟨hpc, hdef⟩ := into_ins hins hW hdr (step_pc_mem s k v hins hs) hin
    refine ⟨by simp only [inIns, decide_eq_true_eq]; omega, hw, ?_⟩
    rw [hx, step_keeps_local prog s k v hins hs hdef]
  other := by
    intro s _ k j v hjk w x hst
    unfold Stab at hst ⊢
    rw [step_cpu_ne (prog := prog) s k j v hjk]
    exact hst
  apart := by
    intro s hr i j hij ins r hins hrf hst
    obtain ⟨hin, hw, hx⟩ := hst
    obtain ⟨hp, hidx⟩ := write_where hins hrf hw
    have hev : r.eval (s.cpu i) = (s.cpu i).l "i" := by
      unfold Ref.eval; rw [hidx]; rfl
    rw [hev] at hx
    obtain ⟨hci, pi, hpi, hii⟩ := write_index hr i hp
    obtain ⟨hcj, pj, hpj, hij'⟩ := ins_index hr j hin
    have hq : (s.cpu i).l "q" = (s.cpu j).l "q" := by
      rw [hii, hij'] at hx
      simp only [NPRIO] at hx hpi hpj
      omega
    exact hij (lock_exclusive hr i j hci hcj hq)

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable drained view. -/
theorem runqueue_tso (h : ReachT prog (initT n) T) : Reach prog (init n) T.view :=
  lag_view windows stable h

/-- A CPU outside the windows has nothing pending. -/
theorem runqueue_buffers_tso (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : Wq (T.cpu j).pc = false) : T.buf j = [] :=
  lag_tso_empty windows stable h j (by simp [hj])

/-- The FIFOs are duplicate-free and pairwise disjoint, with the
buffers drained. -/
theorem queues_separate_tso (h : ReachT prog (initT n) T) :
    (∀ i L, Chain (Nxt T.view) (T.view.g "qhead" i) L → L.Nodup) ∧
    (∀ i i' τ, onFifo T.view i τ → onFifo T.view i' τ → i = i') :=
  queues_separate (runqueue_tso h)

/-- The FIFOs in memory, with the buffers as they are, are
duplicate-free and pairwise disjoint: memory is always the memory of
an SC-reachable state. -/
theorem queues_separate_mem_tso (h : ReachT prog (initT n) T) :
    (∀ i L, Chain (Nxt T.toSC) (T.g "qhead" i) L → L.Nodup) ∧
    (∀ i i' τ, onFifo T.toSC i τ → onFifo T.toSC i' τ → i = i') := by
  obtain ⟨s, hr, hg, -, -⟩ := lag_tso_mem windows stable h
  have hN : Nxt s = Nxt T.toSC := by
    funext a b; simp only [Nxt, hg, SysT.toSC]
  have hF : ∀ i τ, onFifo T.toSC i τ → onFifo s i τ := by
    intro i τ ⟨L, hc, hm⟩
    exact ⟨L, by rw [hN, hg]; exact hc, hm⟩
  obtain ⟨h1, h2⟩ := queues_separate hr
  refine ⟨fun i L hc => h1 i L (by rw [hN, hg]; exact hc), fun i i' τ ha hb => ?_⟩
  exact h2 i i' τ (hF i τ ha) (hF i' τ hb)

/-- RUNNABLE, with the buffers drained, is exactly: on a FIFO with no
CPU in the middle of inserting it, or just popped and not yet
claimed. -/
theorem runnable_iff_tso (h : ReachT prog (initT n) T) (τ : Nat) :
    T.view.g "state" τ = RUNNABLE ↔
      ((∃ i, onFifo T.view i τ) ∧ ∀ c, ¬ insDone (T.cpu c) τ) ∨ ∃ c, popped (T.cpu c) τ :=
  runnable_iff (runqueue_tso h) τ

/-- A WAKING or RUNNING thread is owned by exactly one CPU. -/
theorem active_owned_tso (h : ReachT prog (initT n) T) (τ : Nat)
    (hs : T.view.g "state" τ = WAKING ∨ T.view.g "state" τ = RUNNING) :
    ∃ c, own (T.cpu c) τ ∧ ∀ c', own (T.cpu c') τ → c' = c :=
  active_owned (runqueue_tso h) τ hs

/-- An owned thread is on no FIFO, except inside the section that is
inserting it. -/
theorem owned_off_fifo_tso (h : ReachT prog (initT n) T) (c : Fin n) (τ : Nat)
    (ho : own (T.cpu c) τ) (hni : ¬ insDone (T.cpu c) τ) : ∀ i, ¬ onFifo T.view i τ :=
  owned_off_fifo (runqueue_tso h) c τ ho hni

/-- A BLOCKED thread is owned by nobody and on no FIFO. -/
theorem blocked_nowhere_tso (h : ReachT prog (initT n) T) (τ : Nat)
    (hb : T.view.g "state" τ = BLOCKED) : (∀ c, ¬ own (T.cpu c) τ) ∧ ∀ i, ¬ onFifo T.view i τ :=
  blocked_nowhere (runqueue_tso h) τ hb

/-- At the pop, `t` is the head of level `lvl` of queue `q` and every
level above it is empty. -/
theorem take_is_best_tso (h : ReachT prog (initT n) T) (c : Fin n) (hp : (T.cpu c).pc = 32) :
    (T.cpu c).l "lvl" < NPRIO ∧
    (T.cpu c).l "i" = (T.cpu c).l "q" * NPRIO + (T.cpu c).l "lvl" ∧
    (∃ L, Chain (Nxt T.view) (T.view.g "qhead" ((T.cpu c).l "i")) ((T.cpu c).l "t" :: L)) ∧
    (∀ p', p' < (T.cpu c).l "lvl" → T.view.g "qhead" ((T.cpu c).l "q" * NPRIO + p') = 0) :=
  take_is_best (runqueue_tso h) c hp

/-- The claim after a pop never fails. -/
theorem claim_wins_tso (h : ReachT prog (initT n) T) (c : Fin n) :
    ((T.cpu c).pc = 35 → T.view.g "state" ((T.cpu c).l "t") = RUNNABLE) ∧
    ((T.cpu c).pc = 36 → (T.cpu c).l "old" = RUNNABLE) :=
  claim_wins (runqueue_tso h) c

/-- No two CPUs are inside the same queue's lock section, under TSO. -/
theorem lock_exclusive_tso (h : ReachT prog (initT n) T) (c c' : Fin n)
    (hc : inCrit (T.cpu c)) (hc' : inCrit (T.cpu c')) (hq : (T.cpu c).l "q" = (T.cpu c').l "q") :
    c = c' :=
  lock_exclusive (runqueue_tso h) c c' hc hc' hq

end tso

/-- info: 'Scheduler.RunQueue.runqueue_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runqueue_tso

/-- info: 'Scheduler.RunQueue.queues_separate_mem_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queues_separate_mem_tso

end Scheduler.RunQueue
