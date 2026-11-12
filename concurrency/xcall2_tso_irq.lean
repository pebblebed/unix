-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2_irq
import concurrency.xcall2_tso
import concurrency.xcall_tso_irq
import model.TSOIrq

/-!
# concurrency/xcall2_tso_irq.lean

The second family's cross-call under x86-TSO and under interrupts at
once: a stub on its CPU's own store buffer (PLAN.md, "Cross-calls,
realised"; "In flight", row C2, grain C2.5). concurrency/
xcall_tso_irq.lean is the first family's and is the model of this
module, ported by C2.2's table, over concurrency/xcall2_irq.lean's
discipline: the push window and the wait's poll masked.

The reason is the first family's, at the moved pcs. A stub's first
access to memory is its mailbox's exchange (55), a locked
instruction, which drains whatever the interrupted code left pending;
so a stub never loads with a store of the code under it in the
buffer. Its one store (65, the ghost word of the run it has made) is
followed by the acknowledgement's locked add (66), which drains it; so
a stub returns with nothing of its own pending. No load is forwarded
across levels, and model/TSOIrq.lean's `share_view` carries the
shared-buffer machine to model/TSO.lean's over `n + n` agents, where
concurrency/xcall2_tso.lean's theorems hold. The masked poll changes
none of this: it only removes interleavings of a stub with its own
thread level, and `Text`, the check of the program's text, does not
read the masked set (the thread level has no pc where its loads need
the stub's stores gone, `TQb`).

What is proved, of every state `T` the shared-buffer machine reaches
under xcall2_irq.lean's discipline with `masked`, for up to 2048 CPUs:

* `xcall_view_irq`: an SC-reachable state of xcall.lean's program with
  `T`'s memory as drained and `T`'s agents, each pc mapped by
  `new2old`, up to a drain's spin (as xcall2_tso.lean's `xcall_view`);
  and xcall2_tso.lean's theorems of `T` itself: `run_owed_irq`,
  `push_fresh_irq`, `no_use_after_return_irq`, `wait_covers_irq`,
  `count_eq_irq`, `pending_has_linker_irq`.
* `return_drained_irq`: when a thread level that counted a mailbox is
  at its return (52), its CPU's buffer is empty, unless its stub is at
  its acknowledgement (66) with its ghost store pending.
* `spin_runnable_irq`: xcall2_irq.lean's `spin_runnable` under TSO. A
  drain, at either level, that reads its link pending in memory waits
  for a store in some CPU's buffer, or for the thread level of a CPU
  whose stub is idle, at the link's store and allowed to step.
* `stub_drains`: the two facts above as the simulation keeps them.

What is read, not proved: xcall2_irq.lean's list (that an interrupt is
this discipline, and that the `prim`s bound the masked stretches);
that a buffer is flushed in bounded time; and an interrupt taken
between two instructions of the model, never inside one. The deadlock
with the push window open (`lax_deadlock`) is not restated, as in the
first family. concurrency/xcall2_tso_irq_sim.py runs this machine
first.
-/

set_option warningAsError true

namespace Concurrency.XCall2
open Model Model.Wait
open Concurrency.XCall (thr stub thr_ne_stub thr_inj stub_inj stub_eq owed lift)

variable {n : Nat}

/-! ## The discipline, as the shared-buffer machine takes it -/

/-- xcall2_irq.lean's discipline. -/
def disc (M : Nat → Prop) : Irq.Disc n := fun cpu a v => Allowed M (lift cpu) a v

/-! ## The levels -/

/-- A stub's pcs. -/
def SPb (pc : Nat) : Bool := decide (pc ≤ 2 ∨ (54 ≤ pc ∧ pc ≤ 69))
/-- Past the mailbox's exchange: the interrupted code has nothing
pending. -/
def SEb (pc : Nat) : Bool := decide (56 ≤ pc ∧ pc ≤ 68)
/-- Everywhere but at the acknowledgement: the stub has nothing
pending. -/
def SQb (pc : Nat) : Bool := decide (pc ≠ 66)
/-- No pc of a thread level needs a stub's stores gone: there are none. -/
def TQb (_ : Nat) : Bool := false

set_option maxRecDepth 8000 in
theorem text : Irq.Text prog (fun pc => SPb pc = true) (fun pc => SEb pc = true)
    (fun pc => SQb pc = true) (fun pc => TQb pc = true) :=
  Irq.Text.of_check (by rw [prog_eq]; decide)

theorem levels : Irq.Levels (n := n) prog (disc masked) masked StubAt (fun pc => SPb pc = true)
    (fun pc => SEb pc = true) (fun pc => SQb pc = true) (fun pc => TQb pc = true) where
  text := text
  thrIdle := by
    intro cpu c v hD
    rcases hD with ⟨c', ha, hidle, -⟩ | ⟨c', ha, -⟩
    · have := thr_inj ha; subst this; exact hidle
    · exact absurd ha (thr_ne_stub c c')
  start := by
    intro cpu c v hD h0
    rcases hD with ⟨c', ha, -⟩ | ⟨c', ha, hstart, -⟩
    · exact absurd ha.symm (thr_ne_stub c' c)
    · have := stub_inj ha; subst this; exact hstart h0
  si0 := fun _ h => Or.inl h
  si := by
    intro cpu c v g ins hD hins hsi
    have hv : (cpu (stub c)).pc = 1 → v = 1 := by
      rcases hD with ⟨c', ha, -⟩ | ⟨c', ha, -, hv, -⟩
      · exact absurd ha.symm (thr_ne_stub c' c)
      · have := stub_inj ha; subst this; exact hv
    have h1 := stubAt_step (s := { g := g, cpu := cpu, ctx := fun _ => { pc := 0, l := fun _ => 0 } })
      c v hsi hv
    obtain ⟨hs, hc⟩ := text.noCtx _ ins hins
    rw [Model.step_exec prog _ (stub c) v hins hs hc] at h1
    simpa [upd_apply, stub_eq] using h1
  sp := by
    intro c h
    simp only [SPb, decide_eq_true_eq]
    unfold StubAt at h; omega
  se0 := by decide
  tqM := fun _ h => by cases h

/-! ## The theorems -/

section irq
variable {T : Irq.SysI n}

/-- Every state of the shared-buffer machine under the discipline has
an SC-reachable state of xcall.lean's program with its memory as
drained and its agents, each pc mapped by `new2old`, up to the spin. -/
theorem xcall_view_irq (hn : n + n ≤ 4096) (h : Irq.ReachI prog (disc masked) T) :
    ∃ s : Sys (n + n), Reach XCall.prog (init (n + n)) s ∧ s.g = T.view.g ∧
      ∀ a, Rel XCall.Sp (s.cpu a) (absC (T.cpu a)) := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  obtain ⟨s, hs, hg, hrel⟩ := xcall_view hn hr
  exact ⟨s, hs, by rw [hg, hv], fun a => by rw [← hc]; exact hrel a⟩

/-- A handler runs where a run is owed, and with the request's
arguments. -/
theorem run_owed_irq (hn : n + n ≤ 4096) (h : Irq.ReachI prog (disc masked) T) (c : Fin (n + n))
    (hq : dq (T.cpu c) = 44) :
    T.view.g "owe" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1 ∧
    ∃ i : Fin (n + n), i.val + 2 = (T.cpu c).l "cur" ∧ 13 ≤ (T.cpu i).pc ∧ (T.cpu i).pc ≤ 51 ∧
      (T.cpu c).l "o" = (T.cpu i).l "op" ∧ (T.cpu c).l "a1" = (T.cpu i).l "arg" ∧
      (T.cpu c).l "a2" = (T.cpu i).l "arg2" := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  have := run_owed_tso hn hr c (by rw [hc]; exact hq)
  simp only [hv, hc] at this
  exact this

/-- A mailbox is counted once. -/
theorem push_fresh_irq (hn : n + n ≤ 4096) (h : Irq.ReachI prog (disc masked) T) (c : Fin (n + n))
    (hp : (T.cpu c).pc = 18) :
    T.view.g "owe" ((c.val + 2) * 4096 + (T.cpu c).l "t") ≠ 1 := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  have := push_fresh_tso hn hr c (by rw [hc]; exact hp)
  simp only [hv, hc] at this
  exact this

/-- The request is touched only while its frame is live: an agent
whose drain holds a request, the spin on its link included, holds the
request of an initiator that is inside its call. -/
theorem no_use_after_return_irq (hn : n + n ≤ 4096) (h : Irq.ReachI prog (disc masked) T)
    (c : Fin (n + n)) (hq : 36 ≤ dq (T.cpu c) ∧ dq (T.cpu c) ≤ 45) :
    ∃ i : Fin (n + n), i.val + 2 = (T.cpu c).l "cur" ∧ 13 ≤ (T.cpu i).pc ∧ (T.cpu i).pc ≤ 51 := by
  obtain ⟨T', hr, -, hc, -⟩ := Irq.share_view levels h
  have := no_use_after_return_tso hn hr c (by rw [hc]; exact hq)
  simp only [hc] at this
  exact this

/-- The wait returns after the last run. -/
theorem wait_covers_irq (hn : n + n ≤ 4096) (h : Irq.ReachI prog (disc masked) T) (c : Fin (n + n))
    (hp : ¬ (13 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 51)) :
    (∀ m, m < 4096 → T.view.g "owe" ((c.val + 2) * 4096 + m) ≠ 1) ∧
    (∀ d : Fin (n + n), 36 ≤ dq (T.cpu d) ∧ dq (T.cpu d) ≤ 45 → (T.cpu d).l "cur" ≠ c.val + 2) := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  have := wait_covers_tso hn hr c (by rw [hc]; exact hp)
  simp only [hv, hc] at this
  exact this

/-- The count. -/
theorem count_eq_irq (hn : n + n ≤ 4096) (h : Irq.ReachI prog (disc masked) T) (c : Fin (n + n))
    (hp : 13 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 51) :
    T.view.g "done" (c.val + 2) + owed T.view.g (c.val + 2) 4096 + held T.view (c.val + 2)
      = (T.cpu c).l "k" + (if (T.cpu c).pc = 19 then 1 else 0) := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  have := count_eq_tso hn hr c (by rw [hc]; exact hp)
  simp only [hv, hc] at this
  exact this

/-- A link that reads pending once the buffers have drained has its
linker. -/
theorem pending_has_linker_irq (hn : n + n ≤ 4096) (h : Irq.ReachI prog (disc masked) T)
    (c : Fin (n + n)) (hq : 36 ≤ dq (T.cpu c) ∧ dq (T.cpu c) ≤ 44)
    (hpend : T.view.g "next" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1) :
    ∃ i : Fin (n + n), i.val + 2 = (T.cpu c).l "cur" ∧ (T.cpu i).pc = 23 ∧
      (T.cpu i).l "r" = (T.cpu c).l "cur" ∧ (T.cpu i).l "t" = (T.cpu c).l "m" ∧
      (T.cpu i).l "old" ≠ 1 := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  have := pending_has_linker_tso hn hr c (by rw [hc]; exact hq) (by rw [hv, hc]; exact hpend)
  simp only [hc] at this
  exact this

/-- **A stub brackets itself.** The shared buffer is an interleaving of
two buffers, one a level, in a state model/TSO.lean's machine reaches;
past its mailbox's exchange a stub has none of its thread level's
stores in it, and away from its acknowledgement none of its own. -/
theorem stub_drains (h : Irq.ReachI prog (disc masked) T) :
    ∃ T' : SysT (n + n), ReachT prog (initT (n + n)) T' ∧ T'.g = T.g ∧ T'.cpu = T.cpu ∧
      ∀ c : Fin n, Irq.Merge (T'.buf (thr c)) (T'.buf (stub c)) (T.buf c) ∧
        (56 ≤ (T.cpu (stub c)).pc ∧ (T.cpu (stub c)).pc ≤ 68 → T'.buf (thr c) = []) ∧
        ((T.cpu (stub c)).pc ≠ 66 → T'.buf (stub c) = []) := by
  obtain ⟨T', hs⟩ := Irq.share_sim levels h
  exact ⟨T', hs.reach, hs.g, hs.cpu, fun c => ⟨hs.merge c,
    fun hp => hs.e1 c (decide_eq_true hp), fun hp => hs.e2 c (decide_eq_true hp)⟩⟩

/-- **The frame holds no buffered store at the return**, on the CPU's
own buffer. A thread level at its return (pc 52) that counted a
mailbox has an empty buffer, unless its stub is at its
acknowledgement (66), whose one pending store is the stub's ghost word
for the request it ran. -/
theorem return_drained_irq (hn : n + n ≤ 4096) (h : Irq.ReachI prog (disc masked) T) (c : Fin n)
    (hp : (T.cpu (thr c)).pc = 52) (hk : (T.cpu (thr c)).l "k" ≠ 0)
    (hs : (T.cpu (stub c)).pc ≠ 66) : T.buf c = [] := by
  obtain ⟨T', hr, -, hc, hall⟩ := stub_drains h
  obtain ⟨hm, -, h2⟩ := hall c
  have h1 : T'.buf (thr c) = [] :=
    return_drained hn hr (thr c) (by rw [hc]; exact hp) (by rw [hc]; exact hk)
  rw [h1, h2 hs] at hm
  exact hm.nil_right

/-- **No drain waits on a CPU that cannot move**, under TSO. A drain,
at either level, that holds a request whose link reads pending in
memory waits for a store in a buffer, which a flush ends, or for the
thread level of a CPU whose stub is idle: that agent is at the link's
store and is allowed to step. -/
theorem spin_runnable_irq (hn : n + n ≤ 4096) (h : Irq.ReachI prog (disc masked) T)
    (d : Fin (n + n)) (hq : 36 ≤ dq (T.cpu d) ∧ dq (T.cpu d) ≤ 44)
    (hpend : T.g "next" ((T.cpu d).l "cur" * 4096 + (T.cpu d).l "m") = 1) :
    (∃ c : Fin n, c.val + 2 = (T.cpu d).l "cur" ∧ (T.cpu (thr c)).pc = 23 ∧
      (T.cpu (thr c)).l "t" = (T.cpu d).l "m" ∧ (T.cpu (stub c)).pc = 0 ∧
      ∀ v, disc masked T.cpu (thr c) v) ∨
    (∃ c, ∃ e ∈ T.buf c, e.1 = "next" ∧ e.2.1 = (T.cpu d).l "cur" * 4096 + (T.cpu d).l "m") := by
  by_cases hv : T.view.g "next" ((T.cpu d).l "cur" * 4096 + (T.cpu d).l "m") = 1
  · obtain ⟨i, hi, hp, -, ht, -⟩ := pending_has_linker_irq hn h d hq hv
    -- the linker is not an interrupt level: those never issue
    have hlt : i.val < n := by
      refine Classical.byContradiction fun hge => ?_
      have hst : StubAt (T.cpu (stub (⟨i.val - n, by have := i.isLt; omega⟩ : Fin n))) :=
        Irq.ReachI.stubInv levels h _
      have e : stub (⟨i.val - n, by have := i.isLt; omega⟩ : Fin n) = i :=
        Fin.ext (by simp [stub]; omega)
      rw [e] at hst
      rcases hst with h0 | h0 | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
    have e : thr (⟨i.val, hlt⟩ : Fin n) = i := Fin.ext (by simp [thr])
    have hidle : (T.cpu (stub (⟨i.val, hlt⟩ : Fin n))).pc = 0 := by
      refine Classical.byContradiction fun hs => ?_
      have hm : ¬ masked (T.cpu (thr (⟨i.val, hlt⟩ : Fin n))).pc :=
        Irq.ReachI.unmasked levels h _ hs
      rw [e, hp] at hm; exact hm (Or.inl ⟨by omega, by omega⟩)
    refine Or.inl ⟨⟨i.val, hlt⟩, hi, by rw [e]; exact hp, by rw [e]; exact ht, hidle, fun v => ?_⟩
    exact Or.inl ⟨⟨i.val, hlt⟩, rfl, hidle, fun h1 => by
      have : (T.cpu (thr (⟨i.val, hlt⟩ : Fin n))).pc = 1 := h1
      rw [e, hp] at this; omega⟩
  · exact Or.inr (Irq.view_ne (by rw [hpend]; exact hv))

end irq

/-- info: 'Concurrency.XCall2.xcall_view_irq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xcall_view_irq

/-- info: 'Concurrency.XCall2.wait_covers_irq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_covers_irq

/-- info: 'Concurrency.XCall2.return_drained_irq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms return_drained_irq

/-- info: 'Concurrency.XCall2.spin_runnable_irq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_runnable_irq

end Concurrency.XCall2
