-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.wakebatch_irq
import scheduler.wakebatch_tso
import model.TSOIrq

/-!
# scheduler/wakebatch_tso_irq.lean

The batched wake list's twin of scheduler/wakelist_tso_irq.lean (PLAN.md,
X12b): that module's statements and proofs over scheduler/
wakebatch.lean's program, whose drain is in batches, in
`Scheduler.WakeBatch`. The push's pcs are that module's; the drain is
18 to 36 here, its link reads at 25 and 27. What follows is that
module's account with the names and the pcs this program's; what the
drain does is scheduler/wakebatch.lean's to say.

The wake list under x86-TSO and under interrupts at once: a stub on
its CPU's own store buffer.

scheduler/wakebatch_tso.lean is a theorem of model/TSO.lean's machine,
where every agent has a store buffer of its own, and
scheduler/wakebatch_irq.lean of the sequentially consistent one, where
agent `c` is CPU `c`'s thread level and agent `n + c` its interrupt
level. On the hardware the two levels of a CPU share one buffer, and
until this module the first rested on a line about the hardware (an
interrupt's delivery drains the buffer and its return is
serializing). That line is not needed and is no longer relied on: the
machine here (model/TSOIrq.lean, `ReachI`) drains nothing at a stub's
start or end, and the theorems hold of it.

This is the harder of the two cases, for the stub does *not* bracket
itself as the cross-call's does. A wake's last instruction is the
push's link store (15), and nothing after it drains: the stub returns
with that store in the buffer, the code under it resumes with a
stub's store pending in its own buffer, and stores of both levels sit
there together (scheduler/wakebatch_tso_irq_sim.py counts both). What
holds is narrower and enough: no *load* ever finds the other level's
store. A stub loads nothing; it wakes, and a wake reads memory only
by its two locked instructions. A thread level loads only in the
drain (25, 27), which it enters by the head's exchange (20), a locked
instruction that drains the buffer whoever filled it, and which runs
masked, so no stub adds to the buffer before the drain is left. So
no load is forwarded across levels, and (`Model.Irq.share_sim`) a
buffer a CPU is a buffer an agent.

What is proved, of every state `T` the shared-buffer machine reaches
under wakebatch_irq.lean's discipline with the drain masked:

* `wakebatch_view_irq`: an SC-reachable state with `T`'s memory as
  drained and `T`'s agents up to a drainer's spin; and
  wakebatch_tso.lean's theorems of it as they stand:
  `chains_separate_irq`, `waking_in_flight_irq`,
  `drain_pops_head_irq`, `pending_has_linker_irq`.
* `drainer_alone`: the shared buffer is an interleaving of two
  buffers, one a level, in a state model/TSO.lean's machine reaches,
  and while a thread level is in the drain past its exchange (24 to
  32) its stub's is empty: what a drainer has pending is its own.
* `stub_never_drains_irq`: a stub is never in the block or the drain.
* `spin_awaits_irq`: wakebatch_irq.lean's `spin_awaits` under TSO. A
  drainer that reads its thread's link PENDING in memory waits for a
  store in some CPU's buffer, or for a linker that is allowed to
  step, or for a linker under a stub that is allowed to step and at
  most `STUB_WAKE_MAX` of its own steps from done.

The masking is load-bearing here in a way it is not under SC. With
the drain unmasked a stub can start over a drainer and leave its link
store in the buffer the drainer then loads through
(wakebatch_tso_irq_sim.py, `lax`, sees such loads). They are never of
the stub's word, since the stub's thread was BLOCKED and the
drainer's is on its chain, but that is the SC invariant's fact, not
the buffers'; this module does not need it, because `schedule` runs
masked.

What is read, not proved: wakebatch_irq.lean's list (that `schedule`
runs masked, that a stub only wakes, that `sched_irq_exit` enters
`schedule` as the thread level's own step); that a buffer is flushed
in bounded time; and an interrupt taken between two instructions of
the model, never inside one.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.WakeBatch
open Model Model.Wait

variable {n : Nat}

/-! ## The discipline, as the shared-buffer machine takes it -/

theorem thr_eq (c : Fin n) : Irq.thr c = thr c := rfl
theorem stub_eq (c : Fin n) : Irq.stub c = stub c := rfl

/-- The agents' states as an SC state, for `Allowed`, which reads
nothing else of it. -/
def lift (cpu : Fin (n + n) → Cpu) : Sys (n + n) :=
  { g := fun _ _ => 0, cpu := cpu, ctx := fun _ => { pc := 0, l := fun _ => 0 } }

/-- wakebatch_irq.lean's discipline. -/
def disc (M : Nat → Prop) : Irq.Disc n := fun cpu a v => Allowed M (lift cpu) a v

theorem disc_iff (M : Nat → Prop) (s : Sys (n + n)) (a : Fin (n + n)) (v : Nat) :
    disc M s.cpu a v ↔ Allowed M s a v := Iff.rfl

/-! ## The levels -/

/-- A stub's pcs: the wake. -/
def SPb (pc : Nat) : Bool := decide (pc ≤ 2 ∨ (7 ≤ pc ∧ pc ≤ 17) ∨ pc = 37)
/-- A stub loads nothing, and returns with its link's store pending:
neither set is needed. -/
def none'' (_ : Nat) : Bool := false
/-- The drain past the remainder's exchange, its first instruction and
a draining one: no stub's store is pending. -/
def TQb (pc : Nat) : Bool := decide (19 ≤ pc ∧ pc ≤ 32)

theorem text : Irq.Text prog (fun pc => SPb pc = true) (fun pc => none'' pc = true)
    (fun pc => none'' pc = true) (fun pc => TQb pc = true) :=
  Irq.Text.of_check (by decide)

theorem levels : Irq.Levels (n := n) prog (disc masked) masked StubAt (fun pc => SPb pc = true)
    (fun pc => none'' pc = true) (fun pc => none'' pc = true) (fun pc => TQb pc = true) where
  text := text
  thrIdle := by
    intro cpu c v hD
    rcases hD with ⟨c', ha, hidle⟩ | ⟨c', ha, -⟩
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
      rcases hD with ⟨c', ha, -⟩ | ⟨c', ha, -, hv⟩
      · exact absurd ha.symm (thr_ne_stub c' c)
      · have := stub_inj ha; subst this; exact hv
    have h1 := (stubAt_step (s := { g := g, cpu := cpu, ctx := fun _ => { pc := 0, l := fun _ => 0 } })
      c v hsi hv).1
    obtain ⟨hs, hc⟩ := shape.noCtx _ ins hins
    rw [Model.step_exec prog _ (stub c) v hins hs hc] at h1
    simpa [upd_apply, stub_eq] using h1
  sp := by
    intro c h
    simp only [SPb, decide_eq_true_eq]
    have := h.pcs; omega
  se0 := by decide
  tqM := by
    intro pc h
    simp only [TQb, decide_eq_true_eq] at h
    exact ⟨by omega, by omega⟩

/-! ## The theorems -/

section irq
variable {T : Irq.SysI n}

/-- Every state of the shared-buffer machine under the discipline has
an SC-reachable state with its memory as drained and its agents, up
to the spin. -/
theorem wakebatch_view_irq (h : Irq.ReachI prog (disc masked) T) :
    ∃ s : Sys (n + n), Reach prog (init (n + n)) s ∧ s.g = T.view.g ∧
      ∀ a, Rel Sp (s.cpu a) (T.cpu a) := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  obtain ⟨s, hs, hg, hrel⟩ := wakebatch_view hr
  exact ⟨s, hs, by rw [hg, hv], fun a => by rw [← hc]; exact hrel a⟩

/-- A thread is on at most one list. -/
theorem chains_separate_irq (h : Irq.ReachI prog (disc masked) T) :
    (∀ d L, Chain (Succ T.view) (T.view.g "head" d) L → L.Nodup) ∧
    (∀ c L, Chain (Succ T.view) (droot (T.cpu c)) L → L.Nodup) ∧
    (∀ d d' L L', Chain (Succ T.view) (T.view.g "head" d) L →
       Chain (Succ T.view) (T.view.g "head" d') L' → ∀ τ, τ ∈ L → τ ∈ L' → d = d') ∧
    (∀ c c' L L', Chain (Succ T.view) (droot (T.cpu c)) L →
       Chain (Succ T.view) (droot (T.cpu c')) L' → ∀ τ, τ ∈ L → τ ∈ L' → c = c') ∧
    (∀ d c L L', Chain (Succ T.view) (T.view.g "head" d) L →
       Chain (Succ T.view) (droot (T.cpu c)) L' → ∀ τ, τ ∈ L → τ ∉ L') := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  have := chains_separate_tso hr
  simp only [hv, hc] at this
  exact this

/-- WAKING is exactly "between the wake and the drain". -/
theorem waking_in_flight_irq (h : Irq.ReachI prog (disc masked) T) (τ : Nat) :
    T.view.g "state" τ = WAKING ↔
      (∃ c, preparing (T.cpu c) τ) ∨ onList T.view τ ∨ onChain T.view τ := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  have := waking_in_flight_tso hr τ
  simp only [hv, hc] at this
  exact this

/-- The thread a drainer marks RUNNABLE is the head of its own chain,
WAKING, and on no list or other chain. -/
theorem drain_pops_head_irq (h : Irq.ReachI prog (disc masked) T) (c : Fin (n + n))
    (hp : (T.cpu c).pc = 29) :
    (∃ L, Chain (Succ T.view) (droot (T.cpu c)) ((T.cpu c).l "cur" :: L)) ∧
    T.view.g "state" ((T.cpu c).l "cur") = WAKING ∧
    ¬ onList T.view ((T.cpu c).l "cur") ∧
    (∀ c' L, c' ≠ c → Chain (Succ T.view) (droot (T.cpu c')) L → (T.cpu c).l "cur" ∉ L) := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  have := drain_pops_head_tso hr c (by rw [hc]; exact hp)
  simp only [hv, hc] at this
  exact this

/-- A link that reads PENDING once the buffers have drained has
exactly one agent about to write it. -/
theorem pending_has_linker_irq (h : Irq.ReachI prog (disc masked) T) {r : Nat} {L : List Nat}
    (hch : Chain (Succ T.view) r L) (a : Nat) (ha : a ∈ L)
    (hpend : T.view.g "next" a = PENDING) :
    ∃ c, linking (T.cpu c) a ∧ ∀ c', linking (T.cpu c') a → c' = c := by
  obtain ⟨T', hr, hv, hc, -⟩ := Irq.share_view levels h
  have := pending_has_linker_tso hr (by rw [hv]; exact hch) a ha (by rw [hv]; exact hpend)
  simp only [hc] at this
  exact this

/-- **What a drainer has pending is its own.** The shared buffer is an
interleaving of two buffers, one a level, in a state model/TSO.lean's
machine reaches; while a thread level is in the drain past its first
exchange, the remainder's, its stub's is empty. -/
theorem drainer_alone (h : Irq.ReachI prog (disc masked) T) :
    ∃ T' : SysT (n + n), ReachT prog (initT (n + n)) T' ∧ T'.g = T.g ∧ T'.cpu = T.cpu ∧
      ∀ c : Fin n, Irq.Merge (T'.buf (thr c)) (T'.buf (stub c)) (T.buf c) ∧
        (19 ≤ (T.cpu (thr c)).pc ∧ (T.cpu (thr c)).pc ≤ 32 → T'.buf (stub c) = [] ∧
          T.buf c = T'.buf (thr c)) := by
  obtain ⟨T', hs⟩ := Irq.share_sim levels h
  refine ⟨T', hs.reach, hs.g, hs.cpu, fun c => ⟨hs.merge c, fun hp => ?_⟩⟩
  have he : T'.buf (Irq.stub c) = [] := hs.e3 c (decide_eq_true hp)
  have hm := hs.merge c
  rw [he] at hm
  exact ⟨he, hm.nil_right⟩

/-- **A stub never drains**, on this machine as on the SC one. -/
theorem stub_never_drains_irq (h : Irq.ReachI prog (disc masked) T) (c : Fin n) :
    let p := (T.cpu (stub c)).pc
    (p = 0 ∨ p = 1 ∨ p = 2 ∨ (7 ≤ p ∧ p ≤ 17) ∨ p = 37) ∧ ¬ (20 ≤ p ∧ p ≤ 32) := by
  have hst : StubAt (T.cpu (stub c)) := Irq.ReachI.stubInv levels h c
  have := hst.pcs
  constructor <;> omega

/-- **No drain waits on a stub, nor on code a stub holds for long**,
under TSO. A drainer whose thread's link reads PENDING in memory
waits for a store in a buffer, which a flush ends, or has a linker
(an agent at pc 15), and either the linker is allowed to step now, or
it is a thread level whose stub is active, allowed to step, on the
wake path and at most `STUB_WAKE_MAX` of its own steps from pc 0. -/
theorem spin_awaits_irq (h : Irq.ReachI prog (disc masked) T) (d : Fin (n + n))
    (hq : 25 ≤ (T.cpu d).pc ∧ (T.cpu d).pc ≤ 28)
    (hpend : T.g "next" ((T.cpu d).l "cur") = PENDING) :
    (∃ c, ∃ e ∈ T.buf c, e.1 = "next" ∧ e.2.1 = (T.cpu d).l "cur") ∨
    ∃ i : Fin (n + n), linking (T.cpu i) ((T.cpu d).l "cur") ∧
      ((∀ v, disc masked T.cpu i v) ∨
       ∃ c : Fin n, i = thr c ∧ (T.cpu (stub c)).pc ≠ 0 ∧ disc masked T.cpu (stub c) 1 ∧
         StubAt (T.cpu (stub c)) ∧ 0 < wakeRank (T.cpu (stub c)).pc ∧
         wakeRank (T.cpu (stub c)).pc ≤ STUB_WAKE_MAX) := by
  by_cases hnv : T.view.g "next" ((T.cpu d).l "cur") ≠ PENDING
  · exact Or.inl (Irq.view_ne (by rw [hpend]; exact hnv))
  have hv : T.view.g "next" ((T.cpu d).l "cur") = PENDING := Classical.not_not.1 hnv
  refine Or.inr ?_
  -- the drainer's chain, in the view
  obtain ⟨s, hs, hg, hrel⟩ := wakebatch_view_irq h
  have hi := inv_reach hs
  obtain ⟨L, hL⟩ := hi.lists
  have hcur : (s.cpu d).l "cur" = (T.cpu d).l "cur" := by
    rcases hrel d with e | hsp
    · rw [e]
    · exact (hsp.2.1 "cur" (by decide)).symm
  have hpc : 25 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 28 := by
    rcases hrel d with e | hsp
    · rw [e]; exact hq
    · have := hsp.pc; omega
  have hne : (s.cpu d).l "cur" ≠ 0 := (hi.cpus d).2.2.1 ⟨hpc.1, by omega⟩
  have hc : Chain (Succ s) ((s.cpu d).l "cur") (L.LD d) := by
    have := hL.chD d
    rwa [droot_cur (Or.inl ⟨by omega, by omega⟩)] at this
  obtain ⟨i, hlink, -⟩ := pending_has_linker hs hc _ (hc.head_mem hne)
    (by rw [hg, hcur]; exact hv)
  have hlinkT : linking (T.cpu i) ((T.cpu d).l "cur") := by
    rw [← hcur]; exact ((rel_roles (hrel i)).2.2.1 _).2 hlink
  have hp : (T.cpu i).pc = 15 := hlinkT.2
  refine ⟨i, hlinkT, ?_⟩
  by_cases hlt : i.val < n
  · have e : thr (⟨i.val, hlt⟩ : Fin n) = i := Fin.ext (by simp [thr])
    by_cases hst : (T.cpu (stub ⟨i.val, hlt⟩)).pc = 0
    · exact Or.inl fun _ => Or.inl ⟨⟨i.val, hlt⟩, e.symm, hst⟩
    · have hsa : StubAt (T.cpu (stub (⟨i.val, hlt⟩ : Fin n))) := Irq.ReachI.stubInv levels h _
      refine Or.inr ⟨⟨i.val, hlt⟩, e.symm, hst,
        Or.inr ⟨⟨i.val, hlt⟩, rfl, fun h0 => absurd h0 hst, fun _ => rfl⟩, hsa, ?_⟩
      obtain ⟨h1, h2, -⟩ := stubAt_facts _ (by have := hsa.pcs; omega) hsa.pcs
      exact ⟨Nat.pos_of_ne_zero fun h0 => hst (h2.1 h0), h1⟩
  · have e : stub (⟨i.val - n, by have := i.isLt; omega⟩ : Fin n) = i :=
      Fin.ext (by simp [stub]; omega)
    refine Or.inl fun _ => Or.inr ⟨⟨i.val - n, by have := i.isLt; omega⟩, e.symm,
      fun h0 => ?_, fun h1 => ?_⟩
    · have : (T.cpu i).pc = 0 := h0
      omega
    · have : (T.cpu i).pc = 1 := h1
      omega

end irq

/-- info: 'Scheduler.WakeBatch.wakebatch_view_irq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wakebatch_view_irq

/-- info: 'Scheduler.WakeBatch.chains_separate_irq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chains_separate_irq

/-- info: 'Scheduler.WakeBatch.drainer_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drainer_alone

/-- info: 'Scheduler.WakeBatch.spin_awaits_irq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_awaits_irq

end Scheduler.WakeBatch
