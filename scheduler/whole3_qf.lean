-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_qv
import scheduler.root_fair3

/-!
# scheduler/whole3_qf.lean

The third family's twin of scheduler/whole2_qf.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

Starvation freedom among peers under requeues (scheduler/
INVARIANTS.md; PLAN.md, row B1b, G7): scheduler/root_fair3.lean's
guarantee, of the loop with `sched_requeue` running beside it, on the
joined system of scheduler/whole3_qa.lean.

A requeue moves a thread to the tail of another level of its queue.
INVARIANTS.md's sentence is that the bound then runs from the last
instant the thread itself was enqueued or requeued, with `p` the
threads ahead of it at its level at that instant, other threads' moves
into its level landing behind it. As theorems:

* `fifo_agent`: what a requeue's step does to a FIFO. It leaves the
  FIFO as it was, or adds a thread at its tail (the link, at 51 or
  55), or takes its own thread out of it, the others in their order
  (the unlink, at 38 or 40). With root_fair3's `fifo_step` of the
  loop's steps (here of the loop beside the agents): a thread is added
  to a level at its tail only, by an enqueue or a requeue.
* `leaves_by_pop_or_requeue`: a thread leaves a FIFO only by the pop
  of a pick that then claims it, or by a requeue of that very thread,
  at its unlink. So from the instant a thread is put on a FIFO, by an
  enqueue or a requeue, to the instant it is popped or requeued again,
  it is on that FIFO throughout, and no thread gets in front of it.
* `peers_bounded`: for a thread `τ` on a FIFO of CPU `d` with `p`
  threads ahead of it, while it stays there and nothing outranks its
  level on that CPU, those `d` waits on take at most `(p + 2) *
  (LIVE_MAX (n + m) TS + 1)` steps between them: root_fair3's bound,
  with an agent one more party at each lock (`n + m` for `n`,
  scheduler/whole3_ql.lean). `p` is the position at the instant the
  count begins, which may be the instant `τ` was last enqueued or
  requeued, or any later one.
* `peers_fair`: `F` times as many steps of all, where every CPU and
  every agent moves in every `F`.

Of which schedules. Of the joined system's paced schedules (`sched
TS`, scheduler/whole3_qv.lean): the tick's clock for each CPU counts
the steps of whoever that CPU waits on, and those waited on are CPUs
and agents alike (`AwJ`): a CPU that spins behind a requeue's ticket
waits on that agent, whose tenure is in the ranking. Of the loop's own
`Aw`, which names CPUs only, the sentence is false or empty: behind a
requeue's ticket a CPU waits on no CPU, so no count of CPUs' steps
bounds its wait, and where only the CPUs must move the agent may hold
the lock for ever (scheduler/whole3_rq_sim.py `--cpus`, which fails at
the first such instant). And "nothing outranks its level" is of every
instant of the wait: a requeue can move a thread into a better level
of the queue, or onto the CPU's pinned queue's levels, and from then
on the thread is outranked and may wait for ever, by design.

How. root_fair3's ranking, the position times a round of the root
guarantee plus that guarantee's own ranking (`FMeas`), over the joined
system. A step of the loop's program is root_fair3's case, by its
proofs with the agents a parameter (generated from its text). A step
of an agent does not raise the root guarantee's ranking and lowers it
if the agent is waited on (scheduler/whole3_qv.lean, `lmeas_step`);
and by `fifo_agent` it leaves the position where it was (unchanged or
a link at the tail) or lowers it (the unlink of a thread ahead).
`fifo_agent` is scheduler/whole3_qs.lean's `QI.astep` with the FIFOs'
witness kept: its four linking steps restated with what they do to the
list (generated from that module's text), every other instruction
leaving the witness as it was.

scheduler/whole3_rq_sim.py checks this ranking after every step of its
runs, a requeue's steps among them; it was run first.

## Of the loop before, with no limit (Linear PEB-726)

Since the pick is limited by level this module's theorems are of
scheduler/whole3.lean's loop under ONE MORE CLAUSE of the schedule's
discipline: the limit that loop chooses at its pick (pc 137, `choose
lw`) is the last level, 3 (scheduler/root_live3.lean, `sched`;
whole3_qv.lean's for the system with requeues). That clause is what
makes whole3 the old loop, whose pick scans every level; the
statements are word for word what they were. The kernel's loop is
scheduler/whole4.lean's, which computes the limit from its running
thread; its theorems are root_live4.lean's, whole4_prio.lean's and
the whole4_j family's, and nothing here is of it.
-/

set_option warningAsError true
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole3Q
open Model Scheduler.Fifo Scheduler.Whole3
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.RunQueue2 (DL Ex NPRIO setQ setQ_ne setQ_same CpuOK)

variable {n m : Nat} {s : Sys n} {ag : Fin m → Cpu}
variable {x y : Joint n m} {a : Sys n} {Q : Nat → List Nat} {L : Lists n}

/-! ## What a requeue's step does to a FIFO -/

/-- A FIFO after a step of an agent whose thread is `c.l "t"`: as it
was, or with a thread added at its tail, or with the agent's thread
taken out and the others in their order. -/
def FifoA (c : Cpu) (Q Q' : Nat → List Nat) : Prop :=
  ∀ i, Q' i = Q i ∨ (∃ t, Q' i = Q i ++ [t]) ∨
    ∃ l1 l2, Q i = l1 ++ c.l "t" :: l2 ∧ Q' i = l1 ++ l2

theorem fifo38 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 38) : ∃ Q', QI (astep x j v) a Q' L ∧ FifoA (x.ag j) Q Q' := by
  have hp' : (x.sa.cpu j).pc = 38 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qhead" ((x.ag j).l "i") ((x.ag j).l "nx"), cpu := upd x.sa.cpu j { x.ag j with pc := 39 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  obtain ⟨l1, l2, e0, hpv, hnx⟩ := h.rm_facts j (Or.inl hp)
  have hl1 : l1 = [] := RunQueue2.nil_of_last_zero
    (fun τ hτ => h.jq.qs.mem_ne_zero (i := (x.ag j).l "i") (by rw [e0]; exact List.mem_append_left _ hτ))
    (by rw [← hpv]; exact hK.pv38 hp)
  subst hl1
  have hc := h.jq.qs.chain ((x.ag j).l "i")
  rw [e0] at hc
  obtain ⟨_, _, nx', hr, hcL⟩ := Chain.cons_inv hc
  have enx : (x.ag j).l "nx" = nx' := (hK.nxRm (by omega)).trans hr
  refine ⟨_, h.aunlink hI j 39 _ (Or.inl hp) (Or.inl rfl) e0 hpv hnx ?_
    (fun w h1 _ => by funext i; simp [Store.set_def, h1])
    (fun i hi => by simp [Store.set_def, hi]) (fun τ => Or.inl (by simp [Store.set_def])), fun i => ?_⟩
  simp [Store.set_def]; rw [enx]; exact hcL
  by_cases hi : i = (x.ag j).l "i"
  · subst hi; exact Or.inr (Or.inr ⟨[], l2, e0, by rw [setQ_same]⟩)
  · exact Or.inl (setQ_ne _ _ hi)

theorem fifo40 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 40) : ∃ Q', QI (astep x j v) a Q' L ∧ FifoA (x.ag j) Q Q' := by
  have hp' : (x.sa.cpu j).pc = 40 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qnext" ((x.ag j).l "pv") ((x.ag j).l "nx"), cpu := upd x.sa.cpu j { x.ag j with pc := 41 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  obtain ⟨l1, l2, e0, hpv, hnx⟩ := h.rm_facts j (Or.inr hp)
  have hlast := RunQueue2.last_of_getD hpv (hK.pv40 hp)
  have hpvin : (x.ag j).l "pv" ∈ Q ((x.ag j).l "i") := by
    rw [e0]; exact List.mem_append_left _ (mem_of_getLast? hlast)
  have hc := h.jq.qs.chain ((x.ag j).l "i")
  rw [e0] at hc
  have hnd : (l1 ++ (x.ag j).l "t" :: l2).Nodup := e0 ▸ h.jq.qs.nodup ((x.ag j).l "i")
  refine ⟨_, h.aunlink hI j 41 _ (Or.inr hp) (Or.inr rfl) e0 hpv hnx ?_
    (fun w _ h3 => by funext i; simp [Store.set_def, h3])
    (fun i _ => by simp [Store.set_def]) (fun τ => ?_), fun i => ?_⟩
  · have eh : (x.p.g.set "qnext" ((x.ag j).l "pv") ((x.ag j).l "nx")) "qhead" ((x.ag j).l "i") =
        x.p.g "qhead" ((x.ag j).l "i") := by simp [Store.set_def]
    rw [eh]
    refine hc.erase_mid (R := Nx x.p.g) hnd hlast (hK.nxRm (by omega)).symm
      (fun _ _ h1 h2 => Nx_functional h1 h2) (fun τ _ hne b => ?_) (by simp [Store.set_def])
    simp [Nx, Store.set_def, hne]
  · by_cases eτ : τ = (x.ag j).l "pv"
    · exact Or.inr (eτ ▸ hpvin)
    · exact Or.inl (by simp [Store.set_def, eτ])
  · by_cases hi : i = (x.ag j).l "i"
    · subst hi; exact Or.inr (Or.inr ⟨l1, l2, e0, by rw [setQ_same]⟩)
    · exact Or.inl (setQ_ne _ _ hi)

theorem fifo51 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 51) : ∃ Q', QI (astep x j v) a Q' L ∧ FifoA (x.ag j) Q Q' := by
  have hp' : (x.sa.cpu j).pc = 51 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qhead" ((x.ag j).l "i") ((x.ag j).l "t"), cpu := upd x.sa.cpu j { x.ag j with pc := 52 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hn0 := hK.next0 (by omega)
  have ht0 : (x.ag j).l "t" ≠ 0 := by have := hK.t5 (by omega); omega
  have hnil : Q ((x.ag j).l "i") = [] := h.jq.qs.head_zero (hK.head0 (by omega))
  refine ⟨_, h.alink hI j 52 _ (Or.inl hp) (Or.inl rfl) ?_ (by rw [hnil]; exact hK.prev0 (Or.inr hp))
    (fun w h1 _ => by funext i; simp [Store.set_def, h1])
    (fun i hi => by simp [Store.set_def, hi]) (fun τ => Or.inl (by simp [Store.set_def]))
    (by simpa [Store.set_def] using hn0), fun i => ?_⟩
  rw [hnil]; simp [Store.set_def]
  exact .cons ht0 hn0 .nil
  by_cases hi : i = (x.ag j).l "i"
  · subst hi; exact Or.inr (Or.inl ⟨_, by rw [setQ_same]⟩)
  · exact Or.inl (setQ_ne _ _ hi)

theorem fifo55 (h : QI x a Q L) (hI : Scheduler.Loop.Inv a) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 55) : ∃ Q', QI (astep x j v) a Q' L ∧ FifoA (x.ag j) Q Q' := by
  have hp' : (x.sa.cpu j).pc = 55 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := x.p.g.set "qnext" ((x.ag j).l "tl") ((x.ag j).l "t"), cpu := upd x.sa.cpu j { x.ag j with pc := 56 } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  have hK := h.ag j
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hn0 := hK.next0 (by omega)
  have ht0 : (x.ag j).l "t" ≠ 0 := by have := hK.t5 (by omega); omega
  have hmvt : RunQueue2.moving (x.ag j) ((x.ag j).l "t") := ⟨rfl, by omega⟩
  have hnq : ∀ i, (x.ag j).l "t" ∉ Q i := fun i hm => (h.mv _ ⟨j, hmvt⟩).1 ⟨i, hm⟩
  obtain ⟨L0, hL0⟩ := h.jq.qs.head_ne (hK.headNe (by omega))
  obtain ⟨b, hb⟩ := RunQueue2.getLast?_of_ne_nil (L := Q ((x.ag j).l "i")) (by rw [hL0]; simp)
  have hns : ¬ St x.p.cpu (srcOf x.ag) ((x.ag j).l "i") := by
    obtain ⟨p', hp1, ei⟩ := h.idx_ins j (by omega)
    rintro (⟨c, hc⟩ | ⟨j', hj'⟩)
    · have hcc := (h.jq.cpu c).cr_ei (by unfold stale at hc; omega)
      rw [hc.1, ei] at hcc
      exact h.no_cr hcr hp1 hcc
    · have hr' := (h.rng j').2
      have hsp := hj'.2
      have hcr' : RunQueue2.inCrit (x.ag j') := by unfold RunQueue2.inCrit; omega
      have hi' : ∃ p', p' < 4 ∧ (x.ag j').l "i" = (x.ag j').l "q" * 4 + p' := by
        by_cases h1 : (x.ag j').pc = 52 ∨ (x.ag j').pc = 56
        · exact ⟨_, (h.ag j').pRq (by omega), (h.ag j').iIns (by omega)⟩
        · obtain ⟨hi, hlv⟩ := (h.ag j').iRm (by omega); exact ⟨_, hlv, hi⟩
      obtain ⟨p2, hp2, ei'⟩ := hi'
      have hq := (idx_inj hp2 hp1 (ei'.symm.trans (hj'.1.trans ei))).1
      have ej := h.aexcl hcr' hcr hq
      subst ej; omega
  have htl : (x.ag j).l "tl" = b := by rw [hK.tl (by omega)]; exact h.jq.qs.tail _ b hb hns
  have hbm : b ∈ Q ((x.ag j).l "i") := mem_of_getLast? hb
  have hbt : (x.ag j).l "t" ≠ b := fun e => hnq _ (e ▸ hbm)
  rw [htl]
  refine ⟨_, h.alink hI j 56 _ (Or.inr hp) (Or.inr rfl) ?_
    (by rw [hK.prevTl (Or.inr hp), htl, hb]; rfl)
    (fun w _ h3 => by funext i; simp [Store.set_def, h3])
    (fun i _ => by simp [Store.set_def]) (fun τ => ?_)
    (by simpa [Store.set_def, hbt] using hn0), fun i => ?_⟩
  · have := (h.jq.qs.tailLink hb hn0 ht0 hnq).chain ((x.ag j).l "i")
    rw [upd_same] at this
    exact this
  · by_cases eτ : τ = b
    · exact Or.inr (eτ ▸ hbm)
    · exact Or.inl (by simp [Store.set_def, eτ])
  · by_cases hi : i = (x.ag j).l "i"
    · subst hi; exact Or.inr (Or.inl ⟨_, by rw [setQ_same]⟩)
    · exact Or.inl (setQ_ne _ _ hi)

/-- **A step of a requeue and the FIFOs**: scheduler/whole3_qs.lean's
`QI.astep`, with what the step did to the lists. -/
theorem astep_fifo (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L) (j : Fin m) (v : Nat)
    (hne : (x.ag j).pc ≠ 62) : ∃ Q', QI (astep x j v) a Q' L ∧ FifoA (x.ag j) Q Q' := by
  obtain ⟨hI, -⟩ := Scheduler.Loop.bound_reach hn h.ra
  have hr := h.rng j
  have hd := (h.ag j).dead
  by_cases hp : (x.ag j).pc = 3
  · exact ⟨Q, h.a3 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 4
  · exact ⟨Q, h.a4 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 5
  · exact ⟨Q, h.a5 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 6
  · exact ⟨Q, h.a6 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 7
  · exact ⟨Q, h.a7 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 8
  · exact ⟨Q, h.a8 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 9
  · exact ⟨Q, h.a9 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 11
  · exact ⟨Q, h.a11 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 12
  · exact ⟨Q, h.a12 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 13
  · exact ⟨Q, h.a13 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 14
  · exact ⟨Q, h.a14 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 15
  · exact ⟨Q, h.a15 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 16
  · exact ⟨Q, h.a16 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 17
  · exact ⟨Q, h.a17 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 18
  · exact ⟨Q, h.a18 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 19
  · exact ⟨Q, h.a19 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 20
  · exact ⟨Q, h.a20 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 21
  · exact ⟨Q, h.a21 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 22
  · exact ⟨Q, h.a22 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 23
  · exact ⟨Q, h.a23 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 24
  · exact ⟨Q, h.a24 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 26
  · exact ⟨Q, h.a26 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 27
  · exact ⟨Q, h.a27 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 28
  · exact ⟨Q, h.a28 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 29
  · exact ⟨Q, h.a29 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 30
  · exact ⟨Q, h.a30 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 31
  · exact ⟨Q, h.a31 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 33
  · exact ⟨Q, h.a33 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 34
  · exact ⟨Q, h.a34 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 35
  · exact ⟨Q, h.a35 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 36
  · exact ⟨Q, h.a36 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 37
  · exact ⟨Q, h.a37 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 38
  · exact fifo38 h hI j v hp
  by_cases hp : (x.ag j).pc = 39
  · exact ⟨Q, h.a39 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 40
  · exact fifo40 h hI j v hp
  by_cases hp : (x.ag j).pc = 41
  · exact ⟨Q, h.a41 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 42
  · exact ⟨Q, h.a42 hI j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 43
  · exact ⟨Q, h.a43 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 44
  · exact ⟨Q, h.a44 hI j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 45
  · exact ⟨Q, h.a45 hI j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 46
  · exact ⟨Q, h.a46 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 47
  · exact ⟨Q, h.a47 hI j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 48
  · exact ⟨Q, h.a48 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 49
  · exact ⟨Q, h.a49 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 50
  · exact ⟨Q, h.a50 hI j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 51
  · exact fifo51 h hI j v hp
  by_cases hp : (x.ag j).pc = 52
  · exact ⟨Q, h.a52 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 53
  · exact ⟨Q, h.a53 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 54
  · exact ⟨Q, h.a54 hI j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 55
  · exact fifo55 h hI j v hp
  by_cases hp : (x.ag j).pc = 56
  · exact ⟨Q, h.a56 hI j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 57
  · exact ⟨Q, h.a57 hI j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 58
  · exact ⟨Q, h.a58 hI j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 59
  · exact ⟨Q, h.a59 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 60
  · exact ⟨Q, h.a60 j v hp, fun _ => Or.inl rfl⟩
  by_cases hp : (x.ag j).pc = 61
  · exact ⟨Q, h.a61 j v hp, fun _ => Or.inl rfl⟩
  omega

/-- The FIFOs are a function of the store: the chains from the heads. -/
theorem chain_unique {F F' : Src} {Q Q' : Nat → List Nat} (h : JQF s Q F) (h' : JQF s Q' F') :
    Q = Q' :=
  funext fun i => Chain.unique (R := Nx s.g) (fun _ _ _ h1 h2 => Nx_functional h1 h2)
    (h.qs.chain i) (h'.qs.chain i)

/-- **What a requeue's step does to a FIFO.** An agent's step leaves
FIFO `i` as it was, or adds a thread at its tail, or takes the agent's
own thread out of it. -/
theorem fifo_agent (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L) (j : Fin m) (v : Nat)
    {F' : Src} {Q' : Nat → List Nat} (hJ' : JQF (jstep x (.inr j) v).p Q' F') :
    FifoA (x.ag j) Q Q' := by
  by_cases hp : (x.ag j).pc = 62
  · have e : jstep x (.inr j) v = acall x j := by simp only [jstep, hp, ↓reduceIte]
    rw [e] at hJ'
    have : Q = Q' := chain_unique (s := x.p) h.jq hJ'
    subst this
    exact fun _ => Or.inl rfl
  · have e : jstep x (.inr j) v = astep x j v := by simp only [jstep, hp, ↓reduceIte]
    rw [e] at hJ'
    obtain ⟨Q'', hq'', hf⟩ := astep_fifo hn h j v hp
    have : Q'' = Q' := chain_unique hq''.jq hJ'
    subst this
    exact hf

/-! ## The FIFOs, step by step: the loop's program -/
/-- **What a step does to a FIFO.** The pick's pop of FIFO `i` takes
its head; any other step leaves `i` as it was or adds a thread at its
tail. -/
theorem fifo_step {Q Q' : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (k : Fin n) (v : Nat)
    (hJ' : JQF (step prog s k v) Q' (srcOf ag)) (i : Nat) :
    (((s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = i) → Q i = (s.cpu k).l "next" :: Q' i) ∧
    (¬ ((s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = i) → Q' i = Q i ∨ ∃ x, Q' i = Q i ++ [x]) := by
  have hJ := hG.jq
  have hq := hJ.cpu k
  have huniq : ∀ Q'' : Nat → List Nat,
      (∀ j, Chain (Nx (step prog s k v).g) ((step prog s k v).g "qhead" j) (Q'' j)) →
      Q' i = Q'' i :=
    fun Q'' hc => Chain.unique (R := Nx (step prog s k v).g)
      (fun _ _ _ h1 h2 => Nx_functional h1 h2) (hJ'.qs.chain i) (hc i)
  by_cases hH : (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 226
  · -- the insert into an empty FIFO
    have hfk := hG.fq k (by unfold siteWin; omega)
    have hQe : Q ((s.cpu k).l "ei") = [] := hJ.qs.head_zero (hq.hd0 (by omega))
    have hg : (step prog s k v).g = s.g.set "qhead" ((s.cpu k).l "ei") ((s.cpu k).l "et") := by
      rcases hH with hp | hp | hp <;> step_simp hp prog_eq with [progL]
    have hqs := hJ.qs.headStore (i := (s.cpu k).l "ei") (hq.nx0 (by omega)) hfk.1 hfk.2.1
    have e := huniq _ (fun j => by rw [hg]; exact hqs.chain j)
    refine ⟨fun h => by omega, fun _ => ?_⟩
    by_cases hi : i = (s.cpu k).l "ei"
    · refine Or.inr ⟨(s.cpu k).l "et", ?_⟩
      rw [e, hi, upd_same, hQe]; rfl
    · exact Or.inl (by rw [e, upd_ne _ _ _ _ hi])
  by_cases hT : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230
  · -- the insert at the tail
    have hfk := hG.fq k (by unfold siteWin; omega)
    have hcr := hq.cr_ei (by omega)
    obtain ⟨L0, hL⟩ := hJ.qs.head_ne (hq.hdN (by omega))
    obtain ⟨a, ha⟩ := getLast?_of_ne_nil (L := Q ((s.cpu k).l "ei")) (by rw [hL]; simp)
    have hns : ¬ St s.cpu (srcOf ag) ((s.cpu k).l "ei") := by
      rintro (⟨c, hc⟩ | hF)
      · by_cases hck : c = k
        · subst hck; unfold stale at hc; omega
        · have hcc := (hJ.cpu c).cr_ei (by unfold stale at hc; omega)
          rw [hc.1] at hcc
          exact hJ.cr_ne hck hcc hcr rfl
      · obtain ⟨hkc, jj, hjj, e⟩ := hcr
        rw [e] at hF
        have hheld := hJ.fl.2.1 _ _ hjj hF
        have hk1 := (hJ.lock.2.1 k).2.2 hkc
        exact hJ.fl.1 k (holding_of_inCrit hkc) (by rw [hk1]; exact hheld)
    have hel : (s.cpu k).l "el" = a := by rw [hq.el (by omega)]; exact hJ.qs.tail _ a ha hns
    have hg : (step prog s k v).g = s.g.set "qnext" a ((s.cpu k).l "et") := by
      rw [← hel]
      rcases hT with hp | hp | hp <;> step_simp hp prog_eq with [progL]
    have hqs := hJ.qs.tailLink ha (hq.nx0 (by omega)) hfk.1 hfk.2.1
    have e := huniq _ (fun j => by rw [hg]; exact hqs.chain j)
    refine ⟨fun h => by omega, fun _ => ?_⟩
    by_cases hi : i = (s.cpu k).l "ei"
    · refine Or.inr ⟨(s.cpu k).l "et", ?_⟩
      rw [e, hi, upd_same]
    · exact Or.inl (by rw [e, upd_ne _ _ _ _ hi])
  by_cases hP : (s.cpu k).pc = 149
  · -- the pop
    have hfn := hq.fnd (Or.inr (Or.inr hP))
    obtain ⟨L0, hL⟩ := hJ.qs.head_ne (i := (s.cpu k).l "pi") (by rw [hfn.2.2.2.2]; exact hfn.1)
    rw [hfn.2.2.2.2] at hL
    have hg : (step prog s k v).g =
        s.g.set "qhead" ((s.cpu k).l "pi") (s.g "qnext" ((s.cpu k).l "next")) := by
      rw [← hq.nx hP]
      step_simp hP prog_eq with [progL]
    have hqs := hJ.qs.pop (i := (s.cpu k).l "pi") hfn.2.2.2.2 hfn.1
    have e := huniq _ (fun j => by rw [hg]; exact hqs.chain j)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [e, ← h.2, upd_same, hL]; rfl
    · have hi : i ≠ (s.cpu k).l "pi" := fun e' => h ⟨hP, e'.symm⟩
      exact Or.inl (by rw [e, upd_ne _ _ _ _ hi])
  · -- every other step leaves the FIFOs as they were
    obtain ⟨Q'', hJ'', hrel⟩ := JQF_step hJ hG.fq k v
    unfold Qrel at hrel
    simp only [show ¬ ((s.cpu k).pc = 51 ∨ (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 100 ∨
      (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 226 ∨ (s.cpu k).pc = 230) from by omega, hP,
      ↓reduceIte] at hrel
    have := chain_unique hJ' hJ''
    refine ⟨fun h => absurd h.1 hP, fun _ => Or.inl ?_⟩
    rw [this, hrel]

/-- A thread leaves a FIFO only by the pop that takes it. -/
theorem leaves_by_pop {Q Q' : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (k : Fin n)
    (v : Nat) (hJ' : JQF (step prog s k v) Q' (srcOf ag)) (i τ : Nat) (hτ : τ ∈ Q i) (hτ' : τ ∉ Q' i) :
    (s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = i ∧ (s.cpu k).l "next" = τ := by
  have hfs := fifo_step hG k v hJ' i
  by_cases hp : (s.cpu k).pc = 149 ∧ (s.cpu k).l "pi" = i
  · have e := hfs.1 hp
    rw [e] at hτ
    rcases List.mem_cons.1 hτ with h | h
    · exact ⟨hp.1, hp.2, h.symm⟩
    · exact absurd h hτ'
  · rcases hfs.2 hp with e | ⟨x, e⟩
    · exact absurd (e ▸ hτ) hτ'
    · exact absurd (by rw [e]; exact List.mem_append.2 (Or.inl hτ)) hτ'

/-- Among peers, the pop of the queue's round is of `τ`'s FIFO. -/
theorem peers_pop {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (d : Fin n) (pin : Bool) (lvl τ : Nat)
    (hlvl : lvl < 4) (hid : (s.cpu d).id = d.val) (hpk : PickOK (s.cpu d))
    (hsc : ScanOK s.g (s.cpu d)) (hτ : τ ∈ Q (qOf d pin * 4 + lvl)) (hP : Peers d pin lvl s)
    (hp : (s.cpu d).pc = 149) (hA : willClaim pin (s.cpu d)) :
    (s.cpu d).l "pi" = qOf d pin * 4 + lvl := by
  have hf := (hJ.cpu d).fnd (Or.inr (Or.inr hp))
  obtain ⟨hnz, -, hl4, hpi, hhd⟩ := hf
  have hq0 := hpk.q0 (by omega)
  have hq1 := hpk.q1 (Or.inl (by omega))
  have hne : s.g "qhead" (qOf d pin * 4 + lvl) ≠ 0 := fun h0 => by
    have := hJ.qs.head_zero h0
    rw [this] at hτ; simp at hτ
  have hql : (s.cpu d).l "q" = qOf d pin := by
    unfold willClaim at hA
    rcases hA with hA | ⟨-, -, -, hA⟩
    · omega
    · rcases hA with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
      · subst h1; rw [hq0 (Or.inr h2), hid]; rfl
      · subst h1
        rcases h2 with h2 | ⟨h2, -⟩
        · exfalso
          have := hP.2 rfl ((s.cpu d).l "lvl") hl4
          rw [hpi, hq0 (Or.inr h2), hid] at hhd
          exact hnz (hhd ▸ this)
        · rw [hq1 h2, hid]; rfl
  have hemp := hsc.emp
  simp [low, hp] at hemp
  have h1 : ¬ lvl < (s.cpu d).l "lvl" := fun h => by
    have := hemp lvl hlvl h
    rw [hql] at this
    exact hne this
  have h2 : ¬ (s.cpu d).l "lvl" < lvl := fun h => by
    have := hP.1 _ h
    rw [hpi, hql] at hhd
    exact hnz (hhd ▸ this)
  rw [hpi, hql, show (s.cpu d).l "lvl" = lvl from by omega]

/-- A step of `d` sets the flag only at the pop of the queue's round. -/
theorem flag_own {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (d : Fin n) (v : Nat)
    (pin : Bool) (hlt : (s.cpu d).pc < 249)
    (h1 : popFlag pin ((step prog s d v).cpu d) = 1) :
    ((s.cpu d).pc = 149 ∧ willClaim pin (s.cpu d)) ∨ popFlag pin (s.cpu d) = 1 := by
  have hf : 150 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 156 ∧
      ((step prog s d v).cpu d).l "next" ≠ 0 ∧ willClaim pin ((step prog s d v).cpu d) := by
    apply Classical.byContradiction
    intro hn
    simp [popFlag, hn] at h1
  obtain ⟨f1, f2, f3, f4⟩ := hf
  rcases coverFlag _ hlt with hm | hp | hp | hp | hp | hp | hp
  · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblFlag hm
    simp only [chkFlag, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
    have := hchk.2 _ (step_pc_succs (v := v) hins hchk.1)
    omega
  · have : ((step prog s d v).cpu d).pc = 29 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    omega
  · have := hG.land d v hp; omega
  · -- 147: on to the claim only with nothing found
    exfalso
    by_cases hc : (s.cpu d).l "next" = 0
    · have : ((step prog s d v).cpu d).l "next" = 0 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hc]
      exact f3 this
    · have : ((step prog s d v).cpu d).pc = 148 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hc]
      omega
  · -- 149: the pop
    have e1 : ((step prog s d v).cpu d).pc = 150 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have e2 : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    exact Or.inl ⟨hp, will_pick (by omega) (by omega) e2 f4⟩
  · -- 150 to 154: the new head's `qprev`, the thread's `qof`, the jump
    have e2 : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" ∧
        ((step prog s d v).cpu d).l "next" = (s.cpu d).l "next" := by
      have hq : (s.cpu d).pc = 150 ∨ (s.cpu d).pc = 151 ∨ (s.cpu d).pc = 152 ∨
          (s.cpu d).pc = 153 ∨ (s.cpu d).pc = 154 := by omega
      rcases hq with hq | hq | hq | hq | hq
      · by_cases hc : (s.cpu d).l "nx" = 0
        · step_simp hq prog_eq with [progL]; simp [upd_apply, hc]
        · step_simp hq prog_eq with [progL]; simp [upd_apply, hc]
      · step_simp hq prog_eq with [progL]; simp [upd_apply]
      · step_simp hq prog_eq with [progL]; simp [upd_apply]
      · step_simp hq prog_eq with [progL]; simp [upd_apply]
      · step_simp hq prog_eq with [progL]; simp [upd_apply]
    refine Or.inr ?_
    have hw := will_pick (c := s.cpu d) (by omega) (by omega) e2.1 f4
    have hn : (s.cpu d).l "next" ≠ 0 := e2.2 ▸ f3
    have hp1 : 150 ≤ (s.cpu d).pc := hp.1
    have hp2 : (s.cpu d).pc ≤ 156 := by omega
    simp [popFlag, hp1, hp2, hn, hw]
  · have e2 : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" ∧
        ((step prog s d v).cpu d).l "next" = (s.cpu d).l "next" := by
      by_cases hc : (s.cpu d).l "next" = 0
      · step_simp hp prog_eq with [progL]; simp [upd_apply, hc]
      · step_simp hp prog_eq with [progL]; simp [upd_apply, hc]
    refine Or.inr ?_
    have hw := will_pick (c := s.cpu d) (by omega) (by omega) e2.1 f4
    have hn : (s.cpu d).l "next" ≠ 0 := e2.2 ▸ f3
    simp [popFlag, hp, hn, hw]

/-! ## Position, under a requeue -/

/-- Taking another thread out of a list does not move `τ` back. -/
theorem pos_remove {τ t : Nat} (h : t ≠ τ) :
    ∀ (l1 l2 : List Nat), pos τ (l1 ++ l2) ≤ pos τ (l1 ++ t :: l2)
  | [], l2 => by simp [pos, h]
  | y :: l1, l2 => by
    have ih := pos_remove h l1 l2
    by_cases e : y = τ
    · simp [pos, e]
    · simp only [List.cons_append, pos, e, ↓reduceIte]; omega

/-- **A thread leaves a FIFO only by the pop that takes it or by its
own requeue.** If `τ` is on FIFO `i` before a step of the joined
system and not after it, the step is the pop of a pick that holds `τ`,
or a step of an agent whose requeue is of `τ` itself. -/
theorem leaves_by_pop_or_requeue (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L)
    (hG : Good x.ag x.p Q L) (b : Actor n m) (v : Nat) {F' : Src} {Q' : Nat → List Nat}
    (hJ' : JQF (jstep x b v).p Q' F') (i τ : Nat) (hτ : τ ∈ Q i) (hτ' : τ ∉ Q' i) :
    (∃ k, b = .inl k ∧ (x.p.cpu k).pc = 149 ∧ (x.p.cpu k).l "pi" = i ∧
      (x.p.cpu k).l "next" = τ) ∨
    (∃ j, b = .inr j ∧ (x.ag j).l "t" = τ) := by
  cases b with
  | inl k =>
    obtain ⟨Q'', hJ'', -⟩ := JQF_step hG.jq hG.fq k v
    have e : Q'' = Q' := chain_unique hJ'' hJ'
    subst e
    exact Or.inl ⟨k, rfl, leaves_by_pop hG k v hJ'' i τ hτ hτ'⟩
  | inr j =>
    refine Or.inr ⟨j, rfl, ?_⟩
    rcases fifo_agent hn h j v hJ' i with e | ⟨t, e⟩ | ⟨l1, l2, e1, e2⟩
    · exact absurd (e ▸ hτ) hτ'
    · exact absurd (by rw [e]; exact List.mem_append.2 (Or.inl hτ)) hτ'
    · apply Classical.byContradiction
      intro hne
      rw [e1] at hτ
      rw [e2] at hτ'
      rcases List.mem_append.1 hτ with h1 | h1
      · exact hτ' (List.mem_append.2 (Or.inl h1))
      · rcases List.mem_cons.1 h1 with h2 | h2
        · exact hne h2.symm
        · exact hτ' (List.mem_append.2 (Or.inr h2))

/-- **A step and the position.** While `τ` stays on FIFO `i`, no step
of a CPU or an agent puts a thread ahead of it; the pop of the FIFO
moves it up one. -/
theorem pos_step (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L) (hG : Good x.ag x.p Q L)
    (b : Actor n m) (v : Nat) {F' : Src} {Q' : Nat → List Nat}
    (hJ' : JQF (jstep x b v).p Q' F') (i τ : Nat) (hτ : τ ∈ Q i) (hτ' : τ ∈ Q' i) :
    pos τ (Q' i) ≤ pos τ (Q i) ∧
    (∀ k, b = .inl k → (x.p.cpu k).pc = 149 → (x.p.cpu k).l "pi" = i →
      pos τ (Q i) = pos τ (Q' i) + 1) := by
  cases b with
  | inl k =>
    obtain ⟨Q'', hJ'', -⟩ := JQF_step hG.jq hG.fq k v
    have e : Q'' = Q' := chain_unique hJ'' hJ'
    subst e
    have hfs := fifo_step hG k v hJ'' i
    have hpop : ((x.p.cpu k).pc = 149 ∧ (x.p.cpu k).l "pi" = i) →
        pos τ (Q i) = pos τ (Q'' i) + 1 := by
      intro hh
      have e1 := hfs.1 hh
      have hnd := hG.jq.qs.nodup i
      rw [e1] at hnd
      have hx : (x.p.cpu k).l "next" ≠ τ := fun e2 => (List.nodup_cons.1 hnd).1 (e2 ▸ hτ')
      rw [e1, pos_cons hx]
    refine ⟨?_, fun k' hk' h1 h2 => ?_⟩
    · by_cases hh : (x.p.cpu k).pc = 149 ∧ (x.p.cpu k).l "pi" = i
      · have := hpop hh; omega
      · rcases hfs.2 hh with e1 | ⟨t, e1⟩
        · rw [e1]; exact Nat.le_refl _
        · rw [e1, pos_append t hτ]; exact Nat.le_refl _
    · cases hk'; exact hpop ⟨h1, h2⟩
  | inr j =>
    refine ⟨?_, fun k' hk' => by cases hk'⟩
    rcases fifo_agent hn h j v hJ' i with e | ⟨t, e⟩ | ⟨l1, l2, e1, e2⟩
    · rw [e]; exact Nat.le_refl _
    · rw [e, pos_append t hτ]; exact Nat.le_refl _
    · have hnd := hG.jq.qs.nodup i
      rw [e1] at hnd
      have hne : (x.ag j).l "t" ≠ τ := fun e3 => by
        rw [e2] at hτ'
        have h1 := List.nodup_append.1 hnd
        rcases List.mem_append.1 hτ' with h2 | h2
        · exact h1.2.2 _ h2 _ (List.mem_cons.2 (Or.inl rfl)) e3.symm
        · exact (List.nodup_cons.1 h1.2.1).1 (e3 ▸ h2)
      rw [e1, e2]
      exact pos_remove hne l1 l2

/-! ## The ranking -/

/-- The goal pending, of the joined system: `τ` is on its FIFO, among
peers. -/
def QueuedJ (d : Fin n) (pin : Bool) (lvl τ : Nat) (x : Joint n m) : Prop :=
  (∃ Q, JQF x.p Q (srcOf x.ag) ∧ τ ∈ Q (qOf d pin * 4 + lvl)) ∧ Peers d pin lvl x.p

/-- `R` is the ranking of "`τ` is taken off its FIFO": the threads
ahead of it, and the pop being claimed if there is one, a round of the
root guarantee each, and the root guarantee's own ranking for the
claim to come. -/
def FMeas (TS : Nat) (d : Fin n) (pin : Bool) (lvl τ : Nat) (c : Clock n) (x : Joint n m)
    (R : Nat) : Prop :=
  ∃ Q r, JQF x.p Q (srcOf x.ag) ∧ LMeas TS d pin c x r ∧ r ≤ LIVE_MAX (n + m) TS ∧
    R = (pos τ (Q (qOf d pin * 4 + lvl)) + popFlag pin (x.p.cpu d)) * (LIVE_MAX (n + m) TS + 1) + r

theorem fair_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (c0 : Clock n) (d : Fin n)
    (pin : Bool) (lvl : Nat) (hlvl : lvl < 4) (τ : Nat) :
    Actors.PRanked jstep (sched TS) c0 (jinit n m) (QueuedJ d pin lvl τ) (AwJ d)
      (FMeas TS d pin lvl τ) where
  pos := by
    intro c x R hr _ hm
    obtain ⟨Q, r, -, hL, -, e⟩ := hm
    have := lmeas_pos hn hr.reach hL
    omega
  step := by
    intro c c' x R b v hr hP hm hok hnx hP'
    have hR := hr.reach
    obtain ⟨Q, r, hJ, hL, hrle, e⟩ := hm
    obtain ⟨a, Q0, L, hq, hG⟩ := good_reach hn hR
    have hQ0 : Q0 = Q := chain_unique hG.jq hJ
    subst hQ0
    obtain ⟨⟨Qa, hJa, hτ⟩, hPe⟩ := hP
    have hQa : Qa = Q0 := chain_unique hJa hJ
    subst hQa
    obtain ⟨⟨Q', hJ', hτ'⟩, -⟩ := hP'
    have hne : x.p.g "qhead" (qOf d pin * 4 + lvl) ≠ 0 := fun h0 => by
      have := hJ.qs.head_zero h0
      rw [this] at hτ; simp at hτ
    have hB : Busy (qOf d pin) x.p := ⟨lvl, hlvl, hne⟩
    -- the position: a pop of the FIFO lowers it, nothing raises it
    obtain ⟨hple, hpop⟩ := pos_step hn hq hG b v hJ' (qOf d pin * 4 + lvl) τ hτ hτ'
    rcases lmeas_step hn hr b v hok hnx hB hL with ⟨hbd, h144, hA, hc⟩ | ⟨r', hL', hle, hlt⟩
    · -- the claim: the pop is counted, and the next round begins
      subst hbd
      obtain ⟨r2, hL2, hr2, -⟩ := lmeas_reach hn d pin (hr.next (.inl d) v hok hnx)
      have hnz := (hJ.cpu d).nz (by omega)
      have hf1 : popFlag pin (x.p.cpu d) = 1 := by simp [popFlag, h144, hnz, hA]
      have hc1 : ((jstep x (.inl d) v).p.cpu d).pc = 157 := hc.1
      have hf0 : popFlag pin ((jstep x (.inl d) v).p.cpu d) = 0 := by simp [popFlag, hc1]
      have hmul : (pos τ (Q' (qOf d pin * 4 + lvl)) + 0) * (LIVE_MAX (n + m) TS + 1) +
          (LIVE_MAX (n + m) TS + 1) ≤
          (pos τ (Qa (qOf d pin * 4 + lvl)) + 1) * (LIVE_MAX (n + m) TS + 1) := by
        have := Nat.mul_le_mul_right (LIVE_MAX (n + m) TS + 1)
          (show pos τ (Q' (qOf d pin * 4 + lvl)) + 0 + 1 ≤ pos τ (Qa (qOf d pin * 4 + lvl)) + 1
            from by omega)
        rw [Nat.succ_mul] at this
        exact this
      refine ⟨_, ⟨Q', r2, hJ', hL2, hr2, rfl⟩, ?_⟩
      rw [hf0, e, hf1]
      refine lt_both ?_
      omega
    · -- any other step: the count does not grow, and the claim's ranking falls
      have hcnt : pos τ (Q' (qOf d pin * 4 + lvl)) + popFlag pin ((jstep x b v).p.cpu d) ≤
          pos τ (Qa (qOf d pin * 4 + lvl)) + popFlag pin (x.p.cpu d) := by
        cases b with
        | inl k =>
          show _ + popFlag pin ((step prog x.p k v).cpu d) ≤ _
          by_cases hkd : k = d
          · subst hkd
            have hfl := popFlag_le pin ((step prog x.p k v).cpu k)
            by_cases hf' : popFlag pin ((step prog x.p k v).cpu k) = 1
            · rcases flag_own hG k v pin (pc_lt hn hR k) hf' with ⟨h141, hA⟩ | hf
              · have hpi := peers_pop hJ k pin lvl τ hlvl (id_reach hn hR k) (pick_reach hn hr k)
                  (scan_reach hn hR k) hτ hPe h141 hA
                have := hpop k rfl h141 hpi
                omega
              · omega
            · omega
          · rw [step_cpu_other prog x.p k d v (Ne.symm hkd)]; omega
        | inr j =>
          have hc : (jstep x (.inr j) v).p.cpu d = x.p.cpu d := by rw [(agent_step hq j v).cpu]
          rw [hc]; omega
      have hmul := Nat.mul_le_mul_right (LIVE_MAX (n + m) TS + 1) hcnt
      have hrle' : r' ≤ LIVE_MAX (n + m) TS := Nat.le_trans hle hrle
      refine ⟨_, ⟨Q', r', hJ', hL', hrle', rfl⟩, ?_, fun ha => ?_⟩
      · rw [e]; omega
      · have := hlt ha; rw [e]; omega

/-! ## The theorems -/

/-- **Starvation freedom among peers, under requeues.** On the
schedules of the root guarantee over the joined system (the tick, an
online count of at least 1, and whoever a CPU waits on counted, a CPU
or an agent in a requeue): a thread `τ` on a FIFO of CPU `d`, with `p`
threads ahead of it, while nothing outranks its level on that CPU.
While it stays there those `d` waits on take at most `(p + 2) *
(LIVE_MAX (n + m) TS + 1)` steps between them: a round of the root
guarantee for each thread ahead, for `τ` itself, and for a claim under
way. It leaves only by a pick's pop that takes it, whose claim makes
it RUNNING (`claimed_running`), or by a requeue of `τ` itself
(`leaves_by_pop_or_requeue`), which puts it at the tail of the level
asked, where the count begins again; no other thread's requeue, into
its level or out of it, puts a thread ahead of it (`pos_step`). -/
theorem peers_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) (lvl : Nat)
    (hlvl : lvl < 4) (τ : Nat) {TS : Nat} {c0 c : Clock n}
    (hr : Actors.PReach jstep (sched TS) c0 (jinit n m) c x) {Q : Nat → List Nat}
    (hJ : JQF x.p Q (srcOf x.ag)) {σ : Actors.Trace (Actor n m)} {k : Nat}
    (hd : Actors.Paced jstep (sched TS) c x σ)
    (ha : Actors.Awaited jstep (QueuedJ d pin lvl τ) (AwJ d) x σ k) :
    k ≤ (pos τ (Q (qOf d pin * 4 + lvl)) + 2) * (LIVE_MAX (n + m) TS + 1) := by
  obtain ⟨r, hL, hrle, -⟩ := lmeas_reach hn d pin hr
  have hb := (fair_ranked hn TS c0 d pin lvl hlvl τ).bound hr ⟨Q, r, hJ, hL, hrle, rfl⟩ hd ha
  have hfl := popFlag_le pin (x.p.cpu d)
  have hmul := Nat.mul_le_mul_right (LIVE_MAX (n + m) TS + 1)
    (show pos τ (Q (qOf d pin * 4 + lvl)) + popFlag pin (x.p.cpu d) + 1 ≤
      pos τ (Q (qOf d pin * 4 + lvl)) + 2 from by omega)
  rw [Nat.succ_mul] at hmul
  omega

/-- **Under a scheduler.** If every CPU and every agent moves in every
`F` consecutive steps, then within `F` times that many steps `τ` is
off its FIFO, popped or requeued, or something outranks it. -/
theorem peers_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) (lvl : Nat)
    (hlvl : lvl < 4) (τ : Nat) {TS F : Nat} {c0 c : Clock n}
    (hr : Actors.PReach jstep (sched TS) c0 (jinit n m) c x) {Q : Nat → List Nat}
    (hJ : JQF x.p Q (srcOf x.ag)) (hP : QueuedJ d pin lvl τ x)
    {σ : Actors.Trace (Actor n m)} (hd : Actors.Paced jstep (sched TS) c x σ)
    (hF : Actors.Fair F σ)
    (hlen : F * ((pos τ (Q (qOf d pin * 4 + lvl)) + 2) * (LIVE_MAX (n + m) TS + 1)) ≤ σ.length) :
    ∃ τ' ρ, σ = τ' ++ ρ ∧ ¬ QueuedJ d pin lvl τ (Actors.runTrace jstep x τ') := by
  obtain ⟨r, hL, hrle, -⟩ := lmeas_reach hn d pin hr
  have hfl := popFlag_le pin (x.p.cpu d)
  have hmul := Nat.mul_le_mul_right (LIVE_MAX (n + m) TS + 1)
    (show pos τ (Q (qOf d pin * 4 + lvl)) + popFlag pin (x.p.cpu d) + 1 ≤
      pos τ (Q (qOf d pin * 4 + lvl)) + 2 from by omega)
  rw [Nat.succ_mul] at hmul
  exact (fair_ranked hn TS c0 d pin lvl hlvl τ).fair_exit (waits_of hn d _) _ c x σ hr hP
    ⟨Q, r, hJ, hL, hrle, rfl⟩ hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F (by omega)) hlen)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3Q.fifo_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fifo_step

/-- info: 'Scheduler.Whole3Q.fifo_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fifo_agent

/-- info: 'Scheduler.Whole3Q.leaves_by_pop_or_requeue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_by_pop_or_requeue

/-- info: 'Scheduler.Whole3Q.peers_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peers_bounded

/-- info: 'Scheduler.Whole3Q.peers_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peers_fair

end Scheduler.Whole3Q
