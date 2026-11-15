-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2_call
import model.Window

/-!
# concurrency/xcall2_masked.lean

The cross-call's three masked stretches, each bounded alone (PLAN.md,
X11b; X10's table, rows 28, 29 and 12; the owner's ruling of
2026-11-15 that INTR_OFF_MAX be bound by theorem). Until this module
they were bounded only inside concurrency/xcall2_call.lean's
`call_bounded`, a bound on the whole call. Each is counted in the
steps an agent takes at the stretch's masked pcs, the unmasking
instruction included (it runs masked), from the state just after the
masking one: concurrency/xcall2_irq.lean's `masked` for the thread
level, every pc but 0 for the interrupt level, which runs masked
throughout.

* The push window (row 28; pcs 21 to 24, after the `intr_off` of pc
  20): three instructions, the pending link's store, the exchange onto
  the mailbox, the link's store, then the `intr_on` of pc 24. None
  waits and none goes back (model/Window.lean's `fwdChk`, by
  `decide`), so the CPU reaches the unmask within three of its own
  steps (`push_run`, a section bound as scheduler/
  runqueue2_bound.lean's `section_bounded`) and leaves the window
  within `XCALL_PUSH_MAX = 4` (`push_bounded`), on every schedule and
  whatever the other agents do; under the discipline its stub is idle
  and it is allowed every step (`push_moves`).
* The waiting initiator's poll (row 29; pcs 34 to 48, after the
  `intr_off` of pc 33): the exchange that takes its own mailbox's
  chain, the walk of at most `n - 1` requests (one per other CPU),
  each at most `H` steps with its handler's run and its wait for a
  pending link, the exit test and the `intr_on`. Within
  `XCALL_POLL_MAX n = POLL n - 4 = 3 + H (n - 1)` steps of the agents
  `AwP` names (`poll_bounded`), on every schedule xcall2_bound.lean's
  discipline `arrive IPI` allows, for any `IPI`: the initiator's
  thread level, or, while it spins on a request's pending link, the
  thread level of that request's issuer, which is at pc 23, in its
  own push window, one step from the link's store
  (xcall2_irq.lean's `spin_runnable`). The ranking is
  xcall2_call.lean's `finOwn`, the initiator's own remainder in the
  call's measure, less the four steps from the poll's end to the
  call's return; its steps are `fin34` and `fin_other` of that module
  and, for the walk, `fin_self`'s walk case (`poll_self`, its proof
  restated). `fin_self` assumes that no target owes the request,
  which holds only at the wait's last poll; its walk case does not
  use it (the walk is of the initiator's own mailbox, and reads
  nothing of the targets), so every poll is bounded, not only the
  last. So the poll's bound is a corollary of the call's measure: no
  new ranking over the program.
* The cross-call stub (row 12; the interrupt level from its first
  instruction, pc 0's, which the arrival starts, through pcs 1, 2 and
  54 to 69, back to pc 0): its way in, the exchange, the walk of at
  most `n - 1` requests as the poll's, the exit test and the jump
  back. Within `XCALL_STUB_MAX n = 7 + H (n - 1)` steps of the agents
  `AwS` names (`stub_bounded`), on the same schedules: the stub
  itself, or, while it spins on a pending link, the issuer's thread
  level at pc 23 as above. The ranking is the call's measure's walk of the stub's
  chain (xcall2_bound_t.lean's `walkAll` of `wS`), each request
  budgeted at `H` before the exchange; its steps are the stub's own
  (`stub_self`, by xcall2_bound_t.lean's `walk_step`) and the others'
  (`stub_other`, as xcall2_call.lean's `fin_other` is for the thread
  level).
* `XCALL_MASKED_MAX n`, the largest of the three, with `push_le`,
  `poll_le` and `stub_le`; it is `XCALL_STUB_MAX n`, which is the
  call's `POLL n` (`masked_max_eq`).

A handler's run is one step of the model (the `owe` store of pcs 44
and 65, which the printer emits as `xcall_run(o, a1, a2)`), so each
request's `H` counts it as one step, its own body outside: the TLB
handler's loop (at most TLB_FLUSH_RUN_MAX INVLPGs, or one full flush,
hal/mmu.c's tlb_flush_local_run, trusted C) and the other handlers'
straight-line bodies. arch/x86_64/INVARIANTS.md's line on
xcall_handlers.c says so; a stretch's instructions are the bound here
plus each handler run's own.

What is read, not proved: xcall2_irq.lean's list (an x86 interrupt is
the discipline, `intr_disable` and `intr_set` bound the stretches as
the `prim`s do), and that a model step is a bounded number of
instructions. SC; the TSO forms of the facts read are xcall2_tso.lean's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall2
open Model
open Concurrency.XCall (Lists ListsOK thr stub thr_ne_stub thr_inj stub_inj)

/-! ## The push window -/

/-- The push window's steps at its masked pcs: its three instructions
and the unmask. -/
def XCALL_PUSH_MAX : Nat := 4

set_option maxRecDepth 8000 in
/-- Pcs 21 to 24 only go forward. -/
theorem push_fwd : fwdChk prog 21 24 = true := by
  rw [prog_eq]; decide

/-- **The push window ends within `XCALL_PUSH_MAX` of the CPU's own
steps**: on every schedule, whatever the other agents do, an agent in
the window (pcs 21 to 24) takes at most four steps there before it
leaves, the unmask (pc 24) the last. -/
theorem push_bounded {m : Nat} {s0 s : Sys m} (k : Fin m) (hr : Reach prog s0 s)
    (hin : InWin 21 24 k s) {σ : Trace m} {c : Nat}
    (ha : Awaited prog (InWin 21 24 k) (fun _ j => j = k) s σ c) : c ≤ XCALL_PUSH_MAX := by
  have := win_bounded push_fwd k hr hin ha
  unfold XCALL_PUSH_MAX; omega

/-- **From the masked window's first instruction to the unmask, three
steps**: a run of the agent alone that stays in the window, its end
included, is at most three steps long. -/
theorem push_run {m : Nat} (k : Fin m) (s : Sys m) (vs : List Nat)
    (hin : allWin prog 21 24 k s vs) (hend : InWin 21 24 k (runAlone prog k s vs)) :
    vs.length ≤ 3 :=
  win_run push_fwd k s vs hin hend

variable {n : Nat}

/-- **The window waits on nobody**: under the discipline, a thread
level in its push window has its stub idle, is allowed every step,
and its CPU runs no other agent. -/
theorem push_moves {s : Sys (n + n)} (h : IReach masked s) (c : Fin n)
    (hin : InWin 21 24 (thr c) s) :
    (s.cpu (stub c)).pc = 0 ∧ (∀ v, Allowed masked s (thr c) v) ∧
      ∀ v, ¬ Allowed masked s (stub c) v := by
  have hm : masked (s.cpu (thr c)).pc := Or.inl hin
  have h0 : (s.cpu (stub c)).pc = 0 :=
    Classical.byContradiction fun hs => h.unmasked c hs hm
  refine ⟨h0, fun v => Or.inl ⟨c, rfl, h0, fun h1 => ?_⟩, fun v hal => ?_⟩
  · have := hin.1; omega
  · rcases hal with ⟨c', e, _⟩ | ⟨c', e, hst, _⟩
    · exact thr_ne_stub c' c e.symm
    · have := stub_inj e; subst this; exact hst h0 hm

/-! ## The poll -/

/-- The poll's steps at its masked pcs, in the steps `AwP` counts. -/
def XCALL_POLL_MAX (n : Nat) : Nat := POLL n - 4

/-- Issuer `i`'s thread level is in its masked poll. -/
def InPoll (i : Fin n) (s : Sys (n + n)) : Prop :=
  34 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 48

/-- **Whom the poll awaits**: the thread level itself, or, while it
spins on a request's pending link, that request's issuer's thread
level (`Res`, xcall2_bound_t.lean). -/
def AwP (i : Fin n) (s : Sys (n + n)) (a : Fin (n + n)) : Prop := Res s i (thr i) a

/-- The poll's ranking: the call's `finOwn` less the four steps from
the poll's end to the call's return. -/
def PMeas (i : Fin n) (_ : Sent n) (s : Sys (n + n)) (r : Nat) : Prop :=
  ∃ L, ListsOK (oldS s) L ∧ r = finOwn n s L i - 4

theorem poll_ge {s : Sys (n + n)} {L : Lists (n + n)} {i : Fin n} (hP : InPoll i s) :
    5 ≤ finOwn n s L i := by
  have := hP.1; have := hP.2
  unfold finOwn finC walkAll POLL; (repeat' split) <;> omega

section PollStep
variable {IPI : Nat} {m : Sent n} {s : Sys (n + n)} {L : Lists (n + n)}

set_option maxHeartbeats 1000000 in
/-- **The poll's own step** lowers the initiator's remainder, or leaves
it on a spin: xcall2_call.lean's `fin34`, and `fin_self`'s walk, which
reads nothing of the targets. -/
theorem poll_self (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) (i : Fin n) (hP : InPoll i s) (v : Nat)
    (hP' : InPoll i (Model.step prog s (thr i) v)) :
    finOwn n (Model.step prog s (thr i) v) (Lstep s (thr i) L) i ≤ finOwn n s L i ∧
    (¬ Spin s.g i.val (s.cpu (thr i)) →
      finOwn n (Model.step prog s (thr i) v) (Lstep s (thr i) L) i < finOwn n s L i) := by
  have h := ireach_of hr
  by_cases h34 : (s.cpu (thr i)).pc = 34
  · exact fin34 hn hr hL i h34 v (by have := hP'.2; omega)
  by_cases h48 : (s.cpu (thr i)).pc = 48
  · exfalso
    have : ((Model.step prog s (thr i) v).cpu (thr i)).pc = 49 := by
      step_simp h48 prog_eq; simp [upd_apply]
    have := hP'.2; omega
  have hw : 35 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 47 := by
    have := hP.1; have := hP.2; omega
  have hq : 35 ≤ dq (s.cpu (thr i)) := by simp only [dq]; split <;> omega
  obtain ⟨_, _, hws⟩ := walk_step hn h hL i (thr i) (Or.inl rfl) hq v
  have hpc' := (walk_pc (s := s) (thr i) v).1 hw
  have hq0 : dq (s.cpu (thr i)) ≠ 0 := by omega
  unfold finOwn
  rw [finC_walk hpc'.1 hpc'.2, finC_walk hw.1 (by omega)]
  unfold wT
  have ha := walkAll_le' ((Model.step prog s (thr i) v).cpu (thr i))
    (wl (Model.step prog s (thr i) v).g i.val ((Model.step prog s (thr i) v).cpu (thr i))
      ((Lstep s (thr i) L).LD (thr i)))
  have hb : walkAll (s.cpu (thr i)) (wl s.g i.val (s.cpu (thr i)) (L.LD (thr i))) =
      sumC (wl s.g i.val (s.cpu (thr i)) (L.LD (thr i))) + 2 := by
    unfold walkAll; simp [hq0]
  rcases hws with hw' | ⟨he, hd0⟩
  · rcases hw'.sum_lt with hl | ⟨he, hs⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · rw [he] at ha ⊢; exact ⟨by omega, fun hns => absurd hs hns⟩
  · have : walkAll ((Model.step prog s (thr i) v).cpu (thr i))
        (wl (Model.step prog s (thr i) v).g i.val ((Model.step prog s (thr i) v).cpu (thr i))
          ((Lstep s (thr i) L).LD (thr i))) = 1 := by unfold walkAll; simp [hd0]
    have h0 : sumC (wl s.g i.val (s.cpu (thr i)) (L.LD (thr i))) = 0 := by rw [he]; rfl
    exact ⟨by omega, fun _ => by omega⟩

end PollStep

theorem poll_ranked {IPI : Nat} (hn : n + n ≤ 4096) (i : Fin n) :
    PRanked prog (arrive IPI) (fun _ => none) (init (n + n)) (InPoll i) (AwP i) (PMeas i) where
  pos := by
    intro m s r _ hP hm
    obtain ⟨L, _, rfl⟩ := hm
    have := poll_ge (L := L) hP; omega
  step := by
    intro m m' s r a v hr hP hm _ _ hP'
    obtain ⟨L, hL, rfl⟩ := hm
    have h := ireach_of hr
    refine ⟨_, ⟨_, lists_step_irq hn h hL a v, rfl⟩, ?_⟩
    have g1 := poll_ge (L := Lstep s a L) hP'
    by_cases ha : a = thr i
    · subst ha
      obtain ⟨h1, h2⟩ := poll_self hn hr hL i hP v hP'
      exact ⟨by omega, fun hA => by have := h2 (res_self hn h hL (Or.inl rfl) hA); omega⟩
    · obtain ⟨h1, h2⟩ := fin_other hn hr hL i a v ha
      exact ⟨by omega, fun hA => by have := h2 hA; omega⟩

/-- **The masked poll ends within `XCALL_POLL_MAX n` awaited steps.**
On every schedule the discipline `arrive IPI` allows, from any state it
reaches where issuer `i`'s thread level has just masked its poll (pc
34), the agents `AwP` names take at most `POLL n - 4 = 3 + H (n - 1)`
steps between them while it is masked (pcs 34 to 48, the unmask
included). -/
theorem poll_bounded {IPI : Nat} (hn : n + n ≤ 4096) (i : Fin n) {m : Sent n} {s : Sys (n + n)}
    (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (h34 : (s.cpu (thr i)).pc = 34) {σ : Trace (n + n)} {c : Nat}
    (hd : Paced prog (arrive IPI) m s σ) (ha : Awaited prog (InPoll i) (AwP i) s σ c) :
    c ≤ XCALL_POLL_MAX n := by
  obtain ⟨L, hL⟩ := lists_exist hn (ireach_of hr).reach
  have hb := (poll_ranked hn i).bound hr ⟨L, hL, rfl⟩ hd ha
  have e : finOwn n s L i = POLL n := by unfold finOwn finC; simp [h34]
  unfold XCALL_POLL_MAX; omega

/-! ## The cross-call stub -/

/-- The stub's steps, in the steps `AwS` counts, from its first
instruction (pc 0's, which starts it) to its last (pc 69's jump
back). -/
def XCALL_STUB_MAX (n : Nat) : Nat := 7 + H * (n - 1)

/-- CPU `t`'s stub is running. -/
def InStub (t : Fin n) (s : Sys (n + n)) : Prop := (s.cpu (stub t)).pc ≠ 0

/-- **Whom the stub awaits**: itself, or, while it spins on a request's
pending link, that request's issuer's thread level. -/
def AwS (t : Fin n) (s : Sys (n + n)) (a : Fin (n + n)) : Prop := Res s t (stub t) a

/-- What the stub has left: its way in with its chain budgeted at `H`
a request, then its walk. -/
def stubR (n : Nat) (s : Sys (n + n)) (L : Lists (n + n)) (t : Fin n) : Nat :=
  if (s.cpu (stub t)).pc = 1 then H * (n - 1) + 6
  else if (s.cpu (stub t)).pc = 2 then H * (n - 1) + 5
  else if (s.cpu (stub t)).pc = 54 then H * (n - 1) + 4
  else if (s.cpu (stub t)).pc = 55 then H * (n - 1) + 3
  else walkAll (s.cpu (stub t)) (wS s L t)

def SMeas (t : Fin n) (_ : Sent n) (s : Sys (n + n)) (r : Nat) : Prop :=
  ∃ L, ListsOK (oldS s) L ∧ r = stubR n s L t

theorem stubR_walk {s : Sys (n + n)} {L : Lists (n + n)} {t : Fin n}
    (h1 : (s.cpu (stub t)).pc ≠ 1) (h2 : (s.cpu (stub t)).pc ≠ 2)
    (h54 : (s.cpu (stub t)).pc ≠ 54) (h55 : (s.cpu (stub t)).pc ≠ 55) :
    stubR n s L t = walkAll (s.cpu (stub t)) (wS s L t) := by
  unfold stubR; simp [h1, h2, h54, h55]

theorem stubR_pos (s : Sys (n + n)) (L : Lists (n + n)) (t : Fin n) : 0 < stubR n s L t := by
  unfold stubR walkAll; (repeat' split) <;> omega

section StubStep
variable {IPI : Nat} {m : Sent n} {s : Sys (n + n)} {L : Lists (n + n)}

set_option maxHeartbeats 1000000 in
/-- **The stub's own step** lowers what it has left, or leaves it on a
spin. -/
theorem stub_self (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) (t : Fin n) (hP : InStub t s) (v : Nat)
    (hok : (arrive IPI : Pace (n + n) (Sent n)).ok m s (stub t) v)
    (hP' : InStub t (Model.step prog s (stub t) v)) :
    stubR n (Model.step prog s (stub t) v) (Lstep s (stub t) L) t ≤ stubR n s L t ∧
    (¬ Spin s.g t.val (s.cpu (stub t)) →
      stubR n (Model.step prog s (stub t) v) (Lstep s (stub t) L) t < stubR n s L t) := by
  have h := ireach_of hr
  obtain ⟨hv1, hv54⟩ : ((s.cpu (stub t)).pc = 1 → v = 1) ∧ ((s.cpu (stub t)).pc = 54 → v = t.val) := by
    rcases hok.1 with ⟨c', e, _⟩ | ⟨c', e, _, h1, h54⟩
    · exact absurd e.symm (thr_ne_stub c' t)
    · have := stub_inj e; subst this; exact ⟨h1, h54⟩
  rcases h.stubAt t with hp | hp | ⟨hp, hd⟩ | ⟨q1, q2⟩
  · exact absurd hp hP
  · have := hv1 hp; subst this
    have f : ((Model.step prog s (stub t) 1).cpu (stub t)).pc = 2 := by
      step_simp hp prog_eq; simp [upd_apply]
    have e : stubR n s L t = H * (n - 1) + 6 := by simp [stubR, hp]
    have e' : stubR n (Model.step prog s (stub t) 1) (Lstep s (stub t) L) t = H * (n - 1) + 5 := by
      simp [stubR, f]
    rw [e, e']; exact ⟨by omega, fun _ => by omega⟩
  · have f : ((Model.step prog s (stub t) v).cpu (stub t)).pc = 54 := by
      step_simp hp prog_eq; simp [upd_apply, hd]
    have e : stubR n s L t = H * (n - 1) + 5 := by simp [stubR, hp]
    have e' : stubR n (Model.step prog s (stub t) v) (Lstep s (stub t) L) t = H * (n - 1) + 4 := by
      simp [stubR, f]
    rw [e, e']; exact ⟨by omega, fun _ => by omega⟩
  by_cases h54 : (s.cpu (stub t)).pc = 54
  · have f : ((Model.step prog s (stub t) v).cpu (stub t)).pc = 55 := by
      step_simp h54 prog_eq; simp [upd_apply]
    have e : stubR n s L t = H * (n - 1) + 4 := by simp [stubR, h54]
    have e' : stubR n (Model.step prog s (stub t) v) (Lstep s (stub t) L) t = H * (n - 1) + 3 := by
      simp [stubR, f]
    rw [e, e']; exact ⟨by omega, fun _ => by omega⟩
  by_cases h55 : (s.cpu (stub t)).pc = 55
  · -- the exchange: the chain taken is at most `n - 1` requests
    have hm := (h.mb hn t).2 (by omega) (by omega)
    have hLd : (Lstep s (stub t) L).LD (stub t) = L.LH t.val := by simp [Lstep, h55, ltake, hm]
    have f1 : ((Model.step prog s (stub t) v).cpu (stub t)).pc = 56 := by
      step_simp h55 prog_eq; simp [upd_apply]
    have f2 : ((Model.step prog s (stub t) v).cpu (stub t)).l "cur" = s.g "head" t.val := by
      step_simp h55 prog_eq; simp [upd_apply, hm]
    have f3 : ∀ y, (Model.step prog s (stub t) v).g "next" y = s.g "next" y := by
      intro y; step_simp h55 prog_eq; simp [Store.set_def]
    have e : stubR n s L t = H * (n - 1) + 3 := by simp [stubR, h55]
    rw [e, stubR_walk (by omega) (by omega) (by omega) (by omega)]
    unfold wS; rw [hLd]
    have hlen := (len_le hn h hL t).1
    have hsum : sumC (wl (Model.step prog s (stub t) v).g t.val
        ((Model.step prog s (stub t) v).cpu (stub t)) (L.LH t.val)) ≤ H * (n - 1) := by
      by_cases hh0 : s.g "head" t.val = 0
      · have e0 : wl (Model.step prog s (stub t) v).g t.val ((Model.step prog s (stub t) v).cpu (stub t))
            (L.LH t.val) = [] := wl_nil (by simp [dq, f1, f2, hh0]) (by simp [dq, f1])
        rw [e0]; simp [sumC]
      · have hD : L.LH t.val = s.g "head" t.val :: (L.LH t.val).tail := by
          have hc := hL.chH t.val; rw [oldS_g] at hc
          obtain ⟨_, L'', e, _, _⟩ := hc.uncons hh0; rw [e]; rfl
        rw [take_wl f3 (by simp [dq, f1]) (by rw [f2]; exact hh0) (by rw [f2]; exact hD), sumC_fl]
        exact Nat.le_trans (fl_sum_le _ _ _) (Nat.mul_le_mul_left H hlen)
    have hwa := walkAll_le' ((Model.step prog s (stub t) v).cpu (stub t))
      (wl (Model.step prog s (stub t) v).g t.val ((Model.step prog s (stub t) v).cpu (stub t)) (L.LH t.val))
    exact ⟨by omega, fun _ => by omega⟩
  by_cases h69 : (s.cpu (stub t)).pc = 69
  · exfalso
    have : ((Model.step prog s (stub t) v).cpu (stub t)).pc = 0 := by
      step_simp h69 prog_eq; simp [upd_apply]
    exact hP' this
  -- the walk, pcs 56 to 68
  have hw : 56 ≤ (s.cpu (stub t)).pc ∧ (s.cpu (stub t)).pc ≤ 68 := by omega
  have hq : 35 ≤ dq (s.cpu (stub t)) := by simp only [dq]; (repeat' split) <;> omega
  obtain ⟨_, _, hws⟩ := walk_step hn h hL t (stub t) (Or.inr rfl) hq v
  have hpc' := (walk_pc (s := s) (stub t) v).2 hw
  have hq0 : dq (s.cpu (stub t)) ≠ 0 := by omega
  rw [stubR_walk (by omega) (by omega) (by omega) (by omega),
    stubR_walk (by omega) (by omega) (by omega) (by omega)]
  unfold wS
  have ha := walkAll_le' ((Model.step prog s (stub t) v).cpu (stub t))
    (wl (Model.step prog s (stub t) v).g t.val ((Model.step prog s (stub t) v).cpu (stub t))
      ((Lstep s (stub t) L).LD (stub t)))
  have hb : walkAll (s.cpu (stub t)) (wl s.g t.val (s.cpu (stub t)) (L.LD (stub t))) =
      sumC (wl s.g t.val (s.cpu (stub t)) (L.LD (stub t))) + 2 := by
    unfold walkAll; simp [hq0]
  rcases hws with hw' | ⟨he, hd0⟩
  · rcases hw'.sum_lt with hl | ⟨he, hs⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · rw [he] at ha ⊢; exact ⟨by omega, fun hns => absurd hs hns⟩
  · have : walkAll ((Model.step prog s (stub t) v).cpu (stub t))
        (wl (Model.step prog s (stub t) v).g t.val ((Model.step prog s (stub t) v).cpu (stub t))
          ((Lstep s (stub t) L).LD (stub t))) = 1 := by unfold walkAll; simp [hd0]
    have h0 : sumC (wl s.g t.val (s.cpu (stub t)) (L.LD (stub t))) = 0 := by rw [he]; rfl
    exact ⟨by omega, fun _ => by omega⟩

set_option maxHeartbeats 1000000 in
/-- **Another agent's step** raises nothing of what the stub has left,
and lowers it if it is the linker the stub spins on (xcall2_call.lean's
`fin_other`, for the interrupt level). -/
theorem stub_other (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) (t : Fin n) (a : Fin (n + n)) (v : Nat) (ha : a ≠ stub t) :
    stubR n (Model.step prog s a v) (Lstep s a L) t ≤ stubR n s L t ∧
    (Res s t (stub t) a → stubR n (Model.step prog s a v) (Lstep s a L) t < stubR n s L t) := by
  have h := ireach_of hr
  have hR := h.reach
  have hI := inv2 hn hR
  have e1 : (Model.step prog s a v).cpu (stub t) = s.cpu (stub t) := step_other s a (stub t) v (Ne.symm ha)
  have hPT : PendLe (Model.step prog s a v).g s.g t.val (L.LD (stub t)) := by
    intro x hx h1
    rcases next_one hn hR a v _ h1 with h2 | ⟨hp21, hslot⟩
    · exact h2
    · exfalso
      have hini := hI.ini a
      have ht : (s.cpu a).l "t" < 4096 := by
        have k1 := hini.onl (by rw [oldS_pc]; simp [new2old, hp21])
        have k2 := hini.tlt (by rw [oldS_pc]; simp [new2old, hp21])
        rw [oldS_l] at k1; rw [oldS_l, oldS_l] at k2; omega
      have hx1 : x = (s.cpu a).l "r" := by omega
      have ht1 : t.val = (s.cpu a).l "t" := by omega
      refine hL.memP x t.val a (ld_on hn h hL t _ (Or.inr rfl) hx) ⟨?_, ?_, ?_, ?_⟩
      · rw [oldS_pc]; simp [new2old, hp21]
      · rw [oldS_pc]; simp [new2old, hp21]
      · rw [oldS_l]; exact hx1.symm
      · rw [oldS_l]; exact ht1.symm
  have hT : WLe (wS (Model.step prog s a v) (Lstep s a L) t) (wS s L t) := by
    unfold wS; rw [e1, LD_step _ _ _ _ (Ne.symm ha)]
    exact wl_le (fun h1 h2 h0 => ld_cons hL _ ⟨h1, h2⟩ h0) hPT
  by_cases hq4 : (s.cpu (stub t)).pc = 1 ∨ (s.cpu (stub t)).pc = 2 ∨
      (s.cpu (stub t)).pc = 54 ∨ (s.cpu (stub t)).pc = 55
  · have e : stubR n (Model.step prog s a v) (Lstep s a L) t = stubR n s L t := by
      rcases hq4 with hp | hp | hp | hp <;> simp [stubR, e1, hp]
    refine ⟨Nat.le_of_eq e, fun hres => ?_⟩
    exfalso
    rcases hres with ⟨hs, _⟩ | ⟨_, e⟩
    · have := hs.1; revert this; simp only [dq]; (repeat' split) <;> omega
    · exact ha e
  have g1 : (s.cpu (stub t)).pc ≠ 1 := fun e => hq4 (Or.inl e)
  have g2 : (s.cpu (stub t)).pc ≠ 2 := fun e => hq4 (Or.inr (Or.inl e))
  have g54 : (s.cpu (stub t)).pc ≠ 54 := fun e => hq4 (Or.inr (Or.inr (Or.inl e)))
  have g55 : (s.cpu (stub t)).pc ≠ 55 := fun e => hq4 (Or.inr (Or.inr (Or.inr e)))
  rw [stubR_walk g1 g2 g54 g55, stubR_walk (by rw [e1]; exact g1) (by rw [e1]; exact g2)
    (by rw [e1]; exact g54) (by rw [e1]; exact g55), e1]
  refine ⟨walkAll_le_of rfl hT, fun hres => ?_⟩
  rcases hres with ⟨hs, e⟩ | ⟨_, e⟩
  · have hm := lv_m hn h t (stub t) (Or.inr rfl) (by have := hs.1; omega)
    obtain ⟨i', e', h1, h2, h3, h4⟩ := pending_has_linker hn hR (stub t) ⟨by have := hs.1; omega,
      by have := hs.2.1; omega⟩ (by rw [hm]; exact hs.2.2.2)
    have : i' = a := Fin.ext (by omega)
    subst this
    have hc' : (Model.step prog s i' v).g "next" ((s.cpu (stub t)).l "cur" * 4096 + t.val) ≠ 1 := by
      step_simp h1 prog_eq; simp [Store.set_def, h2, h3, h4, hm]
    have h0 : (s.cpu (stub t)).l "cur" ≠ 0 := by omega
    have hlt := wl_lt_spin hPT hs h0 hc'
    have hq0 : dq (s.cpu (stub t)) ≠ 0 := by have := hs.1; omega
    have := walkAll_lt_of (c := s.cpu (stub t)) rfl hq0 hlt
    unfold wS; rw [LD_step _ _ _ _ (Ne.symm ha), e1]
    exact this
  · exact absurd e ha

end StubStep

theorem stub_ranked {IPI : Nat} (hn : n + n ≤ 4096) (t : Fin n) :
    PRanked prog (arrive IPI) (fun _ => none) (init (n + n)) (InStub t) (AwS t) (SMeas t) where
  pos := by
    intro m s r _ _ hm
    obtain ⟨L, _, rfl⟩ := hm
    exact stubR_pos s L t
  step := by
    intro m m' s r a v hr hP hm hok _ hP'
    obtain ⟨L, hL, rfl⟩ := hm
    have h := ireach_of hr
    refine ⟨_, ⟨_, lists_step_irq hn h hL a v, rfl⟩, ?_⟩
    by_cases ha : a = stub t
    · subst ha
      obtain ⟨h1, h2⟩ := stub_self hn hr hL t hP v hok hP'
      exact ⟨h1, fun hA => h2 (res_self hn h hL (Or.inr rfl) hA)⟩
    · exact stub_other hn hr hL t a v ha

/-- **The cross-call stub ends within `XCALL_STUB_MAX n` awaited
steps.** On every schedule the discipline `arrive IPI` allows, from any
state it reaches where CPU `t`'s stub has taken its first instruction
(pc 0 to 1), the agents `AwS` names take at most `6 + H (n - 1)` steps
between them before it is idle again (pc 0): with the first,
`XCALL_STUB_MAX n`. -/
theorem stub_bounded {IPI : Nat} (hn : n + n ≤ 4096) (t : Fin n) {m : Sent n} {s : Sys (n + n)}
    (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (h1 : (s.cpu (stub t)).pc = 1) {σ : Trace (n + n)} {c : Nat}
    (hd : Paced prog (arrive IPI) m s σ) (ha : Awaited prog (InStub t) (AwS t) s σ c) :
    c + 1 ≤ XCALL_STUB_MAX n := by
  obtain ⟨L, hL⟩ := lists_exist hn (ireach_of hr).reach
  have hb := (stub_ranked hn t).bound hr ⟨L, hL, rfl⟩ hd ha
  have e : stubR n s L t = H * (n - 1) + 6 := by simp [stubR, h1]
  unfold XCALL_STUB_MAX; omega

/-! ## The cross-call's largest masked stretch -/

/-- The largest of the cross-call's three masked stretches. -/
def XCALL_MASKED_MAX (n : Nat) : Nat := max XCALL_PUSH_MAX (max (XCALL_POLL_MAX n) (XCALL_STUB_MAX n))

theorem push_le (n : Nat) : XCALL_PUSH_MAX ≤ XCALL_MASKED_MAX n := by
  unfold XCALL_MASKED_MAX; omega

theorem poll_le (n : Nat) : XCALL_POLL_MAX n ≤ XCALL_MASKED_MAX n := by
  unfold XCALL_MASKED_MAX; omega

theorem stub_le (n : Nat) : XCALL_STUB_MAX n ≤ XCALL_MASKED_MAX n := by
  unfold XCALL_MASKED_MAX; omega

/-- The stub's is the largest: `7 + H (n - 1)`, which is the call's
`POLL n`. -/
theorem masked_max_eq (n : Nat) : XCALL_MASKED_MAX n = XCALL_STUB_MAX n ∧
    XCALL_MASKED_MAX n = POLL n := by
  unfold XCALL_MASKED_MAX XCALL_PUSH_MAX XCALL_POLL_MAX XCALL_STUB_MAX POLL; omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.XCall2.push_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push_bounded

/-- info: 'Concurrency.XCall2.poll_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms poll_bounded

/-- info: 'Concurrency.XCall2.stub_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stub_bounded

end Concurrency.XCall2
