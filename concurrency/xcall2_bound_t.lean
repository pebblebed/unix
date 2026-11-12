-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2_bound
import concurrency.xcall2_lists

/-!
# concurrency/xcall2_bound_t.lean

A target's part of the bound on a cross-call of the second family
(PLAN.md, "In flight", row C2, grain C2.4c; the decision is
"Cross-calls, realised", the owner's of 2026-11-12). Issuer `i` waits
(pcs 30 to 51) for target `t` to run and acknowledge its request
`r = i + 2`; `W` is what `t` has left of `r`, the term per target of
the call's ranking (concurrency/xcall2_bound_sim.py's `W`, which is
the definition), over xcall2_bound.lean's discipline `arrive IPI` and
xcall2_lists.lean's lists.

## The ranking

`wl` is a drain's walk (the simulator's `walk`): the requests its
chain still holds, each with what it costs to the loop's top (`full`:
`H` = 16 while the link reads pending, else 10), the one in hand first
from where the drain stands (`part`). Then `W` is

* held by `t`'s thread level or stub (`r` in its walk): the walk to
  `r`'s acknowledgement (`wto`);
* on the mailbox: the front (`frontT`: the stub's way in, a walk of a
  chain taken before `r`, or the arrival, xcall2_bound.lean's
  `front`), the requests ahead of `r` at their cost, a budget `H` for
  each other initiator not ahead, and `r`'s own walk, `OWN` = 8.

The budget is written `H * (n - 2 - |ahead|)`. The requests ahead are
distinct and other initiators' (xcall2_lists.lean's `len_le`), so this
is the simulator's count. `Owes` (target `t` still owes `r`) is read
off the lists: `r` in a walk of `t`'s or on its mailbox. `Aw` is the
simulator's `awaited` for one target, with `Res` the linker of a spin
(xcall2_irq.lean's `spin_runnable`).

## What is proved

* `W_wait`: a target that owes `r` has `W ≤ WAIT IPI n`, with
  `WAIT = IPI + 32 (n - 2) + 21`. This holds in every owing state, not
  only from pc 30.
* `W_step`: from a state the discipline reaches, with `i` in its wait
  and `t` owing `r`, a step the discipline allows does not raise `W`
  while `t` still owes `r`, and lowers it if the step is `Aw`'s
  agent's.

The cases, by who steps:

* Another agent's step (`W_other`): a link only stops reading pending
  (`next_one`; the pending mark at pc 21 is of a request on no list,
  xcall.lean's `memP`). A push onto `t`'s mailbox (`W_push`) spends
  one budget on one request ahead. The linker's store, when `Aw` names
  it, clears the link a spin waits on (`wl_lt_spin`). `W_frame` is the
  comparison.
* `t`'s thread level (`W_thr`) or stub (`W_stub`). Holding `r`, its
  walk moves by `WStep` (`walk_step`, pc by pc over both copies of the
  drain). Its exchange takes `r` with the list, from a front of 1 to
  `r`'s walk. Otherwise its step lowers the front: the arrival's by
  xcall2_bound.lean's `front_thr`, the stub's way, or a walk of an
  earlier chain.

Three small invariants were needed beyond the predecessors':

* `AckOK`, on xcall.lean's program as xcall2_lists.lean's `OwnOK`:
  between a handler's run and its acknowledgement, the request's `owe`
  word is clear, so it is on no list of its mailbox; it is not its
  mailbox's own; and its initiator, if still issuing, has passed that
  mailbox (`ack_reach`, read here as `ack45`).
* `IReach.mb`: each CPU's levels drain their own mailbox.
* `reach_nx`: between the spin's test and its reload (pcs 38, 39 and
  59, 60), the link read was pending. xcall.lean's `DrnOK` says so at
  37 and 40 only.

## Changed from the brief

* `Owes` is read off the lists, not off the `owe` word. The simulator's
  `owed` is the word, or a request in hand at its acknowledgement. The
  two differ between the word's store (pc 18) and the push (pc 22),
  before the wait. That they agree in the wait is not proved here; it
  is owed to C2.4d, with the fact that no step makes `t` owe `r` again.
* The non-rise is stated for steps after which `t` still owes `r`. The
  step that ends the debt is the holder's acknowledgement.

Tried on executions first, by a scratch script over
xcall2_bound_sim.py (n = 2, 3, 4, six runs of 20000 steps each). For
every owed target, no step raised `W`, every awaited step lowered it,
`W ≤ WAIT` held, and the length form of the budget equalled the
simulator's count.

Assumptions: xcall2_bound.lean's and xcall2_lists.lean's, unchanged;
at most 4096 agents. SC; the TSO form of what this module reads is
grain C2.5's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall2
open Model
open Concurrency.XCall (Lists ListsOK Succ droot mb Inv IniOK DrnOK thr stub thr_ne_stub thr_inj
  stub_inj)

/-! ## A request at its acknowledgement is off its mailbox

On xcall.lean's program, as xcall2_lists.lean's `OwnOK`: an agent
between a handler's run and its acknowledgement (xcall.lean's `dq` 44)
holds a request its mailbox no longer owes, not its mailbox's own, and
whose initiator, if it is still issuing, has passed that mailbox. -/

section Ack
variable {N : Nat}

/-- How far an issue has gone: the mailboxes below it may have been
pushed (xcall.lean's `IniOK`, its sixth clause). -/
def bound (c : Cpu) : Nat :=
  if c.pc ≤ 14 then 0 else c.l "t" + (if 19 ≤ c.pc ∧ c.pc ≤ 27 then 1 else 0)

structure AckOK (s : Sys N) : Prop where
  off : ∀ a : Fin N, XCall.dq (s.cpu a) = 44 →
    s.g "owe" ((s.cpu a).l "cur" * 4096 + (s.cpu a).l "m") ≠ 1
  own : ∀ a : Fin N, XCall.dq (s.cpu a) = 44 → (s.cpu a).l "cur" ≠ (s.cpu a).l "m" + 2
  bnd : ∀ a : Fin N, XCall.dq (s.cpu a) = 44 → ∀ i : Fin N, i.val + 2 = (s.cpu a).l "cur" →
    13 ≤ (s.cpu i).pc → (s.cpu i).pc ≤ 28 → (s.cpu a).l "m" < bound (s.cpu i)

theorem AckOK.frame {s : Sys N} (h : AckOK s) (k : Fin N) (c' : Cpu) (g' : Store)
    (howe : ∀ x, g' "owe" x = s.g "owe" x) (h44 : XCall.dq c' ≠ 44)
    (hb : 13 ≤ c'.pc → c'.pc ≤ 28 →
      13 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 28 ∧ bound (s.cpu k) ≤ bound c') :
    AckOK { s with g := g', cpu := upd s.cpu k c' } := by
  have hne : ∀ a, XCall.dq (upd s.cpu k c' a) = 44 → a ≠ k := fun a ha e => by
    subst e; simp [upd_apply] at ha; exact h44 ha
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha i hi h1 h2 => ?_⟩
  · have := hne a ha; simp only [upd_ne _ _ _ _ this] at ha ⊢; rw [howe]; exact h.off a ha
  · have := hne a ha; simp only [upd_ne _ _ _ _ this] at ha ⊢; exact h.own a ha
  · have hak := hne a ha
    simp only [upd_ne _ _ _ _ hak] at ha hi ⊢
    by_cases hik : i = k
    · subst hik; simp only [upd_same] at h1 h2 ⊢
      obtain ⟨o1, o2, o3⟩ := hb h1 h2
      exact Nat.lt_of_lt_of_le (h.bnd a ha i hi o1 o2) o3
    · simp only [upd_ne _ _ _ _ hik] at h1 h2 ⊢; exact h.bnd a ha i hi h1 h2

/-- The run (pcs 43 and 63): the request was on the mailbox, so its
initiator has passed the mailbox, and the run clears its word. -/
theorem ack_run {s : Sys N} (h : Inv s) (ho : OwnOK s) (ha : AckOK s) (k : Fin N) (p : Nat)
    (hp : (s.cpu k).pc = p) (hpp : p = 43 ∨ p = 63) (c' : Cpu) (g' : Store)
    (hc' : c' = { s.cpu k with pc := p + 1 })
    (hg' : g' = s.g.set "owe" ((s.cpu k).l "cur" * 4096 + (s.cpu k).l "m") 0) :
    AckOK { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨L, hL⟩ := h.lists
  have hq : XCall.dq (s.cpu k) = 43 := by rcases hpp with e | e <;> simp [XCall.dq, hp, e]
  have hr : droot (s.cpu k) = (s.cpu k).l "cur" := by simp [droot, hq]
  have hon := hL.root_on k (by rw [hr]; exact (h.drn k).cur0 (by omega))
  rw [hr] at hon
  have hO := hL.memO _ _ hon
  obtain ⟨hB2, hBn, hBm⟩ := hL.memB _ _ hon
  simp only [mb] at hO hB2 hBn hBm
  have hpc : c'.pc = p + 1 := by rw [hc']
  have hl : c'.l = (s.cpu k).l := by rw [hc']
  subst hg'
  refine ⟨fun a hq' => ?_, fun a hq' => ?_, fun a hq' i hi h1 h2 => ?_⟩
  · by_cases hak : a = k
    · subst hak; simp only [upd_same, hl, Store.set_def]; simp
    · simp only [upd_ne _ _ _ _ hak] at hq' ⊢
      have := ha.off a hq'
      simp only [Store.set_def]; split
      · simp
      · exact this
  · by_cases hak : a = k
    · subst hak; simp only [upd_same, hl]
      intro e
      have := ho.owe ⟨(s.cpu a).l "m", by omega⟩
      simp only at this; rw [← e] at this; exact this hO
    · simp only [upd_ne _ _ _ _ hak] at hq' ⊢; exact ha.own a hq'
  · have hik : i ≠ k := fun e => by subst e; simp only [upd_same, hpc] at h1 h2; omega
    simp only [upd_ne _ _ _ _ hik] at h1 h2 ⊢
    by_cases hak : a = k
    · subst hak; simp only [upd_same, hl] at hi ⊢
      refine Nat.lt_of_not_le fun hle => ?_
      have hfr := (h.ini i).fresh ⟨h1, h2⟩ ((s.cpu a).l "m") hle hBm
      rw [h.ids i, hi] at hfr; exact hfr hO
    · simp only [upd_ne _ _ _ _ hak] at hq' hi ⊢; exact ha.bnd a hq' i hi h1 h2

/-- The count (pc 18): a holder of this request holds it for a
mailbox below the one counted, so the word set is not its. -/
theorem ack_count {s : Sys N} (h : Inv s) (ha : AckOK s) (k : Fin N) (hp : (s.cpu k).pc = 18) :
    AckOK { s with g := s.g.set "owe" ((s.cpu k).l "r" * 4096 + (s.cpu k).l "t") 1,
                   cpu := upd s.cpu k { s.cpu k with pc := 18 + 1 } } := by
  have hini := h.ini k
  have hr : (s.cpu k).l "r" = k.val + 2 := by rw [hini.self (by omega), h.ids k]
  have ht : (s.cpu k).l "t" < 4096 := by
    have := hini.onl (by omega); have := hini.tlt (by omega); omega
  have hne : ∀ a, XCall.dq (s.cpu a) = 44 →
      (s.cpu a).l "cur" * 4096 + (s.cpu a).l "m" ≠ (s.cpu k).l "r" * 4096 + (s.cpu k).l "t" := by
    intro a hq e
    have hm := (h.drn a).mlt (by omega)
    have e1 : (s.cpu a).l "cur" = (s.cpu k).l "r" := by omega
    have e2 : (s.cpu a).l "m" = (s.cpu k).l "t" := by omega
    have hb := ha.bnd a hq k (by omega) (by omega) (by omega)
    simp only [bound, hp] at hb; simp at hb; omega
  have hk44 : ∀ a, XCall.dq (s.cpu a) = 44 → a ≠ k := fun a hq e => by
    subst e; simp [XCall.dq, hp] at hq
  refine ⟨fun a hq => ?_, fun a hq => ?_, fun a hq i hi h1 h2 => ?_⟩
  · have hq0 : XCall.dq (s.cpu a) = 44 := by
      by_cases hak : a = k
      · subst hak; simp [upd_same, XCall.dq] at hq
      · simpa [upd_ne _ _ _ _ hak] using hq
    have hak := hk44 a hq0
    simp only [upd_ne _ _ _ _ hak, Store.set_def]
    simp only [hne a hq0, and_false, ite_false]; exact ha.off a hq0
  · have hq0 : XCall.dq (s.cpu a) = 44 := by
      by_cases hak : a = k
      · subst hak; simp [upd_same, XCall.dq] at hq
      · simpa [upd_ne _ _ _ _ hak] using hq
    simp only [upd_ne _ _ _ _ (hk44 a hq0)]; exact ha.own a hq0
  · have hq0 : XCall.dq (s.cpu a) = 44 := by
      by_cases hak : a = k
      · subst hak; simp [upd_same, XCall.dq] at hq
      · simpa [upd_ne _ _ _ _ hak] using hq
    simp only [upd_ne _ _ _ _ (hk44 a hq0)] at hi ⊢
    by_cases hik : i = k
    · subst hik
      have hb := ha.bnd a hq0 i hi (by omega) (by omega)
      simp only [upd_same, bound, hp] at hb ⊢; simp at hb ⊢; omega
    · simp only [upd_ne _ _ _ _ hik] at h1 h2 ⊢; exact ha.bnd a hq0 i hi h1 h2

/-- The issue's start (pc 12 to 13): with the count at zero, no agent
holds the request. -/
theorem ack_start {s : Sys N} (hn : N ≤ 4096) (h : Inv s) (ha : AckOK s) (k : Fin N) (v : Nat)
    (hp : (s.cpu k).pc = 12) : AckOK (Model.step XCall.prog s k v) := by
  have h' := XCall.Inv.step hn s k v h
  have hc : (Model.step XCall.prog s k v).cpu k =
      { s.cpu k with l := upd (s.cpu k).l "k" 0, pc := 13 } := by
    step_simp hp XCall.prog_eq; simp [upd_apply]
  have hg : (Model.step XCall.prog s k v).g = s.g := by step_simp hp XCall.prog_eq
  have hoth : ∀ a, a ≠ k → (Model.step XCall.prog s k v).cpu a = s.cpu a := fun a hak => by
    step_simp hp XCall.prog_eq; simp [upd_ne _ _ _ _ hak]
  -- the count at 13 reads 0, so nothing holds the request
  have hz : XCall.held (Model.step XCall.prog s k v) (k.val + 2) = 0 := by
    have e := (h'.ini k).eqn (by rw [hc]; simp)
    rw [h'.ids k, hc] at e; simp [upd_apply] at e; omega
  have hk44 : ∀ a, XCall.dq ((Model.step XCall.prog s k v).cpu a) = 44 → a ≠ k := fun a hq e => by
    subst e; rw [hc] at hq; simp [XCall.dq] at hq
  refine ⟨fun a hq => ?_, fun a hq => ?_, fun a hq i hi h1 h2 => ?_⟩
  · have hak := hk44 a hq; rw [hoth a hak] at hq ⊢; rw [hg]; exact ha.off a hq
  · have hak := hk44 a hq; rw [hoth a hak] at hq ⊢; exact ha.own a hq
  · have hak := hk44 a hq
    by_cases hik : i = k
    · subst hik
      exfalso
      have hge := cpuSum_ge (Model.step XCall.prog s i v).cpu (XCall.hold (i.val + 2)) a
      have h1' : XCall.hold (i.val + 2) ((Model.step XCall.prog s i v).cpu a) = 1 := by
        simp [XCall.hold, hq, hi]
      unfold XCall.held at hz; omega
    · rw [hoth a hak] at hq hi ⊢; rw [hoth i hik] at h1 h2 ⊢; exact ha.bnd a hq i hi h1 h2

set_option hygiene false in
macro "afr1" : tactic => `(tactic| (
  refine ha.frame k _ _ ?_ ?_ ?_
  · intro x; simp [Store.set_def]
  · simp [XCall.dq]
  · intro h1 h2
    first
      | (simp at h1 h2; done)
      | (refine ⟨by simp at h1 h2 ⊢; omega, by simp at h1 h2 ⊢; omega, ?_⟩
         simp [bound, hp, upd_apply]
         try split
         all_goals omega)))

set_option hygiene false in
macro "afr " hp:ident : tactic => `(tactic| (
  step_simp $hp XCall.prog_eq
  first
    | afr1
    | (split <;> afr1)))

set_option maxHeartbeats 4000000 in
theorem ack_step (hn : N ≤ 4096) {s : Sys N} (h : Inv s) (ho : OwnOK s) (ha : AckOK s) (k : Fin N)
    (v : Nat) : AckOK (Model.step XCall.prog s k v) := by
  pc_cases (s.cpu k).pc : 68 with hp
  · afr hp   -- 0
  · afr hp   -- 1
  · afr hp   -- 2
  · afr hp   -- 3
  · afr hp   -- 4
  · afr hp   -- 5
  · afr hp   -- 6
  · afr hp   -- 7
  · afr hp   -- 8
  · afr hp   -- 9
  · afr hp   -- 10
  · afr hp   -- 11
  · exact ack_start hn h ha k v hp   -- 12
  · afr hp   -- 13
  · afr hp   -- 14
  · afr hp   -- 15
  · afr hp   -- 16
  · afr hp   -- 17
  · step_simp hp XCall.prog_eq; exact ack_count h ha k hp   -- 18
  · afr hp   -- 19
  · afr hp   -- 20
  · afr hp   -- 21
  · afr hp   -- 22
  · afr hp   -- 23
  · afr hp   -- 24
  · afr hp   -- 25
  · afr hp   -- 26
  · afr hp   -- 27
  · afr hp   -- 28
  · afr hp   -- 29
  · afr hp   -- 30
  · afr hp   -- 31
  · afr hp   -- 32
  · afr hp   -- 33
  · afr hp   -- 34
  · afr hp   -- 35
  · afr hp   -- 36
  · afr hp   -- 37
  · afr hp   -- 38
  · afr hp   -- 39
  · afr hp   -- 40
  · afr hp   -- 41
  · afr hp   -- 42
  · step_simp hp XCall.prog_eq; exact ack_run h ho ha k 43 hp (Or.inl rfl) _ _ rfl rfl   -- 43
  · afr hp   -- 44
  · afr hp   -- 45
  · afr hp   -- 46
  · afr hp   -- 47
  · afr hp   -- 48
  · afr hp   -- 49
  · afr hp   -- 50
  · afr hp   -- 51
  · afr hp   -- 52
  · afr hp   -- 53
  · afr hp   -- 54
  · afr hp   -- 55
  · afr hp   -- 56
  · afr hp   -- 57
  · afr hp   -- 58
  · afr hp   -- 59
  · afr hp   -- 60
  · afr hp   -- 61
  · afr hp   -- 62
  · step_simp hp XCall.prog_eq; exact ack_run h ho ha k 63 hp (Or.inr rfl) _ _ rfl rfl   -- 63
  · afr hp   -- 64
  · afr hp   -- 65
  · afr hp   -- 66
  · afr hp   -- 67
  · have hnone : XCall.prog[(s.cpu k).pc]? = none := by
      rw [XCall.prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact ha

theorem ack_init : AckOK (init N) :=
  ⟨fun a ha => by simp [Model.init, XCall.dq] at ha, fun a ha => by simp [Model.init, XCall.dq] at ha,
    fun a ha => by simp [Model.init, XCall.dq] at ha⟩

/-- `AckOK` in every state xcall.lean's program reaches. -/
theorem ack_reach (hn : N ≤ 4096) {s : Sys N} (h : Reach XCall.prog (init N) s) : AckOK s :=
  (Reach.inv (P := fun s => Inv s ∧ OwnOK s ∧ AckOK s) ⟨XCall.Inv.init N, own_init, ack_init⟩
    (fun s i v hs => ⟨XCall.Inv.step hn s i v hs.1, own_step hn hs.1 hs.2.1 i v,
      ack_step hn hs.1 hs.2.1 hs.2.2 i v⟩) h).2.2

end Ack

/-! ## Read at xcall2.lean's pcs -/

section Carry
variable {N : Nat}

theorem oldS_g (s : Sys N) : (oldS s).g = s.g := by
  funext w x; simp [RMap.absS, RMap.store, rmap]

theorem oldS_id (s : Sys N) (a : Fin N) : ((oldS s).cpu a).id = (s.cpu a).id := rfl

theorem odq_iff (s : Sys N) (a : Fin N) (q : Nat) (hq : 34 ≤ q) :
    XCall.dq ((oldS s).cpu a) = q ↔ dq (s.cpu a) = q + 1 := by
  simp only [XCall.dq, dq, oldS_pc, new2old]; (repeat' split) <;> omega

theorem odq_ge (s : Sys N) (a : Fin N) :
    34 ≤ XCall.dq ((oldS s).cpu a) ↔ 35 ≤ dq (s.cpu a) := by
  simp only [XCall.dq, dq, oldS_pc, new2old]; (repeat' split) <;> omega

/-- The root of an agent's private chain, at xcall2.lean's pcs. -/
theorem droot_new (s : Sys N) (a : Fin N) :
    droot ((oldS s).cpu a) =
      if (35 ≤ dq (s.cpu a) ∧ dq (s.cpu a) ≤ 44) ∨ dq (s.cpu a) = 47 then (s.cpu a).l "cur"
      else if dq (s.cpu a) = 45 ∨ dq (s.cpu a) = 46 then (s.cpu a).l "nxt" else 0 := by
  simp only [droot, oldS_l, XCall.dq, dq, oldS_pc, new2old]
  (repeat' split) <;> first | rfl | omega

theorem mb_old (s : Sys N) (a : Fin N) : mb ((oldS s).cpu a) = (s.cpu a).l "m" := by
  simp [mb, oldS_l]

/-- The facts of xcall.lean's invariant, xcall2_lists.lean's `OwnOK`
and `AckOK`, in every state xcall2.lean's program reaches. -/
theorem inv2 (hn : N ≤ 4096) {s : Sys N} (h : Reach prog (init N) s) : Inv (oldS s) :=
  XCall.reach_inv hn (reach_oldS h)

theorem ack2 (hn : N ≤ 4096) {s : Sys N} (h : Reach prog (init N) s) : AckOK (oldS s) :=
  ack_reach hn (reach_oldS h)

theorem ids2 (hn : N ≤ 4096) {s : Sys N} (h : Reach prog (init N) s) (a : Fin N) :
    (s.cpu a).id = a.val := by
  rw [← oldS_id]; exact (inv2 hn h).ids a

end Carry

/-! ## Each CPU's levels drain their own mailbox -/

section Mb
variable {n : Nat}

def ThrMb (c : Fin n) (x : Cpu) : Prop := 33 ≤ x.pc → x.pc ≤ 48 → x.l "m" = c.val
def StubMb (c : Fin n) (x : Cpu) : Prop := 55 ≤ x.pc → x.pc ≤ 68 → x.l "m" = c.val

set_option maxHeartbeats 2000000 in
theorem thrMb_step {s : Sys (n + n)} (c : Fin n) (v : Nat) (hid : (s.cpu (thr c)).id = c.val)
    (h : ThrMb c (s.cpu (thr c))) : ThrMb c ((Model.step prog s (thr c) v).cpu (thr c)) := by
  pc_cases (s.cpu (thr c)).pc : 0 .. 70 with hp
  all_goals first
    | omega
    | (rw [step_halt _ v (by omega)]; exact h)
    | (step_simp hp prog_eq; simp [ThrMb, upd_apply]; done)
    | (step_simp hp prog_eq; simp [ThrMb, upd_apply, hid]; done)
    | (step_simp hp prog_eq; have := h (by omega) (by omega); simp [ThrMb, upd_apply, this]; done)
    | (step_simp hp prog_eq; split <;> simp [ThrMb, upd_apply]; done)
    | (step_simp hp prog_eq; have := h (by omega) (by omega); split <;> simp [ThrMb, upd_apply, this]; done)

set_option maxHeartbeats 2000000 in
theorem stubMb_step {s : Sys (n + n)} (hn : n + n ≤ 4096) (c : Fin n) (v : Nat)
    (hv : (s.cpu (stub c)).pc = 54 → v = c.val)
    (h : StubMb c (s.cpu (stub c))) : StubMb c ((Model.step prog s (stub c) v).cpu (stub c)) := by
  have hc : c.val < 4096 := by have := c.isLt; omega
  pc_cases (s.cpu (stub c)).pc : 0 .. 70 with hp
  all_goals first
    | omega
    | (rw [step_halt _ v (by omega)]; exact h)
    | (step_simp hp prog_eq; simp [StubMb, upd_apply]; done)
    | (step_simp hp prog_eq; simp [StubMb, upd_apply, hv hp, hc]; done)
    | (step_simp hp prog_eq; have := h (by omega) (by omega); simp [StubMb, upd_apply, this]; done)
    | (step_simp hp prog_eq; split <;> simp [StubMb, upd_apply]; done)
    | (step_simp hp prog_eq; have := h (by omega) (by omega); split <;> simp [StubMb, upd_apply, this]; done)

/-- Under the discipline, a CPU's thread level drains its own mailbox
(it assigns `m` its CPU at pc 32), and so does its stub (its choice at
pc 54 is its CPU). -/
theorem IReach.mb {M : Nat → Prop} (hn : n + n ≤ 4096) {s : Sys (n + n)} (h : IReach M s)
    (c : Fin n) : ThrMb c (s.cpu (thr c)) ∧ StubMb c (s.cpu (stub c)) := by
  induction h with
  | init => exact ⟨fun h1 _ => by simp [Model.init] at h1, fun h1 _ => by simp [Model.init] at h1⟩
  | @next s a v hr hal ih =>
    rcases hal with ⟨c', ha, _, _⟩ | ⟨c', ha, _, _, h54⟩
    · subst ha
      rw [step_other _ _ _ _ (fun e => thr_ne_stub c' c e.symm)]
      by_cases hcc : c = c'
      · subst hcc
        exact ⟨thrMb_step c v (by rw [ids2 hn hr.reach]; rfl) ih.1, ih.2⟩
      · rw [step_other _ _ _ _ (fun e => hcc (thr_inj e))]; exact ih
    · subst ha
      rw [step_other _ _ _ _ (thr_ne_stub c c')]
      by_cases hcc : c = c'
      · subst hcc; exact ⟨ih.1, stubMb_step hn c v h54 ih.2⟩
      · rw [step_other _ _ _ _ (fun e => hcc (stub_inj e))]; exact ih

/-- Between the spin's test and its reload (pcs 38, 39 and the stub's
59, 60), the link read was pending. -/
def ThrNx (x : Cpu) : Prop := 38 ≤ x.pc → x.pc ≤ 39 → x.l "nxt" = 1
def StubNx (x : Cpu) : Prop := 59 ≤ x.pc → x.pc ≤ 60 → x.l "nxt" = 1

set_option maxHeartbeats 2000000 in
theorem nx_step {s : Sys (n + n)} (a : Fin (n + n)) (v : Nat)
    (h : ThrNx (s.cpu a) ∧ StubNx (s.cpu a)) :
    ThrNx ((Model.step prog s a v).cpu a) ∧ StubNx ((Model.step prog s a v).cpu a) := by
  obtain ⟨h1, h2⟩ := h
  pc_cases (s.cpu a).pc : 0 .. 70 with hp
  all_goals first
    | omega
    | (rw [step_halt _ v (by omega)]; exact ⟨h1, h2⟩)
    | (step_simp hp prog_eq; simp [ThrNx, StubNx, upd_apply]; done)
    | (step_simp hp prog_eq; have := h1 (by omega) (by omega); simp [ThrNx, StubNx, upd_apply, this]; done)
    | (step_simp hp prog_eq; have := h2 (by omega) (by omega); simp [ThrNx, StubNx, upd_apply, this]; done)
    | (step_simp hp prog_eq; split <;> simp_all [ThrNx, StubNx, upd_apply]; done)

theorem reach_nx {s : Sys (n + n)} (h : Reach prog (init (n + n)) s) (a : Fin (n + n)) :
    ThrNx (s.cpu a) ∧ StubNx (s.cpu a) := by
  induction h with
  | refl => exact ⟨fun h1 _ => by simp [Model.init] at h1, fun h1 _ => by simp [Model.init] at h1⟩
  | @next s k v _ ih =>
    by_cases hak : a = k
    · subst hak; exact nx_step a v ih
    · rw [step_other _ _ _ _ hak]; exact ih

end Mb

/-! ## The ranking of a target's part, `W` -/

section Defs
variable {n : Nat}

/-- What a request with a pending link costs a drain (xcall2_bound_sim.py's `H`). -/
def H : Nat := 16
/-- The request's own walk, from its loop's top to its acknowledgement. -/
def OWN : Nat := 8
/-- The bound on a target's part, from pc 30. -/
def WAIT (IPI n : Nat) : Nat := IPI + 2 * H * (n - 2) + 21

/-- What request `x` on mailbox `t` costs a drain from its loop's top
(pc 35) back to it: `H` while its link reads pending, else 10. -/
def full (g : Store) (t x : Nat) : Nat := if g "next" (x * 4096 + t) = 1 then H else 10

/-- What the request in hand (`cur`) costs from walk pc `q` to the loop's top. -/
def part (g : Store) (t : Nat) (c : Cpu) (q : Nat) : Nat :=
  if q = 35 then (if g "next" (c.l "cur" * 4096 + t) = 1 then H else 10)
  else if q = 36 then (if g "next" (c.l "cur" * 4096 + t) = 1 then H - 1 else 9)
  else if 37 ≤ q ∧ q ≤ 40 ∧ c.l "nxt" = 1 ∧ g "next" (c.l "cur" * 4096 + t) = 1 then H - 2
  else if q = 37 then (if c.l "nxt" = 1 then 12 else 8)
  else if q = 38 then 11
  else if q = 39 then 10
  else if q = 40 then (if c.l "nxt" = 1 then 13 else 9)
  else 48 - q

/-- A chain's requests with their costs. -/
def fl (g : Store) (t : Nat) (D : List Nat) : List (Nat × Nat) := D.map fun x => (x, full g t x)

/-- A drain's walk (xcall2_bound_sim.py's `walk`): the requests it has
yet to acknowledge, each with what it costs to the loop's top, the one
in hand first from where the drain stands; 0 for a request already
acknowledged. `D` is the drain's private chain (xcall2_lists.lean). -/
def wl (g : Store) (t : Nat) (c : Cpu) (D : List Nat) : List (Nat × Nat) :=
  if 35 ≤ dq c ∧ dq c ≤ 44 ∧ c.l "cur" ≠ 0 then (c.l "cur", part g t c (dq c)) :: fl g t D.tail
  else if dq c = 45 then (c.l "cur", 3) :: fl g t D
  else if dq c = 46 then (0, 2) :: fl g t D
  else if dq c = 47 then (0, 1) :: fl g t D
  else []

def sumC (w : List (Nat × Nat)) : Nat := (w.map Prod.snd).sum

/-- A walk to and including `r`'s acknowledgement. -/
def wto (r : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (x, k) :: w => if x = r then k - 2 else k + wto r w

/-- A walk to the loop's exit (the thread level's pc 49, the stub's 0). -/
def walkAll (c : Cpu) (w : List (Nat × Nat)) : Nat := if dq c = 0 then 1 else sumC w + 2

/-- The requests ahead of `r` on a list. -/
def pre (r : Nat) : List Nat → List Nat
  | [] => []
  | x :: l => if x = r then [] else x :: pre r l

/-- CPU `t`'s thread level's walk and its stub's. -/
def wT (s : Sys (n + n)) (L : Lists (n + n)) (t : Fin n) : List (Nat × Nat) :=
  wl s.g t.val (s.cpu (thr t)) (L.LD (thr t))
def wS (s : Sys (n + n)) (L : Lists (n + n)) (t : Fin n) : List (Nat × Nat) :=
  wl s.g t.val (s.cpu (stub t)) (L.LD (stub t))

/-- What holds off the taking of `t`'s mailbox, and the taking
(xcall2_bound_sim.py's `front`): the stub's way in; a stub's walk of a
chain taken before; the thread level's poll; xcall2_bound.lean's
`front`, the arrival. -/
def frontT (IPI : Nat) (s : Sys (n + n)) (m : Sent n) (L : Lists (n + n)) (t : Fin n) : Nat :=
  if (s.cpu (stub t)).pc = 1 then 4
  else if (s.cpu (stub t)).pc = 2 then 3
  else if (s.cpu (stub t)).pc = 54 then 2
  else if (s.cpu (stub t)).pc = 55 then 1
  else if (s.cpu (stub t)).pc ≠ 0 then walkAll (s.cpu (stub t)) (wS s L t) + front IPI 0 0
  else if 35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 48 then
    walkAll (s.cpu (thr t)) (wT s L t) + front IPI (s.cpu (thr t)).pc ((m t).getD 0)
  else front IPI (s.cpu (thr t)).pc ((m t).getD 0)

/-- **What target `t` has left of issuer `i`'s request** `r = i + 2`
(xcall2_bound_sim.py's `W`): held by one of `t`'s levels, its walk to
`r`'s acknowledgement; on the mailbox, the front, the requests ahead
of `r`, a budget `H` for each other initiator not ahead, and `r`'s own
walk. The budget is written `H * (n - 2 - |ahead|)`, which is the
simulator's count, since the requests ahead are distinct and
another's. -/
def W (IPI : Nat) (s : Sys (n + n)) (m : Sent n) (L : Lists (n + n)) (i t : Fin n) : Nat :=
  if i.val + 2 ∈ (wT s L t).map Prod.fst then wto (i.val + 2) (wT s L t)
  else if i.val + 2 ∈ (wS s L t).map Prod.fst then wto (i.val + 2) (wS s L t)
  else frontT IPI s m L t + ((pre (i.val + 2) (L.LH t.val)).map (full s.g t.val)).sum +
    H * (n - 2 - (pre (i.val + 2) (L.LH t.val)).length) + OWN

/-- Target `t` still owes `r`: in one of its levels' walks, or on its mailbox. -/
def Owes (s : Sys (n + n)) (L : Lists (n + n)) (i t : Fin n) : Prop :=
  i.val + 2 ∈ (wT s L t).map Prod.fst ∨ i.val + 2 ∈ (wS s L t).map Prod.fst ∨
    i.val + 2 ∈ L.LH t.val

end Defs

/-! ### Lists -/

section ListLemmas

theorem pre_mem {r x : Nat} : ∀ {l : List Nat}, x ∈ pre r l → x ∈ l ∧ x ≠ r
  | [], h => by simp [pre] at h
  | y :: l, h => by
    simp only [pre] at h; split at h
    · simp at h
    · rcases List.mem_cons.1 h with e | h'
      · subst e; exact ⟨List.mem_cons_self, by assumption⟩
      · exact ⟨List.mem_cons_of_mem _ (pre_mem h').1, (pre_mem h').2⟩

theorem pre_nodup {r : Nat} : ∀ {l : List Nat}, l.Nodup → (pre r l).Nodup
  | [], _ => by simp [pre]
  | y :: l, h => by
    simp only [pre]; split
    · simp
    · have h' := List.nodup_cons.1 h
      exact List.nodup_cons.2 ⟨fun hm => h'.1 (pre_mem hm).1, pre_nodup h'.2⟩

theorem sum_le_mul {f : Nat → Nat} {b : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, f x ≤ b) →
    (l.map f).sum ≤ b * l.length
  | [], _ => by simp
  | y :: l, h => by
    have h1 := h y List.mem_cons_self
    have h2 := sum_le_mul (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

theorem full_le (g : Store) (t x : Nat) : full g t x ≤ H := by
  unfold full H; split <;> omega

theorem part_le (g : Store) (t : Nat) (c : Cpu) (q : Nat) (hq : 35 ≤ q) : part g t c q ≤ H := by
  unfold part H; (repeat' split) <;> omega

theorem sumC_fl (g : Store) (t : Nat) (D : List Nat) : sumC (fl g t D) = (D.map (full g t)).sum := by
  induction D with
  | nil => rfl
  | cons x D ih => simp only [fl, sumC, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]

@[simp] theorem sumC_cons (x k : Nat) (w : List (Nat × Nat)) : sumC ((x, k) :: w) = k + sumC w := by
  simp [sumC]

@[simp] theorem sumC_nil : sumC [] = 0 := rfl

theorem mem_fl {g : Store} {t r : Nat} {D : List Nat} : r ∈ (fl g t D).map Prod.fst ↔ r ∈ D := by
  simp [fl]

/-- A walk over a chain, to `r`: the requests ahead and `r`'s own part. -/
theorem wto_fl (g : Store) (t r : Nat) : ∀ (D : List Nat), r ∈ D →
    wto r (fl g t D) = ((pre r D).map (full g t)).sum + (full g t r - 2)
  | [], h => by simp at h
  | x :: D, h => by
    simp only [fl, List.map_cons, wto, pre] at *
    by_cases e : x = r
    · subst e; simp
    · simp only [e, ite_false, List.map_cons, List.sum_cons]
      have := wto_fl g t r D ((List.mem_cons.1 h).resolve_left (fun e' => e e'.symm))
      simp only [fl] at this; rw [this]; omega

theorem wl_in {g : Store} {t : Nat} {c : Cpu} {D : List Nat}
    (hq : 35 ≤ dq c ∧ dq c ≤ 44 ∧ c.l "cur" ≠ 0) :
    wl g t c D = (c.l "cur", part g t c (dq c)) :: fl g t D.tail := by
  unfold wl; split
  · rfl
  · contradiction

theorem wl_45 {g : Store} {t : Nat} {c : Cpu} {D : List Nat} (hq : dq c = 45) :
    wl g t c D = (c.l "cur", 3) :: fl g t D := by
  unfold wl; split
  · omega
  · simp [hq]

theorem wl_46 {g : Store} {t : Nat} {c : Cpu} {D : List Nat} (hq : dq c = 46) :
    wl g t c D = (0, 2) :: fl g t D := by
  unfold wl; split
  · omega
  · simp [hq]

theorem wl_47 {g : Store} {t : Nat} {c : Cpu} {D : List Nat} (hq : dq c = 47) :
    wl g t c D = (0, 1) :: fl g t D := by
  unfold wl; split
  · omega
  · simp [hq]

theorem wl_nil {g : Store} {t : Nat} {c : Cpu} {D : List Nat}
    (hq : ¬ (35 ≤ dq c ∧ dq c ≤ 44 ∧ c.l "cur" ≠ 0)) (h4 : dq c ≠ 45 ∧ dq c ≠ 46 ∧ dq c ≠ 47) :
    wl g t c D = [] := by
  unfold wl; split
  · contradiction
  · simp [h4.1, h4.2.1, h4.2.2]

/-- The four shapes of a walk. -/
theorem wl_cases (g : Store) (t : Nat) (c : Cpu) (D : List Nat) :
    (35 ≤ dq c ∧ dq c ≤ 44 ∧ c.l "cur" ≠ 0 ∧ wl g t c D = (c.l "cur", part g t c (dq c)) :: fl g t D.tail) ∨
    (dq c = 45 ∧ wl g t c D = (c.l "cur", 3) :: fl g t D) ∨
    (dq c = 46 ∧ wl g t c D = (0, 2) :: fl g t D) ∨
    (dq c = 47 ∧ wl g t c D = (0, 1) :: fl g t D) ∨
    (¬ (35 ≤ dq c ∧ dq c ≤ 44 ∧ c.l "cur" ≠ 0) ∧ dq c ≠ 45 ∧ dq c ≠ 46 ∧ dq c ≠ 47 ∧ wl g t c D = []) := by
  by_cases hq : 35 ≤ dq c ∧ dq c ≤ 44 ∧ c.l "cur" ≠ 0
  · exact Or.inl ⟨hq.1, hq.2.1, hq.2.2, wl_in hq⟩
  by_cases h45 : dq c = 45
  · exact Or.inr (Or.inl ⟨h45, wl_45 h45⟩)
  by_cases h46 : dq c = 46
  · exact Or.inr (Or.inr (Or.inl ⟨h46, wl_46 h46⟩))
  by_cases h47 : dq c = 47
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h47, wl_47 h47⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, h45, h46, h47, wl_nil hq ⟨h45, h46, h47⟩⟩)))

end ListLemmas

/-! ### What a target's levels hold -/

section Facts
variable {n : Nat} {s : Sys (n + n)} {L : Lists (n + n)}

theorem wl_mem {g : Store} {t : Nat} {c : Cpu} {D : List Nat} {x : Nat}
    (hD : 35 ≤ dq c → dq c ≤ 44 → c.l "cur" ≠ 0 → D = c.l "cur" :: D.tail)
    (hx : x ∈ (wl g t c D).map Prod.fst) : x = 0 ∨ x ∈ D ∨ (dq c = 45 ∧ x = c.l "cur") := by
  unfold wl at hx
  split at hx
  · rename_i hq
    simp only [List.map_cons, List.mem_cons, mem_fl] at hx
    rcases hx with e | hx
    · rw [hD hq.1 hq.2.1 hq.2.2]; exact Or.inr (Or.inl (e ▸ List.mem_cons_self))
    · exact Or.inr (Or.inl (List.mem_of_mem_tail hx))
  · split at hx
    · simp only [List.map_cons, List.mem_cons, mem_fl] at hx
      rcases hx with e | hx
      · exact Or.inr (Or.inr ⟨by assumption, e⟩)
      · exact Or.inr (Or.inl hx)
    · split at hx
      · simp only [List.map_cons, List.mem_cons, mem_fl] at hx
        rcases hx with e | hx
        · exact Or.inl e
        · exact Or.inr (Or.inl hx)
      · split at hx
        · simp only [List.map_cons, List.mem_cons, mem_fl] at hx
          rcases hx with e | hx
          · exact Or.inl e
          · exact Or.inr (Or.inl hx)
        · simp at hx

variable (hn : n + n ≤ 4096) (h : IReach masked s) (hL : ListsOK (oldS s) L)
include hn h hL

omit hn h in
theorem LD_nil (d : Fin (n + n)) (hq : dq (s.cpu d) < 35) : L.LD d = [] := by
  have hc := hL.chD d
  rw [droot_new] at hc
  simp only [show ¬ ((35 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 44) ∨ dq (s.cpu d) = 47) from by omega,
    show ¬ (dq (s.cpu d) = 45 ∨ dq (s.cpu d) = 46) from by omega, ite_false] at hc
  exact hc.zero

omit hL in
/-- A level of `t` in its walk drains `t`'s mailbox. -/
theorem lv_m (t : Fin n) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t) (hq : 35 ≤ dq (s.cpu d)) :
    (s.cpu d).l "m" = t.val := by
  have hmb := h.mb hn t
  rcases hd with rfl | rfl
  · have ht := (h.thrAt t).1
    exact hmb.1 (by revert hq; simp only [dq]; (repeat' split) <;> omega)
      (by revert hq; simp only [dq]; (repeat' split) <;> omega)
  · have hst := h.stubAt t
    simp only [StubAt] at hst
    exact hmb.2 (by revert hq; simp only [dq]; (repeat' split) <;> omega)
      (by revert hq; simp only [dq]; (repeat' split) <;> omega)

theorem ld_on (t : Fin n) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t) {x : Nat}
    (hx : x ∈ L.LD d) : L.on (oldS s) x t.val := by
  have hq : 35 ≤ dq (s.cpu d) := Classical.byContradiction fun hq => by
    rw [LD_nil hL d (by omega)] at hx; simp at hx
  exact Or.inr ⟨d, by rw [mb_old, lv_m hn h t d hd hq], hx⟩

/-- A request on a chain of `t`'s is another CPU's thread level's. -/
theorem ld_mem (t : Fin n) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t) {x : Nat}
    (hx : x ∈ L.LD d) : ∃ j : Fin n, x = j.val + 2 ∧ j ≠ t := by
  obtain ⟨j, e, hne⟩ := on_thr hn h hL (ld_on hn h hL t d hd hx)
  exact ⟨j, e, fun e' => hne (by rw [e'])⟩

theorem lh_mem (t : Fin n) {x : Nat} (hx : x ∈ L.LH t.val) : ∃ j : Fin n, x = j.val + 2 ∧ j ≠ t := by
  obtain ⟨j, e, hne⟩ := on_thr hn h hL (Or.inl hx)
  exact ⟨j, e, fun e' => hne (by rw [e'])⟩

theorem lh_ld (t : Fin n) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t) {x : Nat}
    (hx : x ∈ L.LH t.val) : x ∉ L.LD d := by
  by_cases hq : 35 ≤ dq (s.cpu d)
  · exact hL.HD t.val d x hx (by rw [mb_old, lv_m hn h t d hd hq])
  · rw [LD_nil hL d (by omega)]; simp

omit hn h in
theorem ld_cons (d : Fin (n + n)) (hq : 35 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 44)
    (h0 : (s.cpu d).l "cur" ≠ 0) : L.LD d = (s.cpu d).l "cur" :: (L.LD d).tail := by
  have hc := hL.chD d
  rw [droot_new] at hc
  simp only [show (35 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 44) ∨ dq (s.cpu d) = 47 from Or.inl hq,
    ite_true] at hc
  obtain ⟨_, L', e, _, _⟩ := hc.uncons h0
  rw [e]; rfl

omit hn h in
theorem ld_cons' (d : Fin (n + n)) (hq : (35 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 44) ∨ dq (s.cpu d) = 47)
    (h0 : (s.cpu d).l "cur" ≠ 0) : L.LD d = (s.cpu d).l "cur" :: (L.LD d).tail := by
  have hc := hL.chD d
  rw [droot_new] at hc
  simp only [hq, ite_true] at hc
  obtain ⟨_, L', e, _, _⟩ := hc.uncons h0
  rw [e]; rfl

omit hn h in
theorem ld_zero (d : Fin (n + n)) (hq : (35 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 44) ∨ dq (s.cpu d) = 47)
    (h0 : (s.cpu d).l "cur" = 0) : L.LD d = [] := by
  have hc := hL.chD d
  rw [droot_new] at hc
  simp only [hq, ite_true, h0] at hc
  exact hc.zero

/-- The request in hand at the acknowledgement (pc 45 or 66) is on no
list of its mailbox, and is another CPU's thread level's. -/
theorem ack45 (t : Fin n) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t) (hq : dq (s.cpu d) = 45) :
    ¬ L.on (oldS s) ((s.cpu d).l "cur") t.val ∧
      ∃ j : Fin n, (s.cpu d).l "cur" = j.val + 2 ∧ j ≠ t := by
  have hR := h.reach
  have hA := ack2 hn hR
  have hI := inv2 hn hR
  have hq' : XCall.dq ((oldS s).cpu d) = 44 := (odq_iff s d 44 (by omega)).2 hq
  have hm := lv_m hn h t d hd (by omega)
  have hoff := hA.off d hq'
  rw [oldS_g, oldS_l, oldS_l, hm] at hoff
  refine ⟨fun hon => hoff (by have := hL.memO _ _ hon; rwa [oldS_g] at this), ?_⟩
  obtain ⟨i, hi, h1, h2, _⟩ := hI.hold_live d hq'
  rw [oldS_l] at hi
  have hlt : i.val < n := by
    refine Classical.byContradiction fun hge => ?_
    have hst := h.stubAt (⟨i.val - n, by have := i.isLt; omega⟩ : Fin n)
    have e : stub (⟨i.val - n, by have := i.isLt; omega⟩ : Fin n) = i := Fin.ext (by simp [stub]; omega)
    rw [e] at hst
    rw [oldS_pc] at h1 h2
    simp only [StubAt] at hst; simp only [new2old] at h1 h2
    rcases hst with e | e | ⟨e, _⟩ | ⟨e1, e2⟩ <;> (repeat' split at h1) <;> (repeat' split at h2) <;> omega
  have hown := hA.own d hq'
  rw [oldS_l, oldS_l, hm] at hown
  exact ⟨⟨i.val, hlt⟩, hi.symm, fun e => hown (by rw [← hi, ← e])⟩

omit hn h in
/-- A level's walk, read off its chain. -/
theorem lv_wl_mem {g : Store} {t : Nat} (d : Fin (n + n)) {x : Nat}
    (hx : x ∈ (wl g t (s.cpu d) (L.LD d)).map Prod.fst) :
    x = 0 ∨ x ∈ L.LD d ∨ (dq (s.cpu d) = 45 ∧ x = (s.cpu d).l "cur") :=
  wl_mem (fun h1 h2 h0 => ld_cons hL d ⟨h1, h2⟩ h0) hx

/-- The issuer of a request a target owes is not the target. -/
theorem owes_ne {i t : Fin n} (ho : Owes s L i t) : i ≠ t := by
  have key : ∀ d, (d = thr t ∨ d = stub t) →
      i.val + 2 ∈ (wl s.g t.val (s.cpu d) (L.LD d)).map Prod.fst → i ≠ t := by
    intro d hd hx
    rcases lv_wl_mem hL d hx with e | hx | ⟨hq, e⟩
    · omega
    · obtain ⟨j, e, hne⟩ := ld_mem hn h hL t d hd hx
      intro e'; exact hne (Fin.ext (by rw [← e']; omega))
    · obtain ⟨_, j, e2, hne⟩ := ack45 hn h hL t d hd hq
      intro e'; exact hne (Fin.ext (by rw [← e']; omega))
  rcases ho with hx | hx | hx
  · exact key _ (Or.inl rfl) hx
  · exact key _ (Or.inr rfl) hx
  · obtain ⟨j, e, hne⟩ := lh_mem hn h hL t hx
    intro e'; exact hne (Fin.ext (by rw [← e']; omega))

end Facts

/-! ### The bound: from pc 30, `W ≤ WAIT` -/

section Bound
variable {n : Nat} {s : Sys (n + n)} {L : Lists (n + n)}

/-- Distinct requests of initiators other than `i` and `t` number at most `n - 2`. -/
theorem card_others {i t : Fin n} (hit : i ≠ t) {l : List Nat} (hnd : l.Nodup)
    (hl : ∀ x ∈ l, ∃ j : Fin n, x = j.val + 2 ∧ j ≠ t ∧ j ≠ i) : l.length ≤ n - 2 := by
  let S : List Nat := (((List.range n).erase t.val).erase i.val).map (· + 2)
  have hS : S.length = n - 2 := by
    simp only [S, List.length_map]
    have hi : i.val ∈ (List.range n).erase t.val :=
      (List.mem_erase_of_ne (fun e => hit (Fin.ext e))).2 (List.mem_range.2 i.isLt)
    rw [List.length_erase_of_mem hi, List.length_erase_of_mem (List.mem_range.2 t.isLt),
      List.length_range]; omega
  rw [← hS]
  refine nodup_len_le _ _ hnd fun x hx => ?_
  obtain ⟨j, e, h1, h2⟩ := hl x hx
  exact List.mem_map.2 ⟨j.val, (List.mem_erase_of_ne (fun e' => h2 (Fin.ext e'))).2
    ((List.mem_erase_of_ne (fun e' => h1 (Fin.ext e'))).2 (List.mem_range.2 j.isLt)), e.symm⟩

theorem fl_sum_le (g : Store) (t : Nat) (D : List Nat) : (D.map (full g t)).sum ≤ H * D.length :=
  sum_le_mul (fun x _ => full_le g t x)

variable (hn : n + n ≤ 4096) (h : IReach masked s) (hL : ListsOK (oldS s) L)
include hn h hL

/-- The requests ahead of `r` on a chain of `t`'s are at most `n - 2`. -/
theorem pre_ld_len {i t : Fin n} (hit : i ≠ t) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t) :
    (pre (i.val + 2) (L.LD d)).length ≤ n - 2 := by
  refine card_others hit (pre_nodup (hL.nodD d)) fun x hx => ?_
  obtain ⟨hx, hne⟩ := pre_mem hx
  obtain ⟨j, e, hjt⟩ := ld_mem hn h hL t d hd hx
  exact ⟨j, e, hjt, fun e' => hne (by rw [e, e'])⟩

theorem pre_lh_len {i t : Fin n} (hit : i ≠ t) : (pre (i.val + 2) (L.LH t.val)).length ≤ n - 2 := by
  refine card_others hit (pre_nodup (hL.nodH _)) fun x hx => ?_
  obtain ⟨hx, hne⟩ := pre_mem hx
  obtain ⟨j, e, hjt⟩ := lh_mem hn h hL t hx
  exact ⟨j, e, hjt, fun e' => hne (by rw [e, e'])⟩

/-- A chain of `t`'s without `r`: at most `n - 2` requests. -/
theorem ld_len {i t : Fin n} (hit : i ≠ t) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t)
    (hr : i.val + 2 ∉ L.LD d) : (L.LD d).length ≤ n - 2 := by
  refine card_others hit (hL.nodD d) fun x hx => ?_
  obtain ⟨j, e, hjt⟩ := ld_mem hn h hL t d hd hx
  exact ⟨j, e, hjt, fun e' => hr (by rw [← e', ← e]; exact hx)⟩

/-- A holder's walk to `r`'s acknowledgement. -/
theorem wto_le {i t : Fin n} (hit : i ≠ t) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t)
    (hx : i.val + 2 ∈ (wl s.g t.val (s.cpu d) (L.LD d)).map Prod.fst) :
    wto (i.val + 2) (wl s.g t.val (s.cpu d) (L.LD d)) ≤ H * (n - 2) + H + 1 := by
  have hpl := pre_ld_len hn h hL hit d hd
  have hfl : ∀ D : List Nat, i.val + 2 ∈ D → (pre (i.val + 2) D).length ≤ n - 2 →
      wto (i.val + 2) (fl s.g t.val D) ≤ H * (n - 2) + H - 2 := by
    intro D hD hlen
    rw [wto_fl _ _ _ D hD]
    have := fl_sum_le s.g t.val (pre (i.val + 2) D)
    have := full_le s.g t.val (i.val + 2)
    have := Nat.mul_le_mul_left H hlen
    unfold H at *; omega
  rcases wl_cases s.g t.val (s.cpu d) (L.LD d) with ⟨h1, h2, h0, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ |
    ⟨_, _, _, _, e⟩ <;> rw [e] at hx ⊢
  · have hD := ld_cons hL d ⟨h1, h2⟩ h0
    have hp := part_le s.g t.val (s.cpu d) (dq (s.cpu d)) h1
    simp only [wto]
    split
    · unfold H at *; omega
    · rename_i hne
      have hmem : i.val + 2 ∈ (L.LD d).tail := by
        simp only [List.map_cons, List.mem_cons, mem_fl] at hx
        exact hx.resolve_left (fun e => hne e.symm)
      rw [wto_fl _ _ _ _ hmem]
      have hpre : pre (i.val + 2) (L.LD d) = (s.cpu d).l "cur" :: pre (i.val + 2) (L.LD d).tail := by
        conv => lhs; rw [hD]
        simp only [pre, hne, ite_false]
      rw [hpre] at hpl
      simp only [List.length_cons] at hpl
      have := fl_sum_le s.g t.val (pre (i.val + 2) (L.LD d).tail)
      have := full_le s.g t.val (i.val + 2)
      have := Nat.mul_le_mul_left H hpl
      unfold H at *; rw [Nat.mul_succ] at *; omega
  · simp only [wto]; split
    · omega
    · rename_i hne
      simp only [List.map_cons, List.mem_cons, mem_fl] at hx
      have := hfl _ (hx.resolve_left (fun e => hne e.symm)) hpl
      unfold H at *; omega
  · simp only [wto, show ¬ (0 = i.val + 2) from by omega, ite_false]
    simp only [List.map_cons, List.mem_cons, mem_fl] at hx
    have := hfl _ (hx.resolve_left (by omega)) hpl
    unfold H at *; omega
  · simp only [wto, show ¬ (0 = i.val + 2) from by omega, ite_false]
    simp only [List.map_cons, List.mem_cons, mem_fl] at hx
    have := hfl _ (hx.resolve_left (by omega)) hpl
    unfold H at *; omega
  · simp at hx

/-- A walk that does not hold `r`, to the loop's exit. -/
theorem walkAll_le {i t : Fin n} (hit : i ≠ t) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t)
    (hr : i.val + 2 ∈ L.LH t.val) :
    walkAll (s.cpu d) (wl s.g t.val (s.cpu d) (L.LD d)) ≤ H * (n - 2) + 4 := by
  have hnr := lh_ld hn h hL t d hd hr
  have hlen := ld_len hn h hL hit d hd hnr
  unfold walkAll; split
  · omega
  rcases wl_cases s.g t.val (s.cpu d) (L.LD d) with ⟨h1, h2, h0, e⟩ | ⟨h45, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ |
    ⟨_, _, _, _, e⟩ <;> rw [e] <;> simp only [sumC_cons, sumC_fl, sumC_nil]
  · have hD := ld_cons hL d ⟨h1, h2⟩ h0
    have hp := part_le s.g t.val (s.cpu d) (dq (s.cpu d)) h1
    rw [hD] at hlen; simp only [List.length_cons] at hlen
    have := fl_sum_le s.g t.val (L.LD d).tail
    have := Nat.mul_le_mul_left H hlen
    unfold H at *; rw [Nat.mul_succ] at *; omega
  · obtain ⟨hoff, j, ej, hjt⟩ := ack45 hn h hL t d hd h45
    have hcd : (s.cpu d).l "cur" ∉ L.LD d := fun hx => hoff (ld_on hn h hL t d hd hx)
    have hcr : (s.cpu d).l "cur" ≠ i.val + 2 := fun e => hoff (by rw [e]; exact Or.inl hr)
    have hl2 : ((s.cpu d).l "cur" :: L.LD d).length ≤ n - 2 := by
      refine card_others hit (List.nodup_cons.2 ⟨hcd, hL.nodD d⟩) fun x hx => ?_
      rcases List.mem_cons.1 hx with ex | hx
      · exact ⟨j, by rw [ex, ej], hjt, fun e' => hcr (by rw [ej, e'])⟩
      · obtain ⟨j', e', hj't⟩ := ld_mem hn h hL t d hd hx
        exact ⟨j', e', hj't, fun e'' => hnr (by rw [← e'', ← e']; exact hx)⟩
    simp only [List.length_cons] at hl2
    have := fl_sum_le s.g t.val (L.LD d)
    have := Nat.mul_le_mul_left H hl2
    unfold H at *; rw [Nat.mul_succ] at *; omega
  all_goals
    have := fl_sum_le s.g t.val (L.LD d)
    have := Nat.mul_le_mul_left H hlen
    unfold H at *; omega

/-- The front, while `r` is on the mailbox. -/
theorem frontT_le (IPI : Nat) (m : Sent n) {i t : Fin n} (hit : i ≠ t) (hr : i.val + 2 ∈ L.LH t.val) :
    frontT IPI s m L t ≤ H * (n - 2) + 4 + (IPI + ARRIVE_MAX) := by
  have h1 := walkAll_le hn h hL hit (stub t) (Or.inr rfl) hr
  have h2 := walkAll_le hn h hL hit (thr t) (Or.inl rfl) hr
  unfold frontT
  repeat' split
  all_goals first
    | omega
    | (have := front_le IPI 0 0; unfold wS at *; omega)
    | (have := front_le IPI (s.cpu (thr t)).pc ((m t).getD 0); unfold wT at *; omega)
    | (have := front_le IPI (s.cpu (thr t)).pc ((m t).getD 0); omega)

/-- **A target's part is at most `WAIT`.** -/
theorem W_le (IPI : Nat) (m : Sent n) {i t : Fin n} (ho : Owes s L i t) :
    W IPI s m L i t ≤ WAIT IPI n := by
  have hit := owes_ne hn h hL ho
  unfold W WAIT
  split
  · have := wto_le hn h hL hit (thr t) (Or.inl rfl) (by assumption)
    unfold wT at *; unfold H at *; omega
  split
  · have := wto_le hn h hL hit (stub t) (Or.inr rfl) (by assumption)
    unfold wS at *; unfold H at *; omega
  have hr : i.val + 2 ∈ L.LH t.val := by
    rcases ho with h1 | h1 | h1
    · contradiction
    · contradiction
    · exact h1
  have hf := frontT_le hn h hL IPI m hit hr
  have hp := pre_lh_len hn h hL hit
  have := fl_sum_le s.g t.val (pre (i.val + 2) (L.LH t.val))
  have := Nat.mul_le_mul_left H hp
  unfold ARRIVE_MAX PW ARRIVE OWN at *; unfold H at *; omega

end Bound

/-! ### How a walk moves -/

section WStep

/-- A drain's own step on its walk: the cost in hand down by one; the
acknowledgement (the request leaves, the cost of the advance stays);
the advance done (its entry dropped); or the spin on a pending link,
which changes nothing. -/
def WStep (w w' : List (Nat × Nat)) (sp : Prop) : Prop :=
  (∃ x k tl, w = (x, k) :: tl ∧ w' = (x, k - 1) :: tl ∧ 2 ≤ k ∧ (x = 0 ∨ 4 ≤ k)) ∨
  (∃ x tl, w = (x, 3) :: tl ∧ w' = (0, 2) :: tl ∧ x ∉ tl.map Prod.fst) ∨
  w = (0, 1) :: w' ∨
  (w' = w ∧ sp)

theorem wto_cons_ne {r x k : Nat} {w : List (Nat × Nat)} (h : x ≠ r) :
    wto r ((x, k) :: w) = k + wto r w := by simp [wto, h]

theorem WStep.mem {w w' : List (Nat × Nat)} {sp : Prop} (h : WStep w w' sp) {r : Nat} (hr0 : r ≠ 0)
    (hr : r ∈ w'.map Prod.fst) : r ∈ w.map Prod.fst := by
  rcases h with ⟨x, k, tl, rfl, rfl, _⟩ | ⟨x, tl, rfl, rfl, _⟩ | rfl | ⟨rfl, _⟩
  · simpa using hr
  · simp only [List.map_cons, List.mem_cons] at hr ⊢
    exact Or.inr (hr.resolve_left (fun e => hr0 e))
  · simp only [List.map_cons, List.mem_cons]; exact Or.inr hr
  · exact hr

theorem WStep.to_lt {w w' : List (Nat × Nat)} {sp : Prop} (h : WStep w w' sp) {r : Nat} (hr0 : r ≠ 0)
    (hr : r ∈ w'.map Prod.fst) : wto r w' < wto r w ∨ (w' = w ∧ sp) := by
  rcases h with ⟨x, k, tl, rfl, rfl, h2, h4⟩ | ⟨x, tl, rfl, rfl, hx⟩ | rfl | hs
  · left
    by_cases e : x = r
    · subst e; simp only [wto, ite_true]; omega
    · rw [wto_cons_ne e, wto_cons_ne e]; omega
  · left
    have hr' : r ∈ tl.map Prod.fst := by
      simp only [List.map_cons, List.mem_cons] at hr; exact hr.resolve_left (fun e => hr0 e)
    have e : x ≠ r := fun e => hx (e ▸ hr')
    rw [wto_cons_ne e, wto_cons_ne (fun e => hr0 e.symm)]; omega
  · left; rw [wto_cons_ne (fun e => hr0 e.symm)]; omega
  · exact Or.inr hs

theorem WStep.sum_lt {w w' : List (Nat × Nat)} {sp : Prop} (h : WStep w w' sp) :
    sumC w' < sumC w ∨ (w' = w ∧ sp) := by
  rcases h with ⟨x, k, tl, rfl, rfl, h2, _⟩ | ⟨x, tl, rfl, rfl, _⟩ | rfl | hs
  · left; simp only [sumC_cons]; omega
  · left; simp only [sumC_cons]; omega
  · left; simp only [sumC_cons]; omega
  · exact Or.inr hs

/-- The acknowledgement drops the request in hand, and only it. -/
theorem WStep.mem_back {w w' : List (Nat × Nat)} {sp : Prop} (h : WStep w w' sp) {r : Nat}
    (hr0 : r ≠ 0) (hr : r ∈ w.map Prod.fst) :
    r ∈ w'.map Prod.fst ∨ (∃ tl, w = (r, 3) :: tl ∧ w' = (0, 2) :: tl ∧ r ∉ tl.map Prod.fst) := by
  rcases h with ⟨x, k, tl, rfl, rfl, _⟩ | ⟨x, tl, rfl, rfl, hx⟩ | rfl | ⟨rfl, _⟩
  · left; simpa using hr
  · simp only [List.map_cons, List.mem_cons] at hr
    rcases hr with e | hr
    · subst e; exact Or.inr ⟨tl, rfl, rfl, hx⟩
    · left; simp only [List.map_cons, List.mem_cons]; exact Or.inr hr
  · left; simp only [List.map_cons, List.mem_cons] at hr; exact hr.resolve_left hr0
  · exact Or.inl hr

end WStep

/-! ### A drain's own step -/

section Walk
variable {n : Nat}

/-- The drain spins on a pending link. -/
def Spin (g : Store) (t : Nat) (c : Cpu) : Prop :=
  37 ≤ dq c ∧ dq c ≤ 40 ∧ c.l "nxt" = 1 ∧ g "next" (c.l "cur" * 4096 + t) = 1

theorem fl_congr {g g' : Store} {t : Nat} (hg : ∀ x, g' "next" x = g "next" x) (D : List Nat) :
    fl g' t D = fl g t D := by
  simp [fl, full, hg]

theorem part_ge (g : Store) (t : Nat) (c : Cpu) {q : Nat} (h1 : 35 ≤ q) (h2 : q ≤ 44) :
    4 ≤ part g t c q := by
  unfold part H; (repeat' split) <;> omega

theorem part_congr {g g' : Store} {t : Nat} (hg : ∀ x, g' "next" x = g "next" x) (c : Cpu) (q : Nat) :
    part g' t c q = part g t c q := by
  simp [part, hg]

theorem part_hi (g : Store) (t : Nat) (c : Cpu) {q : Nat} (h : 41 ≤ q) : part g t c q = 48 - q := by
  unfold part
  simp only [show ¬ q = 35 from by omega, show ¬ q = 36 from by omega, show ¬ q = 37 from by omega,
    show ¬ q = 38 from by omega, show ¬ q = 39 from by omega, show ¬ q = 40 from by omega,
    show ¬ (37 ≤ q ∧ q ≤ 40 ∧ c.l "nxt" = 1 ∧ g "next" (c.l "cur" * 4096 + t) = 1) from by omega,
    ite_false]

/-- A step inside the walk of one request. -/
theorem ws_in {g g' : Store} {t : Nat} {c c' : Cpu} {D D' : List Nat} {sp : Prop}
    (hq : 35 ≤ dq c ∧ dq c ≤ 44) (hq' : 35 ≤ dq c' ∧ dq c' ≤ 44) (h0 : c.l "cur" ≠ 0)
    (hcur : c'.l "cur" = c.l "cur") (hD : D' = D) (hg : ∀ x, g' "next" x = g "next" x)
    (hpart : part g t c' (dq c') + 1 = part g t c (dq c) ∨
      (part g t c' (dq c') = part g t c (dq c) ∧ sp)) :
    WStep (wl g t c D) (wl g' t c' D') sp := by
  rw [wl_in ⟨hq.1, hq.2, h0⟩, wl_in ⟨hq'.1, hq'.2, by rw [hcur]; exact h0⟩, hD, fl_congr hg,
    part_congr hg, hcur]
  have := part_ge g t c hq.1 hq.2
  rcases hpart with e | ⟨e, hs⟩
  · left; exact ⟨_, _, _, rfl, by rw [← e]; rfl, by omega, Or.inr this⟩
  · right; right; right; exact ⟨by rw [e], hs⟩

theorem Lstep_walk {N : Nat} {s : Sys N} {L : Lists N} {d : Fin N}
    (hp : (s.cpu d).pc ≠ 22 ∧ (s.cpu d).pc ≠ 34 ∧ (s.cpu d).pc ≠ 55) :
    (Lstep s d L).LH = L.LH ∧ ∀ d', d' ≠ d → (Lstep s d L).LD d' = L.LD d' := by
  obtain ⟨h1, h2, h3⟩ := hp
  unfold Lstep
  simp only [h1, h2, h3, false_or, ite_false]
  split
  · exact ⟨rfl, fun d' hd => by simp [ldrop, hd]⟩
  · exact ⟨rfl, fun _ _ => rfl⟩

theorem odq_eq {N : Nat} (s : Sys N) (a : Fin N) (hq : 35 ≤ dq (s.cpu a)) :
    XCall.dq ((oldS s).cpu a) = dq (s.cpu a) - 1 :=
  (odq_iff s a (dq (s.cpu a) - 1) (by omega)).2 (by omega)

set_option maxHeartbeats 8000000 in
/-- **A drain's own step on its walk**, either level of CPU `t`: the
walk moves by `WStep`, or the drain leaves an empty walk; the links
and the heads are as they were. -/
theorem walk_step (hn : n + n ≤ 4096) {s : Sys (n + n)} (h : IReach masked s) {L : Lists (n + n)}
    (hL : ListsOK (oldS s) L) (t : Fin n) (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t)
    (hq : 35 ≤ dq (s.cpu d)) (v : Nat) :
    (Model.step prog s d v).g "next" = s.g "next" ∧ (Model.step prog s d v).g "head" = s.g "head" ∧
    (WStep (wl s.g t.val (s.cpu d) (L.LD d))
        (wl (Model.step prog s d v).g t.val ((Model.step prog s d v).cpu d) ((Lstep s d L).LD d))
        (Spin s.g t.val (s.cpu d)) ∨
      (wl s.g t.val (s.cpu d) (L.LD d) = [] ∧ dq ((Model.step prog s d v).cpu d) = 0)) := by
  have hm := lv_m hn h t d hd hq
  have hI := inv2 hn h.reach
  have hdr := hI.drn d
  have hcur0 : 36 ≤ dq (s.cpu d) → dq (s.cpu d) ≤ 44 → (s.cpu d).l "cur" ≠ 0 := fun h1 h2 => by
    have := hdr.cur0; rw [odq_eq s d hq, oldS_l] at this; exact this ⟨by omega, by omega⟩
  have hnx := reach_nx h.reach d
  have hnxp : ∀ {p}, (s.cpu d).pc = p → (p = 38 ∨ p = 39 ∨ p = 59 ∨ p = 60) → (s.cpu d).l "nxt" = 1 :=
    fun hp hpp => by rcases hpp with e | e | e | e <;> subst e
                     · exact hnx.1 (by omega) (by omega)
                     · exact hnx.1 (by omega) (by omega)
                     · exact hnx.2 (by omega) (by omega)
                     · exact hnx.2 (by omega) (by omega)
  have h45 : dq (s.cpu d) = 45 → (s.cpu d).l "cur" ∉ L.LD d := fun hq45 hx =>
    (ack45 hn h hL t d hd hq45).1 (ld_on hn h hL t d hd hx)
  have hpc : (35 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 47) ∨ (56 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 68) := by
    revert hq; simp only [dq]; (repeat' split) <;> omega
  pc_cases (s.cpu d).pc : 35 .. 69 with hp
  · omega
  · -- 35
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    by_cases h0 : (s.cpu d).l "cur" = 0
    · step_simp hp prog_eq; simp only [upd_same]
      exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inr ⟨wl_nil (by simp [dq, hp, h0]) (by simp [dq, hp]), by simp [dq, h0]⟩⟩
    · step_simp hp prog_eq; simp only [upd_same]
      exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq, h0]) h0 (by simp)
        rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, h0]))⟩
  · -- 36
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd]))⟩
  · -- 37
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    by_cases hx1 : (s.cpu d).l "nxt" = 1
    · step_simp hp prog_eq; simp only [upd_same]
      exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq, hx1]) h0 (by simp [upd_apply])
        rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, hx1]))⟩
    · step_simp hp prog_eq; simp only [upd_same]
      exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq, hx1]) h0 (by simp [upd_apply])
        rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, hx1]))⟩
  · -- 38
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, hnxp hp (by omega)]))⟩
  · -- 39
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, hnxp hp (by omega)]))⟩
  · -- 40
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl)
      (by simp only [dq, hp, part, Spin, upd_apply, hm, H]
          by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;>
          by_cases hx1 : (s.cpu d).l "nxt" = 1 <;> simp [hpd, hx1]))⟩
  · -- 41
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (Or.inl (by rw [part_hi _ _ _ (by simp [dq]), part_hi _ _ _ (by simp [dq, hp])]; simp [dq, hp])))⟩
  · -- 42
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (Or.inl (by rw [part_hi _ _ _ (by simp [dq]), part_hi _ _ _ (by simp [dq, hp])]; simp [dq, hp])))⟩
  · -- 43
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (Or.inl (by rw [part_hi _ _ _ (by simp [dq]), part_hi _ _ _ (by simp [dq, hp])]; simp [dq, hp])))⟩
  · -- 44
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    have hLd : (Lstep s d L).LD d = (L.LD d).tail := by simp [Lstep, hp, ldrop]
    rw [hLd]
    step_simp hp prog_eq; simp only [upd_same]
    refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inl ⟨(s.cpu d).l "cur", 4, fl s.g t.val (L.LD d).tail, ?_, ?_, by omega, Or.inr (by omega)⟩)⟩
    · rw [wl_in ⟨by simp [dq, hp], by simp [dq, hp], h0⟩]; simp [dq, hp, part]
    · rw [wl_45 (by simp [dq])]; simp [fl, full, Store.set_def]
  · -- 45
    have hnot := h45 (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inr (Or.inl ⟨(s.cpu d).l "cur", fl s.g t.val (L.LD d), ?_, ?_, by rw [mem_fl]; exact hnot⟩))⟩
    · rw [wl_45 (by simp [dq, hp])]
    · rw [wl_46 (by simp [dq])]; simp [fl, full, Store.set_def]
  · -- 46
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inl ⟨0, 2, fl s.g t.val (L.LD d), ?_, ?_, by omega, Or.inl rfl⟩)⟩
    · rw [wl_46 (by simp [dq, hp])]
    · rw [wl_47 (by simp [dq])]
  · -- 47
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    by_cases h0 : (s.cpu d).l "cur" = 0
    · have hz := ld_zero hL d (Or.inr (by simp [dq, hp])) h0
      step_simp hp prog_eq; simp only [upd_same]
      refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inr (Or.inr (Or.inl ?_)))⟩
      rw [wl_47 (by simp [dq, hp]), wl_nil (by simp [dq, h0]) (by simp [dq]), hz]; rfl
    · have hD := ld_cons' hL d (Or.inr (by simp [dq, hp])) h0
      step_simp hp prog_eq; simp only [upd_same]
      refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inr (Or.inr (Or.inl ?_)))⟩
      rw [wl_47 (by simp [dq, hp]), wl_in ⟨by simp [dq], by simp [dq], by simpa using h0⟩]
      conv => lhs; rw [hD]
      simp [fl, part, full, dq, hm]
  · omega   -- 48
  · omega   -- 49
  · omega   -- 50
  · omega   -- 51
  · omega   -- 52
  · omega   -- 53
  · omega   -- 54
  · omega   -- 55
  · -- 56
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    by_cases h0 : (s.cpu d).l "cur" = 0
    · step_simp hp prog_eq; simp only [upd_same]
      exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inr ⟨wl_nil (by simp [dq, hp, h0]) (by simp [dq, hp]), by simp [dq, h0]⟩⟩
    · step_simp hp prog_eq; simp only [upd_same]
      exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq, h0]) h0 (by simp)
        rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, h0]))⟩
  · -- 57
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd]))⟩
  · -- 58
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    by_cases hx1 : (s.cpu d).l "nxt" = 1
    · step_simp hp prog_eq; simp only [upd_same]
      exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq, hx1]) h0 (by simp [upd_apply])
        rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, hx1]))⟩
    · step_simp hp prog_eq; simp only [upd_same]
      exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq, hx1]) h0 (by simp [upd_apply])
        rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, hx1]))⟩
  · -- 59
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, hnxp hp (by omega)]))⟩
  · -- 60
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (by simp only [dq, hp, part, Spin, upd_apply, hm, H]; by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;> simp [hpd, hnxp hp (by omega)]))⟩
  · -- 61
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl)
      (by simp only [dq, hp, part, Spin, upd_apply, hm, H]
          by_cases hpd : s.g "next" ((s.cpu d).l "cur" * 4096 + t.val) = 1 <;>
          by_cases hx1 : (s.cpu d).l "nxt" = 1 <;> simp [hpd, hx1]))⟩
  · -- 62
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (Or.inl (by rw [part_hi _ _ _ (by simp [dq]), part_hi _ _ _ (by simp [dq, hp])]; simp [dq, hp])))⟩
  · -- 63
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (Or.inl (by rw [part_hi _ _ _ (by simp [dq]), part_hi _ _ _ (by simp [dq, hp])]; simp [dq, hp])))⟩
  · -- 64
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    exact ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (ws_in (by simp [dq, hp]) (by simp [dq]) h0 (by simp [upd_apply])
      rfl (fun x => rfl) (Or.inl (by rw [part_hi _ _ _ (by simp [dq]), part_hi _ _ _ (by simp [dq, hp])]; simp [dq, hp])))⟩
  · -- 65
    have h0 := hcur0 (by simp [dq, hp]) (by simp [dq, hp])
    have hLd : (Lstep s d L).LD d = (L.LD d).tail := by simp [Lstep, hp, ldrop]
    rw [hLd]
    step_simp hp prog_eq; simp only [upd_same]
    refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inl ⟨(s.cpu d).l "cur", 4, fl s.g t.val (L.LD d).tail, ?_, ?_, by omega, Or.inr (by omega)⟩)⟩
    · rw [wl_in ⟨by simp [dq, hp], by simp [dq, hp], h0⟩]; simp [dq, hp, part]
    · rw [wl_45 (by simp [dq])]; simp [fl, full, Store.set_def]
  · -- 66
    have hnot := h45 (by simp [dq, hp])
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inr (Or.inl ⟨(s.cpu d).l "cur", fl s.g t.val (L.LD d), ?_, ?_, by rw [mem_fl]; exact hnot⟩))⟩
    · rw [wl_45 (by simp [dq, hp])]
    · rw [wl_46 (by simp [dq])]; simp [fl, full, Store.set_def]
  · -- 67
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    step_simp hp prog_eq; simp only [upd_same]
    refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inl ⟨0, 2, fl s.g t.val (L.LD d), ?_, ?_, by omega, Or.inl rfl⟩)⟩
    · rw [wl_46 (by simp [dq, hp])]
    · rw [wl_47 (by simp [dq])]
  · -- 68
    rw [Lstep_same (s := s) (k := d) (L := L) (by omega)]
    by_cases h0 : (s.cpu d).l "cur" = 0
    · have hz := ld_zero hL d (Or.inr (by simp [dq, hp])) h0
      step_simp hp prog_eq; simp only [upd_same]
      refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inr (Or.inr (Or.inl ?_)))⟩
      rw [wl_47 (by simp [dq, hp]), wl_nil (by simp [dq, h0]) (by simp [dq]), hz]; rfl
    · have hD := ld_cons' hL d (Or.inr (by simp [dq, hp])) h0
      step_simp hp prog_eq; simp only [upd_same]
      refine ⟨by first | trivial | (funext x; simp [Store.set_def]), by first | trivial | (funext x; simp [Store.set_def]), Or.inl (Or.inr (Or.inr (Or.inl ?_)))⟩
      rw [wl_47 (by simp [dq, hp]), wl_in ⟨by simp [dq], by simp [dq], by simpa using h0⟩]
      conv => lhs; rw [hD]
      simp [fl, part, full, dq, hm]
  · omega

end Walk

/-! ### Monotone in the pending links -/

section Mono

/-- A walk no dearer, request by request. -/
inductive WLe : List (Nat × Nat) → List (Nat × Nat) → Prop
  | nil : WLe [] []
  | cons {x k' k : Nat} {w' w : List (Nat × Nat)} : k' ≤ k → WLe w' w → WLe ((x, k') :: w') ((x, k) :: w)

theorem WLe.refl (w : List (Nat × Nat)) : WLe w w := by
  induction w with
  | nil => exact .nil
  | cons p w ih => obtain ⟨x, k⟩ := p; exact .cons (Nat.le_refl _) ih

theorem WLe.fst {w' w : List (Nat × Nat)} (h : WLe w' w) : w'.map Prod.fst = w.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem WLe.wto {w' w : List (Nat × Nat)} (h : WLe w' w) (r : Nat) : wto r w' ≤ wto r w := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hk _ ih => simp only [_root_.Concurrency.XCall2.wto]; split <;> omega

theorem WLe.sum {w' w : List (Nat × Nat)} (h : WLe w' w) : sumC w' ≤ sumC w := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hk _ ih => simp only [sumC_cons]; omega

/-- Dearer in hand, no dearer after. -/
def WLt (w' w : List (Nat × Nat)) : Prop :=
  ∃ x k k' tl' tl, w = (x, k) :: tl ∧ w' = (x, k') :: tl' ∧ k' < k ∧ 3 ≤ k ∧ WLe tl' tl

theorem WLt.le {w' w : List (Nat × Nat)} (h : WLt w' w) : WLe w' w := by
  obtain ⟨x, k, k', tl', tl, rfl, rfl, hk, _, hl⟩ := h
  exact .cons (Nat.le_of_lt hk) hl

theorem WLt.wto {w' w : List (Nat × Nat)} (h : WLt w' w) {r : Nat} (hr : r ∈ w.map Prod.fst) :
    wto r w' < wto r w := by
  obtain ⟨x, k, k', tl', tl, rfl, rfl, hk, h3, hl⟩ := h
  simp only [_root_.Concurrency.XCall2.wto]
  have := hl.wto r
  split <;> omega

theorem WLt.sum {w' w : List (Nat × Nat)} (h : WLt w' w) : sumC w' < sumC w := by
  obtain ⟨x, k, k', tl', tl, rfl, rfl, hk, _, hl⟩ := h
  have := hl.sum; simp only [sumC_cons]; omega

theorem walkAll_le_of {c c' : Cpu} {w' w : List (Nat × Nat)} (hc : dq c' = dq c) (h : WLe w' w) :
    walkAll c' w' ≤ walkAll c w := by
  have := h.sum; unfold walkAll; rw [hc]; split <;> omega

theorem walkAll_lt_of {c c' : Cpu} {w' w : List (Nat × Nat)} (hc : dq c' = dq c) (hq : dq c ≠ 0)
    (h : WLt w' w) : walkAll c' w' < walkAll c w := by
  have := h.sum; unfold walkAll; rw [hc]; simp only [hq, ite_false]; omega

/-- Pending links of `t`'s requests only clear. -/
def PendLe (g' g : Store) (t : Nat) (D : List Nat) : Prop :=
  ∀ x ∈ D, g' "next" (x * 4096 + t) = 1 → g "next" (x * 4096 + t) = 1

theorem full_mono {g' g : Store} {t x : Nat}
    (h : g' "next" (x * 4096 + t) = 1 → g "next" (x * 4096 + t) = 1) : full g' t x ≤ full g t x := by
  unfold full H; split
  · simp [h (by assumption)]
  · split <;> omega

theorem fl_le {g' g : Store} {t : Nat} {D : List Nat} (h : PendLe g' g t D) : WLe (fl g' t D) (fl g t D) := by
  induction D with
  | nil => exact .nil
  | cons x D ih =>
    exact .cons (full_mono (h x List.mem_cons_self))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sum_pre_le {g' g : Store} {t r : Nat} {D : List Nat} (h : PendLe g' g t D) :
    ((pre r D).map (full g' t)).sum ≤ ((pre r D).map (full g t)).sum := by
  induction D with
  | nil => simp [pre]
  | cons x D ih =>
    simp only [pre]; split
    · simp
    · simp only [List.map_cons, List.sum_cons]
      have := full_mono (h x List.mem_cons_self)
      have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega

theorem part_mono {g' g : Store} {t : Nat} {c : Cpu} {q : Nat}
    (h : g' "next" (c.l "cur" * 4096 + t) = 1 → g "next" (c.l "cur" * 4096 + t) = 1) :
    part g' t c q ≤ part g t c q := by
  by_cases h1 : g' "next" (c.l "cur" * 4096 + t) = 1
  · have h2 := h h1; unfold part; simp only [h1, h2]; exact Nat.le_refl _
  · by_cases h2 : g "next" (c.l "cur" * 4096 + t) = 1
    · unfold part; simp only [h1, h2, and_false, false_and, and_true, true_and, ↓reduceIte]; unfold H; (repeat' split) <;> omega
    · unfold part; simp only [h1, h2]; exact Nat.le_refl _

theorem wl_le {g' g : Store} {t : Nat} {c : Cpu} {D : List Nat}
    (hD : 35 ≤ dq c → dq c ≤ 44 → c.l "cur" ≠ 0 → D = c.l "cur" :: D.tail) (h : PendLe g' g t D) :
    WLe (wl g' t c D) (wl g t c D) := by
  rcases wl_cases g t c D with ⟨h1, h2, h0, e⟩ | ⟨h45, e⟩ | ⟨h46, e⟩ | ⟨h47, e⟩ | ⟨hq, a, b, d, e⟩
  · rw [e, wl_in ⟨h1, h2, h0⟩]
    have hc : c.l "cur" ∈ D := by rw [hD h1 h2 h0]; exact List.mem_cons_self
    exact .cons (part_mono (h _ hc)) (fl_le fun x hx => h x (List.mem_of_mem_tail hx))
  · rw [e, wl_45 h45]; exact .cons (Nat.le_refl _) (fl_le h)
  · rw [e, wl_46 h46]; exact .cons (Nat.le_refl _) (fl_le h)
  · rw [e, wl_47 h47]; exact .cons (Nat.le_refl _) (fl_le h)
  · rw [e, wl_nil hq ⟨a, b, d⟩]; exact .nil

/-- The linker's store clears the link a spinning drain waits on. -/
theorem wl_lt_spin {g' g : Store} {t : Nat} {c : Cpu} {D : List Nat} (h : PendLe g' g t D)
    (hs : Spin g t c) (h0 : c.l "cur" ≠ 0) (hc' : g' "next" (c.l "cur" * 4096 + t) ≠ 1) :
    WLt (wl g' t c D) (wl g t c D) := by
  obtain ⟨h1, h2, hx, hp⟩ := hs
  rw [wl_in ⟨by omega, by omega, h0⟩, wl_in ⟨by omega, by omega, h0⟩]
  refine ⟨_, _, _, _, _, rfl, rfl, ?_, ?_, fl_le fun x hx => h x (List.mem_of_mem_tail hx)⟩
  · unfold part; simp only [hc', hp, hx, and_false, false_and, and_true, true_and, ↓reduceIte]; unfold H; (repeat' split) <;> omega
  · unfold part; simp only [hp, hx, and_false, false_and, and_true, true_and, ↓reduceIte]; unfold H; (repeat' split) <;> omega

end Mono

/-! ### Who is awaited, and the frame -/

section Frame
variable {n : Nat}

instance (p : Nat) : Decidable (masked p) := by unfold masked; infer_instance

/-- Whom drain `d` waits on: the linker of the request in hand while
it spins on its pending link (xcall2_irq.lean's `spin_runnable`: the
thread level whose request it is), else itself. -/
def Res (s : Sys (n + n)) (t : Fin n) (d a : Fin (n + n)) : Prop :=
  (Spin s.g t.val (s.cpu d) ∧ a.val + 2 = (s.cpu d).l "cur") ∨ (¬ Spin s.g t.val (s.cpu d) ∧ a = d)

/-- **The agent awaited for target `t`** (xcall2_bound_sim.py's
`awaited`, for one target): the holder of `r`; else the stub in its
way or its walk; else the thread level while masked; else the stub
once the clock has run out; else the thread level. -/
def Aw (IPI : Nat) (s : Sys (n + n)) (m : Sent n) (L : Lists (n + n)) (i t : Fin n)
    (a : Fin (n + n)) : Prop :=
  if i.val + 2 ∈ (wT s L t).map Prod.fst then Res s t (thr t) a
  else if i.val + 2 ∈ (wS s L t).map Prod.fst then Res s t (stub t) a
  else if (s.cpu (stub t)).pc ≠ 0 then Res s t (stub t) a
  else if masked (s.cpu (thr t)).pc then Res s t (thr t) a
  else if IPI ≤ (m t).getD 0 then a = stub t
  else a = thr t

theorem front_anti' (IPI p : Nat) {x x' : Nat} (h : x ≤ x') : front IPI p x' ≤ front IPI p x :=
  front_anti IPI p h

/-- **The frame.** With `t`'s two levels as they were, their walks no
dearer, the mailbox's list the same with its links no dearer, and the
clock not run back, `W` does not rise; it falls if the walk it reads
falls in hand. -/
theorem W_frame (IPI : Nat) {s s' : Sys (n + n)} {m m' : Sent n} {L L' : Lists (n + n)} {i t : Fin n}
    (ho : Owes s L i t)
    (e1 : s'.cpu (thr t) = s.cpu (thr t)) (e2 : s'.cpu (stub t) = s.cpu (stub t))
    (hT : WLe (wT s' L' t) (wT s L t)) (hS : WLe (wS s' L' t) (wS s L t))
    (hH : L'.LH t.val = L.LH t.val) (hP : PendLe s'.g s.g t.val (L.LH t.val))
    (hclk : i.val + 2 ∈ L.LH t.val → (s.cpu (stub t)).pc = 0 → (m t).getD 0 ≤ (m' t).getD 0) :
    W IPI s' m' L' i t ≤ W IPI s m L i t ∧
    ((WLt (wT s' L' t) (wT s L t) ∧ (i.val + 2 ∈ (wT s L t).map Prod.fst ∨
        (i.val + 2 ∉ (wS s L t).map Prod.fst ∧ (s.cpu (stub t)).pc = 0 ∧
          35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 48 ∧ dq (s.cpu (thr t)) ≠ 0))) ∨
     (WLt (wS s' L' t) (wS s L t) ∧ i.val + 2 ∉ (wT s L t).map Prod.fst ∧
        (i.val + 2 ∈ (wS s L t).map Prod.fst ∨
          ((s.cpu (stub t)).pc ≠ 0 ∧ (s.cpu (stub t)).pc ≠ 1 ∧
            (s.cpu (stub t)).pc ≠ 2 ∧ (s.cpu (stub t)).pc ≠ 54 ∧ (s.cpu (stub t)).pc ≠ 55 ∧
            dq (s.cpu (stub t)) ≠ 0))) →
      W IPI s' m' L' i t < W IPI s m L i t) := by
  have fT := hT.fst; have fS := hS.fst
  have hpre := sum_pre_le (r := i.val + 2) hP
  have a1 := walkAll_le_of (c := s.cpu (stub t)) rfl hS
  have a2 := walkAll_le_of (c := s.cpu (thr t)) rfl hT
  -- the front, while `r` is on the mailbox: no rise, and a fall with the walk it reads
  have hfr : i.val + 2 ∈ L.LH t.val → frontT IPI s' m' L' t ≤ frontT IPI s m L t ∧
      ((WLt (wT s' L' t) (wT s L t) ∧ (s.cpu (stub t)).pc = 0 ∧
          35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 48 ∧ dq (s.cpu (thr t)) ≠ 0) ∨
        (WLt (wS s' L' t) (wS s L t) ∧ (s.cpu (stub t)).pc ≠ 0 ∧ (s.cpu (stub t)).pc ≠ 1 ∧
            (s.cpu (stub t)).pc ≠ 2 ∧ (s.cpu (stub t)).pc ≠ 54 ∧ (s.cpu (stub t)).pc ≠ 55 ∧
            dq (s.cpu (stub t)) ≠ 0) →
        frontT IPI s' m' L' t < frontT IPI s m L t) := fun hr => by
    have hc := hclk hr
    unfold frontT; rw [e1, e2]
    refine ⟨?_, fun hlt => ?_⟩
    · by_cases b1 : (s.cpu (stub t)).pc = 1; · simp [b1]
      by_cases b2 : (s.cpu (stub t)).pc = 2; · simp [b2]
      by_cases b3 : (s.cpu (stub t)).pc = 54; · simp [b3]
      by_cases b4 : (s.cpu (stub t)).pc = 55; · simp [b4]
      by_cases b5 : (s.cpu (stub t)).pc ≠ 0
      · simp only [b1, b2, b3, b4, b5, ite_false, ite_true, ne_eq, not_false_eq_true]; omega
      · have b0 : (s.cpu (stub t)).pc = 0 := by omega
        have := front_anti IPI (s.cpu (thr t)).pc (hc b0)
        simp only [b0, ite_false, ne_eq, not_true_eq_false, show ¬ ((0 : Nat) = 1) from by omega,
          show ¬ ((0 : Nat) = 2) from by omega, show ¬ ((0 : Nat) = 54) from by omega,
          show ¬ ((0 : Nat) = 55) from by omega]
        split <;> omega
    · rcases hlt with ⟨hw, b0, h1, h2, hq⟩ | ⟨hw, b0, b1, b2, b3, b4, hq⟩
      · have := walkAll_lt_of (c := s.cpu (thr t)) rfl hq hw
        have := front_anti IPI (s.cpu (thr t)).pc (hc b0)
        simp only [b0, ite_false, ne_eq, not_true_eq_false, show ¬ ((0 : Nat) = 1) from by omega,
          show ¬ ((0 : Nat) = 2) from by omega, show ¬ ((0 : Nat) = 54) from by omega,
          show ¬ ((0 : Nat) = 55) from by omega, h1, h2, and_self, ite_true]
        omega
      · have := walkAll_lt_of (c := s.cpu (stub t)) rfl hq hw
        simp only [b0, b1, b2, b3, b4, ite_false, ne_eq, not_false_eq_true, ite_true]
        omega
  unfold W; rw [fT, fS, hH]
  by_cases c1 : i.val + 2 ∈ (wT s L t).map Prod.fst
  · simp only [c1, ite_true]
    exact ⟨hT.wto _, fun h => by
      rcases h with ⟨hw, _⟩ | ⟨_, hn, _⟩
      · exact hw.wto c1
      · exact absurd trivial hn⟩
  by_cases c2 : i.val + 2 ∈ (wS s L t).map Prod.fst
  · simp only [c1, c2, ite_true, ite_false]
    exact ⟨hS.wto _, fun h => by
      rcases h with ⟨_, hT' | hT'⟩ | ⟨hw, _⟩
      · exact hT'.elim
      · exact absurd trivial hT'.1
      · exact hw.wto c2⟩
  simp only [c1, c2, ite_false]
  have hr : i.val + 2 ∈ L.LH t.val := by
    rcases ho with h | h | h
    · exact absurd h c1
    · exact absurd h c2
    · exact h
  obtain ⟨f1, f2⟩ := hfr hr
  refine ⟨by omega, fun h => ?_⟩
  have : frontT IPI s' m' L' t < frontT IPI s m L t := by
    rcases h with ⟨hw, hT' | ⟨_, b0, h1, h2, hq⟩⟩ | ⟨hw, _, hS' | ⟨b0, b1, b2, b3, b4, hq⟩⟩
    · exact hT'.elim
    · exact f2 (Or.inl ⟨hw, b0, h1, h2, hq⟩)
    · exact hS'.elim
    · exact f2 (Or.inr ⟨hw, b0, b1, b2, b3, b4, hq⟩)
  omega

end Frame

/-! ### What another agent's step writes -/

section Others
variable {N : Nat}

set_option maxHeartbeats 4000000 in
/-- A link reads pending after a step only if it did before, or the
step is the pending mark (pc 21) of that link. -/
theorem next_one (hn : N ≤ 4096) {s : Sys N} (h : Reach prog (init N) s) (a : Fin N) (v y : Nat)
    (hy : (Model.step prog s a v).g "next" y = 1) :
    s.g "next" y = 1 ∨ ((s.cpu a).pc = 21 ∧ y = (s.cpu a).l "r" * 4096 + (s.cpu a).l "t") := by
  have hI := inv2 hn h
  have hold : (s.cpu a).pc = 23 → (s.cpu a).l "old" ≠ 1 := fun hp => by
    have := (hI.ini a).oldne; rw [oldS_pc, oldS_l] at this; exact this (by simp [new2old, hp])
  revert hy
  pc_cases (s.cpu a).pc : 0 .. 70 with hp
  all_goals first
    | (rw [step_halt _ v (by omega)]; exact Or.inl)
    | (step_simp hp prog_eq; intro hy; exact Or.inl (by simpa [Store.set_def] using hy))
    | (step_simp hp prog_eq; intro hy; split at hy <;> exact Or.inl (by simpa [Store.set_def] using hy))
    | (step_simp hp prog_eq; intro hy
       simp only [Store.set_def] at hy
       split at hy
       · rename_i hc
         right; constructor
         · trivial
         · simp at hc; omega
       · exact Or.inl hy)
    | (step_simp hp prog_eq; intro hy
       simp only [Store.set_def] at hy
       split at hy
       · exact absurd hy (hold hp)
       · exact Or.inl hy)

/-- A step of agent `a` changes `t`'s mailbox list only if it pushes
onto it (pc 22) or takes it (pcs 34, 55, with `m = t`). -/
theorem LH_step (s : Sys N) (a : Fin N) (L : Lists N) (t : Nat) :
    (Lstep s a L).LH t = L.LH t ∨ ((s.cpu a).pc = 22 ∧ (s.cpu a).l "t" = t) ∨
      (((s.cpu a).pc = 34 ∨ (s.cpu a).pc = 55) ∧ (s.cpu a).l "m" = t) := by
  unfold Lstep
  split
  · by_cases e : t = (s.cpu a).l "t"
    · exact Or.inr (Or.inl ⟨by assumption, e.symm⟩)
    · left; simp [lpush, e]
  split
  · by_cases e : t = (s.cpu a).l "m"
    · exact Or.inr (Or.inr ⟨by assumption, e.symm⟩)
    · left; simp [ltake, e]
  split
  · left; simp [ldrop]
  · left; rfl

theorem LD_step (s : Sys N) (a : Fin N) (L : Lists N) (d : Fin N) (hd : d ≠ a) :
    (Lstep s a L).LD d = L.LD d := by
  unfold Lstep
  split
  · rfl
  split
  · simp [ltake, hd]
  split
  · simp [ldrop, hd]
  · rfl

end Others

/-! ### Another agent's step -/

section CaseA
variable {n : Nat} {IPI : Nat}

theorem head_ne {N : Nat} {s : Sys N} {L : Lists N} (hL : ListsOK (oldS s) L) {t x : Nat}
    (hx : x ∈ L.LH t) : s.g "head" t ≠ 0 := by
  intro e
  have hc := hL.chH t
  rw [oldS_g, e] at hc
  rw [hc.zero] at hx; simp at hx

theorem wl_congr {g' g : Store} {t : Nat} (hg : ∀ x, g' "next" x = g "next" x) (c : Cpu) (D : List Nat) :
    wl g' t c D = wl g t c D := by
  unfold wl; simp only [fl_congr hg, part_congr hg]

/-- The clock does not run back while the CPU stays busy. -/
theorem clk_mono {m m' : Sent n} {s : Sys (n + n)} {a : Fin (n + n)} {v : Nat}
    (hnx : (arrive IPI : Pace (n + n) (Sent n)).next m s a v m') (t : Fin n)
    (hb : busy s t) (hb' : busy (Model.step prog s a v) t) : (m t).getD 0 ≤ (m' t).getD 0 := by
  rcases hm : m t with _ | x
  · simp
  · obtain ⟨x', h1, h2, -⟩ := (hnx t hb').1 x hb hm
    rw [h1]; simpa using h2

theorem frontT_le_of {s s' : Sys (n + n)} {m m' : Sent n} {L L' : Lists (n + n)} {t : Fin n}
    (e1 : s'.cpu (thr t) = s.cpu (thr t)) (e2 : s'.cpu (stub t) = s.cpu (stub t))
    (hT : WLe (wT s' L' t) (wT s L t)) (hS : WLe (wS s' L' t) (wS s L t))
    (hc : (s.cpu (stub t)).pc = 0 → (m t).getD 0 ≤ (m' t).getD 0) :
    frontT IPI s' m' L' t ≤ frontT IPI s m L t := by
  have a1 := walkAll_le_of (c := s.cpu (stub t)) rfl hS
  have a2 := walkAll_le_of (c := s.cpu (thr t)) rfl hT
  unfold frontT; rw [e1, e2]
  by_cases b1 : (s.cpu (stub t)).pc = 1; · simp [b1]
  by_cases b2 : (s.cpu (stub t)).pc = 2; · simp [b2]
  by_cases b3 : (s.cpu (stub t)).pc = 54; · simp [b3]
  by_cases b4 : (s.cpu (stub t)).pc = 55; · simp [b4]
  by_cases b5 : (s.cpu (stub t)).pc ≠ 0
  · simp only [b1, b2, b3, b4, b5, ite_false, ite_true, ne_eq, not_false_eq_true]; omega
  · have b0 : (s.cpu (stub t)).pc = 0 := by omega
    have := front_anti IPI (s.cpu (thr t)).pc (hc b0)
    simp only [b0, ite_false, ne_eq, not_true_eq_false, show ¬ ((0 : Nat) = 1) from by omega,
      show ¬ ((0 : Nat) = 2) from by omega, show ¬ ((0 : Nat) = 54) from by omega,
      show ¬ ((0 : Nat) = 55) from by omega]
    split <;> omega

variable {m m' : Sent n} {s : Sys (n + n)} {L : Lists (n + n)}

/-- The push onto `t`'s mailbox (pc 22) of another initiator's request:
it is ahead of `r` now, at its cost, and the budget it had is spent. -/
theorem W_push (hn : n + n ≤ 4096) (h : IReach masked s) (hL : ListsOK (oldS s) L) {i t : Fin n}
    (hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51) (ho : Owes s L i t) (a : Fin (n + n))
    (v : Nat) (hal : Allowed masked s a v) (ha1 : a ≠ thr t) (ha2 : a ≠ stub t)
    (hp : (s.cpu a).pc = 22) (htt : (s.cpu a).l "t" = t.val)
    (hc : (s.cpu (stub t)).pc = 0 → busy s t → busy (Model.step prog s a v) t →
      (m t).getD 0 ≤ (m' t).getD 0) :
    W IPI (Model.step prog s a v) m' (Lstep s a L) i t ≤ W IPI s m L i t := by
  have hR := h.reach
  have hI := inv2 hn hR
  have hit := owes_ne hn h hL ho
  have hini := hI.ini a
  have hra : (s.cpu a).l "r" = a.val + 2 := by
    have := hini.self (by rw [oldS_pc]; simp [new2old, hp])
    rw [oldS_l, oldS_id, ids2 hn hR] at this; exact this
  have hpend : s.g "next" ((a.val + 2) * 4096 + t.val) = 1 := by
    have := hini.pend (by rw [oldS_pc]; simp [new2old, hp])
    rw [oldS_g, oldS_id, ids2 hn hR, oldS_l, htt] at this; exact this
  have hai : a.val ≠ i.val := fun e => by
    have : a = thr i := Fin.ext (by simp [thr, e])
    rw [this] at hp; omega
  have e1 : (Model.step prog s a v).cpu (thr t) = s.cpu (thr t) := step_other _ _ _ _ (Ne.symm ha1)
  have e2 : (Model.step prog s a v).cpu (stub t) = s.cpu (stub t) := step_other _ _ _ _ (Ne.symm ha2)
  have hg : ∀ x, (Model.step prog s a v).g "next" x = s.g "next" x := by
    intro x; step_simp hp prog_eq; simp [Store.set_def]
  have hLH : (Lstep s a L).LH t.val = (a.val + 2) :: L.LH t.val := by
    simp [Lstep, hp, lpush, htt, hra]
  have hT : wT (Model.step prog s a v) (Lstep s a L) t = wT s L t := by
    unfold wT; rw [e1, LD_step _ _ _ _ (Ne.symm ha1), wl_congr hg]
  have hS : wS (Model.step prog s a v) (Lstep s a L) t = wS s L t := by
    unfold wS; rw [e2, LD_step _ _ _ _ (Ne.symm ha2), wl_congr hg]
  have hL' := lists_step_irq hn h hL a v
  have h' : IReach masked (Model.step prog s a v) := h.next a v hal
  have hlen' := pre_lh_len hn h' hL' hit
  rw [hLH] at hlen'
  simp only [pre, show ¬ (a.val + 2 = i.val + 2) from by omega, ite_false, List.length_cons] at hlen'
  unfold W; rw [hT, hS, hLH]
  split
  · exact Nat.le_refl _
  split
  · exact Nat.le_refl _
  rename_i c1 c2
  have hr : i.val + 2 ∈ L.LH t.val := by
    rcases ho with h1 | h1 | h1
    · exact absurd h1 c1
    · exact absurd h1 c2
    · exact h1
  have hf : frontT IPI (Model.step prog s a v) m' (Lstep s a L) t ≤ frontT IPI s m L t := by
    refine frontT_le_of e1 e2 (by rw [hT]; exact WLe.refl _) (by rw [hS]; exact WLe.refl _) fun b0 => ?_
    refine hc b0 ⟨head_ne hL hr, b0⟩ ⟨?_, by rw [e2]; exact b0⟩
    exact head_ne hL' (by rw [hLH]; exact List.mem_cons_self)
  have hfull : full (Model.step prog s a v).g t.val = full s.g t.val :=
    funext fun x => by simp only [full, hg]
  have hfa : full s.g t.val (a.val + 2) = H := by simp [full, hpend]
  rw [hfull]
  simp only [pre, show ¬ (a.val + 2 = i.val + 2) from by omega, ite_false, List.map_cons,
    List.sum_cons, List.length_cons, hfa]
  unfold H at *; omega

/-- Whom `Aw` names, when it is neither of `t`'s levels: the linker of
a spin, in the walk `W` reads. -/
theorem aw_other {IPI : Nat} {s : Sys (n + n)} {m : Sent n} {L : Lists (n + n)} {i t : Fin n}
    {a : Fin (n + n)} (hA : Aw IPI s m L i t a) (ha1 : a ≠ thr t) (ha2 : a ≠ stub t) :
    (Spin s.g t.val (s.cpu (thr t)) ∧ a.val + 2 = (s.cpu (thr t)).l "cur" ∧
      (i.val + 2 ∈ (wT s L t).map Prod.fst ∨ (i.val + 2 ∉ (wS s L t).map Prod.fst ∧
        (s.cpu (stub t)).pc = 0))) ∨
    (Spin s.g t.val (s.cpu (stub t)) ∧ a.val + 2 = (s.cpu (stub t)).l "cur" ∧
      i.val + 2 ∉ (wT s L t).map Prod.fst) := by
  unfold Aw at hA
  split at hA
  · rcases hA with ⟨hs, e⟩ | ⟨_, e⟩
    · exact Or.inl ⟨hs, e, Or.inl (by assumption)⟩
    · exact absurd e ha1
  split at hA
  · rcases hA with ⟨hs, e⟩ | ⟨_, e⟩
    · exact Or.inr ⟨hs, e, by assumption⟩
    · exact absurd e ha2
  rename_i c1 c2
  split at hA
  · rcases hA with ⟨hs, e⟩ | ⟨_, e⟩
    · exact Or.inr ⟨hs, e, c1⟩
    · exact absurd e ha2
  rename_i c3
  split at hA
  · rcases hA with ⟨hs, e⟩ | ⟨_, e⟩
    · exact Or.inl ⟨hs, e, Or.inr ⟨c2, by simpa using c3⟩⟩
    · exact absurd e ha1
  split at hA
  · exact absurd hA ha2
  · exact absurd hA ha1

/-- **Another agent's step**: no rise, and the awaited linker's lowers. -/
theorem W_other (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) {i t : Fin n}
    (hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51) (ho : Owes s L i t)
    (a : Fin (n + n)) (v : Nat) (ha1 : a ≠ thr t) (ha2 : a ≠ stub t)
    (hok : (arrive IPI : Pace (n + n) (Sent n)).ok m s a v)
    (hnx : (arrive IPI : Pace (n + n) (Sent n)).next m s a v m') :
    W IPI (Model.step prog s a v) m' (Lstep s a L) i t ≤ W IPI s m L i t ∧
    (Aw IPI s m L i t a → W IPI (Model.step prog s a v) m' (Lstep s a L) i t < W IPI s m L i t) := by
  have h := ireach_of hr
  have hR := h.reach
  have hI := inv2 hn hR
  have hL' := lists_step_irq hn h hL a v
  have e1 : (Model.step prog s a v).cpu (thr t) = s.cpu (thr t) := step_other _ _ _ _ (Ne.symm ha1)
  have e2 : (Model.step prog s a v).cpu (stub t) = s.cpu (stub t) := step_other _ _ _ _ (Ne.symm ha2)
  -- the linker of a spin is at its link store, so it pushes nothing
  have hlink : Aw IPI s m L i t a → (s.cpu a).pc = 23 ∧ (s.cpu a).l "r" * 4096 + (s.cpu a).l "t" =
      ((s.cpu a).l "r") * 4096 + t.val ∧ ∃ d, (d = thr t ∨ d = stub t) ∧ Spin s.g t.val (s.cpu d) ∧
      a.val + 2 = (s.cpu d).l "cur" ∧ (s.cpu a).l "r" = (s.cpu d).l "cur" ∧ (s.cpu a).l "t" = t.val ∧
      (s.cpu a).l "old" ≠ 1 := by
    intro hA
    have key : ∀ d, (d = thr t ∨ d = stub t) → Spin s.g t.val (s.cpu d) →
        a.val + 2 = (s.cpu d).l "cur" → (s.cpu a).pc = 23 ∧ (s.cpu a).l "r" = (s.cpu d).l "cur" ∧
          (s.cpu a).l "t" = t.val ∧ (s.cpu a).l "old" ≠ 1 := by
      intro d hd hs e
      have hm := lv_m hn h t d hd (by have := hs.1; omega)
      obtain ⟨i', e', h1, h2, h3, h4⟩ := pending_has_linker hn hR d ⟨by have := hs.1; omega,
        by have := hs.2.1; omega⟩ (by rw [hm]; exact hs.2.2.2)
      have : i' = a := Fin.ext (by omega)
      subst this
      exact ⟨h1, h2, by rw [h3, hm], h4⟩
    rcases aw_other hA ha1 ha2 with ⟨hs, e, _⟩ | ⟨hs, e, _⟩
    · obtain ⟨k1, k2, k3, k4⟩ := key _ (Or.inl rfl) hs e
      exact ⟨k1, by rw [k3], _, Or.inl rfl, hs, e, k2, k3, k4⟩
    · obtain ⟨k1, k2, k3, k4⟩ := key _ (Or.inr rfl) hs e
      exact ⟨k1, by rw [k3], _, Or.inr rfl, hs, e, k2, k3, k4⟩
  -- the links of `t`'s requests only clear
  have hPL : ∀ D : List Nat, (∀ x ∈ D, L.on (oldS s) x t.val) → PendLe (Model.step prog s a v).g s.g t.val D := by
    intro D hD x hx h1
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
      refine hL.memP x t.val a (hD x hx) ⟨?_, ?_, ?_, ?_⟩
      · rw [oldS_pc]; simp [new2old, hp21]
      · rw [oldS_pc]; simp [new2old, hp21]
      · rw [oldS_l]; exact hx1.symm
      · rw [oldS_l]; exact ht1.symm
  have hPT := hPL (L.LD (thr t)) fun x hx => ld_on hn h hL t _ (Or.inl rfl) hx
  have hPS := hPL (L.LD (stub t)) fun x hx => ld_on hn h hL t _ (Or.inr rfl) hx
  have hPH := hPL (L.LH t.val) fun x hx => Or.inl hx
  have hT : WLe (wT (Model.step prog s a v) (Lstep s a L) t) (wT s L t) := by
    unfold wT; rw [e1, LD_step _ _ _ _ (Ne.symm ha1)]
    exact wl_le (fun h1 h2 h0 => ld_cons hL _ ⟨h1, h2⟩ h0) hPT
  have hS : WLe (wS (Model.step prog s a v) (Lstep s a L) t) (wS s L t) := by
    unfold wS; rw [e2, LD_step _ _ _ _ (Ne.symm ha2)]
    exact wl_le (fun h1 h2 h0 => ld_cons hL _ ⟨h1, h2⟩ h0) hPS
  rcases LH_step s a L t.val with hH | ⟨hp22, htt⟩ | ⟨hp34, hmt⟩
  · have hclk : i.val + 2 ∈ L.LH t.val → (s.cpu (stub t)).pc = 0 → (m t).getD 0 ≤ (m' t).getD 0 :=
      fun hr hsp => clk_mono hnx t ⟨head_ne hL hr, hsp⟩
        ⟨head_ne hL' (by rw [hH]; exact hr), by rw [e2]; exact hsp⟩
    obtain ⟨f1, f2⟩ := W_frame IPI ho e1 e2 hT hS hH hPH hclk
    refine ⟨f1, fun hA => f2 ?_⟩
    obtain ⟨k1, _, d, hd, hs, e, k2, k3, k4⟩ := hlink hA
    have hc' : (Model.step prog s a v).g "next" ((s.cpu d).l "cur" * 4096 + t.val) ≠ 1 := by
      step_simp k1 prog_eq; simp [Store.set_def, k2, k3, k4]
    have h0 : (s.cpu d).l "cur" ≠ 0 := by omega
    rcases aw_other hA ha1 ha2 with ⟨hsT, eT, hb⟩ | ⟨hsS, eS, hb⟩
    · left
      refine ⟨?_, ?_⟩
      · unfold wT; rw [e1, LD_step _ _ _ _ (Ne.symm ha1)]
        have : (s.cpu d).l "cur" = (s.cpu (thr t)).l "cur" := by omega
        rw [this] at hc'
        exact wl_lt_spin hPT hsT (by omega) hc'
      · rcases hb with hb | ⟨hb1, hb2⟩
        · exact Or.inl hb
        · have hq := hsT.1; have hq2 := hsT.2.1
          have ht := (h.thrAt t).1
          refine Or.inr ⟨hb1, hb2, ?_, ?_, by omega⟩ <;>
            (revert hq hq2; simp only [dq]; (repeat' split) <;> omega)
    · right
      refine ⟨?_, hb, ?_⟩
      · unfold wS; rw [e2, LD_step _ _ _ _ (Ne.symm ha2)]
        have : (s.cpu d).l "cur" = (s.cpu (stub t)).l "cur" := by omega
        rw [this] at hc'
        exact wl_lt_spin hPS hsS (by omega) hc'
      · by_cases hw : i.val + 2 ∈ (wS s L t).map Prod.fst
        · exact Or.inl hw
        · have hq := hsS.1; have hq2 := hsS.2.1
          have hst := h.stubAt t
          simp only [StubAt] at hst
          right
          refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩ <;>
            (revert hq hq2; simp only [dq]; (repeat' split) <;> omega)
  · have hc : (s.cpu (stub t)).pc = 0 → busy s t → busy (Model.step prog s a v) t →
        (m t).getD 0 ≤ (m' t).getD 0 := fun _ hb hb' => clk_mono hnx t hb hb'
    refine ⟨W_push hn h hL hi ho a v hok.1 ha1 ha2 hp22 htt hc, fun hA => ?_⟩
    have := (hlink hA).1; omega
  · exfalso
    rcases thr_or_stub a with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have ht := (h.thrAt j).1
      have hm := (h.mb hn j).1 (by omega) (by omega)
      exact ha1 (by rw [show j = t from Fin.ext (by omega)])
    · have hst := h.stubAt j
      simp only [StubAt] at hst
      have hm := (h.mb hn j).2 (by omega) (by omega)
      exact ha2 (by rw [show j = t from Fin.ext (by omega)])

end CaseA

/-! ### A target's own levels -/

section Own
variable {n : Nat} {IPI : Nat}

/-- Once its issuer waits (pc 30 on), a request on a mailbox has its
link stored: a pending link has its linker at pc 23, and the request's
linker is its issuer. -/
theorem link_stored (hn : n + n ≤ 4096) {s : Sys (n + n)} (h : IReach masked s) {L : Lists (n + n)}
    (hL : ListsOK (oldS s) L) {i : Fin n} (hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51)
    {t : Nat} (hon : L.on (oldS s) (i.val + 2) t) : s.g "next" ((i.val + 2) * 4096 + t) ≠ 1 := by
  have hI := inv2 hn h.reach
  have hsucc : ∃ b, Succ (oldS s) t (i.val + 2) b := by
    rcases hon with hx | ⟨c, hc, hx⟩
    · exact (hL.chH t).succ_of_mem hx
    · have := (hL.chD c).succ_of_mem hx; rw [hc] at this; exact this
  obtain ⟨b, hb⟩ := hsucc
  rcases hb with ⟨hne, _⟩ | ⟨_, c, hp, hr, _, _⟩
  · rw [oldS_g] at hne; exact hne
  · exfalso
    have hself := (hI.ini c).self (by rw [hp]; omega)
    rw [hI.ids c, hr] at hself
    have : c = thr i := Fin.ext (by simp [thr]; omega)
    subst this
    rw [oldS_pc, new2old_eq _ 23 (by omega)] at hp
    omega

/-- A step that leaves `r` on the mailbox, out of both walks, lowers
`W` with the front. -/
theorem W_front {s s' : Sys (n + n)} {m m' : Sent n} {L L' : Lists (n + n)} {i t : Fin n}
    (c1 : i.val + 2 ∉ (wT s L t).map Prod.fst) (c2 : i.val + 2 ∉ (wS s L t).map Prod.fst)
    (c1' : i.val + 2 ∉ (wT s' L' t).map Prod.fst) (c2' : i.val + 2 ∉ (wS s' L' t).map Prod.fst)
    (hH : L'.LH t.val = L.LH t.val) (hP : PendLe s'.g s.g t.val (L.LH t.val))
    (hf : frontT IPI s' m' L' t ≤ frontT IPI s m L t) :
    W IPI s' m' L' i t ≤ W IPI s m L i t ∧
      (frontT IPI s' m' L' t < frontT IPI s m L t → W IPI s' m' L' i t < W IPI s m L i t) := by
  have := sum_pre_le (r := i.val + 2) hP
  unfold W; simp only [c1, c2, c1', c2', ite_false, hH]
  exact ⟨by omega, fun h => by omega⟩

/-- A holder's own step moves its walk by `WStep`. -/
theorem W_hold {s s' : Sys (n + n)} {m m' : Sent n} {L L' : Lists (n + n)} {i t : Fin n} {sp : Prop}
    (hT : (i.val + 2 ∈ (wT s L t).map Prod.fst ∧ WStep (wT s L t) (wT s' L' t) sp) ∨
      (i.val + 2 ∉ (wT s L t).map Prod.fst ∧ i.val + 2 ∉ (wT s' L' t).map Prod.fst ∧
        i.val + 2 ∈ (wS s L t).map Prod.fst ∧ WStep (wS s L t) (wS s' L' t) sp))
    (hin : (i.val + 2 ∈ (wT s L t).map Prod.fst → i.val + 2 ∈ (wT s' L' t).map Prod.fst) ∧
      (i.val + 2 ∈ (wS s L t).map Prod.fst → i.val + 2 ∈ (wS s' L' t).map Prod.fst)) :
    W IPI s' m' L' i t < W IPI s m L i t ∨ (W IPI s' m' L' i t = W IPI s m L i t ∧ sp) := by
  rcases hT with ⟨h1, hw⟩ | ⟨h1, h1', h2, hw⟩
  · have h1' := hin.1 h1
    unfold W; simp only [h1, h1', ite_true]
    rcases hw.to_lt (by omega) h1' with h | ⟨e, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨by rw [e], hs⟩
  · have h2' := hin.2 h2
    unfold W; simp only [h1, h1', h2, h2', ite_true, ite_false]
    rcases hw.to_lt (by omega) h2' with h | ⟨e, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨by rw [e], hs⟩

theorem wl_out {g : Store} {t : Nat} {c : Cpu} {D : List Nat} (hq : dq c < 35) : wl g t c D = [] :=
  wl_nil (by omega) ⟨by omega, by omega, by omega⟩

theorem front_mid (IPI : Nat) {p : Nat} (x : Nat) (h1 : 35 ≤ p) (h2 : p ≤ 49) :
    front IPI p x = front IPI 35 x := by
  simp [front, show ¬ p = 34 from by omega, show ¬ (21 ≤ p ∧ p ≤ 24) from by omega]

theorem front_le0 (IPI : Nat) {p : Nat} (hp : ¬ masked p) (x : Nat) : front IPI p x ≤ front IPI 0 0 := by
  unfold masked at hp
  simp only [front, show ¬ p = 34 from by omega, show ¬ (21 ≤ p ∧ p ≤ 24) from by omega,
    show ¬ ((0 : Nat) = 34) from by omega, show ¬ (21 ≤ 0 ∧ 0 ≤ 24) from by omega, and_self,
    ↓reduceIte, PW, ARRIVE]
  split <;> split <;> omega

set_option maxHeartbeats 2000000 in
/-- A walk's step stays in the walk or leaves at its exit. -/
theorem walk_pc {s : Sys (n + n)} (d : Fin (n + n)) (v : Nat) :
    ((35 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 47) →
      35 ≤ ((Model.step prog s d v).cpu d).pc ∧ ((Model.step prog s d v).cpu d).pc ≤ 48) ∧
    ((56 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 68) →
      56 ≤ ((Model.step prog s d v).cpu d).pc ∧ ((Model.step prog s d v).cpu d).pc ≤ 69) := by
  constructor <;> intro hq
  · pc_cases (s.cpu d).pc : 35 .. 48 with hp
    all_goals first
      | omega
      | (step_simp hp prog_eq; simp [upd_apply]; done)
      | (step_simp hp prog_eq; simp [upd_apply]; split <;> simp)
  · pc_cases (s.cpu d).pc : 56 .. 69 with hp
    all_goals first
      | omega
      | (step_simp hp prog_eq; simp [upd_apply]; done)
      | (step_simp hp prog_eq; simp [upd_apply]; split <;> simp)

variable {m m' : Sent n} {s : Sys (n + n)} {L : Lists (n + n)}

/-- A level spinning on its link holds another CPU's request. -/
theorem spin_other (hn : n + n ≤ 4096) (h : IReach masked s) (hL : ListsOK (oldS s) L) {t : Fin n}
    {d : Fin (n + n)} (hd : d = thr t ∨ d = stub t) (hs : Spin s.g t.val (s.cpu d)) :
    ∃ j : Fin n, (s.cpu d).l "cur" = j.val + 2 ∧ j ≠ t := by
  have hq1 := hs.1; have hq2 := hs.2.1
  have hI := inv2 hn h.reach
  have h0 : (s.cpu d).l "cur" ≠ 0 := by
    have := (hI.drn d).cur0; rw [odq_eq s d (by omega), oldS_l] at this
    exact this ⟨by omega, by omega⟩
  have hD := ld_cons hL d ⟨by omega, by omega⟩ h0
  exact ld_mem hn h hL t d hd (by rw [hD]; exact List.mem_cons_self)

/-- Res names the level itself only when it does not spin. -/
theorem res_self (hn : n + n ≤ 4096) (h : IReach masked s) (hL : ListsOK (oldS s) L) {t : Fin n}
    {d : Fin (n + n)} (hd : d = thr t ∨ d = stub t) (hr : Res s t d d) : ¬ Spin s.g t.val (s.cpu d) := by
  rcases hr with ⟨hs, e⟩ | ⟨hs, _⟩
  · obtain ⟨j, ej, hjt⟩ := spin_other hn h hL hd hs
    exfalso
    rcases hd with rfl | rfl
    · exact hjt (Fin.ext (by have : (thr t).val = t.val := rfl; omega))
    · have : (stub t).val = n + t.val := rfl
      have := j.isLt; omega
  · exact hs

/-- A thread level counting or pushing does not target its own mailbox. -/
theorem own_t (hn : n + n ≤ 4096) (h : IReach masked s) (t : Fin n)
    (hp : 19 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 22) :
    (s.cpu (thr t)).l "t" ≠ t.val ∧ (s.cpu (thr t)).l "t" < 4096 := by
  have hR := h.reach
  have hI := inv2 hn hR
  have hini := hI.ini (thr t)
  have ho := (own_reach hn (reach_oldS hR)).owe ⟨t.val, by omega⟩
  have h1 := hini.owe1 (by rw [oldS_pc]; simp only [new2old]; split <;> omega)
  have h2 := hini.onl (by rw [oldS_pc]; simp only [new2old]; split <;> omega)
  have h3 := hini.tlt (by rw [oldS_pc]; simp only [new2old]; split <;> omega)
  rw [oldS_g, oldS_id, ids2 hn hR, oldS_l] at h1
  rw [oldS_l] at h2; rw [oldS_l, oldS_l] at h3
  rw [oldS_g] at ho
  refine ⟨fun e => ho ?_, by omega⟩
  rw [e] at h1; simpa [thr] using h1

/-- The exchange of a drain of `t`'s mailbox takes its list as the
drain's chain: the walk is the list's. -/
theorem take_wl {g g' : Store} {t : Nat} {c' : Cpu} {D : List Nat} (hg : ∀ x, g' "next" x = g "next" x)
    (hq : dq c' = 35) (h0 : c'.l "cur" ≠ 0) (hD : D = c'.l "cur" :: D.tail) :
    wl g' t c' D = fl g t D := by
  rw [wl_in ⟨by omega, by omega, h0⟩, fl_congr hg, part_congr hg, hq]
  conv => rhs; rw [hD]
  simp [fl, part, full]

theorem W_thr (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) {i t : Fin n}
    (hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51) (ho : Owes s L i t) (v : Nat)
    (hok : (arrive IPI : Pace (n + n) (Sent n)).ok m s (thr t) v)
    (hnx : (arrive IPI : Pace (n + n) (Sent n)).next m s (thr t) v m')
    (ho' : Owes (Model.step prog s (thr t) v) (Lstep s (thr t) L) i t) :
    W IPI (Model.step prog s (thr t) v) m' (Lstep s (thr t) L) i t ≤ W IPI s m L i t ∧
    (Aw IPI s m L i t (thr t) →
      W IPI (Model.step prog s (thr t) v) m' (Lstep s (thr t) L) i t < W IPI s m L i t) := by
  have h := ireach_of hr
  have hR := h.reach
  have hL' := lists_step_irq hn h hL (thr t) v
  have hsp : (s.cpu (stub t)).pc = 0 := by
    rcases hok.1 with ⟨c', e, h0, _⟩ | ⟨c', e, _⟩
    · have := thr_inj e; subst this; exact h0
    · exact absurd e (thr_ne_stub t c')
  have e2 : (Model.step prog s (thr t) v).cpu (stub t) = s.cpu (stub t) :=
    step_other _ _ _ _ (fun e => thr_ne_stub t t e.symm)
  have hwS : wS s L t = [] := by unfold wS; exact wl_out (by simp [dq, hsp])
  have hwS' : wS (Model.step prog s (thr t) v) (Lstep s (thr t) L) t = [] := by
    unfold wS; rw [e2]; exact wl_out (by simp [dq, hsp])
  have ht := (h.thrAt t).1
  by_cases c1 : i.val + 2 ∈ (wT s L t).map Prod.fst
  · -- the thread level holds `r`
    have hq : 35 ≤ dq (s.cpu (thr t)) := Classical.byContradiction fun hq => by
      unfold wT at c1; rw [wl_out (by omega)] at c1; simp at c1
    obtain ⟨_, _, hws⟩ := walk_step hn h hL t (thr t) (Or.inl rfl) hq v
    have hp : 35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 47 := by
      revert hq; simp only [dq]; (repeat' split) <;> omega
    have hLH := (Lstep_walk (s := s) (L := L) (d := thr t) ⟨by omega, by omega, by omega⟩).1
    have hnot : i.val + 2 ∉ L.LH t.val := fun hx => by
      rcases lv_wl_mem hL (thr t) c1 with e | hx' | ⟨h45, e⟩
      · omega
      · exact lh_ld hn h hL t _ (Or.inl rfl) hx hx'
      · exact (ack45 hn h hL t _ (Or.inl rfl) h45).1 (by rw [← e]; exact Or.inl hx)
    rcases hws with hw | ⟨he, _⟩
    · have hT' : i.val + 2 ∈ (wT (Model.step prog s (thr t) v) (Lstep s (thr t) L) t).map Prod.fst := by
        rcases ho' with h1 | h1 | h1
        · exact h1
        · rw [hwS'] at h1; simp at h1
        · rw [hLH] at h1; exact absurd h1 hnot
      have := W_hold (IPI := IPI) (m := m) (m' := m') (Or.inl ⟨c1, hw⟩)
        ⟨fun _ => hT', fun hh => by rw [hwS] at hh; simp at hh⟩
      refine ⟨by rcases this with h1 | ⟨h1, _⟩ <;> omega, fun hA => ?_⟩
      unfold Aw at hA; simp only [c1, ite_true] at hA
      have hns := res_self hn h hL (Or.inl rfl) hA
      rcases this with h1 | ⟨_, hs⟩
      · exact h1
      · exact absurd hs hns
    · unfold wT at c1; rw [he] at c1; simp at c1
  · -- `r` on the mailbox
    have c2 : i.val + 2 ∉ (wS s L t).map Prod.fst := by rw [hwS]; simp
    have hrL : i.val + 2 ∈ L.LH t.val := by
      rcases ho with h1 | h1 | h1
      · exact absurd h1 c1
      · exact absurd h1 c2
      · exact h1
    have hb : busy s t := ⟨head_ne hL hrL, hsp⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (busy_sent hr t hb)
    have hclk : busy (Model.step prog s (thr t) v) t → ∃ x', m' t = some x' ∧ x < x' := fun hb' => by
      obtain ⟨x', h1, _, h3⟩ := (hnx t hb').1 x hb hx
      exact ⟨x', h1, h3 rfl⟩
    have c2' : i.val + 2 ∉ (wS (Model.step prog s (thr t) v) (Lstep s (thr t) L) t).map Prod.fst := by
      rw [hwS']; simp
    have hfr : frontT IPI s m L t = if 35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 48 then
        walkAll (s.cpu (thr t)) (wT s L t) + front IPI (s.cpu (thr t)).pc x
        else front IPI (s.cpu (thr t)).pc x := by
      simp [frontT, hsp, hx]
    have hfr' : frontT IPI (Model.step prog s (thr t) v) m' (Lstep s (thr t) L) t =
        if 35 ≤ ((Model.step prog s (thr t) v).cpu (thr t)).pc ∧
            ((Model.step prog s (thr t) v).cpu (thr t)).pc ≤ 48 then
          walkAll ((Model.step prog s (thr t) v).cpu (thr t)) (wT (Model.step prog s (thr t) v) (Lstep s (thr t) L) t) +
            front IPI ((Model.step prog s (thr t) v).cpu (thr t)).pc ((m' t).getD 0)
        else front IPI ((Model.step prog s (thr t) v).cpu (thr t)).pc ((m' t).getD 0) := by
      simp [frontT, e2, hsp]
    have hfull : full s.g t.val (i.val + 2) = 10 := by
      simp [full, link_stored hn h hL hi (Or.inl hrL)]
    by_cases h34 : (s.cpu (thr t)).pc = 34
    · -- the take: `r` goes with the list into the thread level's chain
      have hm := (h.mb hn t).1 (by omega) (by omega)
      have hh0 := head_ne hL hrL
      have hD : L.LH t.val = s.g "head" t.val :: (L.LH t.val).tail := by
        have hc := hL.chH t.val; rw [oldS_g] at hc
        obtain ⟨_, L'', e, _, _⟩ := hc.uncons hh0; rw [e]; rfl
      have hLd : (Lstep s (thr t) L).LD (thr t) = L.LH t.val := by simp [Lstep, h34, ltake, hm]
      have f1 : ((Model.step prog s (thr t) v).cpu (thr t)).pc = 35 := by
        step_simp h34 prog_eq; simp [upd_apply]
      have f2 : ((Model.step prog s (thr t) v).cpu (thr t)).l "cur" = s.g "head" t.val := by
        step_simp h34 prog_eq; simp [upd_apply, hm]
      have f3 : ∀ y, (Model.step prog s (thr t) v).g "next" y = s.g "next" y := by
        intro y; step_simp h34 prog_eq; simp [Store.set_def]
      have hwT' : wT (Model.step prog s (thr t) v) (Lstep s (thr t) L) t = fl s.g t.val (L.LH t.val) := by
        unfold wT; rw [hLd]
        exact take_wl f3 (by simp [dq, f1]) (by rw [f2]; exact hh0) (by rw [f2]; exact hD)
      have hin : i.val + 2 ∈ (wT (Model.step prog s (thr t) v) (Lstep s (thr t) L) t).map Prod.fst := by
        rw [hwT', mem_fl]; exact hrL
      have hW' : W IPI (Model.step prog s (thr t) v) m' (Lstep s (thr t) L) i t =
          ((pre (i.val + 2) (L.LH t.val)).map (full s.g t.val)).sum + 8 := by
        unfold W; simp only [hin, ite_true]; rw [hwT', wto_fl _ _ _ _ hrL, hfull]
      have hW : W IPI s m L i t = 1 + ((pre (i.val + 2) (L.LH t.val)).map (full s.g t.val)).sum +
          H * (n - 2 - (pre (i.val + 2) (L.LH t.val)).length) + OWN := by
        unfold W; simp only [c1, c2, ite_false, hfr, h34]; simp [front]
      rw [hW', hW]; unfold OWN; exact ⟨by omega, fun _ => by omega⟩
    by_cases hw : 35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 47
    · -- a walk of a chain taken before `r`
      have hq : 35 ≤ dq (s.cpu (thr t)) := by simp only [dq]; split <;> omega
      have hq0 : dq (s.cpu (thr t)) ≠ 0 := by omega
      obtain ⟨hgn, hgh, hws⟩ := walk_step hn h hL t (thr t) (Or.inl rfl) hq v
      have hLH := (Lstep_walk (s := s) (L := L) (d := thr t) ⟨by omega, by omega, by omega⟩).1
      have hpc' := (walk_pc (s := s) (thr t) v).1 hw
      have c1' : i.val + 2 ∉ (wT (Model.step prog s (thr t) v) (Lstep s (thr t) L) t).map Prod.fst := by
        intro hx
        rcases hws with hw' | ⟨_, hd0⟩
        · exact c1 (hw'.mem (by omega) hx)
        · unfold wT at hx; rw [wl_out (by omega)] at hx; simp at hx
      have hP : PendLe (Model.step prog s (thr t) v).g s.g t.val (L.LH t.val) :=
        fun y _ h1 => by rw [hgn] at h1; exact h1
      obtain ⟨x', hx', hlt⟩ := hclk ⟨by rw [hgh]; exact head_ne hL hrL, by rw [e2]; exact hsp⟩
      have hfa : front IPI ((Model.step prog s (thr t) v).cpu (thr t)).pc x' ≤
          front IPI (s.cpu (thr t)).pc x := by
        rw [front_mid IPI x' hpc'.1 (by omega), front_mid IPI x hw.1 (by omega)]
        exact front_anti IPI 35 (Nat.le_of_lt hlt)
      have key : walkAll ((Model.step prog s (thr t) v).cpu (thr t))
            (wT (Model.step prog s (thr t) v) (Lstep s (thr t) L) t) ≤ walkAll (s.cpu (thr t)) (wT s L t) ∧
          (¬ Spin s.g t.val (s.cpu (thr t)) → walkAll ((Model.step prog s (thr t) v).cpu (thr t))
            (wT (Model.step prog s (thr t) v) (Lstep s (thr t) L) t) < walkAll (s.cpu (thr t)) (wT s L t)) := by
        unfold wT; unfold walkAll; simp only [hq0, ite_false]
        rcases hws with hw' | ⟨he, hd0⟩
        · rcases hw'.sum_lt with hl | ⟨he, hs⟩
          · constructor <;> (try intro) <;> split <;> omega
          · rw [he]; exact ⟨by split <;> omega, fun hns => absurd hs hns⟩
        · rw [he, hd0]; simp
      have hf : frontT IPI (Model.step prog s (thr t) v) m' (Lstep s (thr t) L) t ≤ frontT IPI s m L t ∧
          (¬ Spin s.g t.val (s.cpu (thr t)) →
            frontT IPI (Model.step prog s (thr t) v) m' (Lstep s (thr t) L) t < frontT IPI s m L t) := by
        rw [hfr, hfr', hx']; simp only [hpc', hw, and_self, ite_true, Option.getD_some,
          show 35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 48 from ⟨hw.1, by omega⟩]
        exact ⟨by omega, fun hns => by have := key.2 hns; omega⟩
      obtain ⟨w1, w2⟩ := W_front (m := m) c1 c2 c1' c2' (congrFun hLH _) hP hf.1
      refine ⟨w1, fun hA => w2 (hf.2 ?_)⟩
      unfold Aw at hA
      simp only [c1, c2, ite_false, hsp, ne_eq, not_true_eq_false,
        show masked (s.cpu (thr t)).pc from Or.inr ⟨by omega, by omega⟩, ite_true] at hA
      exact res_self hn h hL (Or.inl rfl) hA
    by_cases h48 : (s.cpu (thr t)).pc = 48
    · -- the poll's end
      have f1 : ((Model.step prog s (thr t) v).cpu (thr t)).pc = 49 := by
        step_simp h48 prog_eq; simp [upd_apply]
      have f3 : (Model.step prog s (thr t) v).g = s.g := by step_simp h48 prog_eq
      have hLH : (Lstep s (thr t) L).LH = L.LH := by rw [Lstep_same (by omega)]
      have c1' : i.val + 2 ∉ (wT (Model.step prog s (thr t) v) (Lstep s (thr t) L) t).map Prod.fst := by
        unfold wT; rw [wl_out (by simp [dq, f1])]; simp
      obtain ⟨x', hx', hlt⟩ := hclk ⟨by rw [f3]; exact head_ne hL hrL, by rw [e2]; exact hsp⟩
      have hf : frontT IPI (Model.step prog s (thr t) v) m' (Lstep s (thr t) L) t < frontT IPI s m L t := by
        rw [hfr, hfr', hx', f1]
        simp only [h48, show ¬ (35 ≤ 49 ∧ 49 ≤ 48) from by omega, show (35 ≤ 48 ∧ 48 ≤ 48) from by omega,
          ite_true, ite_false, Option.getD_some, walkAll, show dq (s.cpu (thr t)) = 0 from by simp [dq, h48],
          and_self]
        rw [front_mid IPI x' (by omega) (by omega), front_mid IPI x (by omega) (by omega)]
        have := front_anti IPI 35 (Nat.le_of_lt hlt); omega
      obtain ⟨w1, w2⟩ := W_front (m := m) c1 c2 c1' c2' (congrFun hLH _)
        (fun y _ h1 => by rw [f3] at h1; exact h1) (Nat.le_of_lt hf)
      exact ⟨w1, fun _ => w2 hf⟩
    · -- elsewhere: the arrival's front, as xcall2_bound.lean's `front_thr`
      have hout : ¬ (35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 48) := by omega
      have htn := tnext_step (s := s) (thr t) v (by omega)
      have hout' : ¬ (35 ≤ ((Model.step prog s (thr t) v).cpu (thr t)).pc ∧
          ((Model.step prog s (thr t) v).cpu (thr t)).pc ≤ 48) := fun hh => by
        have := htn.2.2.2.2.2.2.2 hh.1 hh.2; omega
      have h' : IReach masked (Model.step prog s (thr t) v) := h.next _ v hok.1
      have ht' := (h'.thrAt t).1
      have c1' : i.val + 2 ∉ (wT (Model.step prog s (thr t) v) (Lstep s (thr t) L) t).map Prod.fst := by
        unfold wT; rw [wl_out (by simp only [dq]; (repeat' split) <;> omega)]; simp
      have hLH : (Lstep s (thr t) L).LH t.val = L.LH t.val := by
        rcases LH_step s (thr t) L t.val with e | ⟨hp22, htt⟩ | ⟨hp34, _⟩
        · exact e
        · exact absurd htt (own_t hn h t (by omega)).1
        · omega
      have hP : PendLe (Model.step prog s (thr t) v).g s.g t.val (L.LH t.val) := by
        intro y _ h1
        rcases next_one hn hR (thr t) v _ h1 with h2 | ⟨hp21, hslot⟩
        · exact h2
        · obtain ⟨o1, o2⟩ := own_t hn h t (by omega)
          exfalso; omega
      obtain ⟨x', hx', hlt⟩ := hclk ⟨head_ne hL' (by rw [hLH]; exact hrL), by rw [e2]; exact hsp⟩
      have hun : ¬ masked (s.cpu (thr t)).pc → x < IPI := fun hm =>
        Classical.byContradiction fun hge => hm (hok.2.1 t rfl x hx (by omega) hb)
      have hf : frontT IPI (Model.step prog s (thr t) v) m' (Lstep s (thr t) L) t < frontT IPI s m L t := by
        rw [hfr, hfr', hx']; simp only [hout, hout', ite_false, Option.getD_some]
        exact front_thr htn hlt hout hout' hun
      obtain ⟨w1, w2⟩ := W_front (m := m) c1 c2 c1' c2' hLH hP (Nat.le_of_lt hf)
      exact ⟨w1, fun _ => w2 hf⟩

theorem W_stub (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) {i t : Fin n}
    (hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51) (ho : Owes s L i t) (v : Nat)
    (hok : (arrive IPI : Pace (n + n) (Sent n)).ok m s (stub t) v)
    (ho' : Owes (Model.step prog s (stub t) v) (Lstep s (stub t) L) i t) :
    W IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) i t ≤ W IPI s m L i t ∧
    (Aw IPI s m L i t (stub t) →
      W IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) i t < W IPI s m L i t) := by
  have h := ireach_of hr
  have hR := h.reach
  have hL' := lists_step_irq hn h hL (stub t) v
  obtain ⟨hv0, hv1, hv54⟩ : ((s.cpu (stub t)).pc = 0 → ¬ masked (s.cpu (thr t)).pc) ∧
      ((s.cpu (stub t)).pc = 1 → v = 1) ∧ ((s.cpu (stub t)).pc = 54 → v = t.val) := by
    rcases hok.1 with ⟨c', e, _⟩ | ⟨c', e, h0, h1, h54⟩
    · exact absurd e.symm (thr_ne_stub c' t)
    · have := stub_inj e; subst this; exact ⟨h0, h1, h54⟩
  have e1 : (Model.step prog s (stub t) v).cpu (thr t) = s.cpu (thr t) :=
    step_other _ _ _ _ (thr_ne_stub t t)
  have hum : ¬ masked (s.cpu (thr t)).pc := by
    by_cases h0 : (s.cpu (stub t)).pc = 0
    · exact hv0 h0
    · exact h.unmasked t h0
  have ht := (h.thrAt t).1
  have hst := h.stubAt t
  have hdT : dq (s.cpu (thr t)) < 35 := by
    unfold masked at hum; simp only [dq]; (repeat' split) <;> omega
  have hwT : wT s L t = [] := by unfold wT; exact wl_out hdT
  have hwT' : wT (Model.step prog s (stub t) v) (Lstep s (stub t) L) t = [] := by
    unfold wT; rw [e1]; exact wl_out hdT
  have c1 : i.val + 2 ∉ (wT s L t).map Prod.fst := by rw [hwT]; simp
  have c1' : i.val + 2 ∉ (wT (Model.step prog s (stub t) v) (Lstep s (stub t) L) t).map Prod.fst := by
    rw [hwT']; simp
  have hout : ¬ (35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 48) := by unfold masked at hum; omega
  have hP : PendLe (Model.step prog s (stub t) v).g s.g t.val (L.LH t.val) := by
    intro y _ h1
    rcases next_one hn hR (stub t) v _ h1 with h2 | ⟨hp21, _⟩
    · exact h2
    · simp only [StubAt] at hst; omega
  have hfull : full s.g t.val (i.val + 2) = 10 ∨ i.val + 2 ∉ L.LH t.val := by
    by_cases hx : i.val + 2 ∈ L.LH t.val
    · exact Or.inl (by simp [full, link_stored hn h hL hi (Or.inl hx)])
    · exact Or.inr hx
  by_cases c2 : i.val + 2 ∈ (wS s L t).map Prod.fst
  · -- the stub holds `r`
    have hq : 35 ≤ dq (s.cpu (stub t)) := Classical.byContradiction fun hq => by
      unfold wS at c2; rw [wl_out (by omega)] at c2; simp at c2
    obtain ⟨_, _, hws⟩ := walk_step hn h hL t (stub t) (Or.inr rfl) hq v
    have hp : 56 ≤ (s.cpu (stub t)).pc ∧ (s.cpu (stub t)).pc ≤ 68 := by
      simp only [StubAt] at hst; revert hq; simp only [dq]; (repeat' split) <;> omega
    have hLH := (Lstep_walk (s := s) (L := L) (d := stub t) ⟨by omega, by omega, by omega⟩).1
    have hnot : i.val + 2 ∉ L.LH t.val := fun hx => by
      rcases lv_wl_mem hL (stub t) c2 with e | hx' | ⟨h45, e⟩
      · omega
      · exact lh_ld hn h hL t _ (Or.inr rfl) hx hx'
      · exact (ack45 hn h hL t _ (Or.inr rfl) h45).1 (by rw [← e]; exact Or.inl hx)
    rcases hws with hw | ⟨he, _⟩
    · have hS' : i.val + 2 ∈ (wS (Model.step prog s (stub t) v) (Lstep s (stub t) L) t).map Prod.fst := by
        rcases ho' with h1 | h1 | h1
        · exact absurd h1 c1'
        · exact h1
        · rw [hLH] at h1; exact absurd h1 hnot
      have := W_hold (IPI := IPI) (m := m) (m' := m') (Or.inr ⟨c1, c1', c2, hw⟩)
        ⟨fun hh => absurd hh c1, fun _ => hS'⟩
      refine ⟨by rcases this with h1 | ⟨h1, _⟩ <;> omega, fun hA => ?_⟩
      unfold Aw at hA; simp only [c1, c2, ite_true, ite_false] at hA
      have hns := res_self hn h hL (Or.inr rfl) hA
      rcases this with h1 | ⟨_, hs⟩
      · exact h1
      · exact absurd hs hns
    · unfold wS at c2; rw [he] at c2; simp at c2
  · -- `r` on the mailbox
    have hrL : i.val + 2 ∈ L.LH t.val := by
      rcases ho with h1 | h1 | h1
      · exact absurd h1 c1
      · exact absurd h1 c2
      · exact h1
    have hfull' : full s.g t.val (i.val + 2) = 10 := hfull.resolve_right (fun h => h hrL)
    obtain ⟨w0, w1, w2, w54, w55⟩ := stub_way t v hst
    have hfr0 : ∀ (s' : Sys (n + n)) (m'' : Sent n) (L'' : Lists (n + n)), s'.cpu (thr t) = s.cpu (thr t) →
        (s'.cpu (stub t)).pc = 0 → frontT IPI s' m'' L'' t ≤ front IPI 0 0 := by
      intro s' m'' L'' e h0
      simp only [frontT, h0, e, hout, ite_false, show ¬ ((0 : Nat) = 1) from by omega,
        show ¬ ((0 : Nat) = 2) from by omega, show ¬ ((0 : Nat) = 54) from by omega,
        show ¬ ((0 : Nat) = 55) from by omega, ne_eq, not_true_eq_false]
      exact front_le0 IPI hum _
    -- the way in: 0, 1, 2, 54
    have way : ∀ (p p' : Nat), (s.cpu (stub t)).pc = p → ((Model.step prog s (stub t) v).cpu (stub t)).pc = p' →
        (p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 54) → (p' = 1 ∨ p' = 2 ∨ p' = 54 ∨ p' = 55) →
        frontT IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) t < frontT IPI s m L t →
        W IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) i t ≤ W IPI s m L i t ∧
        (Aw IPI s m L i t (stub t) →
          W IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) i t < W IPI s m L i t) := by
      intro p p' hp hp' hpp hpp' hf
      have hLH : (Lstep s (stub t) L).LH t.val = L.LH t.val := by
        rcases LH_step s (stub t) L t.val with e | ⟨h22, _⟩ | ⟨h34, _⟩
        · exact e
        · omega
        · omega
      have c2' : i.val + 2 ∉ (wS (Model.step prog s (stub t) v) (Lstep s (stub t) L) t).map Prod.fst := by
        unfold wS; rw [wl_out (by simp only [dq]; (repeat' split) <;> omega)]; simp
      obtain ⟨u1, u2⟩ := W_front (m := m) c1 c2 c1' c2' hLH hP (Nat.le_of_lt hf)
      exact ⟨u1, fun _ => u2 hf⟩
    simp only [StubAt] at hst
    rcases hst with h0 | h0 | ⟨h0, _⟩ | ⟨h54a, h54b⟩
    · refine way 0 1 h0 (w0 h0) (Or.inl rfl) (Or.inl rfl) ?_
      have := front_unmasked (IPI := IPI) hum ((m t).getD 0)
      simp only [frontT, w0 h0, h0, ite_true, hout, ite_false, show ¬ ((0 : Nat) = 1) from by omega,
        show ¬ ((0 : Nat) = 2) from by omega, show ¬ ((0 : Nat) = 54) from by omega,
        show ¬ ((0 : Nat) = 55) from by omega, ne_eq, not_true_eq_false]
      unfold ARRIVE at this; omega
    · refine way 1 2 h0 (w1 h0) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) ?_
      simp [frontT, w1 h0, h0]
    · refine way 2 54 h0 (w2 h0) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))) ?_
      simp [frontT, w2 h0, h0]
    by_cases h54 : (s.cpu (stub t)).pc = 54
    · refine way 54 55 h54 (w54 h54) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl))) ?_
      simp [frontT, w54 h54, h54]
    by_cases h55 : (s.cpu (stub t)).pc = 55
    · -- the take
      have hm := (h.mb hn t).2 (by omega) (by omega)
      have hh0 := head_ne hL hrL
      have hD : L.LH t.val = s.g "head" t.val :: (L.LH t.val).tail := by
        have hc := hL.chH t.val; rw [oldS_g] at hc
        obtain ⟨_, L'', e, _, _⟩ := hc.uncons hh0; rw [e]; rfl
      have hLd : (Lstep s (stub t) L).LD (stub t) = L.LH t.val := by simp [Lstep, h55, ltake, hm]
      have f1 : ((Model.step prog s (stub t) v).cpu (stub t)).pc = 56 := w55 h55
      have f2 : ((Model.step prog s (stub t) v).cpu (stub t)).l "cur" = s.g "head" t.val := by
        step_simp h55 prog_eq; simp [upd_apply, hm]
      have f3 : ∀ y, (Model.step prog s (stub t) v).g "next" y = s.g "next" y := by
        intro y; step_simp h55 prog_eq; simp [Store.set_def]
      have hwS' : wS (Model.step prog s (stub t) v) (Lstep s (stub t) L) t = fl s.g t.val (L.LH t.val) := by
        unfold wS; rw [hLd]
        exact take_wl f3 (by simp [dq, f1]) (by rw [f2]; exact hh0) (by rw [f2]; exact hD)
      have hin : i.val + 2 ∈ (wS (Model.step prog s (stub t) v) (Lstep s (stub t) L) t).map Prod.fst := by
        rw [hwS', mem_fl]; exact hrL
      have hW' : W IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) i t =
          ((pre (i.val + 2) (L.LH t.val)).map (full s.g t.val)).sum + 8 := by
        unfold W; simp only [c1', hin, ite_true, ite_false]; rw [hwS', wto_fl _ _ _ _ hrL, hfull']
      have hW : W IPI s m L i t = 1 + ((pre (i.val + 2) (L.LH t.val)).map (full s.g t.val)).sum +
          H * (n - 2 - (pre (i.val + 2) (L.LH t.val)).length) + OWN := by
        unfold W; simp only [c1, c2, ite_false]; simp [frontT, h55]
      rw [hW', hW]; unfold OWN; exact ⟨by omega, fun _ => by omega⟩
    have hLH : (Lstep s (stub t) L).LH t.val = L.LH t.val := by
      rcases LH_step s (stub t) L t.val with e | ⟨h22, _⟩ | ⟨h34, _⟩
      · exact e
      · omega
      · omega
    by_cases h69 : (s.cpu (stub t)).pc = 69
    · -- the stub's return
      have f1 : ((Model.step prog s (stub t) v).cpu (stub t)).pc = 0 := by
        step_simp h69 prog_eq; simp [upd_apply]
      have c2' : i.val + 2 ∉ (wS (Model.step prog s (stub t) v) (Lstep s (stub t) L) t).map Prod.fst := by
        unfold wS; rw [wl_out (by simp [dq, f1])]; simp
      have hf : frontT IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) t < frontT IPI s m L t := by
        have := hfr0 _ m' (Lstep s (stub t) L) e1 f1
        have hpre : frontT IPI s m L t = 1 + front IPI 0 0 := by simp [frontT, h69, walkAll, dq]
        omega
      obtain ⟨u1, u2⟩ := W_front (m := m) c1 c2 c1' c2' hLH hP (Nat.le_of_lt hf)
      exact ⟨u1, fun _ => u2 hf⟩
    · -- a walk of a chain taken before `r`
      have hw : 56 ≤ (s.cpu (stub t)).pc ∧ (s.cpu (stub t)).pc ≤ 68 := by omega
      have hq : 35 ≤ dq (s.cpu (stub t)) := by simp only [dq]; (repeat' split) <;> omega
      have hq0 : dq (s.cpu (stub t)) ≠ 0 := by omega
      obtain ⟨_, _, hws⟩ := walk_step hn h hL t (stub t) (Or.inr rfl) hq v
      have hpc' := (walk_pc (s := s) (stub t) v).2 hw
      have c2' : i.val + 2 ∉ (wS (Model.step prog s (stub t) v) (Lstep s (stub t) L) t).map Prod.fst := by
        intro hx
        rcases hws with hw' | ⟨_, hd0⟩
        · exact c2 (hw'.mem (by omega) hx)
        · unfold wS at hx; rw [wl_out (by omega)] at hx; simp at hx
      have key : walkAll ((Model.step prog s (stub t) v).cpu (stub t))
            (wS (Model.step prog s (stub t) v) (Lstep s (stub t) L) t) ≤ walkAll (s.cpu (stub t)) (wS s L t) ∧
          (¬ Spin s.g t.val (s.cpu (stub t)) → walkAll ((Model.step prog s (stub t) v).cpu (stub t))
            (wS (Model.step prog s (stub t) v) (Lstep s (stub t) L) t) < walkAll (s.cpu (stub t)) (wS s L t)) := by
        unfold wS; unfold walkAll; simp only [hq0, ite_false]
        rcases hws with hw' | ⟨he, hd0⟩
        · rcases hw'.sum_lt with hl | ⟨he, hs⟩
          · constructor <;> (try intro) <;> split <;> omega
          · rw [he]; exact ⟨by split <;> omega, fun hns => absurd hs hns⟩
        · rw [he, hd0]; simp
      have hne : ∀ p, 56 ≤ p → p ≤ 69 → ¬ p = 0 ∧ ¬ p = 1 ∧ ¬ p = 2 ∧ ¬ p = 54 ∧ ¬ p = 55 :=
        fun p h1 h2 => ⟨by omega, by omega, by omega, by omega, by omega⟩
      have hf : frontT IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) t ≤ frontT IPI s m L t ∧
          (¬ Spin s.g t.val (s.cpu (stub t)) →
            frontT IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) t < frontT IPI s m L t) := by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hne _ hw.1 (by omega)
        obtain ⟨b1, b2, b3, b4, b5⟩ := hne _ hpc'.1 hpc'.2
        simp only [frontT, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, ite_false, ne_eq, not_false_eq_true,
          ite_true]
        exact ⟨by omega, fun hns => by have := key.2 hns; omega⟩
      obtain ⟨u1, u2⟩ := W_front (m := m) c1 c2 c1' c2' hLH hP hf.1
      refine ⟨u1, fun hA => u2 (hf.2 ?_)⟩
      unfold Aw at hA
      simp only [c1, c2, ite_false, show (s.cpu (stub t)).pc ≠ 0 from by omega, ne_eq,
        not_false_eq_true, ite_true] at hA
      exact res_self hn h hL (Or.inr rfl) hA

end Own

/-! ## The theorems -/

section Main
variable {n : Nat} {IPI : Nat} {m m' : Sent n} {s : Sys (n + n)} {L : Lists (n + n)}

/-- **A target's part does not rise, and its awaited agent lowers it.**
On every state the discipline `arrive IPI` reaches, with `L` its lists
(xcall2_lists.lean), issuer `i` in its wait (pcs 30 to 51) and target
`t` still owing `r = i + 2`: after any step the discipline allows,
`W` is no higher while `t` still owes `r`, and lower after a step of
the agent `Aw` names. -/
theorem W_step (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) {i t : Fin n}
    (hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51) (ho : Owes s L i t)
    (a : Fin (n + n)) (v : Nat)
    (hok : (arrive IPI : Pace (n + n) (Sent n)).ok m s a v)
    (hnx : (arrive IPI : Pace (n + n) (Sent n)).next m s a v m') :
    (Owes (Model.step prog s a v) (Lstep s a L) i t →
      W IPI (Model.step prog s a v) m' (Lstep s a L) i t ≤ W IPI s m L i t) ∧
    (Aw IPI s m L i t a → Owes (Model.step prog s a v) (Lstep s a L) i t →
      W IPI (Model.step prog s a v) m' (Lstep s a L) i t < W IPI s m L i t) := by
  by_cases ha1 : a = thr t
  · subst ha1
    exact ⟨fun ho' => (W_thr hn hr hL hi ho v hok hnx ho').1,
      fun hA ho' => (W_thr hn hr hL hi ho v hok hnx ho').2 hA⟩
  by_cases ha2 : a = stub t
  · subst ha2
    exact ⟨fun ho' => (W_stub hn hr hL hi ho v hok ho').1,
      fun hA ho' => (W_stub hn hr hL hi ho v hok ho').2 hA⟩
  have := W_other hn hr hL hi ho a v ha1 ha2 hok hnx
  exact ⟨fun _ => this.1, fun hA _ => this.2 hA⟩

/-- **From pc 30 a target's part is at most `WAIT`**:
`IPI + 32 (n - 2) + 21`. -/
theorem W_wait (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) {i t : Fin n} (ho : Owes s L i t) :
    W IPI s m L i t ≤ WAIT IPI n :=
  W_le hn (ireach_of hr) hL IPI m ho

end Main

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.XCall2.ack_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ack_reach
/-- info: 'Concurrency.XCall2.W_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms W_step
/-- info: 'Concurrency.XCall2.W_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms W_wait

end Concurrency.XCall2
