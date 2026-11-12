-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2_bound
import concurrency.xcall2_lists

/-!
# concurrency/xcall2_bound_t.lean

A target's part of the bound on a cross-call of the second family
(PLAN.md, "In flight", row C2, grain C2.4c; the decision is
"Cross-calls, realised", the owner's of 2026-11-12).

DRAFT: the docstring is written when the module is done.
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

end Concurrency.XCall2
