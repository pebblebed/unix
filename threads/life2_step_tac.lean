-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_tok_step

/-!
# threads/life2_step_tac.lean

The tactics of the lifetime invariant's step theorem on threads/
life2.lean's program (threads/life2_step_w1.lean, _w2.lean):
threads/thread_life_step.lean's macros with threads/life2_inv.lean's
key (`key2`) for thread_life_inv.lean's and the step opened by the
program's per-pc lemmas, and what the cases take from the scheduler
(threads/life2_sched.lean) and from the token (threads/
life2_tok.lean). The broad simp sets are why `linter.unusedSimpArgs`
is off.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (Key PcK LL Priv Lists readW readL gR holdK takeK detK preK lkK SameLk seenK nx privs
  busyH_keep holdU_keep dead_keep aim_keep busy_acquire busy_release gR_set set_gR)

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

theorem key2_upd (cpu : Fin n → Cpu) (k : Fin n) (c' : Cpu) :
    (fun c => key2 (upd cpu k c' c)) = upd (fun c => key2 (cpu c)) k (key2 c') := by
  funext c; by_cases h : c = k <;> simp [h]

/-! ## The tactics -/

set_option hygiene false in
macro "l_open " hp:ident n:num : tactic =>
  `(tactic| (sstep $hp $n
             unfold L2 at h ⊢
             simp only [key2_upd]))

set_option hygiene false in
macro "l_priv " hp:ident : tactic =>
  `(tactic| (have hk := h.priv k
             obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hk
             constructor <;> (try intro hh) <;>
               simp [key2, kpc2, pcc, rp2, lpc, phi, Scheduler.Whole3.phi, exiting, readL, readW,
                 gR, seenK, $hp:ident, upd_apply, bne_iff_ne, beq_iff_eq, Store.set_def]
                 at hh p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 ⊢ <;>
               (first | omega | simp_all | skip)))

set_option hygiene false in
macro "l_role " hp:ident : tactic =>
  `(tactic| (simp [key2, kpc2, pcc, rp2, lpc, phi, Scheduler.Whole3.phi, exiting, readL, readW,
      gR, holdK, takeK, detK, preK, lkK, SameLk, seenK, $hp:ident, upd_apply, bne_iff_ne, beq_iff_eq,
      Store.set_def]))

set_option hygiene false in
macro "l_roles " hp:ident : tactic =>
  `(tactic| all_goals (first
      | (l_role $hp; done)
      | (l_role $hp; simp_all; done)
      | (have ha := h.aim k
         simp [key2, kpc2, pcc, rp2, lpc, phi, Scheduler.Whole3.phi, exiting, readL, readW, gR,
           holdK, takeK, detK, preK, seenK, $hp:ident, upd_apply, bne_iff_ne, beq_iff_eq] at ha ⊢
         simp_all; done)
      | (l_role $hp; omega)))

set_option hygiene false in
macro "l_local " hp:ident n:num : tactic =>
  `(tactic| (l_open $hp $n
             refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · l_priv $hp
             l_roles $hp))

set_option hygiene false in
macro "l_br " hp:ident n:num : tactic =>
  `(tactic| (l_open $hp $n
             split <;> rename_i hc <;>
               (try simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, decide_eq_true_eq,
                 Bool.not_eq_true, not_and, Decidable.not_not] at hc) <;>
             · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
               · l_priv $hp
               l_roles $hp))

set_option hygiene false in
/-- A scheduler's step through `LL.sched`: the frame hypotheses by
computation, the roles by `l_roles`; what is left is `hst` (a
BLOCKED zombie stays BLOCKED) where the state word is written. -/
macro "l_sched " hp:ident : tactic =>
  `(tactic| (refine LL.sched h k _ rfl ?hsame ?hst ?hpv ?hpriv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             case hsame => intro w _ h1 h2 h3; funext i; simp [Store.set_def, h1, h2, h3]
             case hpriv => l_priv $hp
             all_goals (first
               | (l_role $hp; done)
               | (l_role $hp; simp_all; done)
               | (intro τ _ hs; simpa [Store.set_def] using hs)
               | (intro c _; simp [Store.set_def]; done)
               | skip)))

macro "l_triv" : tactic =>
  `(tactic| (intros; first | (simp [Store.set_def]; done) | (simp_all [Store.set_def]; done)))

set_option hygiene false in
macro "l_others" : tactic =>
  `(tactic| (intro c _
             refine (h.priv c).congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
               first | (simp [Store.set_def]; done) | (simp_all [Store.set_def]; done)))

set_option hygiene false in
macro "l_lists_keep " hp:ident : tactic =>
  `(tactic| (obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
             exact ⟨Lz, Lp, Lq, hl.keep (by intros; simp [Store.set_def]) (by simp [Store.set_def])
               (by simp [Store.set_def]) (fun τ hτ => by simpa [Store.set_def] using hl.md τ hτ)
               (by l_role $hp) (by l_role $hp) (by l_role $hp) (by l_role $hp)
               (by l_role $hp)⟩))

set_option hygiene false in
macro "l_dead_keep " hp:ident : tactic =>
  `(tactic| exact dead_keep h rfl (fun τ hτ => Or.inl (by simpa [Store.set_def] using hτ))
      (fun τ _ hs => by simpa [Store.set_def] using hs) (fun c _ _ => by simp [Store.set_def])
      (by l_role $hp) (by l_role $hp))

set_option hygiene false in
macro "l_aim_keep " hp:ident : tactic =>
  `(tactic| exact aim_keep h (fun _ _ τ hτ _ => by simpa [Store.set_def] using hτ)
      (by l_role $hp) (by l_role $hp))

set_option hygiene false in
/-- Another CPU's clauses when `reaping` is written: a CPU that reads
it holds the flag, and this CPU holds it. -/
macro "l_others_reaping " hp:ident : tactic =>
  `(tactic| (intro c hck
             refine (h.priv c).congr
               (fun hc => absurd (h.holdU c k hc (by l_role $hp)) hck) ?_ ?_ ?_ ?_ ?_ ?_ <;>
               intros <;>
               first | (simp [Store.set_def]; done) | (simp_all [Store.set_def]; done)))

/-! ## The key's classes, read backwards -/

theorem rp2_exit {p : Nat} (h : 44 ≤ rp2 p ∧ rp2 p ≤ 54) : 190 ≤ p ∧ p ≤ 200 := by
  unfold rp2 at h
  repeat' split at h
  all_goals omega

set_option maxRecDepth 100000 in
/-- Where an arrival's choice is still to be made. -/
theorem aim_pcs : ∀ p, p < 449 → ((pcc p).a24 = true → p = 224) ∧ ((pcc p).a25 = true → p = 225) := by
  decide +kernel

/-! ## From the scheduler and the token -/

/-- A thread in its push is RUNNING on this CPU, and a worker. -/
theorem xt_running (hF : Sch2 s) (h : LL (gR s.g) (fun c => key2 (s.cpu c))) (c : Fin n)
    (hc : 47 ≤ (key2 (s.cpu c)).k.rp ∧ (key2 (s.cpu c)).k.rp ≤ 54) :
    s.g "state" ((s.cpu c).l "xt") = RUNNING ∧ own2 s.g (s.cpu c) ((s.cpu c).l "xt") ∧
      isWorker ((s.cpu c).l "xt") := by
  have hrp : 47 ≤ rp2 (s.cpu c).pc ∧ rp2 (s.cpu c).pc ≤ 54 := by
    simpa [key2, kpc2, pcc] using hc
  obtain ⟨hlo, hhi⟩ := rp2_exit (p := (s.cpu c).pc) (by omega)
  have hxs := (h.priv c).xtSelf (by omega)
  have hxd := (h.priv c).xDead hc
  have hw := (h.dead _ hxd).1
  simp [key2, readL] at hxs hw
  obtain ⟨hrun, hown, -⟩ := self_run hF (k := c) (by omega) (by omega)
  rw [← hxs] at hrun hown
  exact ⟨hrun, hown, hw⟩

/-- Two CPUs push different threads. -/
theorem xt_inj (hF : Sch2 s) (h : LL (gR s.g) (fun c => key2 (s.cpu c))) (c k : Fin n)
    (hck : c ≠ k) (hc : 47 ≤ (key2 (s.cpu c)).k.rp ∧ (key2 (s.cpu c)).k.rp ≤ 54)
    (hk : 47 ≤ (key2 (s.cpu k)).k.rp ∧ (key2 (s.cpu k)).k.rp ≤ 54) :
    (s.cpu c).l "xt" ≠ (s.cpu k).l "xt" := by
  obtain ⟨-, ho, hw⟩ := xt_running hF h c hc
  obtain ⟨-, ho', -⟩ := xt_running hF h k hk
  intro e
  rw [e] at ho hw
  exact hck (hF.ownU c k _ hw ho ho')

/-- **No arrival is aimed at a thread that is not BLOCKED, or that
has exited** (threads/thread_life.lean's `Allowed`, of the token): at
the arrival's two instructions the target is firmly in the CPU's
hand. -/
theorem aim_firm (hF : Sch2 s) (hT : T s) (c : Fin n) :
    ((key2 (s.cpu c)).k.a24 = true → s.g "state" ((s.cpu c).l "t" + 5) = 0 ∧
      s.g "dead" ((s.cpu c).l "t" + 5) = 0) ∧
    ((key2 (s.cpu c)).k.a25 = true → s.g "state" ((s.cpu c).l "t") = 0 ∧
      s.g "dead" ((s.cpu c).l "t") = 0) := by
  obtain ⟨Lc, hTT⟩ := hT.glob
  have hlt := hF.pcLt c
  have key : ∀ x, (223 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 225) → (s.cpu c).l "tg" = x →
      s.g "state" x = 0 ∧ s.g "dead" x = 0 := by
    intro x hpc hx
    have hv := (hT.cpu c).hv1 (by simp [keyG, tcls]; omega)
    have hw := (hT.cpu c).tgW (Or.inr (Or.inr (by simp [keyG, tcls]; omega))) hv
    simp [keyG, tL] at hv hw
    have hf : firmK (tkey (s.cpu c)) x :=
      Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (by simp [keyG, tcls]; omega)),
        by simpa [keyG, tL] using hv, by simpa [keyG, tL] using hx⟩))
    have := ((hTT.th x (by rw [isWorker_iff]; omega)).firmQ c hf).2
    simp [quiet, gM, tW] at this
    exact ⟨this.1, this.2.1⟩
  constructor
  · intro ha
    have hp : (s.cpu c).pc = 224 := (aim_pcs _ hlt).1 (by simpa [key2, kpc2] using ha)
    have ht := (hT.cpu c).t224 (by simp [keyG, tcls, hp])
    simp [keyG, tL] at ht
    exact key _ (by omega) ht.symm
  · intro ha
    have hp : (s.cpu c).pc = 225 := (aim_pcs _ hlt).2 (by simpa [key2, kpc2] using ha)
    have ht := (hT.cpu c).t225 (by simp [keyG, tcls, hp])
    simp [keyG, tL] at ht
    exact key _ (by omega) ht.symm

end Threads.Life2
