-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.thread_life_inv

/-!
# threads/thread_life_step.lean

The step theorem over threads/thread_life_inv.lean's invariant:
`L_step`, for every step the discipline `Allowed` permits, and
`L_reach`, the invariant of every state reached under it. Of the 271
instructions 195 write nothing the invariant reads and stay in their
pc class (`neutral_step`, checked on the program text); the other 76
are a theorem each, most by one of a dozen macros. The broad simp
sets are why `linter.unusedSimpArgs` is off here.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

/-- The discipline (module docstring of threads/thread_life.lean): the
thread a wake names has not exited unrecycled, and a thread does not
begin its exit while a wake is aimed at it. -/
def Allowed (s : Sys n) (k : Fin n) (v : Nat) : Prop :=
  (phi (s.cpu k).pc = 23 → ∀ t, ((v < 8 ∧ t = v) ∨ (¬ v < 8 ∧ t = 0)) → s.g "dead" (t + 5) = 0) ∧
  ((s.cpu k).pc = 46 → ∀ c,
    (phi (s.cpu c).pc = 24 → (s.cpu c).l "t" + 5 ≠ (s.cpu k).l "xt") ∧
    (phi (s.cpu c).pc = 25 → (s.cpu c).l "t" ≠ (s.cpu k).l "xt"))

/-! ## The instructions argued one by one -/

set_option hygiene false in
macro "l_open " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             unfold L at h ⊢
             simp only [key_upd]))

set_option hygiene false in
macro "l_priv " hp:ident : tactic =>
  `(tactic| (have hk := h.priv k
             obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := hk
             constructor <;> (try intro hh) <;>
               simp [key, kpc, rpOf, exB, stB, pstB, pubB, a24B, a25B, phi, readL, readW, gR,
                 seenK, $hp:ident, upd_apply, bne_iff_ne, beq_iff_eq, Store.set_def]
                 at hh p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 ⊢ <;>
               (first | omega | simp_all | skip)))

set_option hygiene false in
macro "l_role " hp:ident : tactic =>
  `(tactic| (simp [key, kpc, rpOf, exB, stB, pstB, pubB, a24B, a25B, phi, readL, readW, gR, holdK,
      takeK, detK, preK, seenK, $hp:ident, upd_apply, bne_iff_ne, beq_iff_eq, Store.set_def]))

set_option hygiene false in
macro "l_roles " hp:ident : tactic =>
  `(tactic| all_goals (first
      | (l_role $hp; done)
      | (l_role $hp; simp_all; done)
      | (have ha := h.aim k
         simp [key, kpc, rpOf, exB, stB, pstB, pubB, a24B, a25B, phi, readL, readW, gR, holdK,
           takeK, detK, preK, seenK, $hp:ident, upd_apply, bne_iff_ne, beq_iff_eq] at ha ⊢
         simp_all; done)))

set_option hygiene false in
macro "l_local " hp:ident : tactic =>
  `(tactic| (l_open $hp
             refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · l_priv $hp
             l_roles $hp))

set_option hygiene false in
macro "l_br " hp:ident : tactic =>
  `(tactic| (l_open $hp
             split <;> rename_i hc <;>
               (try simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, decide_eq_true_eq,
                 Bool.not_eq_true, not_and, Decidable.not_not] at hc) <;>
             · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
               · l_priv $hp
               l_roles $hp))

set_option hygiene false in
/-- A scheduler's step through `LL.sched`: the frame hypotheses by
computation, the roles by `l_roles`; what is left is `hst` (a
BLOCKED zombie stays BLOCKED) where the state word is written. -/
macro "l_sched " hp:ident : tactic =>
  `(tactic| (refine LL.sched h k _ rfl ?hsame ?hst ?hpv ?hpriv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             case hsame => intro w _ h1 h2 h3; funext i; simp [Store.set_def, h1, h2, h3]
             case hpriv => l_priv $hp
             all_goals (first
               | (l_role $hp; done)
               | (l_role $hp; simp_all; done)
               | (intro τ _ hs; simpa [Store.set_def] using hs)
               | (intro c _; simp [Store.set_def]; done)
               | skip)))

section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem s10 (h : L s) (hp : (s.cpu k).pc = 10) : L (step prog s k v) := by l_local hp
theorem s11 (h : L s) (hp : (s.cpu k).pc = 11) : L (step prog s k v) := by l_br hp
theorem s12 (h : L s) (hp : (s.cpu k).pc = 12) : L (step prog s k v) := by l_local hp
theorem s13 (h : L s) (hp : (s.cpu k).pc = 13) : L (step prog s k v) := by
  have := (h.priv k).no13
  simp [key, kpc, rpOf, hp] at this
theorem s14 (h : L s) (hp : (s.cpu k).pc = 14) : L (step prog s k v) := by l_local hp
theorem s15 (h : L s) (hp : (s.cpu k).pc = 15) : L (step prog s k v) := by l_br hp
theorem s18 (h : L s) (hp : (s.cpu k).pc = 18) : L (step prog s k v) := by l_local hp
theorem s19 (h : L s) (hp : (s.cpu k).pc = 19) : L (step prog s k v) := by l_local hp
theorem s20 (h : L s) (hp : (s.cpu k).pc = 20) : L (step prog s k v) := by l_br hp
theorem s21 (h : L s) (hp : (s.cpu k).pc = 21) : L (step prog s k v) := by l_local hp
theorem s22 (h : L s) (hp : (s.cpu k).pc = 22) : L (step prog s k v) := by l_br hp
theorem s23 (h : L s) (hp : (s.cpu k).pc = 23) : L (step prog s k v) := by l_local hp
theorem s26 (h : L s) (hp : (s.cpu k).pc = 26) : L (step prog s k v) := by l_local hp
theorem s27 (h : L s) (hp : (s.cpu k).pc = 27) : L (step prog s k v) := by l_local hp
theorem s28 (h : L s) (hp : (s.cpu k).pc = 28) : L (step prog s k v) := by l_local hp
theorem s29 (h : L s) (hp : (s.cpu k).pc = 29) : L (step prog s k v) := by l_local hp
theorem s30 (h : L s) (hp : (s.cpu k).pc = 30) : L (step prog s k v) := by l_local hp
theorem s31 (h : L s) (hp : (s.cpu k).pc = 31) : L (step prog s k v) := by l_br hp
theorem s32 (h : L s) (hp : (s.cpu k).pc = 32) : L (step prog s k v) := by l_local hp
theorem s33 (h : L s) (hp : (s.cpu k).pc = 33) : L (step prog s k v) := by l_local hp
theorem s35 (h : L s) (hp : (s.cpu k).pc = 35) : L (step prog s k v) := by l_local hp
theorem s43 (h : L s) (hp : (s.cpu k).pc = 43) : L (step prog s k v) := by l_br hp
theorem s44 (h : L s) (hp : (s.cpu k).pc = 44) : L (step prog s k v) := by l_local hp
theorem s47 (h : L s) (hp : (s.cpu k).pc = 47) : L (step prog s k v) := by l_local hp
theorem s50 (h : L s) (hp : (s.cpu k).pc = 50) : L (step prog s k v) := by l_br hp
theorem s51 (h : L s) (hp : (s.cpu k).pc = 51) : L (step prog s k v) := by l_local hp
theorem s54 (h : L s) (hp : (s.cpu k).pc = 54) : L (step prog s k v) := by l_local hp
theorem s55 (h : L s) (hp : (s.cpu k).pc = 55) : L (step prog s k v) := by l_local hp
theorem s56 (h : L s) (hp : (s.cpu k).pc = 56) : L (step prog s k v) := by l_local hp
theorem s58 (h : L s) (hp : (s.cpu k).pc = 58) : L (step prog s k v) := by l_local hp
theorem s1 (h : L s) (hp : (s.cpu k).pc = 1) : L (step prog s k v) := by l_local hp
theorem s37 (h : L s) (hp : (s.cpu k).pc = 37) : L (step prog s k v) := by l_local hp
theorem s165 (h : L s) (hp : (s.cpu k).pc = 165) : L (step prog s k v) := by l_local hp
theorem s70 (h : L s) (hp : (s.cpu k).pc = 70) : L (step prog s k v) := by l_local hp
theorem s180 (h : L s) (hp : (s.cpu k).pc = 180) : L (step prog s k v) := by l_local hp
theorem s126 (h : L s) (hp : (s.cpu k).pc = 126) : L (step prog s k v) := by l_br hp
theorem s159 (h : L s) (hp : (s.cpu k).pc = 159) : L (step prog s k v) := by l_local hp
theorem s161 (h : L s) (hp : (s.cpu k).pc = 161) : L (step prog s k v) := by l_local hp
theorem s134 (h : L s) (hp : (s.cpu k).pc = 134) : L (step prog s k v) := by l_local hp
theorem s244 (h : L s) (hp : (s.cpu k).pc = 244) : L (step prog s k v) := by l_local hp
theorem s66 (h : L s) (hp : (s.cpu k).pc = 66) : L (step prog s k v) := by l_local hp
theorem s176 (h : L s) (hp : (s.cpu k).pc = 176) : L (step prog s k v) := by l_local hp

theorem s57 (h : L s) (hp : (s.cpu k).pc = 57) : L (step prog s k v) := by
  l_open hp
  rw [set_gR (w := "blk") rfl]
  refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · l_priv hp
  l_roles hp

theorem s45 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 45) : L (step prog s k v) := by
  have hcur := hF.curRun k (by rw [hp]; decide)
  simp [ar, phi, hp] at hcur
  l_local hp

theorem s65 (h : L s) (hal : Allowed s k v) (hp : (s.cpu k).pc = 65) :
    L (step prog s k v) := by
  have hal1 := hal.1 (by rw [hp]; decide)
  l_open hp
  refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?ha ?_
  case ha =>
    intro _
    by_cases hv : v < 8
    · simpa [key, readL, gR, readW, upd_apply, hv] using hal1 v (Or.inl ⟨hv, rfl⟩)
    · simpa [key, readL, gR, readW, upd_apply, hv] using hal1 0 (Or.inr ⟨hv, rfl⟩)
  · l_priv hp
  l_roles hp

theorem s175 (h : L s) (hal : Allowed s k v) (hp : (s.cpu k).pc = 175) :
    L (step prog s k v) := by
  have hal1 := hal.1 (by rw [hp]; decide)
  l_open hp
  refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?ha ?_
  case ha =>
    intro _
    by_cases hv : v < 8
    · simpa [key, readL, gR, readW, upd_apply, hv] using hal1 v (Or.inl ⟨hv, rfl⟩)
    · simpa [key, readL, gR, readW, upd_apply, hv] using hal1 0 (Or.inr ⟨hv, rfl⟩)
  · l_priv hp
  l_roles hp

set_option hygiene false in
/-- sched_finish's test for the idle thread: a thread being published
that has exited is a worker, so the test fails. -/
macro "l_br100 " hp:ident : tactic =>
  `(tactic| (have hpl := hF.pLoc k (by rw [$hp:ident]; decide)
             have hil := hF.idlLoc k (by rw [$hp:ident]; decide)
             have his := hF.idleSlot k (by rw [$hp:ident]; decide)
             have hidk := hF.ids k
             have hsm := hF.small
             have hlt := k.isLt
             l_open $hp
             split <;> rename_i hc <;>
               (try simp only [beq_iff_eq] at hc) <;>
             · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hpub ?_ ?_
               case hpub =>
                 first
                 | (l_role $hp; done)
                 | (intro _ hd _
                    have hw := (h.dead _ hd).1
                    simp [gR, readW, key, isWorker, NCPU] at hw
                    unfold NCPU at hsm
                    omega)
               · l_priv $hp
               l_roles $hp))

theorem s142 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 142) : L (step prog s k v) := by
  l_br100 hp
theorem s252 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 252) : L (step prog s k v) := by
  l_br100 hp

set_option hygiene false in
/-- sched_finish's test for a yield: an exited thread recorded
SCHED_BLOCK, so the test fails. -/
macro "l_br103 " hp:ident : tactic =>
  `(tactic| (have hps := hF.pstLoc k (by rw [$hp:ident]; decide)
             l_open $hp
             split <;> rename_i hc <;>
               (try simp only [beq_iff_eq] at hc) <;>
             · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hpub ?_ ?_
               case hpub =>
                 first
                 | (l_role $hp; done)
                 | (intro _ _ hs
                    simp [gR, readW, key] at hs
                    omega)
               · l_priv $hp
               l_roles $hp))

theorem s145 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 145) : L (step prog s k v) := by
  l_br103 hp
theorem s255 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 255) : L (step prog s k v) := by
  l_br103 hp

/-! ### The state word -/

theorem s3 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 3) : L (step prog s k v) := by
  have hself := hF.initSelf k (by rw [hp]; decide)
  have hidk := hF.ids k
  have hsm := hF.small
  have hlt := k.isLt
  l_open hp
  rw [gR_set (w := "state") rfl]
  l_sched hp
  intro τ hd hs
  have hw := (h.dead τ hd).1
  have hne : τ ≠ (s.cpu k).l "self" := by unfold isWorker NCPU at hw; unfold NCPU at hsm; omega
  simpa [Store.set_def, hne] using hs

set_option hygiene false in
/-- The wake's compare-and-swap: its thread has not exited. -/
macro "l_wake " hp:ident : tactic =>
  `(tactic| (have ha := (h.aim k).2
             simp [key, kpc, a25B, phi, readL, $hp:ident] at ha
             l_open $hp
             by_cases hc : s.g "state" ((s.cpu k).l "t") = 0 <;> simp only [hc, ↓reduceIte]
             · rw [gR_set (w := "state") rfl]
               l_sched $hp
               intro τ hd hs
               have hne : τ ≠ (s.cpu k).l "t" := fun e => by rw [e] at hd; omega
               simpa [Store.set_def, hne] using hs
             · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
               · l_priv $hp
               l_roles $hp))

theorem s67 (h : L s) (hp : (s.cpu k).pc = 67) : L (step prog s k v) := by l_wake hp
theorem s177 (h : L s) (hp : (s.cpu k).pc = 177) : L (step prog s k v) := by l_wake hp

set_option hygiene false in
/-- The arrival's RUNNABLE store: its thread is WAKING. -/
macro "l_arrive " hp:ident : tactic =>
  `(tactic| (have hcr := hF.crS k ((s.cpu k).l "t") ⟨rfl, Or.inr (by rw [$hp:ident]; decide)⟩
             l_open $hp
             rw [gR_set (w := "state") rfl]
             l_sched $hp
             intro τ hd hs
             have hne : τ ≠ (s.cpu k).l "t" := fun e => by
               rw [e] at hs; simp [gR, readW, hcr, WAKING] at hs
             simpa [Store.set_def, hne] using hs))

theorem s73 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 73) : L (step prog s k v) := by
  l_arrive hp
theorem s183 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 183) : L (step prog s k v) := by
  l_arrive hp

set_option hygiene false in
/-- The pick's claim: its thread is RUNNABLE. -/
macro "l_claim " hp:ident : tactic =>
  `(tactic| (l_open $hp
             by_cases hc : s.g "state" ((s.cpu k).l "pt") = 2 <;> simp only [hc, ↓reduceIte]
             · rw [gR_set (w := "state") rfl]
               l_sched $hp
               intro τ hd hs
               have hne : τ ≠ (s.cpu k).l "pt" := fun e => by
                 rw [e] at hs; simp [gR, readW, hc] at hs
               simpa [Store.set_def, hne] using hs
             · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
               · l_priv $hp
               l_roles $hp))

theorem s94 (h : L s) (hp : (s.cpu k).pc = 94) : L (step prog s k v) := by l_claim hp
theorem s204 (h : L s) (hp : (s.cpu k).pc = 204) : L (step prog s k v) := by l_claim hp

set_option hygiene false in
/-- The yield's RUNNABLE store: the thread switched from is RUNNING. -/
macro "l_yield " hp:ident : tactic =>
  `(tactic| (have hpl := hF.pLoc k (by rw [$hp:ident]; decide)
             have hpw := hF.prevWorker k (by rw [$hp:ident]; decide)
             have hrun := hF.ownS k ((s.cpu k).l "p") (by rw [hpl]; exact hpw)
               (Or.inr (Or.inr ⟨hpl.symm, by rw [$hp:ident]; decide, by rw [$hp:ident]; decide,
                 by rw [$hp:ident]; decide⟩))
             l_open $hp
             rw [gR_set (w := "state") rfl]
             l_sched $hp
             intro τ hd hs
             have hne : τ ≠ (s.cpu k).l "p" := fun e => by
               rw [e] at hs; simp [gR, readW, hrun, RUNNING] at hs
             simpa [Store.set_def, hne] using hs))

theorem s148 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 148) : L (step prog s k v) := by
  l_yield hp
theorem s258 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 258) : L (step prog s k v) := by
  l_yield hp

set_option hygiene false in
/-- The publication: the thread switched from becomes BLOCKED. -/
macro "l_publish " hp:ident : tactic =>
  `(tactic| (have hpl := hF.pLoc k (by rw [$hp:ident]; decide)
             l_open $hp
             rw [gR_set (w := "state") rfl]
             refine LL.sched h k _ rfl ?hsame ?hst ?hpv ?hpriv ?_ ?_ ?_ ?_ ?_ ?_ ?hpub ?_ ?_
             case hsame => intro w _ h1 h2 h3; funext i; simp [Store.set_def, h1, h2, h3]
             case hst =>
               intro τ _ hs
               by_cases e : τ = (s.cpu k).l "p" <;> simp [Store.set_def, e, hs]
             case hpv => intro c _; simp [Store.set_def]
             case hpriv => l_priv $hp
             case hpub => intro _ _ _; right; simp [Store.set_def, gR, readW, key, hpl]
             l_roles $hp))

theorem s151 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 151) : L (step prog s k v) := by
  l_publish hp
theorem s261 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 261) : L (step prog s k v) := by
  l_publish hp

/-! ### The thread switched from, recorded -/

set_option hygiene false in
macro "l_slot " hp:ident w:str : tactic =>
  `(tactic| (have hme := hF.me k (Or.inl (by rw [$hp:ident]; decide))
             have hids := hF.ids
             l_open $hp
             rw [gR_set (w := $w) rfl, hme]
             refine LL.sched h k _ rfl ?hsame ?hst ?hpv ?hpriv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             case hsame => intro w _ h1 h2 h3; funext i; simp [Store.set_def, h1, h2, h3]
             case hst => intro τ _ hs; simpa [Store.set_def] using hs
             case hpv =>
               intro c hck
               have hne : (s.cpu c).id ≠ (s.cpu k).id := by
                 rw [hids, hids]; exact fun e => hck (Fin.ext e)
               simp [Store.set_def, key, hne]
             case hpriv => l_priv $hp
             l_roles $hp))

theorem s127 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 127) : L (step prog s k v) := by
  l_slot hp "prev"
theorem s237 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 237) : L (step prog s k v) := by
  l_slot hp "prev"
theorem s128 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 128) : L (step prog s k v) := by
  l_slot hp "prevst"
theorem s238 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 238) : L (step prog s k v) := by
  l_slot hp "prevst"

/-! ### The switch -/

set_option hygiene false in
macro "l_switch " hp:ident : tactic =>
  `(tactic| (obtain ⟨hne, hent⟩ := hF.swEntry k (by rw [$hp:ident]; decide)
             have hps := hF.prevSlot k (by rw [$hp:ident]; decide)
             have hcl := hF.curLocal k (by rw [$hp:ident]; decide)
             simp [ar, phi, $hp:ident] at hcl
             have hxp := (h.priv k).xPst
             simp [key, kpc, pstB, gR, readW, $hp:ident] at hxp
             l_open $hp
             simp only [upd_ne _ _ _ _ hne]
             rcases phi_91 hent with hq | hq <;> simp only [hq] <;>
             · refine LL.sched h k _ rfl (fun _ _ _ _ _ => rfl) (fun _ _ hs => hs)
                 (fun _ _ => ⟨rfl, rfl⟩) ?hpriv ?_ ?_ ?_ ?_ ?_ ?hex ?_ ?_ ?_
               case hpriv =>
                 constructor <;> (try intro hh) <;>
                   simp [key, kpc, rpOf, stB, pstB, seenK] at hh ⊢
               case hex =>
                 first
                 | (l_role $hp; done)
                 | (intro _; right; simp [key, kpc, pubB, phi, gR, readW, readL]; simp_all)
               l_roles $hp))

theorem s132 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 132) : L (step prog s k v) := by
  l_switch hp
theorem s242 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 242) : L (step prog s k v) := by
  l_switch hp

/-! ### thread_reap and the push -/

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
               (by l_role $hp) (by l_role $hp) (by l_role $hp) (by l_role $hp)⟩))

set_option hygiene false in
macro "l_dead_keep " hp:ident : tactic =>
  `(tactic| exact dead_keep h rfl (fun τ hτ => Or.inl (by simpa [Store.set_def] using hτ))
      (fun τ _ hs => by simpa [Store.set_def] using hs) (fun c _ _ => by simp [Store.set_def])
      (by l_role $hp) (by l_role $hp))

set_option hygiene false in
macro "l_aim_keep " hp:ident : tactic =>
  `(tactic| exact aim_keep h (fun _ _ τ hτ _ => by simpa [Store.set_def] using hτ)
      (by l_role $hp) (by l_role $hp))

/-- A thread in its push is RUNNING on this CPU, and a worker. -/
theorem xt_running (hF : Sched s) (h : LL (gR s.g) (fun c => key (s.cpu c))) (c : Fin n)
    (hc : 47 ≤ (key (s.cpu c)).k.rp ∧ (key (s.cpu c)).k.rp ≤ 54) :
    s.g "state" ((s.cpu c).l "xt") = RUNNING ∧ own s.g (s.cpu c) ((s.cpu c).l "xt") ∧
      isWorker ((s.cpu c).l "xt") := by
  have hrp : rpOf (s.cpu c).pc = (s.cpu c).pc := rp_pc (by simp only [key, kpc] at hc; omega)
  have hpc : 47 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 54 := by simp only [key, kpc] at hc; omega
  have hxs := (h.priv c).xtSelf (by omega)
  have hxd := (h.priv c).xDead hc
  have hw := (h.dead _ hxd).1
  simp [key, readL] at hxs hw
  have har : ar (s.cpu c) = (s.cpu c).l "self" := ar_push (by omega)
  have hphi : 4 ≤ phi (s.cpu c).pc := by
    unfold phi
    repeat' split
    all_goals omega
  have hrun := hF.runState c hphi
  rw [har, ← hxs] at hrun
  exact ⟨hrun, Or.inl (by rw [har, hxs]), hw⟩

/-- Two CPUs push different threads. -/
theorem xt_inj (hF : Sched s) (h : LL (gR s.g) (fun c => key (s.cpu c))) (c k : Fin n)
    (hck : c ≠ k) (hc : 47 ≤ (key (s.cpu c)).k.rp ∧ (key (s.cpu c)).k.rp ≤ 54)
    (hk : 47 ≤ (key (s.cpu k)).k.rp ∧ (key (s.cpu k)).k.rp ≤ 54) :
    (s.cpu c).l "xt" ≠ (s.cpu k).l "xt" := by
  obtain ⟨-, ho, hw⟩ := xt_running hF h c hc
  obtain ⟨-, ho', -⟩ := xt_running hF h k hk
  intro e
  rw [e] at ho hw
  exact hck (hF.ownU c k _ hw ho ho')

theorem s9 (h : L s) (hp : (s.cpu k).pc = 9) : L (step prog s k v) := by
  l_open hp
  rw [gR_set (w := "reap_busy") rfl]
  refine ⟨privs ?_ ?_, Or.inr (by simp [Store.set_def]), (busy_acquire h ?_ ?_).1,
    (busy_acquire h ?_ ?_).2, ?_, ?_, ?_⟩
  all_goals first | (l_role hp; done) | skip
  · l_others
  · l_priv hp
  · l_lists_keep hp
  · l_dead_keep hp
  · l_aim_keep hp

theorem s34 (h : L s) (hp : (s.cpu k).pc = 34) : L (step prog s k v) := by
  l_open hp
  rw [gR_set (w := "reap_busy") rfl]
  refine ⟨privs ?_ ?_, Or.inl (by simp [Store.set_def]), (busy_release h ?_ ?_).1,
    (busy_release h ?_ ?_).2, ?_, ?_, ?_⟩
  all_goals first | (l_role hp; done) | skip
  · l_others
  · l_priv hp
  · l_lists_keep hp
  · l_dead_keep hp
  · l_aim_keep hp

theorem s16 (h : L s) (hp : (s.cpu k).pc = 16) : L (step prog s k v) := by
  l_open hp
  rw [gR_set (w := "zombies") rfl]
  have hk := h.priv k
  have h0 := hk.take0
  have hh := hk.rzHead
  simp [key, kpc, rpOf, readL, hp] at h0 hh
  have hr0 : gR s.g "reaping" 0 = 0 := by omega
  have hnt : ∀ c, ¬ takeK (key (s.cpu c)) := by
    intro c hc
    have hck := h.holdU c k (Or.inr (by unfold takeK at hc; omega)) (by l_role hp)
    rw [hck] at hc; simp [takeK, key, kpc, rpOf, hp] at hc
  obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
  refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
    busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
    ⟨[], [], Lz, hl.take hr0 hnt ?_ ?_ ?_ ?_⟩, ?_, ?_⟩
  all_goals first | (l_role hp; done) | skip
  · l_others
  · l_priv hp
  · l_dead_keep hp
  · l_aim_keep hp

set_option hygiene false in
/-- Another CPU's clauses when `reaping` is written: a CPU that reads
it holds the flag, and this CPU holds it. -/
macro "l_others_reaping " hp:ident : tactic =>
  `(tactic| (intro c hck
             refine (h.priv c).congr
               (fun hc => absurd (h.holdU c k hc (by l_role $hp)) hck) ?_ ?_ ?_ ?_ ?_ ?_ <;>
               intros <;>
               first | (simp [Store.set_def]; done) | (simp_all [Store.set_def]; done)))

theorem s17 (h : L s) (hp : (s.cpu k).pc = 17) : L (step prog s k v) := by
  l_open hp
  rw [gR_set (w := "reaping") rfl]
  have hu : ∀ c, takeK (key (s.cpu c)) → c = k := fun c hc =>
    h.holdU c k (Or.inr (by unfold takeK at hc; omega)) (by l_role hp)
  obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
  refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
    busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
    ⟨Lz, Lq, [], hl.takeStore ?_ hu ?_ ?_ ?_ ?_⟩, ?_, ?_⟩
  all_goals first | (l_role hp; done) | skip
  · l_others_reaping hp
  · l_priv hp
  · l_dead_keep hp
  · l_aim_keep hp

theorem s24 (h : L s) (hp : (s.cpu k).pc = 24) : L (step prog s k v) := by
  l_open hp
  rw [gR_set (w := "reaping") rfl]
  have hk := h.priv k
  have hz := hk.rzNZ
  have hhd := hk.rzHead
  have hrn := hk.rnLink
  simp [key, kpc, rpOf, readL, hp] at hz hhd hrn
  obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
  have hdd : s.g "dead" ((s.cpu k).l "rz") = 1 := by
    have := hl.head_dead (by rw [← hhd]; exact hz)
    rw [← hhd] at this
    simpa [gR, readW] using this
  refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
    busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
    ⟨Lz, Lp.tail, Lq, hl.detach ?hz ?hhd ?hx ?_ ?_ ?_⟩, ?_, ?_⟩
  case hz => simpa [key, readL] using hz
  case hhd => simpa [key, readL] using hhd
  case hx => simpa [key, readL] using hrn
  all_goals first | (l_role hp; done) | skip
  · l_others_reaping hp
  · l_priv hp
  · l_dead_keep hp
  · l_aim_keep hp

theorem s25 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 25) : L (step prog s k v) := by
  l_open hp
  rw [gR_set (w := "dead") rfl]
  have hk := h.priv k
  have hsb := hk.seenB
  simp [seenK, key, kpc, rpOf, readL, gR, readW, hp] at hsb
  obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
  have hdet := hl.det k (by l_role hp)
  have hrzk : (key (s.cpu k)).l "rz" = (s.cpu k).l "rz" := by simp [key, readL]
  rw [hrzk] at hdet
  refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
    busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
    ⟨Lz, Lp, Lq, hl.keep (by intros; simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) ?hd ?_ ?_ ?_ ?_⟩, ?dead, ?aim⟩
  case hd =>
    intro τ hτ
    have h1 := hl.md τ hτ
    have hne : τ ≠ (s.cpu k).l "rz" := fun e => hdet (e ▸ hτ)
    simpa [Store.set_def, hne] using h1
  case dead =>
    refine dead_keep h rfl ?_ (fun τ _ hs => by simpa [Store.set_def] using hs)
      (fun c _ _ => by simp [Store.set_def]) (by l_role hp) (by l_role hp)
    intro τ hτ
    by_cases e : τ = (s.cpu k).l "rz"
    · simp [Store.set_def, e] at hτ
    · exact Or.inl (by simpa [Store.set_def, e] using hτ)
  case aim =>
    refine aim_keep h ?_ (by l_role hp) (by l_role hp)
    intro c _ τ hτ _
    by_cases e : τ = (s.cpu k).l "rz" <;> simp [Store.set_def, e, hτ]
  all_goals first | (l_role hp; done) | skip
  · intro c hck
    refine (h.priv c).congr ?_ ?_ ?_ ?h5 ?h6 ?_ ?_
    case h5 =>
      intro hc _
      exact absurd (h.holdU c k (Or.inr (by omega)) (by l_role hp)) hck
    case h6 =>
      intro hc hd
      obtain ⟨hrun, -, -⟩ := xt_running hF h c hc
      have hne : (s.cpu c).l "xt" ≠ (s.cpu k).l "rz" := fun e => by
        rw [e, hsb] at hrun; simp [RUNNING] at hrun
      simpa [Store.set_def, key, readL, hne] using hd
    all_goals l_triv
  · l_priv hp

theorem s46 (hF : Sched s) (h : L s) (hal : Allowed s k v) (hp : (s.cpu k).pc = 46) :
    L (step prog s k v) := by
  have hal2 := hal.2 hp
  l_open hp
  rw [gR_set (w := "dead") rfl]
  have hk := h.priv k
  have hni := hk.xNotIdle
  have hxs := hk.xtSelf
  simp [key, kpc, rpOf, readL, hp] at hni hxs
  have har : ar (s.cpu k) = (s.cpu k).l "self" := ar_push (by rw [hp]; omega)
  have hrun := hF.runState k (by rw [hp]; decide)
  rw [har] at hrun
  have hw : isWorker ((s.cpu k).l "xt") := by
    rcases hF.runKind k (by rw [hp]; decide) with e | e
    · rw [har] at e; exact absurd e hni
    · rw [har] at e; rw [hxs]; exact e
  have hd1 : gR s.g "dead" ((s.cpu k).l "xt") ≠ 1 := by
    intro hd
    obtain ⟨-, hcase⟩ := h.dead _ hd
    rcases hcase with ⟨c, hc, hs⟩ | ⟨c, hc, hp', -⟩ | hst
    · have hck : c ≠ k := fun e => by rw [e] at hc; simp [key, kpc, exB, hp] at hc
      refine hck (hF.ownU c k _ hw (Or.inl ?_) (Or.inl (by rw [har, hxs])))
      rw [ar_ex (by simpa [key, kpc] using hc)]
      simpa [key, readL] using hs
    · have hck : c ≠ k := fun e => by rw [e] at hc; simp [key, kpc, pubB, phi, hp] at hc
      exact hck (hF.ownU c k _ hw
        (Or.inr (Or.inr (pub_sw (by simpa [key, kpc] using hc)
          (by simpa [key, gR, readW] using hp'))))
        (Or.inl (by rw [har, hxs])))
    · simp [gR, readW, hxs, hrun, RUNNING] at hst
  obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
  refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
    busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
    ⟨Lz, Lp, Lq, hl.keep (by intros; simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) ?hd ?_ ?_ ?hpre ?_⟩, ?dead, ?aim⟩
  case hd =>
    intro τ hτ
    have h1 := hl.md τ hτ
    by_cases e : τ = (s.cpu k).l "xt" <;> simp [Store.set_def, e, h1]
  case hpre =>
    intro _ hm
    exact hd1 (hl.md _ (by simpa [key, readL, upd_apply] using hm))
  case dead =>
    refine dead_keep h rfl ?_ (fun τ _ hs => by simpa [Store.set_def] using hs)
      (fun c _ _ => by simp [Store.set_def]) (by l_role hp) (by l_role hp)
    intro τ hτ
    by_cases e : τ = (s.cpu k).l "xt"
    · right; rw [e]; exact ⟨hw, by simp [key, kpc, exB], by simp [key, readL, hxs]⟩
    · left; simpa [Store.set_def, e] using hτ
  case aim =>
    refine aim_keep h ?_ (by l_role hp) (by l_role hp)
    intro c _ τ hτ hc
    have hne : τ ≠ (s.cpu k).l "xt" := by
      rcases hc with ⟨ha, e⟩ | ⟨ha, e⟩
      · simp [key, kpc, a24B, readL] at ha e; rw [e]; exact (hal2 c).1 ha
      · simp [key, kpc, a25B, readL] at ha e; rw [e]; exact (hal2 c).2 ha
    simpa [Store.set_def, hne] using hτ
  all_goals first | (l_role hp; done) | skip
  · l_others
  · l_priv hp

set_option hygiene false in
/-- The store of the link: the thread is on no list yet, so no chain
passes through it, and no other CPU pushes the same thread. -/
macro "l_link " hp:ident : tactic =>
  `(tactic| (l_open $hp
             rw [gR_set (w := "reap_next") rfl]
             obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
             have hpk : preK (key (s.cpu k)) := by l_role $hp
             have hxk : (key (s.cpu k)).l "xt" = (s.cpu k).l "xt" := by simp [key, readL]
             have hx := hl.pre k hpk
             rw [hxk] at hx
             refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
               busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
               ⟨Lz, Lp, Lq, hl.link hpk ?_ _ ?_ ?_ ?_ ?_⟩, ?_, ?_⟩
             all_goals first | (l_role $hp; done) | skip
             · intro c hck
               refine (h.priv c).congr ?_ ?_ ?h4 ?_ ?_ ?h7 ?_
               case h4 =>
                 intro hc
                 have hz := (h.priv c).rzNZ (by omega)
                 have hh := (h.priv c).rzHead (Or.inl (by omega))
                 have hm : (key (s.cpu c)).l "rz" ∈ Lz ++ Lp ++ Lq := by
                   rw [hh]
                   exact List.mem_append.2 (Or.inl (List.mem_append.2
                     (Or.inr (hl.cp.head_mem (by rw [← hh]; exact hz)))))
                 have hne : (key (s.cpu c)).l "rz" ≠ (s.cpu k).l "xt" := fun e => hx (e ▸ hm)
                 simp [Store.set_def, hne]
               case h7 =>
                 intro hc
                 have hne := xt_inj hF h c k hck (by omega) (by simp [key, kpc, rpOf, $hp:ident])
                 simp [Store.set_def, key, readL, hne]
               all_goals l_triv
             · l_priv $hp
             · l_dead_keep $hp
             · l_aim_keep $hp))

theorem s48 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 48) : L (step prog s k v) := by
  l_link hp
theorem s52 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 52) : L (step prog s k v) := by
  l_link hp

set_option hygiene false in
/-- The push's compare-and-swap. -/
macro "l_push " hp:ident : tactic =>
  `(tactic| (l_open $hp
             obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
             have hpk : preK (key (s.cpu k)) := by l_role $hp
             have hk := h.priv k
             have hlk := hk.xLink
             have hdd := hk.xDead
             simp [key, kpc, rpOf, readL, $hp:ident] at hlk hdd
             obtain ⟨hrun, -, hw⟩ := xt_running hF h k (by simp [key, kpc, rpOf, $hp:ident])
             by_cases hc : s.g "zombies" 0 = (s.cpu k).l "xold" <;> simp only [hc, ↓reduceIte]
             · rw [gR_set (w := "zombies") rfl]
               refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
                 busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
                 ⟨_ :: Lz, Lp, Lq, hl.push hpk ?hx0 ?hlk ?hdd ?hne ?hdn ?_ ?_ ?_ ?_ ?_⟩, ?_, ?_⟩
               case hx0 => simp [key, readL]; unfold isWorker NCPU at hw; omega
               case hlk => simp [gR, readW] at hlk; simp [key, readL, gR, readW, hc, hlk]
               case hdd => simpa [key, readL] using hdd
               case hne =>
                 intro c hck hpc
                 have := xt_inj hF h c k hck (by unfold preK at hpc; omega)
                   (by simp [key, kpc, rpOf, $hp:ident])
                 simpa [key, readL] using this
               case hdn =>
                 intro c hdc
                 have hsb := (h.priv c).seenB (Or.inr (by unfold detK at hdc; omega))
                 intro e
                 rw [e] at hsb
                 simp [key, readL, gR, readW, hrun, RUNNING] at hsb
               all_goals first | (l_role $hp; done) | (l_role $hp; simp_all; done) | skip
               · l_others
               · l_priv $hp
               · l_dead_keep $hp
               · l_aim_keep $hp
             · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
               · l_priv $hp
               l_roles $hp))

theorem s49 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 49) : L (step prog s k v) := by
  l_push hp
theorem s53 (hF : Sched s) (h : L s) (hp : (s.cpu k).pc = 53) : L (step prog s k v) := by
  l_push hp

end

/-! ## The step theorem -/

set_option maxRecDepth 100000 in
theorem Xpcs_eq : Xpcs =
    [1, 3, 37, 165, 70, 180, 126, 159, 161, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
     22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 43, 44, 45, 46, 47, 48, 49, 50,
     51, 52, 53, 54, 55, 56, 57, 58, 65, 66, 67, 73, 94, 127, 128, 132, 134, 142, 145, 148,
     151, 175, 176, 177, 183, 204, 237, 238, 242, 244, 252, 255, 258, 261] := by
  decide +kernel

/-- Every step the discipline allows keeps the invariant, given the
scheduler's facts of the state it leaves. -/
theorem L_step (hF : Sched s) (h : L s) (hal : Allowed s k v) : L (step prog s k v) := by
  by_cases hlt : (s.cpu k).pc < 271
  · rcases coverN _ hlt with hN | hX
    · obtain ⟨ins, hins, hn⟩ := allAt_mem tblN hN
      exact neutral_step hins hn h
    rw [Xpcs_eq] at hX
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp
    · exact s1 h hp
    · exact s3 hF h hp
    · exact s37 h hp
    · exact s165 h hp
    · exact s70 h hp
    · exact s180 h hp
    · exact s126 h hp
    · exact s159 h hp
    · exact s161 h hp
    · exact s9 h hp
    · exact s10 h hp
    · exact s11 h hp
    · exact s12 h hp
    · exact s13 h hp
    · exact s14 h hp
    · exact s15 h hp
    · exact s16 h hp
    · exact s17 h hp
    · exact s18 h hp
    · exact s19 h hp
    · exact s20 h hp
    · exact s21 h hp
    · exact s22 h hp
    · exact s23 h hp
    · exact s24 h hp
    · exact s25 hF h hp
    · exact s26 h hp
    · exact s27 h hp
    · exact s28 h hp
    · exact s29 h hp
    · exact s30 h hp
    · exact s31 h hp
    · exact s32 h hp
    · exact s33 h hp
    · exact s34 h hp
    · exact s35 h hp
    · exact s43 h hp
    · exact s44 h hp
    · exact s45 hF h hp
    · exact s46 hF h hal hp
    · exact s47 h hp
    · exact s48 hF h hp
    · exact s49 hF h hp
    · exact s50 h hp
    · exact s51 h hp
    · exact s52 hF h hp
    · exact s53 hF h hp
    · exact s54 h hp
    · exact s55 h hp
    · exact s56 h hp
    · exact s57 h hp
    · exact s58 h hp
    · exact s65 h hal hp
    · exact s66 h hp
    · exact s67 h hp
    · exact s73 hF h hp
    · exact s94 h hp
    · exact s127 hF h hp
    · exact s128 hF h hp
    · exact s132 hF h hp
    · exact s134 h hp
    · exact s142 hF h hp
    · exact s145 hF h hp
    · exact s148 hF h hp
    · exact s151 hF h hp
    · exact s175 h hal hp
    · exact s176 h hp
    · exact s177 h hp
    · exact s183 hF h hp
    · exact s204 h hp
    · exact s237 hF h hp
    · exact s238 hF h hp
    · exact s242 hF h hp
    · exact s244 h hp
    · exact s252 hF h hp
    · exact s255 hF h hp
    · exact s258 hF h hp
    · exact s261 hF h hp
  · have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
    rw [step_none hnone]; exact h

theorem L_init : L (init n) := by
  unfold L
  have hg : gR (init n).g = fun _ _ => 0 := by funext w i; simp [gR, init]
  rw [hg]
  refine ⟨fun c => ?_, Or.inl rfl, ?_, ?_, ⟨[], [], [], ?_⟩, ?_, ?_⟩
  · constructor <;> simp [key, kpc, rpOf, stB, pstB, seenK, init]
  · simp [holdK, key, kpc, rpOf, init]
  · intro c c' hc; simp [holdK, key, kpc, rpOf, init] at hc
  · refine ⟨Chain.nil, Chain.nil, by simp, ?_, ?_, fun _ => rfl, ?_, ?_⟩
    · intro τ hτ; simp at hτ
    · intro c hc; simp [takeK, key, kpc, rpOf, init] at hc
    · intro c hc; simp [preK, key, kpc, rpOf, init] at hc
    · intro c hc; simp [detK, key, kpc, rpOf, init] at hc
  · intro τ hτ; simp at hτ
  · intro c; simp [key, kpc, a24B, a25B, phi, init]

/-- Reachable under the discipline. -/
inductive DReach : Sys n → Prop
  | refl : DReach (init n)
  | next {s : Sys n} (k : Fin n) (v : Nat) : DReach s → Allowed s k v → DReach (step prog s k v)

/-- A disciplined run is a run. -/
theorem DReach.reach {s : Sys n} (h : DReach s) : Reach prog (init n) s := by
  induction h with
  | refl => exact Reach.refl
  | next k v _ _ ih => exact Reach.next k v ih

theorem sched_reach {s : Sys n} (hn : n ≤ NCPU) (h : DReach s) : Sched s :=
  sched_facts (sched_inv hn h.reach)

theorem L_reach {s : Sys n} (hn : n ≤ NCPU) (h : DReach s) : L s := by
  induction h with
  | refl => exact L_init
  | next k v hr hal ih => exact L_step (sched_reach hn hr) ih hal

end Threads.Life
