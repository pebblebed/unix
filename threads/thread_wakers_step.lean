-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.thread_wakers

/-!
# threads/thread_wakers_step.lean

The step theorem over threads/thread_wakers.lean's invariant:
`W_step`, for every step the wakers' discipline permits, given the
scheduler's facts and the lifetime invariant of the state it leaves.
Of the 271 instructions the 193 that threads/thread_life_inv.lean's
table calls neutral change nothing the token's invariant reads
(`neutral_frame`) and move no token; the other 78 are a theorem
each, most by one of two macros. The broad simp sets are why
`linter.unusedSimpArgs` is off here.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)

variable {n : Nat} {M : Nat → Prop} {s : Sys n} {k : Fin n} {v : Nat} {tok : Nat → Nat}

set_option hygiene false in
/-- This step moves no token. -/
macro "w_tok0 " hp:ident : tactic =>
  `(tactic| (have hg : gtok M s k v tok = tok := by simp [gtok, phi, $hp:ident]
             rw [hg]))

set_option hygiene false in
macro "w_open " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             unfold W
             simp only [key_upd]))

set_option hygiene false in
macro "w_H " hp:ident : tactic =>
  `(tactic| (intro τ
             simp [Hk, key, kpc, a24B, a25B, phi, readL, $hp:ident, upd_apply]))

macro "w_mem" : tactic =>
  `(tactic| (intros
             first
             | assumption
             | (simp_all [gR, readW, Store.set_def]; done)))

macro "w_fl" : tactic =>
  `(tactic| (intro τ; constructor <;> w_mem))

macro "w_pv" : tactic =>
  `(tactic| (intro c _
             first
             | exact ⟨rfl, rfl⟩
             | (simp [gR, readW, Store.set_def]; done)))

set_option hygiene false in
/-- The stepping CPU is not publishing, or stays so with what it
publishes unchanged. -/
macro "w_pub " hp:ident : tactic =>
  `(tactic| first
      | (simp [key, kpc, pubB, phi, $hp:ident]; done)
      | (intro _ _ _ hs; left
         simp [key, kpc, pubB, phi, $hp:ident, gR, readW, Store.set_def] at hs ⊢
         first | exact hs | simp_all))

set_option hygiene false in
macro "w_keep " hp:ident : tactic =>
  `(tactic| (refine WW.keep h k _ _ ?_ ?_ ?_ ?_ ?_ ?_
             · w_fl
             · w_H $hp
             · w_mem
             · w_mem
             · w_pv
             · w_pub $hp))

set_option hygiene false in
macro "w_local " hp:ident : tactic =>
  `(tactic| (have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             w_keep $hp))

set_option hygiene false in
macro "w_br " hp:ident : tactic =>
  `(tactic| (have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             split <;> w_keep $hp))

set_option hygiene false in
/-- The push's compare-and-swap of the zombie list's head. -/
macro "w_push " hp:ident : tactic =>
  `(tactic| (have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             by_cases hc : s.g "zombies" 0 = (s.cpu k).l "xold" <;> simp only [hc, ↓reduceIte] <;>
               w_keep $hp))

section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem w1 (hW : W M s tok) (hp : (s.cpu k).pc = 1) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w37 (hW : W M s tok) (hp : (s.cpu k).pc = 37) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w165 (hW : W M s tok) (hp : (s.cpu k).pc = 165) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w70 (hW : W M s tok) (hp : (s.cpu k).pc = 70) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w180 (hW : W M s tok) (hp : (s.cpu k).pc = 180) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w159 (hW : W M s tok) (hp : (s.cpu k).pc = 159) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w9 (hW : W M s tok) (hp : (s.cpu k).pc = 9) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w10 (hW : W M s tok) (hp : (s.cpu k).pc = 10) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w12 (hW : W M s tok) (hp : (s.cpu k).pc = 12) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w13 (hW : W M s tok) (hp : (s.cpu k).pc = 13) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w14 (hW : W M s tok) (hp : (s.cpu k).pc = 14) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w16 (hW : W M s tok) (hp : (s.cpu k).pc = 16) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w17 (hW : W M s tok) (hp : (s.cpu k).pc = 17) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w18 (hW : W M s tok) (hp : (s.cpu k).pc = 18) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w19 (hW : W M s tok) (hp : (s.cpu k).pc = 19) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w21 (hW : W M s tok) (hp : (s.cpu k).pc = 21) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w23 (hW : W M s tok) (hp : (s.cpu k).pc = 23) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w24 (hW : W M s tok) (hp : (s.cpu k).pc = 24) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w26 (hW : W M s tok) (hp : (s.cpu k).pc = 26) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w27 (hW : W M s tok) (hp : (s.cpu k).pc = 27) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w28 (hW : W M s tok) (hp : (s.cpu k).pc = 28) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w29 (hW : W M s tok) (hp : (s.cpu k).pc = 29) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w30 (hW : W M s tok) (hp : (s.cpu k).pc = 30) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w32 (hW : W M s tok) (hp : (s.cpu k).pc = 32) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w33 (hW : W M s tok) (hp : (s.cpu k).pc = 33) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w34 (hW : W M s tok) (hp : (s.cpu k).pc = 34) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w35 (hW : W M s tok) (hp : (s.cpu k).pc = 35) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w44 (hW : W M s tok) (hp : (s.cpu k).pc = 44) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w45 (hW : W M s tok) (hp : (s.cpu k).pc = 45) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w47 (hW : W M s tok) (hp : (s.cpu k).pc = 47) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w48 (hW : W M s tok) (hp : (s.cpu k).pc = 48) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w49 (hW : W M s tok) (hp : (s.cpu k).pc = 49) :
    W M (step prog s k v) (gtok M s k v tok) := by w_push hp
theorem w51 (hW : W M s tok) (hp : (s.cpu k).pc = 51) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w52 (hW : W M s tok) (hp : (s.cpu k).pc = 52) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w53 (hW : W M s tok) (hp : (s.cpu k).pc = 53) :
    W M (step prog s k v) (gtok M s k v tok) := by w_push hp
theorem w54 (hW : W M s tok) (hp : (s.cpu k).pc = 54) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w55 (hW : W M s tok) (hp : (s.cpu k).pc = 55) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w56 (hW : W M s tok) (hp : (s.cpu k).pc = 56) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w57 (hW : W M s tok) (hp : (s.cpu k).pc = 57) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w58 (hW : W M s tok) (hp : (s.cpu k).pc = 58) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w66 (hW : W M s tok) (hp : (s.cpu k).pc = 66) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w176 (hW : W M s tok) (hp : (s.cpu k).pc = 176) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w134 (hW : W M s tok) (hp : (s.cpu k).pc = 134) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w244 (hW : W M s tok) (hp : (s.cpu k).pc = 244) :
    W M (step prog s k v) (gtok M s k v tok) := by w_local hp
theorem w11 (hW : W M s tok) (hp : (s.cpu k).pc = 11) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br hp
theorem w15 (hW : W M s tok) (hp : (s.cpu k).pc = 15) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br hp
theorem w20 (hW : W M s tok) (hp : (s.cpu k).pc = 20) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br hp
theorem w22 (hW : W M s tok) (hp : (s.cpu k).pc = 22) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br hp
theorem w31 (hW : W M s tok) (hp : (s.cpu k).pc = 31) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br hp
theorem w43 (hW : W M s tok) (hp : (s.cpu k).pc = 43) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br hp
theorem w50 (hW : W M s tok) (hp : (s.cpu k).pc = 50) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br hp
theorem w126 (hW : W M s tok) (hp : (s.cpu k).pc = 126) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br hp
theorem w161 (hW : W M s tok) (hp : (s.cpu k).pc = 161) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br hp

/-! ### The state word -/

theorem w3 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 3) :
    W M (step prog s k v) (gtok M s k v tok) := by
  have hself := hF.initSelf k (by rw [hp]; decide)
  have hidk := hF.ids k
  have hsm := hF.small
  have hlt := k.isLt
  have h := hW
  unfold W at h
  w_tok0 hp
  w_open hp
  rw [gR_set (w := "state") rfl]
  refine WW.keep h k _ _ ?_ ?_ ?_ ?hst ?_ ?_
  case hst =>
    intro τ hw _ h0
    have hne : τ ≠ (s.cpu k).l "self" := by unfold isWorker NCPU at hw; unfold NCPU at hsm; omega
    simpa [Store.set_def, hne] using h0
  · w_fl
  · w_H hp
  · w_mem
  · w_pv
  · w_pub hp

set_option hygiene false in
/-- The arrival's RUNNABLE store: its thread is WAKING. -/
macro "w_arrive " hp:ident : tactic =>
  `(tactic| (have hcr := hF.crS k ((s.cpu k).l "t") ⟨rfl, Or.inr (by rw [$hp:ident]; decide)⟩
             have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             rw [gR_set (w := "state") rfl]
             refine WW.keep h k _ _ ?_ ?_ ?_ ?hst ?_ ?_
             case hst =>
               intro τ _ _ h0
               have hne : τ ≠ (s.cpu k).l "t" := fun e => by
                 rw [e] at h0; simp [gR, readW, hcr, WAKING] at h0
               simpa [Store.set_def, hne] using h0
             · w_fl
             · w_H $hp
             · w_mem
             · w_pv
             · w_pub $hp))

theorem w73 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 73) :
    W M (step prog s k v) (gtok M s k v tok) := by w_arrive hp
theorem w183 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 183) :
    W M (step prog s k v) (gtok M s k v tok) := by w_arrive hp

set_option hygiene false in
/-- The pick's claim: its thread is RUNNABLE. -/
macro "w_claim " hp:ident : tactic =>
  `(tactic| (have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             by_cases hc : s.g "state" ((s.cpu k).l "pt") = 2 <;> simp only [hc, ↓reduceIte]
             · rw [gR_set (w := "state") rfl]
               refine WW.keep h k _ _ ?_ ?_ ?_ ?hst ?_ ?_
               case hst =>
                 intro τ _ _ h0
                 have hne : τ ≠ (s.cpu k).l "pt" := fun e => by
                   rw [e] at h0; simp [gR, readW, hc] at h0
                 simpa [Store.set_def, hne] using h0
               · w_fl
               · w_H $hp
               · w_mem
               · w_pv
               · w_pub $hp
             · w_keep $hp))

theorem w94 (hW : W M s tok) (hp : (s.cpu k).pc = 94) :
    W M (step prog s k v) (gtok M s k v tok) := by w_claim hp
theorem w204 (hW : W M s tok) (hp : (s.cpu k).pc = 204) :
    W M (step prog s k v) (gtok M s k v tok) := by w_claim hp

set_option hygiene false in
/-- The yield's RUNNABLE store: the thread switched from is RUNNING. -/
macro "w_yield " hp:ident : tactic =>
  `(tactic| (have hpl := hF.pLoc k (by rw [$hp:ident]; decide)
             have hpw := hF.prevWorker k (by rw [$hp:ident]; decide)
             have hrun := hF.ownS k ((s.cpu k).l "p") (by rw [hpl]; exact hpw)
               (Or.inr (Or.inr ⟨hpl.symm, by rw [$hp:ident]; decide, by rw [$hp:ident]; decide,
                 by rw [$hp:ident]; decide⟩))
             have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             rw [gR_set (w := "state") rfl]
             refine WW.keep h k _ _ ?_ ?_ ?_ ?hst ?_ ?_
             case hst =>
               intro τ _ _ h0
               have hne : τ ≠ (s.cpu k).l "p" := fun e => by
                 rw [e] at h0; simp [gR, readW, hrun, RUNNING] at h0
               simpa [Store.set_def, hne] using h0
             · w_fl
             · w_H $hp
             · w_mem
             · w_pv
             · w_pub $hp))

theorem w148 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 148) :
    W M (step prog s k v) (gtok M s k v tok) := by w_yield hp
theorem w258 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 258) :
    W M (step prog s k v) (gtok M s k v tok) := by w_yield hp

set_option hygiene false in
/-- The publication: the thread switched from becomes BLOCKED. -/
macro "w_publish " hp:ident : tactic =>
  `(tactic| (have hpl := hF.pLoc k (by rw [$hp:ident]; decide)
             have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             rw [gR_set (w := "state") rfl]
             refine WW.keep h k _ _ ?_ ?_ ?_ ?hst ?_ ?hpub
             case hst =>
               intro τ _ _ h0
               by_cases e : τ = (s.cpu k).l "p" <;> simp [Store.set_def, e, h0]
             case hpub => intro _ _ _ _; right; simp [Store.set_def, gR, readW, key, hpl]
             · w_fl
             · w_H $hp
             · w_mem
             · w_pv))

theorem w151 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 151) :
    W M (step prog s k v) (gtok M s k v tok) := by w_publish hp
theorem w261 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 261) :
    W M (step prog s k v) (gtok M s k v tok) := by w_publish hp

set_option hygiene false in
/-- sched_finish's test for the idle thread: a parked thread being
published is a worker, so the test fails. -/
macro "w_br100 " hp:ident : tactic =>
  `(tactic| (have hpl := hF.pLoc k (by rw [$hp:ident]; decide)
             have hil := hF.idlLoc k (by rw [$hp:ident]; decide)
             have his := hF.idleSlot k (by rw [$hp:ident]; decide)
             have hidk := hF.ids k
             have hsm := hF.small
             have hlt := k.isLt
             have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             split <;> rename_i hc <;>
               (try simp only [beq_iff_eq] at hc) <;>
             · refine WW.keep h k _ _ ?_ ?_ ?_ ?_ ?_ ?hpub
               case hpub =>
                 first
                 | (intro _ _ _ hs; left
                    simp [key, kpc, pubB, phi, $hp:ident, gR, readW] at hs ⊢
                    exact hs)
                 | (intro _ hw _ _
                    simp [gR, readW, key, isWorker, NCPU] at hw
                    unfold NCPU at hsm
                    omega)
               · w_fl
               · w_H $hp
               · w_mem
               · w_mem
               · w_pv))

theorem w142 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 142) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br100 hp
theorem w252 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 252) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br100 hp

set_option hygiene false in
/-- sched_finish's test for a yield: a parked thread recorded
SCHED_BLOCK, so the test fails. -/
macro "w_br103 " hp:ident : tactic =>
  `(tactic| (have hps := hF.pstLoc k (by rw [$hp:ident]; decide)
             have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             split <;> rename_i hc <;>
               (try simp only [beq_iff_eq] at hc) <;>
             · refine WW.keep h k _ _ ?_ ?_ ?_ ?_ ?_ ?hpub
               case hpub =>
                 first
                 | (intro _ _ _ hs; left
                    simp [key, kpc, pubB, phi, $hp:ident, gR, readW] at hs ⊢
                    exact hs)
                 | (intro _ _ _ hs
                    simp [gR, readW, key] at hs
                    omega)
               · w_fl
               · w_H $hp
               · w_mem
               · w_mem
               · w_pv))

theorem w145 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 145) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br103 hp
theorem w255 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 255) :
    W M (step prog s k v) (gtok M s k v tok) := by w_br103 hp

/-! ### The thread switched from, recorded -/

set_option hygiene false in
macro "w_slot " hp:ident w:str : tactic =>
  `(tactic| (have hme := hF.me k (Or.inl (by rw [$hp:ident]; decide))
             have hids := hF.ids
             have h := hW
             unfold W at h
             w_tok0 $hp
             w_open $hp
             rw [gR_set (w := $w) rfl, hme]
             refine WW.keep h k _ _ ?_ ?_ ?_ ?_ ?hpv ?_
             case hpv =>
               intro c hck
               have hne : (s.cpu c).id ≠ (s.cpu k).id := by
                 rw [hids, hids]; exact fun e => hck (Fin.ext e)
               simp [Store.set_def, key, hne]
             · w_fl
             · w_H $hp
             · w_mem
             · w_mem
             · w_pub $hp))

theorem w127 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 127) :
    W M (step prog s k v) (gtok M s k v tok) := by w_slot hp "prev"
theorem w237 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 237) :
    W M (step prog s k v) (gtok M s k v tok) := by w_slot hp "prev"
theorem w128 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 128) :
    W M (step prog s k v) (gtok M s k v tok) := by
  w_slot hp "prevst"
theorem w238 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 238) :
    W M (step prog s k v) (gtok M s k v tok) := by
  w_slot hp "prevst"

/-! ### The switches -/

/-- thread_exit's switch: no token moves. -/
theorem w132 (hF : Sched s) (hW : W M s tok) (hp : (s.cpu k).pc = 132) :
    W M (step prog s k v) (gtok M s k v tok) := by
  obtain ⟨hne, hent⟩ := hF.swEntry k (by rw [hp]; decide)
  have h := hW
  unfold W at h
  w_tok0 hp
  w_open hp
  simp only [upd_ne _ _ _ _ hne]
  rcases phi_91 hent with hq | hq <;> simp only [hq] <;> w_keep hp

/-- A wait's switch: the thread switched from, if it recorded
SCHED_BLOCK, is enrolled. It was running, so its token was its own
and it has not exited. -/
theorem w242 (hF : Sched s) (hL : L s) (hW : W M s tok) (hp : (s.cpu k).pc = 242) :
    W M (step prog s k v) (gtok M s k v tok) := by
  obtain ⟨hne, hent⟩ := hF.swEntry k (by rw [hp]; decide)
  have hps := hF.prevSlot k (by rw [hp]; decide)
  have hcl := hF.curLocal k (by rw [hp]; decide)
  have h := hW
  unfold W at h
  by_cases hcnd : s.g "prevst" (s.cpu k).id = 2 ∧ NCPU < s.g "prev" (s.cpu k).id ∧
      ¬ M (s.g "prev" (s.cpu k).id)
  · have hx : s.g "prev" (s.cpu k).id = ar (s.cpu k) := by rw [hps, hcl]
    have hw : isWorker (ar (s.cpu k)) := by rw [← hx]; exact hcnd.2.1
    have hM : ¬ M (ar (s.cpu k)) := by rw [← hx]; exact hcnd.2.2
    have ht1 := tok_running hF hW k (by rw [hp]; decide) hw hM (by rw [hp]; decide)
    have hd1 := alive_running hF hL k (by rw [hp]; decide) hw (by rw [hp]; decide)
      (by rw [hp]; decide)
    have hfl := h.flag (ar (s.cpu k))
    simp only [gR, readW] at hfl
    have hd0 : s.g "dead" (ar (s.cpu k)) = 0 := by
      have : s.g "dead" (ar (s.cpu k)) ≤ 1 := by simpa using hfl
      omega
    rw [← hx] at ht1 hd0 hM
    have hg : gtok M s k v tok = setT tok (s.g "prev" (s.cpu k).id) 0 := by
      simp [gtok, phi, hp, hcnd.1, hcnd.2.1, hcnd.2.2]
    rw [hg]
    w_open hp
    simp only [upd_ne _ _ _ _ hne]
    rcases phi_91 hent with hq | hq <;> simp only [hq] <;>
    · refine WW.settle h k _ _ _ 0 (Or.inl rfl) (fun _ => ⟨id, fun _ h0 => h0⟩) ?_ ?hx
        (fun _ _ _ _ h0 => h0) (fun _ _ _ _ h0 => h0) (fun _ _ => ⟨rfl, rfl⟩) ?_ ?hpx
      case hx =>
        intro c _ hh
        have := (h.hand c _ hM).2 hh
        omega
      case hpx =>
        intro _ _
        refine ⟨by simpa [gR, readW] using hd0, Or.inr ⟨k, ?_, ?_, ?_⟩⟩ <;>
          simp [upd_same, key, kpc, pubB, phi, gR, readW, hcnd.1]
      · intro τ; simp [Hk, key, kpc, a24B, a25B, phi, readL, hp, upd_apply]
      · simp [key, kpc, pubB, phi, hp]
  · have p1 : phi 242 ≠ 23 := by decide
    have p2 : phi 242 ≠ 25 := by decide
    have p3 : (242 : Nat) ≠ 25 := by decide
    have hg : gtok M s k v tok = tok := by
      simp only [gtok, hp, p1, p2, p3, ↓reduceIte]
      split
      · rename_i hh; exact absurd hh.2 hcnd
      · rfl
    rw [hg]
    w_open hp
    simp only [upd_ne _ _ _ _ hne]
    rcases phi_91 hent with hq | hq <;> simp only [hq] <;> w_keep hp

/-! ### The token's moves -/

set_option hygiene false in
/-- An arrival's choice: the discipline says its thread is enrolled,
or of `M`. -/
macro "w_take " hp:ident : tactic =>
  `(tactic| (have hal1 := hal.1 (by rw [$hp:ident]; decide)
             have h := hW
             unfold W at h
             by_cases hM : M (tgt v)
             · have hg : gtok M s k v tok = tok := by simp [gtok, phi, $hp:ident, hM]
               rw [hg]
               w_open $hp
               refine WW.imm_step h k _ _ ?_ (fun _ => rfl) (fun _ _ h0 => h0)
                 (fun _ _ => ⟨rfl, rfl⟩) ?_
               · intro τ hτ
                 have hne : tgt v ≠ τ := fun e => hτ (e ▸ hM)
                 simp only [tgt] at hne
                 simp [Hk, key, kpc, a24B, a25B, phi, readL, $hp:ident, upd_apply]
                 exact hne
               · simp [key, kpc, pubB, phi, $hp:ident]
             · have hx0 : tok (tgt v) = 0 := by
                 rcases hal1 with e | e
                 · exact e
                 · exact absurd e hM
               have hg : gtok M s k v tok = setT tok (tgt v) (2 + k.val) := by
                 simp [gtok, phi, $hp:ident, hM]
               rw [hg]
               w_open $hp
               refine WW.take h k _ (tgt v) ?_ ?_ hx0 ?_
               · intro τ; simp [Hk, key, kpc, a24B, a25B, phi, $hp:ident]
               · intro τ
                 simp only [Hk, key, kpc, a24B, a25B, phi, readL, tgt, upd_apply]
                 simp
                 exact eq_comm
               · simp [key, kpc, pubB, phi, $hp:ident]))

theorem w65 (hW : W M s tok) (hal : WAllowed M s tok k v) (hp : (s.cpu k).pc = 65) :
    W M (step prog s k v) (gtok M s k v tok) := by
  w_take hp
theorem w175 (hW : W M s tok) (hal : WAllowed M s tok k v) (hp : (s.cpu k).pc = 175) :
    W M (step prog s k v) (gtok M s k v tok) := by
  w_take hp

set_option hygiene false in
/-- The wake's compare-and-swap of a thread of `M`: no token moves. -/
macro "w_casM " hp:ident : tactic =>
  `(tactic| (have hg : gtok M s k v tok = tok := by simp [gtok, phi, $hp:ident, hM]
             rw [hg]
             w_open $hp
             by_cases hc : s.g "state" ((s.cpu k).l "t") = 0 <;> simp only [hc, ↓reduceIte]
             · rw [gR_set (w := "state") rfl]
               refine WW.imm_step h k _ _ ?_ (fun _ => by simp [Store.set_def]) ?hst ?_ ?_
               case hst =>
                 intro τ hτ h0
                 have hne : τ ≠ (s.cpu k).l "t" := fun e => hτ (e ▸ hM)
                 simpa [Store.set_def, hne] using h0
               · intro τ hτ
                 constructor
                 · intro hh; simp [Hk, key, kpc, a24B, a25B, phi] at hh
                 · intro hh; exact absurd (hkx τ hh ▸ hM) hτ
               · w_pv
               · simp [key, kpc, pubB, phi, $hp:ident]
             · refine WW.imm_step h k _ _ ?_ (fun _ => rfl) (fun _ _ h0 => h0)
                 (fun _ _ => ⟨rfl, rfl⟩) ?_
               · intro τ hτ
                 constructor
                 · intro hh; simp [Hk, key, kpc, a24B, a25B, phi] at hh
                 · intro hh; exact absurd (hkx τ hh ▸ hM) hτ
               · simp [key, kpc, pubB, phi, $hp:ident]))

set_option hygiene false in
/-- The wake's compare-and-swap: the token goes to the thread, woken,
or back to its queue. -/
macro "w_cas " hp:ident : tactic =>
  `(tactic| (have h := hW
             unfold W at h
             have ha : Hk (key (s.cpu k)) ((s.cpu k).l "t") :=
               Or.inr ⟨by simp [key, kpc, a25B, phi, $hp:ident], by simp [key, readL]⟩
             have hkx : ∀ τ, Hk (key (s.cpu k)) τ → τ = (s.cpu k).l "t" := by
               intro τ hh
               simp [Hk, key, kpc, a24B, a25B, phi, readL, $hp:ident] at hh
               exact hh.symm
             by_cases hM : M ((s.cpu k).l "t")
             · w_casM $hp
             have htk := (h.hand k _ hM).2 ha
             have hx : ∀ c, c ≠ k → ¬ Hk (key (s.cpu c)) ((s.cpu k).l "t") := fun c hck hh => by
               have := (h.hand c _ hM).2 hh
               exact hck (Fin.ext (by omega))
             have hH' : ∀ (κ' : Key), κ'.k.a24 = false → κ'.k.a25 = false →
                 ∀ τ, Hk κ' τ ↔ (Hk (key (s.cpu k)) τ ∧ τ ≠ (s.cpu k).l "t") := by
               intro κ' e1 e2 τ
               constructor
               · intro hh; simp [Hk, e1, e2] at hh
               · rintro ⟨hh, hne⟩; exact absurd (hkx τ hh) hne
             by_cases hc : s.g "state" ((s.cpu k).l "t") = 0
             · have hg : gtok M s k v tok = setT tok ((s.cpu k).l "t") 1 := by
                 simp [gtok, phi, $hp:ident, hc, hM]
               rw [hg]
               w_open $hp
               simp only [hc, ↓reduceIte]
               rw [gR_set (w := "state") rfl]
               refine WW.settle h k _ _ _ 1 (Or.inr rfl) ?_ (hH' _ ?_ ?_) hx ?_ ?hst ?_ ?_ ?_
               case hst => intro τ _ hne _ h0; simpa [Store.set_def, hne] using h0
               · w_fl
               · simp [key, kpc, a24B, phi]
               · simp [key, kpc, a25B, phi]
               · w_mem
               · w_pv
               · simp [key, kpc, pubB, phi, $hp:ident]
               · intro e; cases e
             · have hg : gtok M s k v tok = setT tok ((s.cpu k).l "t") 0 := by
                 simp [gtok, phi, $hp:ident, hc, hM]
               rw [hg]
               w_open $hp
               simp only [hc, ↓reduceIte]
               refine WW.settle h k _ _ _ 0 (Or.inl rfl) (fun _ => ⟨id, fun _ h0 => h0⟩)
                 (hH' _ ?_ ?_) hx (fun _ _ _ _ h0 => h0) (fun _ _ _ _ h0 => h0)
                 (fun _ _ => ⟨rfl, rfl⟩) ?_ ?hpx
               case hpx =>
                 intro _ hw
                 exact park_step h k _ _ _ hw hM (by rw [htk]; omega) id id
                   (fun _ _ => ⟨rfl, rfl⟩)
                   (fun hcc => by simp [key, kpc, pubB, phi, $hp:ident] at hcc)
               · simp [key, kpc, a24B, phi]
               · simp [key, kpc, a25B, phi]
               · simp [key, kpc, pubB, phi, $hp:ident]))

theorem w67 (hW : W M s tok) (hp : (s.cpu k).pc = 67) :
    W M (step prog s k v) (gtok M s k v tok) := by w_cas hp
theorem w177 (hW : W M s tok) (hp : (s.cpu k).pc = 177) :
    W M (step prog s k v) (gtok M s k v tok) := by w_cas hp

/-- thread_free: the record goes back to the cache. It had exited, so
its token was its own. -/
theorem w25 (hL : L s) (hW : W M s tok) (hp : (s.cpu k).pc = 25) :
    W M (step prog s k v) (gtok M s k v tok) := by
  have h := hW
  unfold W at h
  unfold L at hL
  have hk := hL.priv k
  have hsb := hk.seenB
  have hdd := hk.detDead
  simp [seenK, key, kpc, rpOf, readL, gR, readW, hp] at hsb hdd
  have hw := (hL.dead ((s.cpu k).l "rz") (by simpa [gR, readW] using hdd)).1
  have hM : ¬ M ((s.cpu k).l "rz") := fun m => by
    have := h.imm _ m
    simp [gR, readW, hdd] at this
  have ht1 : tok ((s.cpu k).l "rz") = 1 := Classical.byContradiction fun ht => by
    have := (h.park _ hw hM ht).1
    simp [gR, readW, hdd] at this
  have hg : gtok M s k v tok = setT tok ((s.cpu k).l "rz") 0 := by simp [gtok, phi, hp]
  rw [hg]
  w_open hp
  rw [gR_set (w := "dead") rfl]
  refine WW.settle h k _ _ _ 0 (Or.inl rfl) ?hfl ?_ ?hx ?hd ?_ ?_ ?_ ?hpx
  case hfl =>
    intro τ
    refine ⟨fun h0 => ?_, fun _ h0 => ?_⟩ <;>
      by_cases e : τ = (s.cpu k).l "rz" <;> simp [Store.set_def, e, h0]
  case hx =>
    intro c _ hh
    have := (h.hand c _ hM).2 hh
    omega
  case hd => intro τ _ hne _ h0; simpa [Store.set_def, hne] using h0
  case hpx =>
    intro _ _
    exact ⟨by simp [Store.set_def], Or.inl (by simpa [Store.set_def, gR, readW] using hsb)⟩
  · intro τ; simp [Hk, key, kpc, a24B, a25B, phi, readL, hp, upd_apply]
  · w_mem
  · w_pv
  · simp [key, kpc, pubB, phi, hp]

/-- thread_exit's mark: the thread is running and not of `M`, so its
token is its own and no parked thread is marked. -/
theorem w46 (hF : Sched s) (hL : L s) (hW : W M s tok) (hal : WAllowed M s tok k v)
    (hp : (s.cpu k).pc = 46) :
    W M (step prog s k v) (gtok M s k v tok) := by
  have hM := hal.2 hp
  have ht1 := tok_exit hF hL hW hM hp
  have h := hW
  unfold W at h
  w_tok0 hp
  w_open hp
  rw [gR_set (w := "dead") rfl]
  refine WW.keep h k _ _ ?hfl ?_ ?hd ?_ ?_ ?_
  case hfl =>
    intro τ
    refine ⟨fun h0 => ?_, fun hτ h0 => ?_⟩
    · by_cases e : τ = (s.cpu k).l "xt" <;> simp [Store.set_def, e, h0]
    · have hne : τ ≠ (s.cpu k).l "xt" := fun e => hM (e ▸ hτ)
      simpa [Store.set_def, hne] using h0
  case hd =>
    intro τ _ ht h0
    have hne : τ ≠ (s.cpu k).l "xt" := fun e => ht (e ▸ ht1)
    simpa [Store.set_def, hne] using h0
  · w_H hp
  · w_mem
  · w_pv
  · w_pub hp

end

/-! ## The step theorem -/

set_option maxRecDepth 100000 in
theorem Npcs_quiet :
    Npcs.all (fun p => phi p != 23 && phi p != 25 && p != 25 && p != 242) = true := by
  decide +kernel

theorem phi_past {p : Nat} (h : 271 ≤ p) : phi p = 119 := by
  unfold phi
  repeat' split
  all_goals omega

/-- Every step the wakers' discipline allows keeps the token's
invariant, given the scheduler's facts and the lifetime invariant of
the state it leaves. -/
theorem W_step (hF : Sched s) (hL : L s) (hW : W M s tok) (hal : WAllowed M s tok k v) :
    W M (step prog s k v) (gtok M s k v tok) := by
  by_cases hlt : (s.cpu k).pc < 271
  · rcases coverN _ hlt with hN | hX
    · obtain ⟨ins, hins, hn⟩ := allAt_mem tblN hN
      obtain ⟨hg, hk⟩ := neutral_frame (v := v) hins hn
      have hq := List.all_eq_true.1 Npcs_quiet _ hN
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
      have hgt : gtok M s k v tok = tok := by simp [gtok, hq.1.1.1, hq.1.1.2, hq.1.2, hq.2]
      rw [hgt]
      exact W_congr M hg hk hW
    rw [Xpcs_eq] at hX
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp
    · exact w1 hW hp
    · exact w3 hF hW hp
    · exact w37 hW hp
    · exact w165 hW hp
    · exact w70 hW hp
    · exact w180 hW hp
    · exact w126 hW hp
    · exact w159 hW hp
    · exact w161 hW hp
    · exact w9 hW hp
    · exact w10 hW hp
    · exact w11 hW hp
    · exact w12 hW hp
    · exact w13 hW hp
    · exact w14 hW hp
    · exact w15 hW hp
    · exact w16 hW hp
    · exact w17 hW hp
    · exact w18 hW hp
    · exact w19 hW hp
    · exact w20 hW hp
    · exact w21 hW hp
    · exact w22 hW hp
    · exact w23 hW hp
    · exact w24 hW hp
    · exact w25 hL hW hp
    · exact w26 hW hp
    · exact w27 hW hp
    · exact w28 hW hp
    · exact w29 hW hp
    · exact w30 hW hp
    · exact w31 hW hp
    · exact w32 hW hp
    · exact w33 hW hp
    · exact w34 hW hp
    · exact w35 hW hp
    · exact w43 hW hp
    · exact w44 hW hp
    · exact w45 hW hp
    · exact w46 hF hL hW hal hp
    · exact w47 hW hp
    · exact w48 hW hp
    · exact w49 hW hp
    · exact w50 hW hp
    · exact w51 hW hp
    · exact w52 hW hp
    · exact w53 hW hp
    · exact w54 hW hp
    · exact w55 hW hp
    · exact w56 hW hp
    · exact w57 hW hp
    · exact w58 hW hp
    · exact w65 hW hal hp
    · exact w66 hW hp
    · exact w67 hW hp
    · exact w73 hF hW hp
    · exact w94 hW hp
    · exact w127 hF hW hp
    · exact w128 hF hW hp
    · exact w132 hF hW hp
    · exact w134 hW hp
    · exact w142 hF hW hp
    · exact w145 hF hW hp
    · exact w148 hF hW hp
    · exact w151 hF hW hp
    · exact w175 hW hal hp
    · exact w176 hW hp
    · exact w177 hW hp
    · exact w183 hF hW hp
    · exact w204 hW hp
    · exact w237 hF hW hp
    · exact w238 hF hW hp
    · exact w242 hF hL hW hp
    · exact w244 hW hp
    · exact w252 hF hW hp
    · exact w255 hF hW hp
    · exact w258 hF hW hp
    · exact w261 hF hW hp
  · have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
    have hph := phi_past (Nat.le_of_not_lt hlt)
    have hgt : gtok M s k v tok = tok := by
      have h1 : (s.cpu k).pc ≠ 25 := by omega
      have h2 : (s.cpu k).pc ≠ 242 := by omega
      simp [gtok, hph, h1, h2]
    rw [step_none hnone, hgt]; exact hW

end Threads.Life
