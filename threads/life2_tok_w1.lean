-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_tok_tac

/-!
# threads/life2_tok_w1.lean

The token's step theorem (threads/life2_tok.lean), first window: the
instructions of the work up to the waker that the token's frame does
not cover (pcs 1 to 121; `tLeft`). The reaper's reset at 42 takes an
exited thread published BLOCKED from the lifetime invariant; the
cache's push and pop (51, 52, 79, 80) take the lock's exclusion.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Threads.Life2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (nx readL readW gR)

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

theorem t1 (h : T s) (hp : (s.cpu k).pc = 1) : T (step prog s k v) := by t_local hp 1
theorem t7 (h : T s) (hp : (s.cpu k).pc = 7) : T (step prog s k v) := by t_local hp 7
theorem t8 (h : T s) (hp : (s.cpu k).pc = 8) : T (step prog s k v) := by t_local hp 8
theorem t9 (h : T s) (hp : (s.cpu k).pc = 9) : T (step prog s k v) := by t_local hp 9
theorem t10 (h : T s) (hp : (s.cpu k).pc = 10) : T (step prog s k v) := by t_local hp 10
theorem t20 (h : T s) (hp : (s.cpu k).pc = 20) : T (step prog s k v) := by t_local hp 20
theorem t27 (h : T s) (hp : (s.cpu k).pc = 27) : T (step prog s k v) := by t_local hp 27
theorem t38 (h : T s) (hp : (s.cpu k).pc = 38) : T (step prog s k v) := by t_local hp 38
theorem t50 (h : T s) (hp : (s.cpu k).pc = 50) : T (step prog s k v) := by t_local hp 50
theorem t58 (h : T s) (hp : (s.cpu k).pc = 58) : T (step prog s k v) := by t_local hp 58
theorem t76 (h : T s) (hp : (s.cpu k).pc = 76) : T (step prog s k v) := by t_local hp 76
theorem t78 (h : T s) (hp : (s.cpu k).pc = 78) : T (step prog s k v) := by t_local hp 78
theorem t90 (h : T s) (hp : (s.cpu k).pc = 90) : T (step prog s k v) := by t_local hp 90
theorem t91 (h : T s) (hp : (s.cpu k).pc = 91) : T (step prog s k v) := by t_local hp 91
theorem t94 (h : T s) (hp : (s.cpu k).pc = 94) : T (step prog s k v) := by t_local hp 94
theorem t107 (h : T s) (hp : (s.cpu k).pc = 107) : T (step prog s k v) := by t_local hp 107
theorem t108 (h : T s) (hp : (s.cpu k).pc = 108) : T (step prog s k v) := by t_local hp 108
theorem t112 (h : T s) (hp : (s.cpu k).pc = 112) : T (step prog s k v) := by t_local hp 112
theorem t113 (h : T s) (hp : (s.cpu k).pc = 113) : T (step prog s k v) := by t_local hp 113
theorem t116 (h : T s) (hp : (s.cpu k).pc = 116) : T (step prog s k v) := by t_local hp 116
theorem t118 (h : T s) (hp : (s.cpu k).pc = 118) : T (step prog s k v) := by t_local hp 118
theorem t119 (h : T s) (hp : (s.cpu k).pc = 119) : T (step prog s k v) := by t_local hp 119
theorem t120 (h : T s) (hp : (s.cpu k).pc = 120) : T (step prog s k v) := by t_local hp 120

theorem t68 (h : T s) (hp : (s.cpu k).pc = 68) : T (step prog s k v) := by t_br hp 68
theorem t77 (h : T s) (hp : (s.cpu k).pc = 77) : T (step prog s k v) := by t_br hp 77
theorem t93 (h : T s) (hp : (s.cpu k).pc = 93) : T (step prog s k v) := by t_br hp 93
theorem t101 (h : T s) (hp : (s.cpu k).pc = 101) : T (step prog s k v) := by t_br hp 101
theorem t115 (h : T s) (hp : (s.cpu k).pc = 115) : T (step prog s k v) := by t_br hp 115
theorem t117 (h : T s) (hp : (s.cpu k).pc = 117) : T (step prog s k v) := by t_br hp 117

/-- The reaper's exchange of the zombie list: no word of the token's. -/
theorem t29 (h : T s) (hp : (s.cpu k).pc = 29) : T (step prog s k v) := by
  t_old hp
  t_open hp 29
  rw [gM_set_ne (w := "zombies") rfl]
  refine TI.local h ?_ ?_ ?_ ?_
  · t_tc
  · t_hands hp
  · t_hands hp
  · t_hands hp

/-- A CPU's first store of its idle thread's state: not a worker's. -/
theorem t3 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 3) : T (step prog s k v) := by
  have hself := hF.initSelf k (by omega)
  have hsm := id_small hF k
  t_keep hp 3 "state"
  case hO => t_oth
  case hrn => t_hrn
  case hpv => t_hpv
  case hwp => t_hands hp
  case hst =>
    intro τ hw hs
    rw [isWorker_iff] at hw
    have hne : τ ≠ (s.cpu k).l "self" := by omega
    simpa [Store.set_def, hne] using hs

/-- thread_free's reset of the mark: the exited thread, published
BLOCKED, is a record in the reaper's hand. -/
theorem t42 (hL : L2 s) (h : T s) (hp : (s.cpu k).pc = 42) : T (step prog s k v) := by
  have hct : (s.cpu k).l "ct" = (s.cpu k).l "rz" := by
    simpa [keyG, tcls, tL, hp] using (h.cpu k).ctrz
  have hpr := hL.priv k
  have hsb := hpr.seenB
  have hdd := hpr.detDead
  simp [Threads.Life.seenK, key2, kpc2, pcc, rp2, readL, gR, readW, hp] at hsb hdd
  have hwk : isWorker ((s.cpu k).l "rz") := (hL.dead _ (by simpa [gR, readW] using hdd)).1
  rw [← hct] at hsb hdd hwk
  obtain ⟨Lc0, hT0⟩ := h.glob
  have hbn : gM tW s.g "born" ((s.cpu k).l "ct") ≠ 0 := fun hz => by
    have := ((hT0.th _ hwk).unborn hz).2.1
    simp [gM, tW] at this
    omega
  have hbd := hT0.bornR _ hbn
  t_old hp
  t_open hp 42
  rw [gM_set (w := "dead") rfl]
  t_one hp ((s.cpu k).l "ct")
  case hbR => intro hb; left; simpa [Store.set_def] using hb
  case he01 => simpa [Store.set_def] using hT0.enr01 _
  case hd01 => simp [Store.set_def]
  case hX =>
    intro Lc hT hw
    refine (hT.th _ hw).reset (hT.enr01 _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [gM, tW] using hdd
    · simpa [gM, tW] using hsb
    · simp [Store.set_def]
    · simp [Store.set_def]
    · simp [Store.set_def]
    · simp [Store.set_def]
    · simp [tentK, keyG, tcls]

/-- The push's store of the link: of a record in hand, off the list. -/
theorem t51 (hC : CL s) (h : T s) (hp : (s.cpu k).pc = 51) : T (step prog s k v) := by
  have hct := (h.cpu k).rctW
  simp [keyG, tcls, tL, hp] at hct
  have hfm : firmK (tkey (s.cpu k)) ((s.cpu k).l "ct") := by simp [firmK, keyG, tcls, tL, hp]
  t_keep hp 51 "reap_next"
  case hO => t_oth_cache hp
  case hst => t_hst
  case hpv => t_hpv
  case hwp => t_hands hp
  case hrn =>
    intro Lc hT a ha
    have hnm := ((hT.th _ (by rw [isWorker_iff]; omega)).firmQ k hfm).2.2.2.2
    have hne : a ≠ (s.cpu k).l "ct" := fun e => hnm (e ▸ ha)
    simp [Store.set_def, hne]

/-- The push's store of the head: the record is cached. -/
theorem t52 (hC : CL s) (h : T s) (hp : (s.cpu k).pc = 52) : T (step prog s k v) := by
  have hct := (h.cpu k).rctW
  simp [keyG, tcls, tL, hp] at hct
  have h1 := (h.cpu k).lnk52
  have h2 := (h.cpu k).hHead
  simp [keyG, tcls, tL, hp] at h1 h2
  t_old hp
  t_open hp 52
  rw [gM_set (w := "chead") rfl]
  refine TI.push h _ ?hK ?hO ?hx ?hf ?hlk ?hk ?hwp
  case hK => t_tc
  case hO => t_oth_cache hp
  case hx => rw [isWorker_iff]; omega
  case hf => simp [firmK, keyG, tcls, tL, hp]
  case hlk => rw [h1, h2]
  case hk => intro τ; simp [heldK, firmK, tentK, keyG, tcls, upd_apply]
  case hwp => t_hands hp

/-- The pop's store of the head: the first record is in hand. -/
theorem t79 (hC : CL s) (h : T s) (hp : (s.cpu k).pc = 79) : T (step prog s k v) := by
  have hch := (h.cpu k).ctHead
  have h79 := (h.cpu k).h79
  simp [keyG, tcls, tL, hp] at hch h79
  obtain ⟨Lc0, hT0⟩ := h.glob
  have hm0 : (s.cpu k).l "ct" ∈ Lc0 := by
    have := hT0.chain.head_mem (by rw [← hch]; exact h79.1)
    rwa [← hch] at this
  have hwk := hT0.mem _ hm0
  have hbd := hT0.bornR _ ((hT0.th _ hwk).cached hm0).1
  t_old hp
  t_open hp 79
  rw [gM_set (w := "chead") rfl]
  refine TI.pop h ((s.cpu k).l "ct") _ ?hK ?hO ?hx ?hx0 ?hv ?hfirm ?htent ?hwp
  case hK => t_tc
  case hO => t_oth_cache hp
  case hx => exact hch.symm
  case hx0 => exact h79.1
  case hv => exact h79.2
  case hfirm => t_hands' hp
  case htent => t_hands' hp
  case hwp => t_hands hp

/-- The pop's clear of the link: of the record in hand, or of none. -/
theorem t80 (hC : CL s) (h : T s) (hp : (s.cpu k).pc = 80) : T (step prog s k v) := by
  have hct := (h.cpu k).ctW
  simp [keyG, tcls, tL, hp] at hct
  have hfm : firmK (tkey (s.cpu k)) ((s.cpu k).l "ct") := by simp [firmK, keyG, tcls, tL, hp]
  t_keep hp 80 "reap_next"
  case hO => t_oth_cache hp
  case hst => t_hst
  case hpv => t_hpv
  case hwp => t_hands hp
  case hrn =>
    intro Lc hT a ha
    have hne : a ≠ (s.cpu k).l "ct" := by
      intro e
      rw [e] at ha
      rcases hct with h0 | hw
      · exact hT.chain.mem_ne_zero ha h0
      · exact ((hT.th _ (by rw [isWorker_iff]; omega)).firmQ k hfm).2.2.2.2 ha
    simp [Store.set_def, hne]

/-- thread_unit_new's exchange of `born`. -/
theorem t92 (h : T s) (hp : (s.cpu k).pc = 92) : T (step prog s k v) := by
  have hu := (h.cpu k).uW
  simp [keyG, tcls, tL, hp] at hu
  obtain ⟨Lc0, hT0⟩ := h.glob
  t_old hp
  t_open hp 92
  by_cases hc : s.g "born" ((s.cpu k).l "u") = 0 <;> simp only [hc, ↓reduceIte]
  · rw [gM_set (w := "born") rfl]
    t_one hp ((s.cpu k).l "u")
    case hbR => intro _; exact Or.inr hu
    case he01 => simpa [Store.set_def] using hT0.enr01 _
    case hd01 => simpa [Store.set_def] using hT0.dead01 _
    case hX =>
      intro Lc hT hw
      refine (hT.th _ hw).fresh ?_ ?_ ?_ ?_ ?_ ?_
      · simpa [gM, tW] using hc
      · simp [Store.set_def]
      · simp [Store.set_def]
      · simp [Store.set_def]
      · simp [Store.set_def]
      · simp [tentK, keyG, tcls]
  · refine TI.local h ?_ ?_ ?_ ?_
    · t_tc
    · t_hands hp
    · t_hands hp
    · t_hands hp

/-- The waker's exchange of the enrolment. -/
theorem t114 (h : T s) (hp : (s.cpu k).pc = 114) : T (step prog s k v) := by
  obtain ⟨Lc0, hT0⟩ := h.glob
  t_old hp
  t_open hp 114
  by_cases hc : s.g "enr" ((s.cpu k).l "wx") = 1 <;> simp only [hc, ↓reduceIte]
  · -- a thread whose enrolment is there to take is not the arrival's target already
    have hntg : (s.cpu k).l "hv" = 1 → (s.cpu k).l "tg" ≠ (s.cpu k).l "wx" := by
      intro hv1 e
      have hfk : firmK (tkey (s.cpu k)) ((s.cpu k).l "wx") := by
        simp [firmK, keyG, tcls, tL, hp, hv1, e]
      have := ((hT0.th _ (by rw [isWorker_iff]; omega)).firmQ k hfk).2.2.2.1
      simp [gM, tW] at this
      omega
    rw [gM_set (w := "enr") rfl]
    t_one hp ((s.cpu k).l "wx")
    case hbR => intro hb; left; simpa [Store.set_def] using hb
    case he01 => simp [Store.set_def]
    case hd01 => simpa [Store.set_def] using hT0.dead01 _
    case hX =>
      intro Lc hT hw
      refine (hT.th _ hw).taken ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simpa [gM, tW] using hc
      · simp [Store.set_def]
      · simp [Store.set_def]
      · simp [Store.set_def]
      · simp [Store.set_def]
      · intro c; simp [Store.set_def]
      · simp [firmK, keyG, tcls, tL, upd_apply]
        simp_all
      · intro hf
        simp [wayK, pubK, armedK, keyG, tcls, awOf, hp] at hf
  · refine TI.local h ?_ ?_ ?_ ?_
    · t_tc
    · t_hands hp
    · t_hands hp
    · t_hands hp

/-- The waker gives the enrolment back. -/
theorem t121 (h : T s) (hp : (s.cpu k).pc = 121) : T (step prog s k v) := by
  obtain ⟨Lc0, hT0⟩ := h.glob
  t_old hp
  t_open hp 121
  rw [gM_set (w := "enr") rfl]
  t_one hp ((s.cpu k).l "wx")
  case hbR => intro hb; left; simpa [Store.set_def] using hb
  case he01 => simp [Store.set_def]
  case hd01 => simpa [Store.set_def] using hT0.dead01 _
  case hX =>
    intro Lc hT hw
    refine (hT.th _ hw).given ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [tentK, keyG, tcls, tL, hp]
    · simp [Store.set_def]
    · simp [Store.set_def]
    · simp [Store.set_def]
    · intro c; simp [Store.set_def]
    · simp [heldK, firmK, tentK, keyG, tcls, tL, upd_apply]
      simp_all
    · intro hf
      simp [wayK, pubK, armedK, keyG, tcls, awOf, hp] at hf

end Threads.Life2
