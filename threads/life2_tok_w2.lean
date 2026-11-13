-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_tok_tac

/-!
# threads/life2_tok_w2.lean

The token's step theorem (threads/life2_tok.lean), second window: the
exit, the enrolment, and `schedule` and sched_finish (pcs 150 to 390
of `tLeft`). The exit's mark (153) and the enrolment (166) are of the
running thread, which is in no hand and on no other CPU's way; the
arrival's compare-and-swap (186) is the holder's; the scheduler's
other stores of the state word (220, 264, 307, 385) are to threads
that are not BLOCKED, and its publication (390) makes one BLOCKED;
the switch (343) hands an armed CPU's thread to its publication.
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

theorem t162 (h : T s) (hp : (s.cpu k).pc = 162) : T (step prog s k v) := by t_local hp 162
theorem t164 (h : T s) (hp : (s.cpu k).pc = 164) : T (step prog s k v) := by t_local hp 164
theorem t167 (h : T s) (hp : (s.cpu k).pc = 167) : T (step prog s k v) := by t_local hp 167
theorem t168 (h : T s) (hp : (s.cpu k).pc = 168) : T (step prog s k v) := by t_local hp 168
theorem t169 (h : T s) (hp : (s.cpu k).pc = 169) : T (step prog s k v) := by t_local hp 169
theorem t173 (h : T s) (hp : (s.cpu k).pc = 173) : T (step prog s k v) := by t_local hp 173
theorem t174 (h : T s) (hp : (s.cpu k).pc = 174) : T (step prog s k v) := by t_local hp 174
theorem t181 (h : T s) (hp : (s.cpu k).pc = 181) : T (step prog s k v) := by t_local hp 181
theorem t182 (h : T s) (hp : (s.cpu k).pc = 182) : T (step prog s k v) := by t_local hp 182
theorem t184 (h : T s) (hp : (s.cpu k).pc = 184) : T (step prog s k v) := by t_local hp 184
theorem t185 (h : T s) (hp : (s.cpu k).pc = 185) : T (step prog s k v) := by t_local hp 185
theorem t189 (h : T s) (hp : (s.cpu k).pc = 189) : T (step prog s k v) := by t_local hp 189
theorem t229 (h : T s) (hp : (s.cpu k).pc = 229) : T (step prog s k v) := by t_local hp 229
theorem t230 (h : T s) (hp : (s.cpu k).pc = 230) : T (step prog s k v) := by t_local hp 230
theorem t320 (h : T s) (hp : (s.cpu k).pc = 320) : T (step prog s k v) := by t_local hp 320
theorem t322 (h : T s) (hp : (s.cpu k).pc = 322) : T (step prog s k v) := by t_local hp 322
theorem t323 (h : T s) (hp : (s.cpu k).pc = 323) : T (step prog s k v) := by t_local hp 323
theorem t325 (h : T s) (hp : (s.cpu k).pc = 325) : T (step prog s k v) := by t_local hp 325
theorem t326 (h : T s) (hp : (s.cpu k).pc = 326) : T (step prog s k v) := by t_local hp 326
theorem t331 (h : T s) (hp : (s.cpu k).pc = 331) : T (step prog s k v) := by t_local hp 331
theorem t332 (h : T s) (hp : (s.cpu k).pc = 332) : T (step prog s k v) := by t_local hp 332
theorem t334 (h : T s) (hp : (s.cpu k).pc = 334) : T (step prog s k v) := by t_local hp 334
theorem t336 (h : T s) (hp : (s.cpu k).pc = 336) : T (step prog s k v) := by t_local hp 336
theorem t345 (h : T s) (hp : (s.cpu k).pc = 345) : T (step prog s k v) := by t_local hp 345
theorem t352 (h : T s) (hp : (s.cpu k).pc = 352) : T (step prog s k v) := by t_local hp 352

theorem t150 (h : T s) (hp : (s.cpu k).pc = 150) : T (step prog s k v) := by t_br hp 150
theorem t165 (h : T s) (hp : (s.cpu k).pc = 165) : T (step prog s k v) := by t_br hp 165
theorem t170 (h : T s) (hp : (s.cpu k).pc = 170) : T (step prog s k v) := by t_br hp 170
theorem t183 (h : T s) (hp : (s.cpu k).pc = 183) : T (step prog s k v) := by t_br hp 183
theorem t324 (h : T s) (hp : (s.cpu k).pc = 324) : T (step prog s k v) := by t_br hp 324
theorem t327 (h : T s) (hp : (s.cpu k).pc = 327) : T (step prog s k v) := by t_br hp 327
theorem t337 (h : T s) (hp : (s.cpu k).pc = 337) : T (step prog s k v) := by t_br hp 337

/-- The block arm's load of the idle thread. -/
theorem t171 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 171) : T (step prog s k v) := by
  have his := hF.idleSlot k (by omega)
  t_local hp 171

/-- Its test: a worker is not the idle thread. -/
theorem t172 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 172) : T (step prog s k v) := by
  have hsm := id_small hF k
  t_br hp 172

/-- The decision's test for the idle thread. -/
theorem t321 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 321) : T (step prog s k v) := by
  have hsm := id_small hF k
  have hcur := self_cur hF (k := k) (by omega) (by omega)
  have hidl := idl_a hF (k := k) (by omega) (by omega)
  t_br hp 321

/-- sched_finish's test for the idle thread: a worker being published
is not it. -/
theorem t353 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 353) : T (step prog s k v) := by
  have hsm := id_small hF k
  have hpl := hF.pLoc k (by omega)
  have hidl := idl_b hF (k := k) (by omega) (by omega)
  t_br hp 353

/-- Its test for a yield: SCHED_BLOCK was recorded. -/
theorem t356 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 356) : T (step prog s k v) := by
  have hpst := hF.pstLoc k (by omega)
  t_br hp 356

/-! ### The exit's mark and the enrolment -/

/-- The record another CPU's cache clauses read is BLOCKED: not a
thread that is not. -/
theorem ct_ne (h : T s) {x : Nat} (hx : s.g "state" x ≠ 0) (c : Fin n)
    (hh : (tkey (s.cpu c)).k.a52 = true ∨ (tkey (s.cpu c)).k.a79 = true) :
    (tkey (s.cpu c)).l "ct" ≠ x := by
  obtain ⟨Lc, hT⟩ := h.glob
  intro e
  rcases hh with h52 | h79
  · have hpc : (s.cpu c).pc = 52 := by simpa [keyG, tcls] using h52
    have hw := (h.cpu c).rctW (by simp [keyG, tcls, hpc])
    have hf : firmK (tkey (s.cpu c)) ((tkey (s.cpu c)).l "ct") :=
      Or.inl ⟨by simp [keyG, tcls, hpc], rfl⟩
    have := ((hT.th _ (by rw [isWorker_iff]; omega)).firmQ c hf).2.1
    rw [e] at this
    simp [gM, tW] at this
    exact hx this
  · have hpc : (s.cpu c).pc = 79 := by simpa [keyG, tcls] using h79
    obtain ⟨hnz, -⟩ := (h.cpu c).h79 h79
    have hch := (h.cpu c).ctHead (by simp [keyG, tcls, hpc])
    have hm : (tkey (s.cpu c)).l "ct" ∈ Lc := by
      have := hT.chain.head_mem (by rw [← hch]; exact hnz)
      rwa [← hch] at this
    have := ((hT.th _ (hT.mem _ hm)).cached hm).2.1
    rw [e] at this
    simp [gM, tW] at this
    exact hx this

/-- thread_exit's mark: of the running thread, which is in no hand. -/
theorem t153 (hF : Sch2 s) (hL : L2 s) (h : T s) (hp : (s.cpu k).pc = 153) :
    T (step prog s k v) := by
  have hpr := hL.priv k
  have hxs := hpr.xtSelf
  have hni := hpr.xNotIdle
  simp [key2, kpc2, pcc, rp2, readL, hp] at hxs hni
  obtain ⟨hrun, hown, hkind⟩ := self_run hF (k := k) (by omega) (by omega)
  have hwk : isWorker ((s.cpu k).l "xt") := by
    rw [hxs]; exact hkind.resolve_left hni
  rw [← hxs] at hrun hown
  obtain ⟨Lc0, hT0⟩ := h.glob
  t_old hp
  t_open hp 153
  rw [gM_set (w := "dead") rfl]
  t_one hp ((s.cpu k).l "xt")
  case hbR => intro hb; left; simpa [Store.set_def] using hb
  case he01 => simpa [Store.set_def] using hT0.enr01 _
  case hd01 => simp [Store.set_def]
  case hX =>
    intro Lc hT hw
    refine (hT.th _ hw).exited ?_ ?_ ?_ ?_ ?_
    · simp [gM, tW, hrun, RUNNING]
    · intro c hwp
      have hck := no_wp hF hwk hown c hwp
      rw [hck] at hwp
      simp [wayK, pubK, armedK, keyG, tcls, awOf, hp] at hwp
    · simp [Store.set_def]
    · simp [Store.set_def]
    · intro hh
      simp [heldK, firmK, tentK, keyG, tcls, tL, upd_apply, hp] at hh ⊢
      exact hh

set_option hygiene false in
/-- The exit's store of its own link: off the cache's list. -/
macro "t_xlink " hp:ident n:num : tactic =>
  `(tactic| (have hxs := (hL.priv k).xtSelf
             simp [key2, kpc2, pcc, rp2, readL, $hp:ident] at hxs
             obtain ⟨hrun, -, -⟩ := self_run hF (k := k) (by omega) (by omega)
             rw [← hxs] at hrun
             have hx0 : s.g "state" ((s.cpu k).l "xt") ≠ 0 := by rw [hrun]; decide
             t_keep $hp $n "reap_next"
             case hO =>
               intro c hck
               refine (h.cpu c).congr ?_ ?_ ?_
               · intro _; simp [Store.set_def]
               · intro hh
                 have hne := ct_ne h hx0 c hh
                 simp [Store.set_def, hne]
               · intro _; simp [Store.set_def]
             case hrn =>
               intro Lc hT a ha
               have hs0 := ((hT.th _ (hT.mem _ ha)).cached ha).2.1
               have hne : a ≠ (s.cpu k).l "xt" := fun e => by
                 rw [e] at hs0; simp [gM, tW] at hs0; exact hx0 hs0
               simp [Store.set_def, hne]
             case hst => t_hst
             case hpv => t_hpv
             case hwp => t_hands $hp))

theorem t155 (hF : Sch2 s) (hL : L2 s) (h : T s) (hp : (s.cpu k).pc = 155) :
    T (step prog s k v) := by t_xlink hp 155
theorem t159 (hF : Sch2 s) (hL : L2 s) (h : T s) (hp : (s.cpu k).pc = 159) :
    T (step prog s k v) := by t_xlink hp 159

/-- The enrolment: of the running thread, not exiting, on its way to
block. -/
theorem t166 (hF : Sch2 s) (hL : L2 s) (h : T s) (hp : (s.cpu k).pc = 166) :
    T (step prog s k v) := by
  have hx := (h.cpu k).x166
  simp [keyG, tcls, tL, hp] at hx
  obtain ⟨hrun, hown, hkind⟩ := self_run hF (k := k) (by omega) (by omega)
  have hwk : isWorker ((s.cpu k).l "self") := hkind.resolve_left hx.2
  obtain ⟨Lc0, hT0⟩ := h.glob
  have hdn : s.g "dead" ((s.cpu k).l "self") = 0 := by
    have h01 := hT0.dead01 ((s.cpu k).l "self")
    simp [gM, tW] at h01
    have hne : s.g "dead" ((s.cpu k).l "self") ≠ 1 := fun hd => by
      rcases dead_owner hF hL hwk hd hown with he | hpb
      · simp [kpc2, pcc, hp] at he
      · have := pub_pcs _ (hF.pcLt k) hpb
        omega
    omega
  t_old hp
  t_open hp 166
  rw [gM_set (w := "enr") rfl]
  t_one hp ((s.cpu k).l "self")
  case hbR => intro hb; left; simpa [Store.set_def] using hb
  case he01 => simp [Store.set_def]
  case hd01 => simpa [Store.set_def] using hT0.dead01 _
  case hX =>
    intro Lc hT hw
    refine (hT.th _ hw).enrolled ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [gM, tW, hrun, RUNNING]
    · simpa [gM, tW] using hdn
    · intro c hwp
      have hck := no_wp hF hwk hown c hwp
      rw [hck] at hwp
      simp [wayK, pubK, armedK, keyG, tcls, awOf, hp] at hwp
    · simp [Store.set_def]
    · simp [Store.set_def]
    · intro hh
      simp [heldK, firmK, tentK, keyG, tcls, tL, upd_apply, hp] at hh ⊢
      exact hh
    · simp [wayK, keyG, tcls, tL, upd_apply]

/-! ### The scheduler's stores -/

/-- The arrival's compare-and-swap: the holder's, of the thread in
its hand. -/
theorem t186 (h : T s) (hp : (s.cpu k).pc = 186) : T (step prog s k v) := by
  obtain ⟨Lc0, hT0⟩ := h.glob
  have h1 := (h.cpu k).hv1
  have h2 := (h.cpu k).t186
  simp [keyG, tcls, tL, hp] at h1 h2
  t_old hp
  t_open hp 186
  by_cases hc : s.g "state" ((s.cpu k).l "t") = 0 <;> simp only [hc, ↓reduceIte]
  · rw [gM_set (w := "state") rfl]
    t_one hp ((s.cpu k).l "t")
    case hbR => intro hb; left; simpa [Store.set_def] using hb
    case he01 => simpa [Store.set_def] using hT0.enr01 _
    case hd01 => simpa [Store.set_def] using hT0.dead01 _
    case hX =>
      intro Lc hT hw
      refine (hT.th _ hw).woken (k := k) ?_ ?_ ?_ ?_
      · simp [firmK, keyG, tcls, tL, hp, h1, h2]
      · simp [heldK, firmK, tentK, keyG, tcls, upd_apply]
      · simp [Store.set_def]
      · simp [Store.set_def]
  · refine TI.local h ?_ ?_ ?_ ?_
    · t_tc
    · t_hands hp
    · t_hands hp
    · t_hands hp

set_option hygiene false in
/-- A RUNNABLE store: to a thread that is not BLOCKED (`hne0`). -/
macro "t_runnable " hp:ident n:num : tactic =>
  `(tactic| (t_keep $hp $n "state"
             case hO => t_oth
             case hrn => t_hrn
             case hpv => t_hpv
             case hwp => t_hands $hp
             case hst =>
               intro τ _ hs
               have hne : τ ≠ (s.cpu k).l "et" := fun e => by
                 rw [e] at hs; simp [gM, tW] at hs; exact hne0 hs
               simpa [Store.set_def, hne] using hs))

theorem t220 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 220) : T (step prog s k v) := by
  have hne0 : s.g "state" ((s.cpu k).l "et") ≠ 0 := by rw [hF.st220 k hp]; decide
  t_runnable hp 220
theorem t264 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 264) : T (step prog s k v) := by
  have hne0 : s.g "state" ((s.cpu k).l "et") ≠ 0 := by rw [hF.st264 k hp]; decide
  t_runnable hp 264
theorem t385 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 385) : T (step prog s k v) := by
  have hne0 : s.g "state" ((s.cpu k).l "et") ≠ 0 := by rw [hF.st385 k hp]; decide
  t_runnable hp 385

/-- The pick's claim: of a RUNNABLE thread. -/
theorem t307 (h : T s) (hp : (s.cpu k).pc = 307) : T (step prog s k v) := by
  t_old hp
  t_open hp 307
  by_cases hc : s.g "state" ((s.cpu k).l "next") = 2 <;> simp only [hc, ↓reduceIte]
  · t_keep' hp "state"
    case hO => t_oth
    case hrn => t_hrn
    case hpv => t_hpv
    case hwp => t_hands hp
    case hst =>
      intro τ _ hs
      have hne : τ ≠ (s.cpu k).l "next" := fun e => by
        rw [e] at hs; simp [gM, tW, hc] at hs
      simpa [Store.set_def, hne] using hs
  · refine TI.local h ?_ ?_ ?_ ?_
    · t_tc
    · t_hands hp
    · t_hands hp
    · t_hands hp

/-- The record of the thread switched from. -/
theorem t338 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 338) : T (step prog s k v) := by
  have hme := hF.me k (Or.inl ⟨by omega, by omega⟩)
  have hids := hF.ids
  t_keep hp 338 "prev"
  case hO => t_oth
  case hrn => t_hrn
  case hst => t_hst
  case hwp => t_hands hp
  case hpv =>
    intro c hck
    have hne : (s.cpu c).id ≠ (s.cpu k).id := by
      rw [hids, hids]; exact fun e => hck (Fin.ext e)
    simp [Store.set_def, keyG, hme, hne]

/-- The record of how it was switched from: SCHED_BLOCK, of an armed
CPU. -/
theorem t339 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 339) : T (step prog s k v) := by
  have hme := hF.me k (Or.inl ⟨by omega, by omega⟩)
  have hids := hF.ids
  have hne : ∀ c, c ≠ k → (s.cpu c).id ≠ (s.cpu k).id := fun c hck => by
    rw [hids, hids]; exact fun e => hck (Fin.ext e)
  t_keep hp 339 "prevst"
  case hrn => t_hrn
  case hst => t_hst
  case hwp => t_hands hp
  case hO =>
    intro c hck
    refine (h.cpu c).congr ?_ ?_ ?_ <;> intro _ <;> simp [Store.set_def, keyG, hme, hne c hck]
  case hpv =>
    intro c hck
    simp [Store.set_def, keyG, hme, hne c hck]

/-- The switch: an armed CPU's thread is handed to its publication. -/
theorem t343 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 343) : T (step prog s k v) := by
  obtain ⟨hne, hent⟩ := hF.swEntry k hp
  have hps := hF.prevSlot k (by omega)
  have hcur := self_cur hF (k := k) (by omega) (by omega)
  t_old hp
  sstep hp 343
  simp only [upd_ne _ _ _ _ hne, hent]
  unfold T at h ⊢
  simp only [keyG_upd]
  refine TI.keep h ?_ (fun c _ => h.cpu c) rfl rfl rfl rfl (fun _ _ _ _ => rfl)
    (fun _ _ hs => hs) (fun _ _ => ⟨rfl, rfl⟩) ?_ ?_ ?_
  · constructor <;> simp [keyG, tcls, awOf]
  · t_hands hp
  · t_hands hp
  · t_hands hp

/-- The publication: the thread switched from is BLOCKED. -/
theorem t390 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 390) : T (step prog s k v) := by
  have hpl := hF.pLoc k (by omega)
  t_keep hp 390 "state"
  case hO => t_oth
  case hrn => t_hrn
  case hpv => t_hpv
  case hwp => t_hands hp
  case hst =>
    intro τ _ hs
    by_cases e : τ = (s.cpu k).l "p" <;> simp [Store.set_def, e, hs]

end Threads.Life2
