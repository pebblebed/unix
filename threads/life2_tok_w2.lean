-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_tok_tac

/-!
# threads/life2_tok_w2.lean

The token's step theorem (threads/life2_tok.lean), second window: the
exit, the enrolment, and `schedule` and sched_finish (pcs 189 to 429
of `tLeft`). The exit's mark (192) and the enrolment (205) are of the
running thread, which is in no hand and on no other CPU's way; the
arrival's compare-and-swap (225) is the holder's; the scheduler's
other stores of the state word (259, 303, 346, 424) are to threads
that are not BLOCKED, and its publication (429) makes one BLOCKED;
the switch (382) hands an armed CPU's thread to its publication.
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

theorem t201 (h : T s) (hp : (s.cpu k).pc = 201) : T (step prog s k v) := by t_local hp 201
theorem t203 (h : T s) (hp : (s.cpu k).pc = 203) : T (step prog s k v) := by t_local hp 203
theorem t206 (h : T s) (hp : (s.cpu k).pc = 206) : T (step prog s k v) := by t_local hp 206
theorem t207 (h : T s) (hp : (s.cpu k).pc = 207) : T (step prog s k v) := by t_local hp 207
theorem t208 (h : T s) (hp : (s.cpu k).pc = 208) : T (step prog s k v) := by t_local hp 208
theorem t212 (h : T s) (hp : (s.cpu k).pc = 212) : T (step prog s k v) := by t_local hp 212
theorem t213 (h : T s) (hp : (s.cpu k).pc = 213) : T (step prog s k v) := by t_local hp 213
theorem t220 (h : T s) (hp : (s.cpu k).pc = 220) : T (step prog s k v) := by t_local hp 220
theorem t221 (h : T s) (hp : (s.cpu k).pc = 221) : T (step prog s k v) := by t_local hp 221
theorem t223 (h : T s) (hp : (s.cpu k).pc = 223) : T (step prog s k v) := by t_local hp 223
theorem t224 (h : T s) (hp : (s.cpu k).pc = 224) : T (step prog s k v) := by t_local hp 224
theorem t228 (h : T s) (hp : (s.cpu k).pc = 228) : T (step prog s k v) := by t_local hp 228
theorem t268 (h : T s) (hp : (s.cpu k).pc = 268) : T (step prog s k v) := by t_local hp 268
theorem t269 (h : T s) (hp : (s.cpu k).pc = 269) : T (step prog s k v) := by t_local hp 269
theorem t359 (h : T s) (hp : (s.cpu k).pc = 359) : T (step prog s k v) := by t_local hp 359
theorem t361 (h : T s) (hp : (s.cpu k).pc = 361) : T (step prog s k v) := by t_local hp 361
theorem t362 (h : T s) (hp : (s.cpu k).pc = 362) : T (step prog s k v) := by t_local hp 362
theorem t364 (h : T s) (hp : (s.cpu k).pc = 364) : T (step prog s k v) := by t_local hp 364
theorem t365 (h : T s) (hp : (s.cpu k).pc = 365) : T (step prog s k v) := by t_local hp 365
theorem t370 (h : T s) (hp : (s.cpu k).pc = 370) : T (step prog s k v) := by t_local hp 370
theorem t371 (h : T s) (hp : (s.cpu k).pc = 371) : T (step prog s k v) := by t_local hp 371
theorem t373 (h : T s) (hp : (s.cpu k).pc = 373) : T (step prog s k v) := by t_local hp 373
theorem t375 (h : T s) (hp : (s.cpu k).pc = 375) : T (step prog s k v) := by t_local hp 375
theorem t384 (h : T s) (hp : (s.cpu k).pc = 384) : T (step prog s k v) := by t_local hp 384
theorem t391 (h : T s) (hp : (s.cpu k).pc = 391) : T (step prog s k v) := by t_local hp 391

theorem t189 (h : T s) (hp : (s.cpu k).pc = 189) : T (step prog s k v) := by t_br hp 189
theorem t204 (h : T s) (hp : (s.cpu k).pc = 204) : T (step prog s k v) := by t_br hp 204
theorem t209 (h : T s) (hp : (s.cpu k).pc = 209) : T (step prog s k v) := by t_br hp 209
theorem t222 (h : T s) (hp : (s.cpu k).pc = 222) : T (step prog s k v) := by t_br hp 222
theorem t363 (h : T s) (hp : (s.cpu k).pc = 363) : T (step prog s k v) := by t_br hp 363
theorem t366 (h : T s) (hp : (s.cpu k).pc = 366) : T (step prog s k v) := by t_br hp 366
theorem t376 (h : T s) (hp : (s.cpu k).pc = 376) : T (step prog s k v) := by t_br hp 376

/-- The block arm's load of the idle thread. -/
theorem t210 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 210) : T (step prog s k v) := by
  have his := hF.idleSlot k (by omega)
  t_local hp 210

/-- Its test: a worker is not the idle thread. -/
theorem t211 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 211) : T (step prog s k v) := by
  have hsm := id_small hF k
  t_br hp 211

/-- The decision's test for the idle thread. -/
theorem t360 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 360) : T (step prog s k v) := by
  have hsm := id_small hF k
  have hcur := self_cur hF (k := k) (by omega) (by omega)
  have hidl := idl_a hF (k := k) (by omega) (by omega)
  t_br hp 360

/-- sched_finish's test for the idle thread: a worker being published
is not it. -/
theorem t392 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 392) : T (step prog s k v) := by
  have hsm := id_small hF k
  have hpl := hF.pLoc k (by omega)
  have hidl := idl_b hF (k := k) (by omega) (by omega)
  t_br hp 392

/-- Its test for a yield: SCHED_BLOCK was recorded. -/
theorem t395 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 395) : T (step prog s k v) := by
  have hpst := hF.pstLoc k (by omega)
  t_br hp 395

/-! ### The exit's mark and the enrolment -/

/-- The record another CPU's cache clauses read is BLOCKED: not a
thread that is not. -/
theorem ct_ne (h : T s) {x : Nat} (hx : s.g "state" x ≠ 0) (c : Fin n)
    (hh : (tkey (s.cpu c)).k.a52 = true ∨ (tkey (s.cpu c)).k.a104 = true) :
    (tkey (s.cpu c)).l "ct" ≠ x := by
  obtain ⟨Lc, hT⟩ := h.glob
  intro e
  rcases hh with h52 | h104
  · have hpc : (s.cpu c).pc = 52 := by simpa [keyG, tcls] using h52
    have hw := (h.cpu c).rctW (by simp [keyG, tcls, hpc])
    have hf : firmK (tkey (s.cpu c)) ((tkey (s.cpu c)).l "ct") :=
      Or.inl ⟨by simp [keyG, tcls, hpc], rfl⟩
    have := ((hT.th _ (by rw [isWorker_iff]; omega)).firmQ c hf).2.1
    rw [e] at this
    simp [gM, tW] at this
    exact hx this
  · have hpc : (s.cpu c).pc = 104 := by simpa [keyG, tcls] using h104
    obtain ⟨hnz, -⟩ := (h.cpu c).h104 h104
    have hch := (h.cpu c).ctHead (by simp [keyG, tcls, hpc])
    have hm : (tkey (s.cpu c)).l "ct" ∈ Lc := by
      have := hT.chain.head_mem (by rw [← hch]; exact hnz)
      rwa [← hch] at this
    have := ((hT.th _ (hT.mem _ hm)).cached hm).2.1
    rw [e] at this
    simp [gM, tW] at this
    exact hx this

/-- thread_exit's mark: of the running thread, which is in no hand. -/
theorem t192 (hF : Sch2 s) (hL : L2 s) (h : T s) (hp : (s.cpu k).pc = 192) :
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
  t_open hp 192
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

theorem t194 (hF : Sch2 s) (hL : L2 s) (h : T s) (hp : (s.cpu k).pc = 194) :
    T (step prog s k v) := by t_xlink hp 194
theorem t198 (hF : Sch2 s) (hL : L2 s) (h : T s) (hp : (s.cpu k).pc = 198) :
    T (step prog s k v) := by t_xlink hp 198

/-- The enrolment: of the running thread, not exiting, on its way to
block. -/
theorem t205 (hF : Sch2 s) (hL : L2 s) (h : T s) (hp : (s.cpu k).pc = 205) :
    T (step prog s k v) := by
  have hx := (h.cpu k).x205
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
  t_open hp 205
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
theorem t225 (h : T s) (hp : (s.cpu k).pc = 225) : T (step prog s k v) := by
  obtain ⟨Lc0, hT0⟩ := h.glob
  have h1 := (h.cpu k).hv1
  have h2 := (h.cpu k).t225
  simp [keyG, tcls, tL, hp] at h1 h2
  t_old hp
  t_open hp 225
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

theorem t259 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 259) : T (step prog s k v) := by
  have hne0 : s.g "state" ((s.cpu k).l "et") ≠ 0 := by rw [hF.st259 k hp]; decide
  t_runnable hp 259
theorem t303 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 303) : T (step prog s k v) := by
  have hne0 : s.g "state" ((s.cpu k).l "et") ≠ 0 := by rw [hF.st303 k hp]; decide
  t_runnable hp 303
theorem t424 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 424) : T (step prog s k v) := by
  have hne0 : s.g "state" ((s.cpu k).l "et") ≠ 0 := by rw [hF.st424 k hp]; decide
  t_runnable hp 424

/-- The pick's claim: of a RUNNABLE thread. -/
theorem t346 (h : T s) (hp : (s.cpu k).pc = 346) : T (step prog s k v) := by
  t_old hp
  t_open hp 346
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
theorem t377 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 377) : T (step prog s k v) := by
  have hme := hF.me k (Or.inl ⟨by omega, by omega⟩)
  have hids := hF.ids
  t_keep hp 377 "prev"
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
theorem t378 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 378) : T (step prog s k v) := by
  have hme := hF.me k (Or.inl ⟨by omega, by omega⟩)
  have hids := hF.ids
  have hne : ∀ c, c ≠ k → (s.cpu c).id ≠ (s.cpu k).id := fun c hck => by
    rw [hids, hids]; exact fun e => hck (Fin.ext e)
  t_keep hp 378 "prevst"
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
theorem t382 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 382) : T (step prog s k v) := by
  obtain ⟨hne, hent⟩ := hF.swEntry k hp
  have hps := hF.prevSlot k (by omega)
  have hcur := self_cur hF (k := k) (by omega) (by omega)
  t_old hp
  sstep hp 382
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
theorem t429 (hF : Sch2 s) (h : T s) (hp : (s.cpu k).pc = 429) : T (step prog s k v) := by
  have hpl := hF.pLoc k (by omega)
  t_keep hp 429 "state"
  case hO => t_oth
  case hrn => t_hrn
  case hpv => t_hpv
  case hwp => t_hands hp
  case hst =>
    intro τ _ hs
    by_cases e : τ = (s.cpu k).l "p" <;> simp [Store.set_def, e, hs]

end Threads.Life2
