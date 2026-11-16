-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_step_tac

/-!
# threads/life2_step_w1.lean

The lifetime invariant's step theorem on threads/life2.lean's
program, first window: the pcs threads/life2_inv.lean leaves
(`Xpcs2`) up to the cache (1 to 105). thread_reap is threads/
thread_life_step.lean's, case for case, at this program's pcs;
thread_free's store of the mark (42) names the record `ct`, which is
the reaper's `rz` by the token's `ctrz`; and the cache's two stores
of a link (51, 105) are new: they are to a record the token says has
not exited, so to no thread on a zombie list (`Lists.md`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Threads.Life2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (Key PcK LL Priv Lists readW readL gR holdK takeK detK preK lkK SameLk seenK nx privs
  busyH_keep holdU_keep dead_keep aim_keep busy_acquire busy_release gR_set set_gR)

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

theorem s1 (h : L2 s) (hp : (s.cpu k).pc = 1) : L2 (step prog s k v) := by l_local hp 1
theorem s7 (h : L2 s) (hp : (s.cpu k).pc = 7) : L2 (step prog s k v) := by l_local hp 7
theorem s20 (h : L2 s) (hp : (s.cpu k).pc = 20) : L2 (step prog s k v) := by l_local hp 20
theorem s23 (h : L2 s) (hp : (s.cpu k).pc = 23) : L2 (step prog s k v) := by l_local hp 23
theorem s24 (h : L2 s) (hp : (s.cpu k).pc = 24) : L2 (step prog s k v) := by l_br hp 24
theorem s25 (h : L2 s) (hp : (s.cpu k).pc = 25) : L2 (step prog s k v) := by l_local hp 25
theorem s26 (h : L2 s) (hp : (s.cpu k).pc = 26) : L2 (step prog s k v) := by
  have := (h.priv k).no13
  simp [key2, kpc2, pcc, rp2, hp] at this
theorem s27 (h : L2 s) (hp : (s.cpu k).pc = 27) : L2 (step prog s k v) := by l_local hp 27
theorem s28 (h : L2 s) (hp : (s.cpu k).pc = 28) : L2 (step prog s k v) := by l_br hp 28
theorem s31 (h : L2 s) (hp : (s.cpu k).pc = 31) : L2 (step prog s k v) := by l_local hp 31
theorem s32 (h : L2 s) (hp : (s.cpu k).pc = 32) : L2 (step prog s k v) := by l_local hp 32
theorem s33 (h : L2 s) (hp : (s.cpu k).pc = 33) : L2 (step prog s k v) := by l_br hp 33
theorem s34 (h : L2 s) (hp : (s.cpu k).pc = 34) : L2 (step prog s k v) := by l_local hp 34
theorem s35 (h : L2 s) (hp : (s.cpu k).pc = 35) : L2 (step prog s k v) := by l_br hp 35
theorem s36 (h : L2 s) (hp : (s.cpu k).pc = 36) : L2 (step prog s k v) := by l_local hp 36
theorem s69 (h : L2 s) (hp : (s.cpu k).pc = 69) : L2 (step prog s k v) := by l_local hp 69
theorem s70 (h : L2 s) (hp : (s.cpu k).pc = 70) : L2 (step prog s k v) := by l_local hp 70
theorem s71 (h : L2 s) (hp : (s.cpu k).pc = 71) : L2 (step prog s k v) := by l_local hp 71
theorem s72 (h : L2 s) (hp : (s.cpu k).pc = 72) : L2 (step prog s k v) := by l_local hp 72
theorem s73 (h : L2 s) (hp : (s.cpu k).pc = 73) : L2 (step prog s k v) := by l_local hp 73
theorem s74 (h : L2 s) (hp : (s.cpu k).pc = 74) : L2 (step prog s k v) := by l_br hp 74
theorem s75 (h : L2 s) (hp : (s.cpu k).pc = 75) : L2 (step prog s k v) := by l_local hp 75
theorem s76 (h : L2 s) (hp : (s.cpu k).pc = 76) : L2 (step prog s k v) := by l_local hp 76
theorem s78 (h : L2 s) (hp : (s.cpu k).pc = 78) : L2 (step prog s k v) := by l_local hp 78

/-! ### The state word at init -/

theorem s3 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 3) : L2 (step prog s k v) := by
  have hself := hF.initSelf k (by omega)
  have hsm := id_small hF k
  l_open hp 3
  rw [gR_set (w := "state") rfl]
  l_sched hp
  intro τ hd hs
  have hw := (h.dead τ hd).1
  have hne : τ ≠ (s.cpu k).l "self" := by rw [isWorker_iff] at hw; omega
  simpa [Store.set_def, hne] using hs

/-! ### thread_reap -/

theorem s22 (h : L2 s) (hp : (s.cpu k).pc = 22) : L2 (step prog s k v) := by
  l_open hp 22
  rw [gR_set (w := "reap_busy") rfl]
  refine ⟨privs ?_ ?_, Or.inr (by simp [Store.set_def]), (busy_acquire h ?_ ?_).1,
    (busy_acquire h ?_ ?_).2, ?_, ?_, ?_⟩
  all_goals first | (l_role hp; done) | skip
  · l_others
  · l_priv hp
  · l_lists_keep hp
  · l_dead_keep hp
  · l_aim_keep hp

theorem s77 (h : L2 s) (hp : (s.cpu k).pc = 77) : L2 (step prog s k v) := by
  l_open hp 77
  rw [gR_set (w := "reap_busy") rfl]
  refine ⟨privs ?_ ?_, Or.inl (by simp [Store.set_def]), (busy_release h ?_ ?_).1,
    (busy_release h ?_ ?_).2, ?_, ?_, ?_⟩
  all_goals first | (l_role hp; done) | skip
  · l_others
  · l_priv hp
  · l_lists_keep hp
  · l_dead_keep hp
  · l_aim_keep hp

theorem s29 (h : L2 s) (hp : (s.cpu k).pc = 29) : L2 (step prog s k v) := by
  l_open hp 29
  rw [gR_set (w := "zombies") rfl]
  have hk := h.priv k
  have h0 := hk.take0
  have hh := hk.rzHead
  simp [key2, kpc2, pcc, rp2, readL, hp] at h0 hh
  have hr0 : gR s.g "reaping" 0 = 0 := by omega
  have hnt : ∀ c, ¬ takeK (key2 (s.cpu c)) := by
    intro c hc
    have hck := h.holdU c k (Or.inr (by unfold takeK at hc; omega)) (by l_role hp)
    rw [hck] at hc; simp [takeK, key2, kpc2, pcc, rp2, hp] at hc
  obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
  refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
    busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
    ⟨[], [], Lz, hl.take hr0 hnt ?_ ?_ ?_ ?_ ?_⟩, ?_, ?_⟩
  all_goals first | (l_role hp; done) | skip
  · l_others
  · l_priv hp
  · l_dead_keep hp
  · l_aim_keep hp

theorem s30 (h : L2 s) (hp : (s.cpu k).pc = 30) : L2 (step prog s k v) := by
  l_open hp 30
  rw [gR_set (w := "reaping") rfl]
  have hu : ∀ c, takeK (key2 (s.cpu c)) → c = k := fun c hc =>
    h.holdU c k (Or.inr (by unfold takeK at hc; omega)) (by l_role hp)
  obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
  refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
    busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
    ⟨Lz, Lq, [], hl.takeStore ?_ hu ?_ ?_ ?_ ?_ ?_⟩, ?_, ?_⟩
  all_goals first | (l_role hp; done) | skip
  · l_others_reaping hp
  · l_priv hp
  · l_dead_keep hp
  · l_aim_keep hp

theorem s37 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 37) : L2 (step prog s k v) := by
  l_open hp 37
  rw [gR_set (w := "reaping") rfl]
  have hk := h.priv k
  have hz := hk.rzNZ
  have hhd := hk.rzHead
  have hrn := hk.rnLink
  simp [key2, kpc2, pcc, rp2, readL, hp] at hz hhd hrn
  obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
  have hdd : s.g "dead" ((s.cpu k).l "rz") = 1 := by
    have := hl.head_dead (by rw [← hhd]; exact hz)
    rw [← hhd] at this
    simpa [gR, readW] using this
  refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
    busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
    ⟨Lz, Lp.tail, Lq, hl.detach ?hz ?hhd ?hx ?hnl ?_ ?_ ?_ ?_⟩, ?_, ?_⟩
  case hz => simpa [key2, readL] using hz
  case hhd => simpa [key2, readL] using hhd
  case hx => simpa [key2, readL] using hrn
  case hnl =>
    intro c hc
    obtain ⟨hrun, -, -⟩ := xt_running hF h c (by unfold lkK at hc; omega)
    have hsb := (h.priv k).seenB (Or.inr (by simp [key2, kpc2, pcc, rp2, hp]))
    intro e
    rw [← e] at hsb
    simp [key2, readL, gR, readW, hrun, RUNNING] at hsb
  all_goals first | (l_role hp; done) | skip
  · l_others_reaping hp
  · l_priv hp
  · l_dead_keep hp
  · l_aim_keep hp

/-- thread_free's store of the mark: the record is the reaper's `rz`. -/
theorem s42 (hF : Sch2 s) (hT : T s) (h : L2 s) (hp : (s.cpu k).pc = 42) :
    L2 (step prog s k v) := by
  have hct : (s.cpu k).l "ct" = (s.cpu k).l "rz" := by
    simpa [keyG, tcls, tL, hp] using (hT.cpu k).ctrz
  l_open hp 42
  rw [gR_set (w := "dead") rfl, hct]
  have hk := h.priv k
  have hsb := hk.seenB
  simp [seenK, key2, kpc2, pcc, rp2, readL, gR, readW, hp] at hsb
  obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
  have hdet := hl.det k (by l_role hp)
  have hrzk : (key2 (s.cpu k)).l "rz" = (s.cpu k).l "rz" := by simp [key2, readL]
  rw [hrzk] at hdet
  refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
    busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
    ⟨Lz, Lp, Lq, hl.keep (by intros; simp [Store.set_def]) (by simp [Store.set_def])
      (by simp [Store.set_def]) ?hd ?_ ?_ ?_ ?_ ?_⟩, ?dead, ?aim⟩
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
      simpa [Store.set_def, key2, readL, hne] using hd
    all_goals l_triv
  · l_priv hp

/-! ### The cache's stores of a link -/

set_option hygiene false in
/-- A link of a record that has not exited is on no zombie list:
`hnd` is that the record's mark is not set. -/
macro "l_clink " hp:ident n:num : tactic =>
  `(tactic| (l_open $hp $n
             rw [gR_set (w := "reap_next") rfl]
             obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
             have hnl : ∀ a, a ∈ Lz ++ Lp ++ Lq → a ≠ (s.cpu k).l "ct" := fun a ha e => by
               have := hl.md a ha
               rw [e] at this
               exact hnd this
             refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
               busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
               ⟨Lz, Lp, Lq, hl.keep ?hnx (by simp [Store.set_def]) (by simp [Store.set_def])
                 (fun τ hτ => by simpa [Store.set_def] using hl.md τ hτ) ?_ ?_ ?_ ?_ ?_⟩, ?_, ?_⟩
             case hnx =>
               intro a ha
               simp [Store.set_def, hnl a ha]
             all_goals first | (l_role $hp; done) | skip
             · intro c hck
               refine (h.priv c).congr ?_ ?_ ?h4 ?_ ?_ ?h7 ?_
               case h4 =>
                 intro hc
                 have hz := (h.priv c).rzNZ (by omega)
                 have hh := (h.priv c).rzHead (Or.inl (by omega))
                 have hm : (key2 (s.cpu c)).l "rz" ∈ Lz ++ Lp ++ Lq := by
                   rw [hh]
                   exact List.mem_append.2 (Or.inl (List.mem_append.2
                     (Or.inr (hl.cp.head_mem (by rw [← hh]; exact hz)))))
                 simp [Store.set_def, hnl _ hm]
               case h7 =>
                 intro hc
                 have hxd := (h.priv c).xDead (by omega)
                 have hne : (key2 (s.cpu c)).l "xt" ≠ (s.cpu k).l "ct" := fun e => by
                   rw [e] at hxd; exact hnd hxd
                 simp [Store.set_def, hne]
               all_goals l_triv
             · l_priv $hp
             · l_dead_keep $hp
             · l_aim_keep $hp))

/-- A record firmly in a CPU's hand, or none, has no mark. -/
theorem ct_alive (hT : T s) (h : L2 s) (hf : (tkey (s.cpu k)).k.fct = true) :
    ¬ gR s.g "dead" ((s.cpu k).l "ct") = 1 := by
  intro hd
  have hw := (h.dead _ hd).1
  obtain ⟨Lc, hTT⟩ := hT.glob
  have hfm : firmK (tkey (s.cpu k)) ((s.cpu k).l "ct") := Or.inl ⟨hf, by simp [keyG, tL]⟩
  have := ((hTT.th _ hw).firmQ k hfm).2.2.1
  simp [gM, tW] at this
  simp [gR, readW] at hd
  omega

theorem s51 (hT : T s) (h : L2 s) (hp : (s.cpu k).pc = 51) : L2 (step prog s k v) := by
  have hnd := ct_alive (k := k) hT h (by simp [keyG, tcls, hp])
  l_clink hp 51

theorem s105 (hT : T s) (h : L2 s) (hp : (s.cpu k).pc = 105) : L2 (step prog s k v) := by
  have hnd := ct_alive (k := k) hT h (by simp [keyG, tcls, hp])
  l_clink hp 105

end Threads.Life2
