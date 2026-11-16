-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_step_tac

/-!
# threads/life2_step_w2.lean

The lifetime invariant's step theorem on threads/life2.lean's
program, second window: the exit, and `schedule` and sched_finish
(`Xpcs2` from 189). The cases are threads/thread_life_step.lean's at
this program's pcs, but four that are of this program: there is one
copy of `schedule`, so an exiting thread must be shown to take the
block arm and to switch (203, 209, 212, 386: the token's `xex` and
`arm`); and where thread_life_step.lean took `Allowed` from its
schedules, the token gives it: the exit's mark (192) is of a running
thread and an arrival's target is BLOCKED in its CPU's hand
(`aim_firm`), and the arrival's choice (223) is of that target.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Threads.Life2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (Key PcK LL Priv Lists readW readL gR holdK takeK detK preK seenK nx privs
  busyH_keep holdU_keep dead_keep aim_keep busy_acquire busy_release gR_set set_gR)

variable {n : Nat} {s : Sys n} {k : Fin n} {v : Nat}

theorem s189 (h : L2 s) (hp : (s.cpu k).pc = 189) : L2 (step prog s k v) := by l_br hp 189
theorem s190 (h : L2 s) (hp : (s.cpu k).pc = 190) : L2 (step prog s k v) := by l_local hp 190
theorem s193 (h : L2 s) (hp : (s.cpu k).pc = 193) : L2 (step prog s k v) := by l_local hp 193
theorem s196 (h : L2 s) (hp : (s.cpu k).pc = 196) : L2 (step prog s k v) := by l_br hp 196
theorem s197 (h : L2 s) (hp : (s.cpu k).pc = 197) : L2 (step prog s k v) := by l_local hp 197
theorem s200 (h : L2 s) (hp : (s.cpu k).pc = 200) : L2 (step prog s k v) := by l_local hp 200
theorem s204 (h : L2 s) (hp : (s.cpu k).pc = 204) : L2 (step prog s k v) := by l_br hp 204
theorem s206 (h : L2 s) (hp : (s.cpu k).pc = 206) : L2 (step prog s k v) := by l_local hp 206
theorem s208 (h : L2 s) (hp : (s.cpu k).pc = 208) : L2 (step prog s k v) := by l_local hp 208
theorem s213 (h : L2 s) (hp : (s.cpu k).pc = 213) : L2 (step prog s k v) := by l_local hp 213
theorem s224 (h : L2 s) (hp : (s.cpu k).pc = 224) : L2 (step prog s k v) := by l_local hp 224
theorem s228 (h : L2 s) (hp : (s.cpu k).pc = 228) : L2 (step prog s k v) := by l_local hp 228
theorem s394 (h : L2 s) (hp : (s.cpu k).pc = 394) : L2 (step prog s k v) := by l_local hp 394

/-! ### The exit -/

theorem s191 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 191) : L2 (step prog s k v) := by
  have hcur := hF.curRun k (by omega)
  simp [run2, hp] at hcur
  l_local hp 191

/-- thread_exit's mark: no arrival is aimed at the running thread. -/
theorem s192 (hF : Sch2 s) (hT : T s) (h : L2 s) (hp : (s.cpu k).pc = 192) :
    L2 (step prog s k v) := by
  have hk := h.priv k
  have hni := hk.xNotIdle
  have hxs := hk.xtSelf
  simp [key2, kpc2, pcc, rp2, readL, hp] at hni hxs
  obtain ⟨hrun, hown, hkind⟩ := self_run hF (k := k) (by omega) (by omega)
  have hw : isWorker ((s.cpu k).l "xt") := by rw [hxs]; exact hkind.resolve_left hni
  rw [← hxs] at hrun hown
  have hd1 : gR s.g "dead" ((s.cpu k).l "xt") ≠ 1 := by
    intro hd
    rcases dead_owner hF h hw (by simpa [gR, readW] using hd) hown with he | hpb
    · simp [kpc2, pcc, hp] at he
    · have := pub_pcs _ (hF.pcLt k) hpb
      omega
  l_open hp 192
  rw [gR_set (w := "dead") rfl]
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
    exact hd1 (hl.md _ (by simpa [key2, readL, upd_apply] using hm))
  case dead =>
    refine dead_keep h rfl ?_ (fun τ _ hs => by simpa [Store.set_def] using hs)
      (fun c _ _ => by simp [Store.set_def]) (by l_role hp) (by l_role hp)
    intro τ hτ
    by_cases e : τ = (s.cpu k).l "xt"
    · right; rw [e]; exact ⟨hw, by simp [key2, kpc2, pcc], by simp [key2, readL, hxs]⟩
    · left; simpa [Store.set_def, e] using hτ
  case aim =>
    refine aim_keep h ?_ (by l_role hp) (by l_role hp)
    intro c _ τ hτ hc
    have hA := aim_firm hF hT c
    have hne : τ ≠ (s.cpu k).l "xt" := by
      intro e'
      rcases hc with ⟨ha, e⟩ | ⟨ha, e⟩
      · have h0 := (hA.1 ha).1
        simp [key2, readL] at e
        rw [← e, e', hrun] at h0
        simp [RUNNING] at h0
      · have h0 := (hA.2 ha).1
        simp [key2, readL] at e
        rw [← e, e', hrun] at h0
        simp [RUNNING] at h0
    simpa [Store.set_def, hne] using hτ
  all_goals first | (l_role hp; done) | skip
  · l_others
  · l_priv hp

set_option hygiene false in
/-- The store of the link: the thread is on no list yet, so no chain
passes through it, and no other CPU pushes the same thread. -/
macro "l_link " hp:ident n:num : tactic =>
  `(tactic| (l_open $hp $n
             rw [gR_set (w := "reap_next") rfl]
             obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
             have hpk : preK (key2 (s.cpu k)) := by l_role $hp
             have hxk : (key2 (s.cpu k)).l "xt" = (s.cpu k).l "xt" := by simp [key2, readL]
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
                 have hm : (key2 (s.cpu c)).l "rz" ∈ Lz ++ Lp ++ Lq := by
                   rw [hh]
                   exact List.mem_append.2 (Or.inl (List.mem_append.2
                     (Or.inr (hl.cp.head_mem (by rw [← hh]; exact hz)))))
                 have hne : (key2 (s.cpu c)).l "rz" ≠ (s.cpu k).l "xt" := fun e => hx (e ▸ hm)
                 simp [Store.set_def, hne]
               case h7 =>
                 intro hc
                 have hne := xt_inj hF h c k hck (by omega)
                   (by simp [key2, kpc2, pcc, rp2, $hp:ident])
                 simp [Store.set_def, key2, readL, hne]
               all_goals l_triv
             · l_priv $hp
             · l_dead_keep $hp
             · l_aim_keep $hp))

theorem s194 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 194) : L2 (step prog s k v) := by
  l_link hp 194
theorem s198 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 198) : L2 (step prog s k v) := by
  l_link hp 198

set_option hygiene false in
/-- The push's compare-and-swap. -/
macro "l_push " hp:ident n:num : tactic =>
  `(tactic| (l_open $hp $n
             obtain ⟨Lz, Lp, Lq, hl⟩ := h.lists
             have hpk : preK (key2 (s.cpu k)) := by l_role $hp
             have hk := h.priv k
             have hlk := hk.xLink
             have hdd := hk.xDead
             simp [key2, kpc2, pcc, rp2, readL, $hp:ident] at hlk hdd
             obtain ⟨hrun, -, hw⟩ := xt_running hF h k (by simp [key2, kpc2, pcc, rp2, $hp:ident])
             by_cases hc : s.g "zombies" 0 = (s.cpu k).l "xold" <;> simp only [hc, ↓reduceIte]
             · rw [gR_set (w := "zombies") rfl]
               refine ⟨privs ?_ ?_, by simpa [Store.set_def] using h.busy01,
                 busyH_keep h (by simp [Store.set_def]) ?_, holdU_keep h ?_,
                 ⟨_ :: Lz, Lp, Lq, hl.push hpk ?hx0 ?hlk ?hdd ?hne ?hdn ?_ ?_ ?_ ?_ ?_⟩, ?_, ?_⟩
               case hx0 => simp [key2, readL]; rw [isWorker_iff] at hw; omega
               case hlk => simp [gR, readW] at hlk; simp [key2, readL, gR, readW, hc, hlk]
               case hdd => simpa [key2, readL] using hdd
               case hne =>
                 intro c hck hpc
                 have := xt_inj hF h c k hck (by unfold preK at hpc; omega)
                   (by simp [key2, kpc2, pcc, rp2, $hp:ident])
                 simpa [key2, readL] using this
               case hdn =>
                 intro c hdc
                 have hsb := (h.priv c).seenB (Or.inr (by unfold detK at hdc; omega))
                 intro e
                 rw [e] at hsb
                 simp [key2, readL, gR, readW, hrun, RUNNING] at hsb
               all_goals first | (l_role $hp; done) | (l_role $hp; simp_all; done) | skip
               · l_others
               · l_priv $hp
               · l_dead_keep $hp
               · l_aim_keep $hp
             · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
               · l_priv $hp
               l_roles $hp))

theorem s195 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 195) : L2 (step prog s k v) := by
  l_push hp 195
theorem s199 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 199) : L2 (step prog s k v) := by
  l_push hp 199

/-! ### An exiting thread takes the block arm and switches -/

/-- thread_exit's jump to `schedule`: the thread is exiting, by its
role. -/
theorem s203 (hT : T s) (h : L2 s) (hp : (s.cpu k).pc = 203) : L2 (step prog s k v) := by
  have hx := (hT.cpu k).xex (by simp [keyG, tcls, hp])
  simp [exitingK, keyG, tL] at hx
  l_local hp 203

set_option hygiene false in
/-- What the token says of an exiting thread's CPU at this pc. -/
macro "l_arm " hp:ident : tactic =>
  `(tactic| (have ha := (hT.cpu k).arm (by simp [keyG, tcls, awOf, $hp:ident])
             simp [exitingK, armedK, keyG, tcls, awOf, tL, $hp:ident] at ha))

theorem s209 (hT : T s) (h : L2 s) (hp : (s.cpu k).pc = 209) : L2 (step prog s k v) := by
  l_arm hp
  l_br hp 209

theorem s212 (hT : T s) (h : L2 s) (hp : (s.cpu k).pc = 212) : L2 (step prog s k v) := by
  l_arm hp
  l_local hp 212

theorem s386 (hT : T s) (h : L2 s) (hp : (s.cpu k).pc = 386) : L2 (step prog s k v) := by
  l_arm hp
  l_br hp 386

/-! ### The arrival -/

/-- The arrival's choice: of the target in the CPU's hand, which has
not exited. -/
theorem s223 (hT : T s) (h : L2 s) (hp : (s.cpu k).pc = 223) : L2 (step prog s k v) := by
  have hv := (hT.cpu k).hv1 (by simp [keyG, tcls, hp])
  have hw := (hT.cpu k).tgW (Or.inr (Or.inr (by simp [keyG, tcls, hp]))) hv
  simp [keyG, tL] at hv hw
  obtain ⟨Lc, hTT⟩ := hT.glob
  have hf : firmK (tkey (s.cpu k)) ((s.cpu k).l "tg") :=
    Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (by simp [keyG, tcls, hp])),
      by simpa [keyG, tL] using hv, by simp [keyG, tL]⟩))
  have hdn := ((hTT.th _ (by rw [isWorker_iff]; omega)).firmQ k hf).2.2.1
  simp [gM, tW] at hdn
  have e : ((s.cpu k).l "tg" - 5) % 8 + 5 = (s.cpu k).l "tg" := by omega
  l_open hp 223
  refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?ha ?_
  case ha =>
    intro _
    simp [key2, readL, gR, readW, upd_apply, e, hdn]
  · l_priv hp
  l_roles hp

set_option hygiene false in
/-- The wake's compare-and-swap: its thread has not exited. -/
macro "l_wake " hp:ident n:num : tactic =>
  `(tactic| (have ha := (h.aim k).2
             simp [key2, kpc2, pcc, lpc, phi, Scheduler.Whole3.phi, readL, $hp:ident] at ha
             l_open $hp $n
             by_cases hc : s.g "state" ((s.cpu k).l "t") = 0 <;> simp only [hc, ↓reduceIte]
             · rw [gR_set (w := "state") rfl]
               l_sched $hp
               intro τ hd hs
               have hne : τ ≠ (s.cpu k).l "t" := fun e => by rw [e] at hd; omega
               simpa [Store.set_def, hne] using hs
             · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
               · l_priv $hp
               l_roles $hp))

theorem s225 (h : L2 s) (hp : (s.cpu k).pc = 225) : L2 (step prog s k v) := by l_wake hp 225

/-! ### The state word -/

set_option hygiene false in
/-- A RUNNABLE store: to a thread that is not BLOCKED (`hne0`). -/
macro "l_runnable " hp:ident n:num : tactic =>
  `(tactic| (l_open $hp $n
             rw [gR_set (w := "state") rfl]
             l_sched $hp
             intro τ hd hs
             have hne : τ ≠ (s.cpu k).l "et" := fun e => by
               rw [e] at hs; simp [gR, readW] at hs; exact hne0 hs
             simpa [Store.set_def, hne] using hs))

theorem s259 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 259) : L2 (step prog s k v) := by
  have hne0 : s.g "state" ((s.cpu k).l "et") ≠ 0 := by rw [hF.st259 k hp]; decide
  l_runnable hp 259
theorem s308 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 308) : L2 (step prog s k v) := by
  have hne0 : s.g "state" ((s.cpu k).l "et") ≠ 0 := by rw [hF.st308 k hp]; decide
  l_runnable hp 308
theorem s434 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 434) : L2 (step prog s k v) := by
  have hne0 : s.g "state" ((s.cpu k).l "et") ≠ 0 := by rw [hF.st434 k hp]; decide
  l_runnable hp 434

/-- The pick's claim: its thread is RUNNABLE. -/
theorem s356 (h : L2 s) (hp : (s.cpu k).pc = 356) : L2 (step prog s k v) := by
  l_open hp 356
  by_cases hc : s.g "state" ((s.cpu k).l "next") = 2 <;> simp only [hc, ↓reduceIte]
  · rw [gR_set (w := "state") rfl]
    l_sched hp
    intro τ hd hs
    have hne : τ ≠ (s.cpu k).l "next" := fun e => by
      rw [e] at hs; simp [gR, readW, hc] at hs
    simpa [Store.set_def, hne] using hs
  · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · l_priv hp
    l_roles hp

/-- The publication: the thread switched from becomes BLOCKED. -/
theorem s439 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 439) : L2 (step prog s k v) := by
  have hpl := hF.pLoc k (by omega)
  l_open hp 439
  rw [gR_set (w := "state") rfl]
  refine LL.sched h k _ rfl ?hsame ?hst ?hpv ?hpriv ?_ ?_ ?_ ?_ ?_ ?_ ?hpub ?_ ?_
  case hsame => intro w _ h1 h2 h3; funext i; simp [Store.set_def, h1, h2, h3]
  case hst =>
    intro τ _ hs
    by_cases e : τ = (s.cpu k).l "p" <;> simp [Store.set_def, e, hs]
  case hpv => intro c _; simp [Store.set_def]
  case hpriv => l_priv hp
  case hpub => intro _ _ _; right; simp [Store.set_def, gR, readW, key2, hpl]
  l_roles hp

/-! ### The thread switched from, recorded -/

set_option hygiene false in
macro "l_slot " hp:ident n:num w:str : tactic =>
  `(tactic| (have hme := hF.me k (Or.inl (by omega))
             have hids := hF.ids
             l_open $hp $n
             rw [gR_set (w := $w) rfl, hme]
             refine LL.sched h k _ rfl ?hsame ?hst ?hpv ?hpriv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
             case hsame => intro w _ h1 h2 h3; funext i; simp [Store.set_def, h1, h2, h3]
             case hst => intro τ _ hs; simpa [Store.set_def] using hs
             case hpv =>
               intro c hck
               have hne : (s.cpu c).id ≠ (s.cpu k).id := by
                 rw [hids, hids]; exact fun e => hck (Fin.ext e)
               simp [Store.set_def, key2, hne]
             case hpriv => l_priv $hp
             l_roles $hp))

theorem s387 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 387) : L2 (step prog s k v) := by
  l_slot hp 387 "prev"
theorem s388 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 388) : L2 (step prog s k v) := by
  l_slot hp 388 "prevst"

/-! ### The switch -/

theorem s392 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 392) : L2 (step prog s k v) := by
  obtain ⟨hne, hent⟩ := hF.swEntry k hp
  have hps := hF.prevSlot k (by omega)
  have hcl := self_cur hF (k := k) (by omega) (by omega)
  have hxp := (h.priv k).xPst
  simp [key2, kpc2, pcc, exiting, gR, readW, hp] at hxp
  sstep hp 392
  simp only [upd_ne _ _ _ _ hne, hent]
  unfold L2 at h ⊢
  simp only [key2_upd]
  refine LL.sched h k _ rfl (fun _ _ _ _ _ => rfl) (fun _ _ hs => hs)
    (fun _ _ => ⟨rfl, rfl⟩) ?hpriv ?_ ?_ ?_ ?_ ?_ ?hex ?_ ?_ ?_
  case hpriv =>
    constructor <;> (try intro hh) <;>
      simp [key2, kpc2, pcc, rp2, seenK] at hh ⊢
  case hex =>
    first
    | (l_role hp; done)
    | (intro hex; right
       simp [key2, kpc2, pcc, exiting, readL, hp] at hex
       simp [key2, kpc2, pcc, lpc, phi, Scheduler.Whole3.phi, exiting, gR, readW, readL]
       simp_all)
  l_roles hp

/-! ### sched_finish's tests -/

/-- Its test for the idle thread: a thread being published that has
exited is a worker, so the test fails. -/
theorem s402 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 402) : L2 (step prog s k v) := by
  have hpl := hF.pLoc k (by omega)
  have hidl := idl_b hF (k := k) (by omega) (by omega)
  have hsm := id_small hF k
  l_open hp 402
  split <;> rename_i hc <;>
    (try simp only [beq_iff_eq] at hc) <;>
  · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hpub ?_ ?_
    case hpub =>
      first
      | (l_role hp; done)
      | (intro _ hd _
         have hw := (h.dead _ hd).1
         simp [gR, readW, key2] at hw
         rw [isWorker_iff] at hw
         omega)
    · l_priv hp
    l_roles hp

/-- Its test for a yield: an exited thread recorded SCHED_BLOCK, so
the test fails. -/
theorem s405 (hF : Sch2 s) (h : L2 s) (hp : (s.cpu k).pc = 405) : L2 (step prog s k v) := by
  have hps := hF.pstLoc k (by omega)
  l_open hp 405
  split <;> rename_i hc <;>
    (try simp only [beq_iff_eq] at hc) <;>
  · refine LL.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?hpub ?_ ?_
    case hpub =>
      first
      | (l_role hp; done)
      | (intro _ _ hs
         simp [gR, readW, key2] at hs
         omega)
    · l_priv hp
    l_roles hp

end Threads.Life2
