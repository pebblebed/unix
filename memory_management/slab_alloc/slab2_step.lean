-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import memory_management.slab_alloc.slab2_inv

/-!
# memory_management/slab_alloc/slab2_step.lean

The redesigned slab's invariant over every state of any number of
CPUs, and its step theorem (slab_step.lean's, over slab2.lean's
program).

`Inv` is five things: each CPU has its index; the lock (`LockInv`);
each CPU's facts by pc outside the bodies (`CpuOK`); `Stable` when no
CPU is inside a body; and, for a CPU that is, the run to its release
that slab2_inv.lean describes.

The discipline (`Allowed`). slab_free may be given any number at all,
and takes the bad path for every one that is not an object out: but
an object that is out in another CPU's hand it cannot tell from the
caller's own. So the step that enters slab_free's body (the test of
the frame's owner word, pc 102) is allowed, where the pointer is not
the caller's own, only when no other CPU has it in hand. `DReach` is
reachability by allowed steps; the step theorem is of those.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab2
open Model

variable {n : Nat}

theorem upd_self' {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases e : x = a <;> simp [upd_apply, e]

/-! ## The lock -/

/-- One CPU against the lock's owner word: its thread is `current`
of its CPU once it has said so, and the owner while it holds. -/
def LockCpu (g : Store) (c : Cpu) : Prop :=
  (1 ≤ c.pc → g "current" c.id = c.id + 1) ∧ (holdsL c → g "owner" 1 = c.id + 1)

def LockInv (s : Sys n) : Prop := ∀ c, LockCpu s.g (s.cpu c)

theorem critBody_holds {c : Cpu} (h : critBody c.pc) : holdsL c := by
  unfold critBody at h; unfold holdsL; omega
theorem relPc_holds {c : Cpu} (h : relPc c.pc) : holdsL c := by
  unfold relPc at h; unfold holdsL; omega
theorem relPc_not_body {pc : Nat} (h : relPc pc) : ¬ critBody pc := by
  unfold relPc at h; unfold critBody; omega

/-- No two CPUs own the lock: the owner word would name both. -/
theorem LockInv.mutex {s : Sys n} (h : LockInv s) (hid : ∀ c, (s.cpu c).id = c.val) {i j : Fin n}
    (hij : i ≠ j) (hi : holdsL (s.cpu i)) (hj : holdsL (s.cpu j)) : False := by
  have h1 := (h i).2 hi
  have h2 := (h j).2 hj
  rw [hid i, hid j] at *
  exact hij (Fin.ext (by omega))

/-- A step that leaves `current` and the owner word alone. -/
theorem LockInv.local {s : Sys n} (h : LockInv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hcur : ∀ i, g' "current" i = s.g "current" i) (hown : g' "owner" 1 = s.g "owner" 1)
    (hk' : LockCpu s.g c') : LockInv { s with g := g', cpu := upd s.cpu k c' } := by
  intro c
  by_cases hck : c = k
  · subst hck; simp only [upd_same, LockCpu, hcur, hown]; exact hk'
  · simp only [upd_apply, hck, ite_false, LockCpu, hcur, hown]; exact h c

/-- The first instruction: the CPU names its thread. -/
theorem LockInv.first {s : Sys n} (h : LockInv s) (hid : ∀ c, (s.cpu c).id = c.val) (k : Fin n)
    (c' : Cpu) (hid' : c'.id = (s.cpu k).id) (hk' : ¬ holdsL c') :
    LockInv { s with g := s.g.set "current" (s.cpu k).id ((s.cpu k).id + 1),
                     cpu := upd s.cpu k c' } := by
  intro c
  by_cases hck : c = k
  · subst hck
    simp only [upd_same, LockCpu, hid']
    exact ⟨fun _ => by simp [Store.set_def], fun hh => absurd hh hk'⟩
  · simp only [upd_apply, hck, ite_false, LockCpu]
    have hne : ¬ (s.cpu c).id = (s.cpu k).id := fun e => by
      rw [hid c, hid k] at e; exact hck (Fin.ext e)
    have hc := h c
    simp only [LockCpu] at hc
    simpa [Store.set_def, hne] using hc

/-- The compare-and-swap that takes the lock. -/
theorem LockInv.take {s : Sys n} (h : LockInv s) (k : Fin n) (c' : Cpu)
    (hfree : s.g "owner" 1 = 0) (hid' : c'.id = (s.cpu k).id) (hpc : 1 ≤ (s.cpu k).pc) :
    LockInv { s with g := s.g.set "owner" 1 ((s.cpu k).id + 1), cpu := upd s.cpu k c' } := by
  intro c
  by_cases hck : c = k
  · subst hck
    simp only [upd_same, LockCpu, hid']
    exact ⟨fun _ => by simpa [Store.set_def] using (h c).1 hpc, fun _ => by simp [Store.set_def]⟩
  · simp only [upd_apply, hck, ite_false, LockCpu]
    refine ⟨fun hh => by simpa [Store.set_def] using (h c).1 hh, fun hh => ?_⟩
    have := (h c).2 hh; omega

/-- The exchange that frees it. -/
theorem LockInv.release {s : Sys n} (h : LockInv s) (hid : ∀ c, (s.cpu c).id = c.val) (k : Fin n)
    (c' : Cpu) (hk : holdsL (s.cpu k)) (hid' : c'.id = (s.cpu k).id) (hpc : 1 ≤ (s.cpu k).pc)
    (hk' : ¬ holdsL c') :
    LockInv { s with g := s.g.set "owner" 1 0, cpu := upd s.cpu k c' } := by
  intro c
  by_cases hck : c = k
  · subst hck
    simp only [upd_same, LockCpu, hid']
    exact ⟨fun _ => by simpa [Store.set_def] using (h c).1 hpc, fun hh => absurd hh hk'⟩
  · simp only [upd_apply, hck, ite_false, LockCpu]
    exact ⟨fun hh => by simpa [Store.set_def] using (h c).1 hh,
      fun hh => (h.mutex hid hck hh hk).elim⟩

/-! ## The invariant -/

/-- Every CPU's view. -/
def views (s : Sys n) : Fin n → View := fun c => view (s.cpu c)

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  lock  : LockInv s
  cpus  : ∀ c, CpuOK (s.cpu c)
  /-- A CPU inside a body reaches its release alone, soon, touching no
  object in another's hand, with everything in order there. -/
  run   : ∀ k, critBody (s.cpu k).pc →
    ∃ m, m ≤ BODY_MAX ∧ Wp (Others (views s) k) m s.g (s.cpu k) (Post (views s) k)
  /-- With no CPU inside a body, everything is in order now. -/
  quiet : (∀ k, ¬ critBody (s.cpu k).pc) → Stable s.g (views s)

theorem CpuOK_body {c : Cpu} (h : critBody c.pc) : CpuOK c := by
  unfold critBody at h
  unfold CpuOK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro hh <;> omega

theorem views_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) :
    views { s with g := g', cpu := upd s.cpu k c' } = upd (views s) k (view c') := by
  funext j
  by_cases hj : j = k <;> simp [views, upd_apply, hj]

theorem Others_upd (V : Fin n → View) (k : Fin n) (v : View) :
    Others (upd V k v) k = Others V k := by
  funext i
  refine propext ⟨fun ⟨j, hjk, hj, hi⟩ => ⟨j, hjk, by simpa [upd_apply, hjk] using hj, hi⟩,
    fun ⟨j, hjk, hj, hi⟩ => ⟨j, hjk, by simpa [upd_apply, hjk] using hj, hi⟩⟩

theorem Post_upd (V : Fin n → View) (k : Fin n) (v : View) : Post (upd V k v) k = Post V k := by
  funext g' c'; simp only [Post, upd_upd]

/-- `Stable` reads memory only through what `Agree` keeps, when the
objects it lets differ are in hands. -/
theorem Stable.agree {g g2 : Store} {V : Fin n → View} {F : Nat → Prop} (h : Stable g V)
    (ha : Agree F g g2) (hF : ∀ o, F o → ∃ j, (V j).hold = o) : Stable g2 V := by
  obtain ⟨L, P, hL⟩ := h
  exact ⟨L, P, hL.congr ha.2.2
    (fun f _ => ⟨ha.1 "faux" f (by decide) (by decide), ha.1 "mhead" f (by decide) (by decide),
      ha.1 "minuse" f (by decide) (by decide), ha.1 "mnext" f (by decide) (by decide),
      ha.1 "mprev" f (by decide) (by decide)⟩)
    (fun c => ha.1 "pl" c (by decide) (by decide))
    (fun f o hsf ho => ha.2.1 o (fun hFo => by
      obtain ⟨j, hj⟩ := hF o hFo
      exact hL.free_unheld hsf ho j hj))⟩

theorem Post.agree {V : Fin n → View} {k : Fin n} (g g2 : Store) (c : Cpu)
    (ha : Agree (Others V k) g g2) (h : Post V k g c) : Post V k g2 c :=
  ⟨h.1, h.2.1, h.2.2.agree ha fun o ⟨j, hjk, hj, _⟩ => ⟨j, by simpa [upd_apply, hjk] using hj⟩⟩

/-- A word that is not the slab's and not a frame's owner. -/
theorem Agree.other {F : Nat → Prop} {g : Store} {x : String} {i v : Nat}
    (h1 : regName x = false) (h2 : x ≠ "fown") : Agree F g (g.set x i v) := by
  refine ⟨fun y j hy _ => ?_, fun j _ => ?_, fun f => ?_⟩
  · have : y ≠ x := fun e => by rw [e, h1] at hy; cases hy
    simp [Store.set_def, this]
  · have : "onext" ≠ x := fun e => by rw [← e] at h1; revert h1; decide
    simp [Store.set_def, this]
  · simp [Store.set_def, Ne.symm h2]

theorem Agree.refl {F : Nat → Prop} (g : Store) : Agree F g g :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩

/-- A CPU inside a body takes the next step of its run. -/
theorem Inv.bodyStep {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hb : critBody (s.cpu k).pc) : Inv (step progA s k v) := by
  obtain ⟨m, hm, hw⟩ := h.run k hb
  cases m with
  | zero => exact absurd hb (relPc_not_body hw.1)
  | succ m =>
    obtain ⟨r, he, -, hw'⟩ := hw.succ
    obtain ⟨hfg, hfl, hfold, hfid⟩ := exec1_frame he
    rw [exec1_step he v]
    have hin : holdsL (s.cpu k) := critBody_holds hb
    have hin' : holdsL r.2 := by
      cases m with
      | zero => exact relPc_holds hw'.1
      | succ m' =>
        obtain ⟨r', he', -⟩ := hw'.succ
        exact critBody_holds (exec1_body he')
    have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc :=
      fun j hj hbj => h.lock.mutex h.ids hj (critBody_holds hbj) hin
    have hpost : Post (views { s with g := r.1, cpu := upd s.cpu k r.2 }) k = Post (views s) k := by
      rw [views_upd, Post_upd]
    have hoth : Others (views { s with g := r.1, cpu := upd s.cpu k r.2 }) k
        = Others (views s) k := by rw [views_upd, Others_upd]
    refine ⟨fun c => ?_, ?_, fun c => ?_, fun j hbj => ?_, fun hq => ?_⟩
    · by_cases hc : c = k
      · subst hc; simpa [hfid] using h.ids c
      · simpa [upd_apply, hc] using h.ids c
    · refine h.lock.local k r.1 r.2 (fun i => hfg _ _ (by decide) (by decide)) (hfg _ _ (by decide) (by decide)) ?_
      have hl := h.lock k
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · rw [hfid]; exact hl.1 (by unfold critBody at hb; omega)
      · rw [hfid]; exact hl.2 hin
    · by_cases hc : c = k
      · subst hc
        simp only [upd_same]
        by_cases hb' : critBody r.2.pc
        · exact CpuOK_body hb'
        · cases m with
          | zero => exact hw'.2.1
          | succ m' =>
            obtain ⟨r', he', -⟩ := hw'.succ
            exact absurd (exec1_body he') hb'
      · simpa [upd_apply, hc] using h.cpus c
    · by_cases hj : j = k
      · subst hj
        simp only [upd_same] at hbj ⊢
        rw [hpost, hoth]
        exact ⟨m, by omega, hw'⟩
      · simp only [upd_apply, hj, ite_false] at hbj
        exact absurd hbj (hothers j hj)
    · have hb' := hq k
      simp only [upd_same] at hb'
      cases m with
      | zero =>
        rw [views_upd]; exact hw'.2.2
      | succ m' =>
        obtain ⟨r', he', -⟩ := hw'.succ
        exact absurd (exec1_body he') hb'

/-- A step from outside the bodies to outside them. `hst`: what it
does to the lists; `hrun`: a CPU that is inside a body does not see
it. -/
theorem Inv.outside {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c')
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc)
    (hst : Stable s.g (views s) → Stable g' (upd (views s) k (view c')))
    (hrun : ∀ j, j ≠ k → critBody (s.cpu j).pc →
      view c' = view (s.cpu k) ∧ Agree (Others (views s) j) s.g g') :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨fun c => ?_, hlock, fun c => ?_, fun j hbj => ?_, fun hq => ?_⟩
  · by_cases hc : c = k
    · subst hc; simpa [hid] using h.ids c
    · simpa [upd_apply, hc] using h.ids c
  · by_cases hc : c = k
    · subst hc; simpa using hok
    · simpa [upd_apply, hc] using h.cpus c
  · by_cases hj : j = k
    · subst hj; simp only [upd_same] at hbj; exact absurd hbj hb'
    · simp only [upd_apply, hj, ite_false] at hbj ⊢
      obtain ⟨m, hm, hw⟩ := h.run j hbj
      obtain ⟨hv, hag⟩ := hrun j hj hbj
      have hV : views { s with g := g', cpu := upd s.cpu k c' } = views s := by
        rw [views_upd, hv]; exact upd_self' _ _
      rw [hV]
      exact ⟨m, hm, Wp.congr Post.agree hag hw⟩
  · rw [views_upd]
    refine hst (h.quiet fun j => ?_)
    by_cases hj : j = k
    · subst hj; exact hb
    · have := hq j; simpa [upd_apply, hj] using this

/-- A step outside the bodies that writes no word of the lists and
moves no view. -/
theorem Inv.quietStep {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c')
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc)
    (hv : view c' = view (s.cpu k)) (hag : ∀ F, Agree F s.g g') :
    Inv { s with g := g', cpu := upd s.cpu k c' } :=
  h.outside k g' c' hlock hid hok hb hb'
    (fun hS => by
      have e : upd (views s) k (view (s.cpu k)) = views s := upd_self' (views s) k
      rw [hv, e]
      exact hS.agree (hag fun _ => False) fun _ hf => hf.elim)
    (fun j _ _ => ⟨hv, hag _⟩)

/-- A step of the lock's owner outside the bodies: no CPU is inside
one. -/
theorem Inv.locked {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c')
    (hL : holdsL (s.cpu k)) (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc)
    (hst : Stable s.g (views s) → Stable g' (upd (views s) k (view c'))) :
    Inv { s with g := g', cpu := upd s.cpu k c' } :=
  h.outside k g' c' hlock hid hok hb hb' hst
    (fun _ hj hbj => (h.lock.mutex h.ids hj (critBody_holds hbj) hL).elim)

/-- The step that enters a body: the CPU owns the lock, so no CPU was
inside one and `Stable` holds; a section's sequential theorem gives
the run. -/
theorem Inv.enter {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hlock : LockInv { s with cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hL : holdsL (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : critBody c'.pc)
    (hrun : Stable s.g (views s) →
      ∃ m, m ≤ BODY_MAX ∧ Wp (Others (views s) k) m s.g c' (Post (views s) k)) :
    Inv { s with cpu := upd s.cpu k c' } := by
  have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc :=
    fun j hj hbj => h.lock.mutex h.ids hj (critBody_holds hbj) hL
  have hst : Stable s.g (views s) := h.quiet fun j => by
    by_cases hj : j = k
    · subst hj; exact hb
    · exact hothers j hj
  refine ⟨fun c => ?_, hlock, fun c => ?_, fun j hbj => ?_, fun hq => ?_⟩
  · by_cases hc : c = k
    · subst hc; simpa [hid] using h.ids c
    · simpa [upd_apply, hc] using h.ids c
  · by_cases hc : c = k
    · subst hc; simpa using CpuOK_body hb'
    · simpa [upd_apply, hc] using h.cpus c
  · by_cases hj : j = k
    · subst hj; simp only [upd_same]
      rw [views_upd, Others_upd, Post_upd]; exact hrun hst
    · simp only [upd_apply, hj, ite_false] at hbj
      exact absurd hbj (hothers j hj)
  · have := hq k; simp only [upd_same] at this; exact absurd hb' this

/-! ## Every step preserves the invariant -/

theorem CpuOK.l1 {c : Cpu} (h : CpuOK c) :
    (19 ≤ c.pc ∧ c.pc ≤ 36 ∨ c.pc = 68 ∨ 93 ≤ c.pc ∧ c.pc ≤ 104 ∨ c.pc = 152) → c.l "l" = 1 := h.1
theorem CpuOK.me {c : Cpu} (h : CpuOK c) :
    (c.pc = 20 ∨ c.pc = 94) → c.l "me" = c.id := h.2.1
theorem CpuOK.self {c : Cpu} (h : CpuOK c) :
    (21 ≤ c.pc ∧ c.pc ≤ 26 ∨ 95 ≤ c.pc ∧ c.pc ≤ 100) → c.l "self" = c.id + 1 := h.2.2.1
theorem CpuOK.o0 {c : Cpu} (h : CpuOK c) :
    (9 ≤ c.pc ∧ c.pc ≤ 37) → c.l "o" = 0 := h.2.2.2.1
theorem CpuOK.size {c : Cpu} (h : CpuOK c) :
    (12 ≤ c.pc ∧ c.pc ≤ 17) → 1 ≤ c.l "size" ∧ c.l "size" ≤ 2048 := h.2.2.2.2.1
theorem CpuOK.cls {c : Cpu} (h : CpuOK c) :
    (c.pc = 14 ∨ c.pc = 15 ∨ 17 ≤ c.pc ∧ c.pc ≤ 36) → c.l "c" < 8 ∧ c.l "sz" = SZ (c.l "c") := h.2.2.2.2.2.1
theorem CpuOK.small {c : Cpu} (h : CpuOK c) :
    (c.pc = 15 ∨ c.pc = 16) → c.l "sz" < c.l "size" := h.2.2.2.2.2.2.1
theorem CpuOK.mid {c : Cpu} (h : CpuOK c) :
    c.pc = 16 → 1 ≤ c.l "c" ∧ c.l "c" < 8 ∧ c.l "sz" = SZ (c.l "c" - 1) := h.2.2.2.2.2.2.2.1
theorem CpuOK.fit {c : Cpu} (h : CpuOK c) :
    (18 ≤ c.pc ∧ c.pc ≤ 36) → c.l "size" ≤ c.l "sz" := h.2.2.2.2.2.2.2.2.1
theorem CpuOK.ofit {c : Cpu} (h : CpuOK c) :
    (68 ≤ c.pc ∧ c.pc ≤ 74) → c.l "o" ≠ 0 → c.l "size" ≤ SZ (c.l "c") := h.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.frame {c : Cpu} (h : CpuOK c) :
    c.pc = 31 → IsFrame (c.l "f") := h.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.onz {c : Cpu} (h : CpuOK c) :
    (70 ≤ c.pc ∧ c.pc ≤ 74) → c.l "o" ≠ 0 := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.po {c : Cpu} (h : CpuOK c) :
    c.pc = 74 → c.l "p" = c.l "o" := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.hd0 {c : Cpu} (h : CpuOK c) :
    (5 ≤ c.pc ∧ c.pc ≤ 38 ∨ 68 ≤ c.pc ∧ c.pc ≤ 73 ∨ 77 ≤ c.pc ∧ c.pc ≤ 86 ∨ c.pc = 103 ∨
      c.pc = 104) → c.l "hd" = 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.off89 {c : Cpu} (h : CpuOK c) :
    c.pc = 89 → c.l "off" = c.l "p" % 4096 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.fp {c : Cpu} (h : CpuOK c) :
    (90 ≤ c.pc ∧ c.pc ≤ 104) → c.l "f" = frameOf (c.l "p") := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.off {c : Cpu} (h : CpuOK c) :
    (92 ≤ c.pc ∧ c.pc ≤ 104) → c.l "off" = c.l "p" - c.l "f" := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.pnz {c : Cpu} (h : CpuOK c) :
    (88 ≤ c.pc ∧ c.pc ≤ 104) → c.l "p" ≠ 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.f0 {c : Cpu} (h : CpuOK c) :
    c.pc = 34 → c.l "f" = 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.c0 {c : Cpu} (h : CpuOK c) :
    c.pc = 13 → c.l "c" = 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.ow2 {c : Cpu} (h : CpuOK c) :
    c.pc = 102 → c.l "hd" ≠ 0 → c.l "ow" = 2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.bf {c : Cpu} (h : CpuOK c) :
    c.pc = 91 → c.l "base" = c.l "f" := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.fnz {c : Cpu} (h : CpuOK c) :
    c.pc = 102 → c.l "ow" = 2 → c.l "f" ≠ 0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.dead {c : Cpu} (h : CpuOK c) :
    (c.pc = 11 ∨ c.pc = 25 ∨ c.pc = 38 ∨ c.pc = 99) → False := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- While a CPU owns the lock, no other carves a frame or has read a
head or an owner word. -/
theorem Inv.alone {s : Sys n} (h : Inv s) {k : Fin n} (hL : holdsL (s.cpu k)) (j : Fin n)
    (hj : j ≠ k) : (views s j).grow = 0 ∧ (views s j).top = none ∧ (views s j).own = 0 := by
  have hn : ¬ holdsL (s.cpu j) := fun hh => h.lock.mutex h.ids hj hh hL
  have h1 : ¬ (27 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 36) := fun e => hn (by unfold holdsL; omega)
  have h2 : (s.cpu j).pc ≠ 102 := fun e => hn (by unfold holdsL; omega)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [views, view] <;> (repeat' split) <;>
    first | rfl | omega

theorem Stable.setRead {g : Store} {V : Fin n → View} (h : Stable g V) (k : Fin n) (v' : View)
    (hh : v'.hold = (V k).hold) (hhc : v'.hc = (V k).hc) (hg : v'.grow = (V k).grow)
    (ht : ∀ c f, v'.top = some (c, f) → c < 8 ∧ g "pl" c = f)
    (ho : v'.own ≠ 0 → SF g V v'.own) : Stable g (upd V k v') := by
  obtain ⟨L, P, hL⟩ := h
  exact ⟨L, P, hL.setRead k v' hh hhc hg ht ho⟩

theorem Stable.top_eq {g : Store} {V : Fin n → View} (h : Stable g V) {j : Fin n} {c f : Nat}
    (ht : (V j).top = some (c, f)) : c < 8 ∧ g "pl" c = f := by
  obtain ⟨L, P, hL⟩ := h
  exact hL.top j c f ht

theorem Stable.own_sf {g : Store} {V : Fin n → View} (h : Stable g V) {j : Fin n}
    (ho : (V j).own ≠ 0) : SF g V (V j).own := by
  obtain ⟨L, P, hL⟩ := h
  exact hL.own j ho

/-- A frame whose owner word is the slab's, when no CPU carves one. -/
theorem Stable.fown_sf {g : Store} {V : Fin n → View} (h : Stable g V)
    (hq : ∀ j, (V j).grow = 0) {f : Nat} (hf : g "fown" f = 2) : SF g V f := by
  obtain ⟨L, P, hL⟩ := h
  rcases hL.all f hf with a | ⟨f0, j, hj⟩
  · exact a
  · exact absurd ((hq j).symm.trans hj).symm f0

theorem Stable.held_fown {g : Store} {V : Fin n → View} (h : Stable g V) {k : Fin n}
    (hk : (V k).hold ≠ 0) : g "fown" (frameOf (V k).hold) = 2 := by
  obtain ⟨L, P, hL⟩ := h
  exact (hL.held k hk).1.2.1

theorem Stable.claim {g g' : Store} {V : Fin n → View} (h : Stable g V) (k : Fin n) {f : Nat}
    (hf : IsFrame f) (h0 : g "fown" f ≠ 2) (hq : ∀ j, (V j).grow = 0)
    (hw : ∀ x i, g' x i = if x = "fown" ∧ i = f then 2 else g x i) (v' : View)
    (hh : v'.hold = (V k).hold) (hhc : v'.hc = (V k).hc) (hg : v'.grow = f)
    (ht : v'.top = (V k).top) (ho : v'.own = 0) : Stable g' (upd V k v') := by
  obtain ⟨L, P, hL⟩ := h
  exact ⟨L, P, hL.claim k hf h0 hq hw v' hh hhc hg ht ho⟩

/-- A frame's owner word written where it was not the slab's and is
not made so. -/
theorem Agree.fown {F : Nat → Prop} {g : Store} {f v : Nat} (h : g "fown" f ≠ 2) (hv : v ≠ 2) :
    Agree F g (g.set "fown" f v) := by
  refine ⟨fun y j hy _ => ?_, fun j _ => ?_, fun f' => ?_⟩
  · have : y ≠ "fown" := fun e => by rw [e] at hy; revert hy; decide
    simp [Store.set_def, this]
  · simp [Store.set_def]
  · simp only [Store.set_def]
    by_cases e : f' = f
    · subst e; simp [hv, h]
    · simp [e]

/-- A held object's first word written by its holder. -/
theorem Agree.scribble {V : Fin n → View} {j k : Fin n} {g : Store} {o x : Nat} (hkj : k ≠ j)
    (hk : (V k).hold = o) (ho : o ≠ 0) : Agree (Others V j) g (g.set "onext" o x) := by
  refine ⟨fun y i _ hy => ?_, fun i hi => ?_, fun f => ?_⟩
  · simp [Store.set_def, hy]
  · have : i ≠ o := fun e => hi ⟨k, hkj, hk.trans e.symm, e ▸ ho⟩
    simp [Store.set_def, this]
  · simp [Store.set_def]

theorem Stable.scribble {g : Store} {V : Fin n → View} (h : Stable g V) {k : Fin n} {o x : Nat}
    (hk : (V k).hold = o) : Stable (g.set "onext" o x) V := by
  obtain ⟨L, P, hL⟩ := h
  exact ⟨L, P, hL.congr (fun f => by simp [Store.set_def]) (fun f _ => by simp [Store.set_def])
    (fun c => by simp [Store.set_def]) (fun f o' hsf ho' => by
      have : o' ≠ o := fun e => hL.free_unheld hsf ho' k (hk.trans e.symm)
      simp [Store.set_def, this])⟩

/-- The simp set that evaluates one step at a known pc. -/
macro "qstep" hp:ident : tactic =>
  `(tactic| simp [step, $hp:ident, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at])

set_option hygiene false in
/-- This CPU's lock facts after a step that writes no lock word. -/
macro "lock_close" hp:ident : tactic =>
  `(tactic| (
      have hl := h.lock k
      (simp [LockCpu, holdsL, $hp:ident, upd_apply] at hl ⊢) <;> first | assumption | omega | grind))

set_option hygiene false in
/-- This CPU's facts at the new pc. -/
macro "cpu_close" hp:ident : tactic =>
  `(tactic| (
      have hk := h.cpus k
      have hl := (h.lock k).1
      (simp [CpuOK, $hp:ident, upd_apply] at hk hl ⊢) <;> first | assumption | omega | grind))

set_option hygiene false in
/-- This CPU's view did not move. -/
macro "view_close" hp:ident : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (simp [CpuOK, $hp:ident] at hk)
      (simp [view, hv, $hp:ident, upd_apply]) <;> grind))

set_option hygiene false in
/-- A step outside the sections that writes no shared word. -/
macro "local_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · lock_close $hp
      · cpu_close $hp
      · simp [critBody, $hp:ident]
      · simp [critBody]
      · view_close $hp))

set_option hygiene false in
/-- A branch outside the sections, both ways. -/
macro "br_pc" hp:ident : tactic =>
  `(tactic| (
      simp [step, $hp:ident, execInstr]
      split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc <;> local_pc $hp))

set_option hygiene false in
/-- A dead pc. -/
macro "dead_pc" hp:ident : tactic =>
  `(tactic| (exfalso; have hk := h.cpus k; simp [CpuOK, $hp:ident] at hk))

/-- The discipline: the step that enters slab_free's body with a
pointer that is not the caller's own is taken only when the pointer
is in no other CPU's hand. -/
def Allowed (s : Sys n) (k : Fin n) : Prop :=
  (s.cpu k).pc = 102 → (s.cpu k).l "ow" = 2 → (s.cpu k).l "hd" = 0 →
    ∀ j, j ≠ k → (views s j).hold ≠ (s.cpu k).l "p"

set_option maxHeartbeats 4000000 in
theorem step_w1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 0 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 27) : Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 27 with hp
  · omega
  · -- the CPU names its thread
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.first h.ids k _ rfl (by simp [holdsL])) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide))
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- and its state, a word of the lock's
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
      (by simp [Store.set_def]) ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide))
    · lock_close hp
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · dead_pc hp
  · qstep hp; local_pc hp
  · qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · have hk := h.cpus k
      (simp [CpuOK, hp, upd_apply] at hk ⊢)
      exact ⟨hk.1, hk.2.1, by simp [hk.2.2, SZ]⟩
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- is the class large enough
    have hcl := (h.cpus k).cls (by omega)
    have hsize := (h.cpus k).size (by omega)
    have hhd := (h.cpus k).hd0 (by omega)
    have ho := (h.cpus k).o0 (by omega)
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · lock_close hp
      · simp [CpuOK]; exact ⟨ho, hsize, hcl, of_decide_eq_true hc, hhd⟩
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
    · refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · lock_close hp
      · simp [CpuOK]; exact ⟨ho, hcl, Nat.le_of_not_lt (of_decide_eq_false hc), hhd⟩
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
  · -- the next class
    have hcl := (h.cpus k).cls (by omega)
    have hsize := (h.cpus k).size (by omega)
    have hsm := (h.cpus k).small (by omega)
    have hhd := (h.cpus k).hd0 (by omega)
    have ho := (h.cpus k).o0 (by omega)
    have hlt : (s.cpu k).l "c" < 7 := by
      have := SZ_cases hcl.1; omega
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · simp [CpuOK, upd_apply]; exact ⟨ho, hsize, hsm, ⟨by omega, hcl.2⟩, hhd⟩
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- and its size
    have hm := (h.cpus k).mid hp
    have hsize := (h.cpus k).size (by omega)
    have hhd := (h.cpus k).hd0 (by omega)
    have ho := (h.cpus k).o0 (by omega)
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · simp [CpuOK, upd_apply]
      refine ⟨ho, hsize, ⟨hm.2.1, ?_⟩, hhd⟩
      have e : (s.cpu k).l "c" = ((s.cpu k).l "c" - 1) + 1 := by omega
      rw [hm.2.2]; conv => rhs; rw [e, SZ_succ]
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- the lock's compare-and-swap
    have hl1 := (h.cpus k).l1 (by omega)
    have hself := (h.cpus k).self (by omega)
    by_cases hc : s.g "owner" 1 = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hself, hc]
      refine Inv.quietStep h k _ _ (h.lock.take k _ hc rfl (by omega)) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.other (by decide) (by decide))
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hself, hc]
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · have hl := h.lock k
        simp [LockCpu, holdsL, hp, upd_apply, hc] at hl ⊢
        exact hl
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
  · br_pc hp
  · qstep hp; local_pc hp
  · dead_pc hp
  · qstep hp; local_pc hp
  · omega

set_option maxHeartbeats 4000000 in
theorem step_w2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 27 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 39) : Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 27 .. 39 with hp
  · omega
  · -- the class's head, read
    qstep hp
    refine Inv.locked h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_
      (by simp [holdsL, hp]) (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
    · lock_close hp
    · cpu_close hp
    · have hcl := (h.cpus k).cls (by omega)
      refine hS.setRead k _ (by simp [views, view, hv, hp]) (by simp [views, view, hv, hp])
        (by simp [views, view, hp]) ?_ (by simp [view])
      intro c f
      simp [view, upd_apply]
      rintro rfl rfl; exact ⟨hcl.1, rfl⟩
  · -- empty, the grow; else the pop
    have hcl := (h.cpus k).cls (by omega)
    have hfit := (h.cpus k).fit (by omega)
    have hl1 := (h.cpus k).l1 (by omega)
    have hhd := (h.cpus k).hd0 (by omega)
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · refine Inv.locked h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ hL
        (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · cpu_close hp
      · have htop := hS.top_eq (j := k) (c := (s.cpu k).l "c") (f := (s.cpu k).l "f") (by simp [views, view, hp])
        refine hS.setRead k _ (by simp [views, view, hv, hp]) (by simp [views, view, hv, hp])
          (by simp [views, view, hp]) ?_ (by simp [view])
        intro c f
        simp [view]
        rintro rfl rfl; exact ⟨htop.1, by rw [htop.2]; exact hc⟩
    · refine Inv.enter h k _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl hL
        (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · have htop := hS.top_eq (j := k) (c := (s.cpu k).l "c") (f := (s.cpu k).l "f") (by simp [views, view, hp])
        obtain ⟨L, P, hLs⟩ := hS.setRead k View.idle (by simp [views, view, hv, hp, View.idle])
          (by simp [views, view, hv, hp, View.idle]) (by simp [views, view, hp, View.idle])
          (by simp [View.idle]) (by simp [View.idle])
        obtain ⟨m, hm, hw⟩ := pop_run k (c := { pc := 55, id := (s.cpu k).id, l := (s.cpu k).l }) rfl hLs
          (h.alone hL) hcl.1 htop.2 hc hl1 hhd
          (by rw [← hcl.2]; exact hfit)
        exact ⟨m, by unfold BODY_MAX; omega, hw⟩
  · qstep hp; local_pc hp
  · qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · have hk := h.cpus k
      (simp [CpuOK, hp, upd_apply] at hk ⊢)
      refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, ?_, hk.2.2.2.2⟩
      unfold IsFrame; omega
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- the claim
    have hfr := (h.cpus k).frame hp
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    by_cases hc : s.g "fown" ((s.cpu k).l "f") = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.locked h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]) ?_) rfl ?_ hL (by simp [critBody, hp]) (by simp [critBody])
        (fun hS => ?_)
      · lock_close hp
      · cpu_close hp
      · refine hS.claim k hfr (by rw [hc]; decide) (fun j => ?_) (fun x i => by simp [Store.set_def])
          _ (by simp [views, view, hv, hp]) (by simp [views, view, hv, hp])
          (by simp [view, upd_apply]) (by simp [views, view, hp, upd_apply]) (by simp [view])
        by_cases e : j = k
        · subst e; simp [views, view, hp]
        · exact (h.alone hL j e).1
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · lock_close hp
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · simp [view, hv, hp, upd_apply, hc]
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- no frame, give up; else the carve
    have hcl := (h.cpus k).cls (by omega)
    have hfit := (h.cpus k).fit (by omega)
    have hl1 := (h.cpus k).l1 (by omega)
    have hhd := (h.cpus k).hd0 (by omega)
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · refine Inv.locked h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ hL
        (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · cpu_close hp
      · exact hS.setRead k _ (by simp [views, view, hv, hp]) (by simp [views, view, hv, hp])
          (by simp [views, view, hp, hc]) (by simp [view]) (by simp [view])
    · refine Inv.enter h k _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl hL
        (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · have htop := hS.top_eq (j := k) (c := (s.cpu k).l "c") (f := 0) (by simp [views, view, hp])
        obtain ⟨L, P, hLs⟩ := hS.setRead k ⟨0, 0, (s.cpu k).l "f", none, 0⟩
          (by simp [views, view, hv, hp]) (by simp [views, view, hv, hp])
          (by simp [views, view, hp]) (by simp) (by simp)
        exact grow_run k rfl hLs hc (h.alone hL) hcl.1 hcl.2 htop.2 hl1 hhd
          (by rw [← hcl.2]; exact hfit)
  · -- the release
    have hl1 := (h.cpus k).l1 (by omega)
    simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1]
    refine Inv.quietStep h k _ _ (h.lock.release h.ids k _ (by simp [holdsL, hp]) rfl (by omega)
      (by simp [holdsL])) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide))
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · dead_pc hp
  · omega

set_option maxHeartbeats 4000000 in
theorem step_w3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 68 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 88) : Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 68 .. 88 with hp
  · omega
  · -- the release
    have hl1 := (h.cpus k).l1 (by omega)
    simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1]
    refine Inv.quietStep h k _ _ (h.lock.release h.ids k _ (by simp [holdsL, hp]) rfl (by omega)
      (by simp [holdsL])) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide))
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- the holder writes its object
    have ho := (h.cpus k).onz (by omega)
    have hh : (views s k).hold = (s.cpu k).l "o" := by simp [views, view, hv, hp]
    qstep hp
    have hvv : view { pc := 73, id := (s.cpu k).id, l := (s.cpu k).l } = view (s.cpu k) := by
      simp [view, hv, hp]
    refine Inv.outside h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
      (by simp [Store.set_def]) ?_) rfl ?_ (by simp [critBody, hp]) (by simp [critBody])
      (fun hS => ?_) (fun j hj _ => ⟨hvv, Agree.scribble (fun e => hj e.symm) hh ho⟩)
    · lock_close hp
    · cpu_close hp
    · have e : upd (views s) k (view (s.cpu k)) = views s := upd_self' (views s) k
      rw [hvv, e]; exact hS.scribble hh
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · -- another owner of frames
    by_cases hc : s.g "fown" ((s.cpu k).l "ef") = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]) ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.fown (by rw [hc]; decide) (by decide))
      · lock_close hp
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      local_pc hp
  · qstep hp; local_pc hp
  · -- another owner of frames
    by_cases hc : s.g "fown" ((s.cpu k).l "ef") = 3
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]) ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.fown (by rw [hc]; decide) (by decide))
      · lock_close hp
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      local_pc hp
  · br_pc hp
  · omega

set_option maxHeartbeats 4000000 in
theorem step_w4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hd : Allowed s k) (hlo : 88 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 105) : Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 88 .. 105 with hp
  · omega
  · qstep hp; local_pc hp
  · qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · have hk := h.cpus k
      (simp [CpuOK, hp, upd_apply] at hk ⊢)
      refine ⟨?_, hk.2⟩
      rw [hk.1]; rfl
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- the lock's compare-and-swap
    have hl1 := (h.cpus k).l1 (by omega)
    have hself := (h.cpus k).self (by omega)
    by_cases hc : s.g "owner" 1 = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hself, hc]
      refine Inv.quietStep h k _ _ (h.lock.take k _ hc rfl (by omega)) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.other (by decide) (by decide))
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hself, hc]
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · have hl := h.lock k
        simp [LockCpu, holdsL, hp, upd_apply, hc] at hl ⊢
        exact hl
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
  · br_pc hp
  · qstep hp; local_pc hp
  · dead_pc hp
  · qstep hp; local_pc hp
  · -- the frame's owner, read
    have hfp := (h.cpus k).fp (by omega)
    have hpnz := (h.cpus k).pnz (by omega)
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    have hS : Stable s.g (views s) := h.quiet fun j => by
      by_cases hj : j = k
      · subst hj; simp [critBody, hp]
      · exact fun hbj => h.lock.mutex h.ids hj (critBody_holds hbj) hL
    have hgq : ∀ j, (views s j).grow = 0 := fun j => by
      by_cases e : j = k
      · subst e; simp [views, view, hp]
      · exact (h.alone hL j e).1
    have how : (s.cpu k).l "hd" ≠ 0 → s.g "fown" ((s.cpu k).l "f") = 2 := fun hhd => by
      have := hS.held_fown (k := k) (by simpa [views, view, hv, hp, hhd] using hpnz)
      simpa [views, view, hv, hp, hhd, ← hfp] using this
    qstep hp
    refine Inv.locked h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ hL
      (by simp [critBody, hp]) (by simp [critBody]) (fun _ => ?_)
    · lock_close hp
    · have hk := h.cpus k
      (simp [CpuOK, hp, upd_apply] at hk ⊢)
      exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, how, fun h2 => (hS.fown_sf hgq h2).1.1⟩
    · refine hS.setRead k _ (by simp [views, view, hv, hp, upd_apply])
        (by simp [views, view, hv, hp, upd_apply]) (by simp [views, view, hp]) (by simp [view])
        (fun hne => ?_)
      by_cases h2 : s.g "fown" ((s.cpu k).l "f") = 2
      · simpa [view, upd_apply, h2] using hS.fown_sf hgq h2
      · simp [view, upd_apply, h2] at hne
  · -- not the slab's frame: the bad path; else the body
    have hfp := (h.cpus k).fp (by omega)
    have hoff := (h.cpus k).off (by omega)
    have hpnz := (h.cpus k).pnz (by omega)
    have hl1 := (h.cpus k).l1 (by omega)
    have how := (h.cpus k).ow2 hp
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · have hhd : (s.cpu k).l "hd" = 0 := Classical.byContradiction fun e => hc (how e)
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · lock_close hp
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · simp [view, hv, hp, hc, hhd]
    · refine Inv.enter h k _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl hL
        (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · have hfnz := (h.cpus k).fnz hp hc
        have hsf : SF s.g (views s) ((s.cpu k).l "f") := by
          have := hS.own_sf (j := k) (by simpa [views, view, hp, hc] using hfnz)
          simpa [views, view, hp, hc] using this
        by_cases hhd : (s.cpu k).l "hd" = 0
        · obtain ⟨L, P, hLs⟩ := hS.setRead k View.idle
            (by simp [views, view, hv, hp, hhd, View.idle])
            (by simp [views, view, hv, hp, hhd, View.idle]) (by simp [views, view, hp, View.idle])
            (by simp [View.idle]) (by simp [View.idle])
          refine free_run_wild k (c := { pc := 105, id := (s.cpu k).id, l := (s.cpu k).l }) rfl hLs ?_
            hfp hoff hpnz hl1 hhd (fun j hj => hd hp hc hhd j hj)
          exact ⟨hsf.1, hsf.2.1, hsf.2.2.1, fun j e => hsf.1.1 (by
            rw [← e]
            by_cases ej : j = k
            · subst ej; simp [View.idle]
            · simpa [upd_apply, ej] using (h.alone hL j ej).1)⟩
        · obtain ⟨L, P, hLs⟩ := hS.setRead k ⟨(s.cpu k).l "p", (s.cpu k).l "c", 0, none, 0⟩
            (by simp [views, view, hv, hp, hhd]) (by simp [views, view, hv, hp, hhd, hpnz])
            (by simp [views, view, hp]) (by simp) (by simp)
          exact free_run_own k (c := { pc := 105, id := (s.cpu k).id, l := (s.cpu k).l }) rfl hLs
            (h.alone hL) hfp hoff hpnz hl1 hhd
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

set_option maxHeartbeats 4000000 in
theorem step_w5 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 152 ≤ (s.cpu k).pc) :
    Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 152 .. 155 with hp
  · omega
  · -- the release
    have hl1 := (h.cpus k).l1 (by omega)
    simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1]
    refine Inv.quietStep h k _ _ (h.lock.release h.ids k _ (by simp [holdsL, hp]) rfl (by omega)
      (by simp [holdsL])) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide))
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · step_halted progA progA_eq h (s.cpu k).pc

/-- Every allowed step of every CPU preserves the invariant. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hd : Allowed s k) :
    Inv (step progA s k v) := by
  by_cases hb : critBody (s.cpu k).pc
  · exact h.bodyStep k v hb
  · unfold critBody at hb
    by_cases h1 : (s.cpu k).pc < 27
    · exact step_w1 s k v h (by omega) h1
    · by_cases h2 : (s.cpu k).pc < 39
      · exact step_w2 s k v h (by omega) h2
      · by_cases h3 : (s.cpu k).pc < 88
        · exact step_w3 s k v h (by omega) h3
        · by_cases h4 : (s.cpu k).pc < 105
          · exact step_w4 s k v h hd (by omega) h4
          · exact step_w5 s k v h (by omega)

theorem inv_init (n : Nat) : Inv (init n) where
  ids := fun _ => rfl
  lock := fun c => by simp [init, LockCpu, holdsL]
  cpus := fun c => by simp [init, CpuOK]
  run := fun k hb => by simp [init, critBody] at hb
  quiet := fun _ => by
    refine ⟨fun _ => [], fun _ => [], ?_⟩
    exact
      { fr := fun f hf => absurd hf.2.1 (by simp [init])
        held := fun k hk => by simp [views, view, hv, init] at hk
        cover := fun f hf => absurd hf.2.1 (by simp [init])
        apart := fun i j _ hi => by simp [views, view, hv, init] at hi
        dl := fun c _ => ⟨by simp [DLs, init], List.nodup_nil⟩
        mem := fun c f _ => ⟨fun hx => by simp at hx, fun hx => absurd hx.1.2.1 (by simp [init])⟩
        grow := fun k hk => by simp [views, view, init] at hk
        top := fun k c f hk => by simp [views, view, init] at hk
        own := fun k hk => by simp [views, view, init] at hk
        all := fun f hf => by simp [init] at hf }

/-- Reachable by allowed steps. -/
inductive DReach : Sys n → Prop
  | refl : DReach (init n)
  | next {s : Sys n} (k : Fin n) (v : Nat) : DReach s → Allowed s k → DReach (step progA s k v)

theorem DReach.reach {s : Sys n} (h : DReach s) : Reach progA (init n) s := by
  induction h with
  | refl => exact .refl
  | next k v _ _ ih => exact .next k v ih

theorem inv_reach {s : Sys n} (h : DReach s) : Inv s := by
  induction h with
  | refl => exact inv_init n
  | next k v _ ha ih => exact inv_step _ k v ih ha

end MemoryManagement.Slab2
