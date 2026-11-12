-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import memory_management.slab_alloc.slab_inv

/-!
# memory_management/slab_alloc/slab_step.lean

The slab's invariant over every state of any number of CPUs, and its
step theorem.

`Inv` is five things: each CPU has its index; the lock (`LockInv`:
the owner word names whoever is between the compare-and-swap that
took it and the exchange that frees it, so there is one); each CPU's
facts by pc outside the bodies (`CpuOK`); `Stable` when no CPU is
inside a body; and, for a CPU that is, the run to its release that
slab_inv.lean describes.

The step theorem has four kinds of step. A CPU inside a body takes
the first step of its run (`Inv.bodyStep`: no case on the pc). A CPU
that owns the lock and passes the last test before the lists are
written enters a body, where one of the three sequential theorems
supplies the run (`Inv.enter`: the pop at 26, the carve at 33, the
push at 74). A step of the lock's owner before that, which may move
its own view (the head read, the frame claimed), restates `Stable`
(`Inv.locked`); no CPU is inside a body then. Every other step writes
no word of the lists and moves no view (`Inv.quietStep`), or is a
holder's write to its own object (`Inv.outside` at 57), and the run
of a CPU inside a body carries over by `Wp.congr`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab
open Model

variable {n : Nat}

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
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
    (ha : Agree F g g2) (hF : ∀ o, F o → ∃ j, (V j).hold = o) : Stable g2 V :=
  h.congr ha.1 (fun o ho => ha.2.2.2.1 o fun hf => by
      obtain ⟨j, hj⟩ := hF o hf; exact ho j hj)
    ha.2.2.2.2 (fun f _ => ha.2.2.1 f) ha.2.1

theorem Post.agree {V : Fin n → View} {k : Fin n} (g g2 : Store) (c : Cpu)
    (ha : Agree (Others V k) g g2) (h : Post V k g c) : Post V k g2 c :=
  ⟨h.1, h.2.1, h.2.2.agree ha fun o ⟨j, hjk, hj, _⟩ => ⟨j, by simpa [upd_apply, hjk] using hj⟩⟩

/-- A word that is not the slab's and not a frame's owner. -/
theorem Agree.other {F : Nat → Prop} {g : Store} {x : String} {i v : Nat}
    (h1 : x ≠ "fl") (h2 : x ≠ "taken") (h3 : x ≠ "faux") (h4 : x ≠ "onext") (h5 : x ≠ "fown") :
    Agree F g (g.set x i v) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j _ => ?_, fun f hf => ?_⟩ <;>
    simp [Store.set_def, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]
  exact hf

theorem Agree.refl {F : Nat → Prop} (g : Store) : Agree F g g :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ h => h⟩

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
    · refine h.lock.local k r.1 r.2 (fun i => hfg _ _ (by decide)) (hfg _ _ (by decide)) ?_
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
    (17 ≤ c.pc ∧ c.pc ≤ 34 ∨ c.pc = 53 ∨ 65 ≤ c.pc ∧ c.pc ≤ 76 ∨ c.pc = 81) → c.l "l" = 1 := h.1
theorem CpuOK.self {c : Cpu} (h : CpuOK c) :
    (19 ≤ c.pc ∧ c.pc ≤ 24 ∨ 67 ≤ c.pc ∧ c.pc ≤ 72) → c.l "self" = c.id + 1 := h.2.2.1
theorem CpuOK.size {c : Cpu} (h : CpuOK c) :
    (10 ≤ c.pc ∧ c.pc ≤ 15) → 1 ≤ c.l "size" ∧ c.l "size" ≤ 2048 := h.2.2.2.2.1
theorem CpuOK.cls {c : Cpu} (h : CpuOK c) :
    (c.pc = 12 ∨ c.pc = 13 ∨ 15 ≤ c.pc ∧ c.pc ≤ 34) → c.l "c" < 8 ∧ c.l "sz" = SZ (c.l "c") :=
  h.2.2.2.2.2.1
theorem CpuOK.small {c : Cpu} (h : CpuOK c) : (c.pc = 13 ∨ c.pc = 14) → c.l "sz" < c.l "size" :=
  h.2.2.2.2.2.2.1
theorem CpuOK.mid {c : Cpu} (h : CpuOK c) :
    c.pc = 14 → 1 ≤ c.l "c" ∧ c.l "c" < 8 ∧ c.l "sz" = SZ (c.l "c" - 1) := h.2.2.2.2.2.2.2.1
theorem CpuOK.fit {c : Cpu} (h : CpuOK c) : (16 ≤ c.pc ∧ c.pc ≤ 34) → c.l "size" ≤ c.l "sz" :=
  h.2.2.2.2.2.2.2.2.1
theorem CpuOK.frame {c : Cpu} (h : CpuOK c) : c.pc = 29 → IsFrame (c.l "f") :=
  h.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.onz {c : Cpu} (h : CpuOK c) : (55 ≤ c.pc ∧ c.pc ≤ 76) → c.l "o" ≠ 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.po {c : Cpu} (h : CpuOK c) : (59 ≤ c.pc ∧ c.pc ≤ 76) → c.l "p" = c.l "o" :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CpuOK.fp {c : Cpu} (h : CpuOK c) :
    (64 ≤ c.pc ∧ c.pc ≤ 76) → c.l "f" = frameOf (c.l "p") := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- While a CPU owns the lock, no other has read a head or claimed a
frame. -/
theorem Inv.alone {s : Sys n} (h : Inv s) {k : Fin n} (hL : holdsL (s.cpu k)) (j : Fin n)
    (hj : j ≠ k) : (views s j).top = none ∧ (views s j).grow = 0 := by
  have hn : ¬ holdsL (s.cpu j) := fun hh => h.lock.mutex h.ids hj hh hL
  have h26 : (s.cpu j).pc ≠ 26 := fun e => hn (by unfold holdsL; omega)
  have h33 : (s.cpu j).pc ≠ 33 := fun e => hn (by unfold holdsL; omega)
  have h30 : (s.cpu j).pc ≠ 30 := fun e => hn (by unfold holdsL; omega)
  simp [views, view, h26, h33, h30]

theorem Stable.top_eq {g : Store} {V : Fin n → View} (h : Stable g V) {j : Fin n} {c o : Nat}
    (ht : (V j).top = some (c, o)) : g "fl" c = o := by
  obtain ⟨Lf, h⟩ := h
  exact h.top j c o ht

theorem Stable.grow_own {g : Store} {V : Fin n → View} (h : Stable g V) {j : Fin n}
    (hj : (V j).grow ≠ 0) : IsFrame (V j).grow ∧ g "fown" (V j).grow = 2 := by
  obtain ⟨Lf, h⟩ := h
  exact h.grow j hj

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
      (simp [view, $hp:ident, upd_apply]) <;> grind))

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

theorem step_w1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hhi : (s.cpu k).pc < 20) :
    Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 20 with hp
  · omega
  · -- 0: the CPU names its thread
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.first h.ids k _ rfl (by simp [holdsL])) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide) (by decide))
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- 1: and its state, a word of the lock's
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
      (by simp [Store.set_def]) ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide) (by decide))
    · lock_close hp
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · dead_pc hp
  · qstep hp; local_pc hp
  · -- 11: the smallest class
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · have hk := h.cpus k
      (simp [CpuOK, hp, upd_apply] at hk ⊢)
      exact ⟨hk.1, by simp [hk.2, SZ]⟩
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- 12: is the class large enough
    have hcl := (h.cpus k).cls (by omega)
    have hsize := (h.cpus k).size (by omega)
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · lock_close hp
      · simp [CpuOK]; exact ⟨hsize, hcl, of_decide_eq_true hc⟩
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
    · refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · lock_close hp
      · simp [CpuOK]; exact ⟨hcl, Nat.le_of_not_lt (of_decide_eq_false hc)⟩
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
  · -- 13: the next class
    have hcl := (h.cpus k).cls (by omega)
    have hsize := (h.cpus k).size (by omega)
    have hsm := (h.cpus k).small (by omega)
    have hlt : (s.cpu k).l "c" < 7 := by
      have := SZ_cases hcl.1; omega
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · simp [CpuOK, upd_apply]; exact ⟨hsize, hsm, by omega, hcl.2⟩
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- 14: and its size
    have hm := (h.cpus k).mid hp
    have hsize := (h.cpus k).size (by omega)
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · simp [CpuOK, upd_apply]
      refine ⟨hsize, hm.2.1, ?_⟩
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
  · omega

/-- A frame's owner word written where it was not the slab's. -/
theorem Agree.fown {F : Nat → Prop} {g : Store} {f v : Nat} (h : g "fown" f ≠ 2) :
    Agree F g (g.set "fown" f v) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j _ => ?_, fun f' hf => ?_⟩ <;>
    simp [Store.set_def]
  by_cases e : f' = f
  · rw [e] at hf; exact absurd hf h
  · simp [e, hf]

/-- A held object's first word written by its holder. -/
theorem Agree.scribble {V : Fin n → View} {j k : Fin n} {g : Store} {o x : Nat} (hkj : k ≠ j)
    (hk : (V k).hold = o) (ho : o ≠ 0) : Agree (Others V j) g (g.set "onext" o x) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i hi => ?_, fun f hf => ?_⟩ <;>
    simp [Store.set_def]
  · intro e; exact absurd ⟨k, hkj, hk.trans e.symm, e ▸ ho⟩ hi
  · exact hf

theorem Stable.scribble {g : Store} {V : Fin n → View} (h : Stable g V) {k : Fin n} {o x : Nat}
    (hk : (V k).hold = o) : Stable (g.set "onext" o x) V :=
  h.congr (by simp [Store.set_def])
    (fun o' ho' => by
      have : o' ≠ o := fun e => ho' k (hk.trans e.symm)
      simp [Store.set_def, this])
    (by simp [Store.set_def]) (by simp [Store.set_def]) (by simp [Store.set_def])

theorem step_w2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 20 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 37) : Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 20 .. 37 with hp
  · omega
  · -- 20: the lock's compare-and-swap
    have hl1 := (h.cpus k).l1 (by omega)
    have hself := (h.cpus k).self (by omega)
    by_cases hc : s.g "owner" 1 = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hself, hc]
      refine Inv.quietStep h k _ _ (h.lock.take k _ hc rfl (by omega)) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide) (by decide))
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
  · -- 25: the class's head, read
    qstep hp
    refine Inv.locked h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_
      (by simp [holdsL, hp]) (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
    · lock_close hp
    · cpu_close hp
    · refine hS.setTop k _ (by simp [views, view, hp]) (by simp [views, view, hp])
        (by simp [views, view, hp]) (by simp [views, view, hp]) ?_
      intro c o
      simp [view, upd_apply]
      rintro rfl rfl; rfl
  · -- 26: empty, the grow; else the pop
    have hcl := (h.cpus k).cls (by omega)
    have hfit := (h.cpus k).fit (by omega)
    have hl1 := (h.cpus k).l1 (by omega)
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · refine Inv.locked h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ hL
        (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · cpu_close hp
      · exact hS.setTop k _ (by simp [views, view, hp]) (by simp [views, view, hp])
          (by simp [views, view, hp]) (by simp [views, view, hp]) (by simp [view])
    · refine Inv.enter h k _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl hL
        (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · have htop : s.g "fl" ((s.cpu k).l "c") = (s.cpu k).l "o" :=
          hS.top_eq (j := k) (by simp [views, view, hp])
        refine ⟨2, by decide, pop_run k rfl ?_ (fun j hj => (h.alone hL j hj).1) hcl.1 htop hc hl1
          (by rw [← hcl.2]; exact hfit)⟩
        exact hS.setTop k View.idle (by simp [views, view, hp, View.idle])
          (by simp [views, view, hp, View.idle]) (by simp [views, view, hp, View.idle])
          (by simp [views, view, hp, View.idle]) (by simp [View.idle])
  · qstep hp; local_pc hp
  · -- 28: the frame the allocator picked
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · have hk := h.cpus k
      (simp [CpuOK, hp, upd_apply] at hk ⊢)
      refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, ?_⟩
      unfold IsFrame; omega
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- 29: the claim
    have hfr := (h.cpus k).frame hp
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    by_cases hc : s.g "fown" ((s.cpu k).l "f") = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.locked h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]) ?_) rfl ?_ hL (by simp [critBody, hp]) (by simp [critBody])
        (fun hS => ?_)
      · lock_close hp
      · cpu_close hp
      · have hv : ∀ l1 : String → Nat, l1 "ow" = 0 → l1 "f" = (s.cpu k).l "f" →
            view { pc := 30, id := (s.cpu k).id, l := l1 } = ⟨0, 0, (s.cpu k).l "f", 0, none⟩ := by
          intro l1 h1 h2; simp [view, h1, h2]
        rw [hv _ (by simp [upd_apply]) (by simp [upd_apply])]
        exact hS.claim k hfr hc (by simp [views, view, hp, View.idle])
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.refl _)
      · lock_close hp
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · simp [view, hp, upd_apply, hc]
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 33: no frame, give up; else the carve
    have hcl := (h.cpus k).cls (by omega)
    have hfit := (h.cpus k).fit (by omega)
    have hl1 := (h.cpus k).l1 (by omega)
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · local_pc hp
    · refine Inv.enter h k _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl hL
        (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · have e : views s k = ⟨0, 0, (s.cpu k).l "f", 0, none⟩ := by simp [views, view, hp]
        refine grow_run k rfl ?_ hc (h.alone hL) hcl.1 hcl.2 hl1 (by rw [← hcl.2]; exact hfit)
        rw [← e, upd_self']; exact hS
  · -- 34: no frame: the release
    have hl1 := (h.cpus k).l1 (by omega)
    simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1]
    refine Inv.quietStep h k _ _ (h.lock.release h.ids k _ (by simp [holdsL, hp]) rfl (by omega)
      (by simp [holdsL])) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide) (by decide))
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · dead_pc hp
  · omega

theorem step_w3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 53 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 77) : Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 53 .. 77 with hp
  · omega
  · -- 53: the release
    have hl1 := (h.cpus k).l1 (by omega)
    simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1]
    refine Inv.quietStep h k _ _ (h.lock.release h.ids k _ (by simp [holdsL, hp]) rfl (by omega)
      (by simp [holdsL])) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide) (by decide))
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 57: the holder writes its object
    have ho := (h.cpus k).onz (by omega)
    have hh : (views s k).hold = (s.cpu k).l "o" := by simp [views, view, hp]
    qstep hp
    have hv : view { pc := 58, id := (s.cpu k).id, l := (s.cpu k).l } = view (s.cpu k) := by
      simp [view, hp]
    refine Inv.outside h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
      (by simp [Store.set_def]) ?_) rfl ?_ (by simp [critBody, hp]) (by simp [critBody])
      (fun hS => ?_) (fun j hj _ => ⟨hv, Agree.scribble (fun e => hj e.symm) hh ho⟩)
    · lock_close hp
    · cpu_close hp
    · have e : upd (views s) k (view (s.cpu k)) = views s := upd_self' (views s) k
      rw [hv, e]; exact hS.scribble hh
  · qstep hp; local_pc hp
  · br_pc hp
  · dead_pc hp
  · dead_pc hp
  · qstep hp; local_pc hp
  · -- 63: the object's frame
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · have hk := h.cpus k
      (simp [CpuOK, hp, upd_apply] at hk ⊢)
      refine ⟨hk.1, hk.2.1, hk.2.2.1, ?_⟩
      rw [hk.2.2.2]; rfl
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 68: the lock's compare-and-swap
    have hl1 := (h.cpus k).l1 (by omega)
    have hself := (h.cpus k).self (by omega)
    by_cases hc : s.g "owner" 1 = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1, hself, hc]
      refine Inv.quietStep h k _ _ (h.lock.take k _ hc rfl (by omega)) rfl ?_ ?_ ?_ ?_
        (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide) (by decide))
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
  · -- 73: the frame's owner, read
    have ho := (h.cpus k).onz (by omega)
    have hpo := (h.cpus k).po (by omega)
    have hfp := (h.cpus k).fp (by omega)
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    have hS : Stable s.g (views s) := h.quiet fun j => by
      by_cases hj : j = k
      · subst hj; simp [critBody, hp]
      · exact fun hbj => h.lock.mutex h.ids hj (critBody_holds hbj) hL
    have hobj := hS.held_obj k (by simpa [views, view, hp] using ho)
    have hown : s.g "fown" ((s.cpu k).l "f") = 2 := by
      have := hobj.2.2.1
      simpa [views, view, hp, ← hpo, ← hfp] using this
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.refl _)
    · lock_close hp
    · have hk := h.cpus k
      (simp [CpuOK, hp, upd_apply] at hk ⊢)
      exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2, hown⟩
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- 74: the slab's frame: the push
    have ho := (h.cpus k).onz (by omega)
    have hpo := (h.cpus k).po (by omega)
    have hfp := (h.cpus k).fp (by omega)
    have hl1 := (h.cpus k).l1 (by omega)
    have hL : holdsL (s.cpu k) := by simp [holdsL, hp]
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · local_pc hp
    · refine Inv.enter h k _ (h.lock.local k _ _ (fun _ => rfl) rfl ?_) rfl hL
        (by simp [critBody, hp]) (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · have e : views s k = ⟨(s.cpu k).l "p", (s.cpu k).l "c", 0, 0, none⟩ := by
          simp [views, view, hp, hpo, ho]
        refine ⟨4, by decide, Wp.mono (fun _ _ hh => hh.1)
          (free_run k (cl := (s.cpu k).l "c") rfl ?_ (by rw [hpo]; exact ho) hfp
            (fun j hj => (h.alone hL j hj).1) hl1)⟩
        rw [← e, upd_self']; exact hS
  · dead_pc hp
  · dead_pc hp
  · omega

theorem step_w4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 81 ≤ (s.cpu k).pc) :
    Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 81 .. 91 with hp
  · omega
  · -- 81: the release
    have hl1 := (h.cpus k).l1 (by omega)
    simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hl1]
    refine Inv.quietStep h k _ _ (h.lock.release h.ids k _ (by simp [holdsL, hp]) rfl (by omega)
      (by simp [holdsL])) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide) (by decide))
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · -- 87: another owner takes a free frame
    by_cases hc : s.g "fown" ((s.cpu k).l "ef") = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]) ?_) rfl ?_ ?_ ?_ ?_ (fun _ => Agree.fown (by rw [hc]; decide))
      · lock_close hp
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      local_pc hp
  · qstep hp; local_pc hp
  · -- 89: and gives one back
    by_cases hc : s.g "fown" ((s.cpu k).l "ef") = 3
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ (fun _ => by simp [Store.set_def])
        (by simp [Store.set_def]) ?_) rfl ?_ ?_ ?_ ?_ (fun _ => Agree.fown (by rw [hc]; decide))
      · lock_close hp
      · cpu_close hp
      · simp [critBody, hp]
      · simp [critBody]
      · view_close hp
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      local_pc hp
  · qstep hp; local_pc hp
  · step_halted progA progA_eq h (s.cpu k).pc

/-- Every step of every CPU preserves the invariant. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progA s k v) := by
  by_cases hb : critBody (s.cpu k).pc
  · exact h.bodyStep k v hb
  · unfold critBody at hb
    by_cases h1 : (s.cpu k).pc < 20
    · exact step_w1 s k v h h1
    · by_cases h2 : (s.cpu k).pc < 37
      · exact step_w2 s k v h (by omega) h2
      · by_cases h3 : (s.cpu k).pc < 77
        · exact step_w3 s k v h (by omega) h3
        · exact step_w4 s k v h (by omega)

theorem inv_init (n : Nat) : Inv (init n) where
  ids := fun _ => rfl
  lock := fun c => by simp [init, LockCpu, holdsL]
  cpus := fun c => by simp [init, CpuOK]
  run := fun k hb => by simp [init, critBody] at hb
  quiet := fun _ => by
    refine ⟨fun _ => [], fun c _ => .nil, fun c _ => List.nodup_nil, fun c _ o ho => by simp at ho,
      fun j hj => ?_, fun j c _ hj => ?_, fun i j _ hi => ?_, fun j hj => ?_, fun j c o ht => ?_,
      fun c _ => ?_⟩
    rotate_right
    · rw [vsum_zero (fun j => by simp [carvedOf, views, view, init]),
        vsum_zero (fun j => by simp [heldOf, views, view, init])]
      simp [init]
    all_goals simp [views, view, init] at *

theorem inv_reach {s : Sys n} (h : Reach progA (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

end MemoryManagement.Slab
