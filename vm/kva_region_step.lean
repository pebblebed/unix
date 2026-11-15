-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import vm.kva_region_inv

/-!
# vm/kva_region_step.lean

The region allocator's invariant over every state of any number of
CPUs, and the theorems.

`Inv` is four things: each CPU has its index; the lock's tickets
(`LockInv`, concurrency/corelock.lean's invariant re-proved over this
program, as scheduler/runqueue.lean does); each CPU's facts by pc
outside the sections' bodies (`CpuOK`); and the allocator proper,
`Stable` when no CPU is inside a section's body and, for a CPU that
is, the run to its release that vm/kva_region_inv.lean describes.

The step theorem has three kinds of step. A CPU inside a body takes
the first step of its run (`Inv.bodyStep`: no case on the pc; the
instruction is one the run already executed). A CPU that wins its
ticket enters a body, where one of the three sequential theorems
supplies the run (`Inv.enter`). Every other step changes no word of
the allocator and no CPU's view (`Inv.localStep`, by evaluation at
the pc), so the clause of a CPU that is inside a body carries over by
`Wp.congr`.

What is proved, of every state reached from `init n` (zeroed memory,
every CPU at pc 0) for any `n`, under every interleaving:

* `runs_disjoint`: no two outstanding runs overlap. A run is
  outstanding from the release that ends the `kva_alloc` that
  returned it to the acquire of the `kva_free` that returns it (and
  the whole area is the boot CPU's until it frees it).
* `run_in_area`: an outstanding run is a run of the area: at least a
  page, inside it, page aligned.
* `extents_merged`: whenever no CPU is inside a section's body, the
  free extents are a chain from `head` in address order, each a run
  of the area ending strictly below the next: no two overlap and no
  two are adjacent, so a freed run has merged with its neighbours;
  no outstanding run meets a free extent; and the list is no longer
  than KVA_EXTENTS.
* `free_merges`: a CPU at the first instruction of free's section,
  the pool not empty, reaches its release by its own steps with its
  run inside one free extent of a list that is again sorted with no
  two adjacent.
* `lock_exclusive`: no two CPUs are inside a section.
* `section_bounded`: a CPU inside a section leaves it within
  `KVAREGION_MAX = 30 + 7 * KVA_EXTENTS` of its own steps.
* `bad_dead`: no CPU is ever at four of the five bad paths.

What is not proved: that pages are conserved across the bad path
that is live (a free with the pool empty; the C stops there), and
anything of `nfree`, the count the boot harness prints.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- omega over a page's 4096 bytes runs deeper than the default
set_option maxRecDepth 20000

namespace VM.KvaRegion
open Model

variable {n : Nat}

/-! ## The lock -/

/-- One CPU's ticket, against the lock's two words. -/
def LockCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c.pc → owner ≤ c.l "tk" ∧ c.l "tk" < next) ∧
  (freshSv c.pc → c.l "sv" ≤ owner) ∧
  (inCrit c.pc → c.l "tk" = owner)

def LockInv (s : Sys n) : Prop :=
  s.g "lk_owner" 0 ≤ s.g "lk_next" 0 ∧
  (∀ c, LockCpu (s.g "lk_owner" 0) (s.g "lk_next" 0) (s.cpu c)) ∧
  (∀ c c', c ≠ c' → holding (s.cpu c).pc → holding (s.cpu c').pc →
    (s.cpu c).l "tk" ≠ (s.cpu c').l "tk")

theorem inCrit_holding {pc : Nat} (h : inCrit pc) : holding pc := by
  unfold inCrit at h; unfold holding; omega
theorem critBody_inCrit {pc : Nat} (h : critBody pc) : inCrit pc := by
  unfold critBody at h; unfold inCrit; omega
theorem relPc_inCrit {pc : Nat} (h : relPc pc) : inCrit pc := by
  unfold relPc at h; unfold inCrit; omega
theorem relPc_not_body {pc : Nat} (h : relPc pc) : ¬ critBody pc := by
  unfold relPc at h; unfold critBody; omega
theorem inCrit_not_fresh {pc : Nat} (h : inCrit pc) : ¬ freshSv pc := by
  unfold inCrit at h; unfold freshSv; omega

/-- No two CPUs are inside a section: both would hold the ticket being
served. -/
theorem LockInv.mutex {s : Sys n} (h : LockInv s) {i j : Fin n} (hij : i ≠ j)
    (hi : inCrit (s.cpu i).pc) (hj : inCrit (s.cpu j).pc) : False := by
  obtain ⟨-, h2, h3⟩ := h
  have := h3 i j hij (inCrit_holding hi) (inCrit_holding hj)
  have := (h2 i).2.2 hi
  have := (h2 j).2.2 hj
  omega

/-- A step that leaves the lock's words alone and keeps, or drops,
its CPU's ticket. -/
theorem LockInv.local {s : Sys n} (h : LockInv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hg1 : g' "lk_owner" 0 = s.g "lk_owner" 0) (hg2 : g' "lk_next" 0 = s.g "lk_next" 0)
    (hk' : LockCpu (s.g "lk_owner" 0) (s.g "lk_next" 0) c')
    (hold : holding c'.pc → holding (s.cpu k).pc ∧ c'.l "tk" = (s.cpu k).l "tk") :
    LockInv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp only [hg1, hg2]; exact h1, fun i => ?_, fun i j hij hi hj => ?_⟩
  · simp only [hg1, hg2]
    by_cases hik : i = k
    · subst hik; simpa [upd_apply] using hk'
    · simpa [upd_apply, hik] using h2 i
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik
      simp only [upd_same, upd_apply, hjk, ite_false] at hi hj ⊢
      obtain ⟨hh, ht⟩ := hold hi
      rw [ht]; exact h3 _ j hij hh hj
    · subst hjk
      simp only [upd_same, upd_apply, hik, ite_false] at hi hj ⊢
      obtain ⟨hh, ht⟩ := hold hj
      rw [ht]; exact h3 i _ hij hi hh
    · simp only [upd_apply, hik, hjk, ite_false] at hi hj ⊢
      exact h3 i j hij hi hj

/-- Taking a ticket: `k` gets `lk_next`, which no holder has. -/
theorem LockInv.take {s : Sys n} (h : LockInv s) (k : Fin n) (c' : Cpu)
    (htk : c'.l "tk" = s.g "lk_next" 0) (hf : ¬ freshSv c'.pc) (hc : ¬ inCrit c'.pc) :
    LockInv { s with g := s.g.set "lk_next" 0 (s.g "lk_next" 0 + 1), cpu := upd s.cpu k c' } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [Store.set_def]; omega, fun i => ?_, fun i j hij hi hj => ?_⟩
  · by_cases hik : i = k
    · subst hik
      simp only [upd_same, Store.set_def]
      refine ⟨fun _ => ?_, fun hh => absurd hh hf, fun hh => absurd hh hc⟩
      simp; omega
    · simp only [upd_apply, hik, ite_false, Store.set_def]
      obtain ⟨a, b, c⟩ := h2 i
      refine ⟨fun hh => ?_, fun hh => by simpa using b hh, fun hh => by simpa using c hh⟩
      have := a hh; simp; omega
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik
      simp only [upd_same, upd_apply, hjk, ite_false] at hi hj ⊢
      have := ((h2 j).1 hj).2; omega
    · subst hjk
      simp only [upd_same, upd_apply, hik, ite_false] at hi hj ⊢
      have := ((h2 i).1 hi).2; omega
    · simp only [upd_apply, hik, hjk, ite_false] at hi hj ⊢
      exact h3 i j hij hi hj

/-- Serving the next ticket: `k` was inside a section and lets go. -/
theorem LockInv.serve {s : Sys n} (h : LockInv s) (k : Fin n) (c' : Cpu)
    (hin : inCrit (s.cpu k).pc) (hh' : ¬ holding c'.pc) :
    LockInv { s with g := s.g.set "lk_owner" 0 (s.g "lk_owner" 0 + 1), cpu := upd s.cpu k c' } := by
  obtain ⟨h1, h2, h3⟩ := h
  have hkh := inCrit_holding hin
  have hkc := (h2 k).2.2 hin
  have hkn := ((h2 k).1 hkh).2
  refine ⟨by simp [Store.set_def]; omega, fun i => ?_, fun i j hij hi hj => ?_⟩
  · by_cases hik : i = k
    · subst hik
      simp only [upd_same, Store.set_def]
      exact ⟨fun hh => absurd hh hh', fun hh => absurd (by unfold freshSv at hh; unfold holding; omega) hh',
        fun hh => absurd (inCrit_holding hh) hh'⟩
    · simp only [upd_apply, hik, ite_false, Store.set_def]
      obtain ⟨a, b, c⟩ := h2 i
      have hne : holding (s.cpu i).pc → (s.cpu i).l "tk" ≠ s.g "lk_owner" 0 :=
        fun hh heq => h3 i k hik hh hkh (heq.trans hkc.symm)
      refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
      · have := a hh; have := hne hh; simp; omega
      · have := b hh; simp; omega
      · exact absurd (c hh) (hne (inCrit_holding hh))
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik; simp only [upd_same] at hi; exact absurd hi hh'
    · subst hjk; simp only [upd_same] at hj; exact absurd hj hh'
    · simp only [upd_apply, hik, hjk, ite_false] at hi hj ⊢
      exact h3 i j hij hi hj

/-! ## The invariant -/

/-- Every CPU's view. -/
def views (s : Sys n) : Fin n → View := fun c => view (s.cpu c)

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  lock  : LockInv s
  cpus  : ∀ c, CpuOK (s.cpu c)
  /-- A CPU inside a section's body reaches its release alone, soon,
  with everything in order there. -/
  run   : ∀ k, critBody (s.cpu k).pc → ∃ m, m ≤ BODY_MAX ∧ Wp m s.g (s.cpu k) (Post (views s) k)
  /-- With no CPU inside a body, everything is in order now. -/
  quiet : (∀ k, ¬ critBody (s.cpu k).pc) → Stable s.g (views s)

theorem CpuOK_body {c : Cpu} (h : critBody c.pc) : CpuOK c := by
  unfold critBody at h
  unfold CpuOK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hh <;> omega

theorem views_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) :
    views { s with g := g', cpu := upd s.cpu k c' } = upd (views s) k (view c') := by
  funext c; by_cases hc : c = k
  · subst hc; simp [views]
  · simp [views, upd_apply, hc]

theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b b' : β) :
    upd (upd f a b) a b' = upd f a b' := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

theorem Stable.agree {g g2 : Store} {V : Fin n → View} (h : Stable g V) (ha : Agree g g2) :
    Stable g2 V :=
  h.congr (fun a => ha "next" a rfl) (ha "head" 0 rfl) (ha "pool" 0 rfl)
    (fun a => ha "base" a rfl) (fun a => ha "np" a rfl)

theorem Post.agree {V : Fin n → View} {k : Fin n} (g g2 : Store) (c : Cpu) (ha : Agree g g2)
    (h : Post V k g c) : Post V k g2 c := ⟨h.1, h.2.1, h.2.2.agree ha⟩

/-- A CPU inside a section's body takes the next step of its run. -/
theorem Inv.bodyStep {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hb : critBody (s.cpu k).pc) : Inv (step prog s k v) := by
  obtain ⟨m, hm, hw⟩ := h.run k hb
  cases m with
  | zero => exact absurd hb (relPc_not_body hw.1)
  | succ m =>
    obtain ⟨r, he, hw'⟩ := hw.succ
    obtain ⟨hfg, hftk, hfsv, hfid⟩ := exec1_frame he
    rw [exec1_step he v]
    have hin : inCrit (s.cpu k).pc := critBody_inCrit hb
    have hin' : inCrit r.2.pc := by
      cases m with
      | zero => exact relPc_inCrit hw'.1
      | succ m' =>
        obtain ⟨r', he', -⟩ := hw'.succ
        exact critBody_inCrit (exec1_body he').1
    have hlk := h.lock.2.1 k
    have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc :=
      fun j hj hbj => h.lock.mutex hj (critBody_inCrit hbj) hin
    have hpost : Post (views { s with g := r.1, cpu := upd s.cpu k r.2 }) k = Post (views s) k := by
      funext g' c'; simp only [Post, views_upd, upd_upd]
    refine ⟨fun c => ?_, ?_, fun c => ?_, fun j hbj => ?_, fun hq => ?_⟩
    · by_cases hc : c = k
      · subst hc; simpa [hfid] using h.ids c
      · simpa [upd_apply, hc] using h.ids c
    · refine h.lock.local k r.1 r.2 (hfg _ _ rfl) (hfg _ _ rfl)
        ⟨fun _ => by rw [hftk]; exact hlk.1 (inCrit_holding hin),
         fun hf => absurd hf (inCrit_not_fresh hin'),
         fun _ => by rw [hftk]; exact hlk.2.2 hin⟩
        (fun _ => ⟨inCrit_holding hin, hftk⟩)
    · by_cases hc : c = k
      · subst hc
        simp only [upd_same]
        by_cases hb' : critBody r.2.pc
        · exact CpuOK_body hb'
        · cases m with
          | zero => exact hw'.2.1
          | succ m' =>
            obtain ⟨r', he', -⟩ := hw'.succ
            exact absurd (exec1_body he').1 hb'
      · simpa [upd_apply, hc] using h.cpus c
    · by_cases hj : j = k
      · subst hj
        simp only [upd_same] at hbj ⊢
        rw [hpost]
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
        exact absurd (exec1_body he').1 hb'

/-- A step outside the sections' bodies that changes no word of the
allocator and no view. -/
theorem Inv.outside {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' }) (hag : Agree s.g g')
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c') (hv : view c' = view (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hV : views { s with g := g', cpu := upd s.cpu k c' } = views s := by
    rw [views_upd, hv]; exact upd_self' _ _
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
      rw [hV]
      exact ⟨m, hm, Wp.congr Post.agree hag hw⟩
  · rw [hV]
    refine (h.quiet fun j => ?_).agree hag
    by_cases hj : j = k
    · subst hj; exact hb
    · have := hq j; simpa [upd_apply, hj] using this

/-- The step that enters a section's body: no CPU was inside one, so
`Stable` holds, and the section's sequential theorem gives the run. -/
theorem Inv.enter {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hlock : LockInv { s with cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hv : view c' = view (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : critBody c'.pc)
    (hrun : Stable s.g (views s) → ∃ m, m ≤ BODY_MAX ∧ Wp m s.g c' (Post (views s) k)) :
    Inv { s with cpu := upd s.cpu k c' } := by
  have hV : views { s with cpu := upd s.cpu k c' } = views s := by
    rw [views_upd, hv]; exact upd_self' _ _
  have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc := by
    intro j hj hbj
    refine hlock.mutex hj ?_ ?_
    · simpa [upd_apply, hj] using critBody_inCrit hbj
    · simpa using critBody_inCrit hb'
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
    · subst hj; simp only [upd_same]; rw [hV]; exact hrun hst
    · simp only [upd_apply, hj, ite_false] at hbj
      exact absurd hbj (hothers j hj)
  · have := hq k; simp only [upd_same] at this; exact absurd hb' this


/-! ## Every step preserves the invariant -/

theorem Wp.exists {post : Store → Cpu → Prop} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp m g c post → ∃ g' c', post g' c'
  | 0, g, c, h => ⟨g, c, h⟩
  | m + 1, _, _, h => by
    obtain ⟨r, -, hw⟩ := h.succ
    exact Wp.exists hw

/-- The simp set that evaluates one step at a known pc. -/
macro "qstep" hp:ident : tactic =>
  `(tactic| simp [step, $hp:ident, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at])

/-- The same at a branch whose condition's value is `hc`. -/
macro "qstepb" hp:ident hc:ident : tactic =>
  `(tactic| simp [step, $hp:ident, execInstr, $hc:ident])

set_option hygiene false in
/-- A step outside the sections that touches no lock word. -/
macro "local_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.outside h k _ _ (h.lock.local k _ _ rfl rfl ?_ ?_) (fun _ _ _ => rfl) rfl ?_ ?_ ?_ ?_
      · have hl := h.lock.2.1 k
        (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢) <;> omega
      · simp [holding, $hp:ident, upd_apply]
      · have hk := h.cpus k
        (simp [CpuOK, $hp:ident, upd_apply] at hk ⊢) <;> first | omega | grind
      · have hk := h.cpus k
        (simp [CpuOK, $hp:ident] at hk)
        simp [view, heldPc, $hp:ident, upd_apply] <;> grind
      · simp [critBody, $hp:ident]
      · simp [critBody]))


/-- A held run is a run of the area, whoever is inside a section. -/
theorem Inv.held_run {s : Sys n} (h : Inv s) (k : Fin n) (hb : ¬ critBody (s.cpu k).pc)
    {r : Nat × Nat} (hr : (view (s.cpu k)).hold = some r) : RunOK r := by
  by_cases hq : ∀ j, ¬ critBody (s.cpu j).pc
  · obtain ⟨L, P, -, hA, -⟩ := h.quiet hq
    exact (hA.held k r hr).1
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 hq
    have hj' : critBody (s.cpu j).pc := Classical.not_not.1 hj
    have hjk : k ≠ j := fun e => hb (e ▸ hj')
    obtain ⟨m, -, hw⟩ := h.run j hj'
    obtain ⟨g', c', -, -, L, P, -, hA, -⟩ := hw.exists
    exact (hA.held k r (by simpa [upd_apply, hjk, views] using hr)).1

/-- The boot CPU's count of donated records is the largest. -/
theorem Inv.dn_max {s : Sys n} (h : Inv s) (k : Fin n) (hk : (s.cpu k).id = 0) :
    ∀ j, (views s j).dn ≤ (views s k).dn := by
  intro j
  by_cases hj : j = k
  · subst hj; exact Nat.le_refl _
  · have h1 := h.ids j
    have h2 := h.ids k
    have : (s.cpu j).id ≠ 0 := by
      intro e; apply hj; apply Fin.ext; omega
    simp [views, view, this]

set_option hygiene false in
/-- Taking a ticket. -/
macro "take_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.outside h k _ _ (h.lock.take k _ ?_ ?_ ?_) ?_ rfl ?_ ?_ ?_ ?_
      · simp [upd_apply]
      · simp [freshSv]
      · simp [inCrit]
      · intro x i hx
        have : x ≠ "lk_next" := by rintro rfl; simp [regName] at hx
        simp [Store.set_def, this]
      · have hk := h.cpus k
        (simp [CpuOK, $hp:ident, upd_apply] at hk ⊢) <;> first | omega | grind
      · have hk := h.cpus k
        (simp [CpuOK, $hp:ident] at hk)
        simp [view, heldPc, $hp:ident, upd_apply] <;> grind
      · simp [critBody, $hp:ident]
      · simp [critBody]))

set_option hygiene false in
/-- Serving the next ticket: the release. -/
macro "serve_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.outside h k _ _ (h.lock.serve k _ ?_ ?_) ?_ rfl ?_ ?_ ?_ ?_
      · simp [inCrit, $hp:ident]
      · simp [holding]
      · intro x i hx
        have : x ≠ "lk_owner" := by rintro rfl; simp [regName] at hx
        simp [Store.set_def, this]
      · have hk := h.cpus k
        (simp [CpuOK, $hp:ident, upd_apply] at hk ⊢) <;> first | omega | grind
      · have hk := h.cpus k
        (simp [CpuOK, $hp:ident] at hk)
        simp [view, heldPc, $hp:ident, upd_apply] <;> grind
      · simp [critBody, $hp:ident]
      · simp [critBody]))

set_option hygiene false in
/-- The spin's exit into a section: everything but the run. -/
macro "enter_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.enter h k _ (h.lock.local k _ _ rfl rfl ?_ ?_) rfl ?_ ?_ ?_ ?_
      · have hl := h.lock.2.1 k
        (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢) <;> omega
      · simp [holding, $hp:ident, upd_apply]
      · simp [view, heldPc, $hp:ident, upd_apply]
      · simp [critBody, $hp:ident]
      · simp [critBody]))

set_option hygiene false in
/-- A dead pc. -/
macro "dead_pc" hp:ident : tactic =>
  `(tactic| (exfalso; have hk := h.cpus k; simp [CpuOK, $hp:ident] at hk))

theorem step_w1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : (s.cpu k).pc < 12) :
    Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 12 with hp
  · omega
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · by_cases hc : (s.cpu k).l "op" = 0
    · have hcv : Cond.eval (s.cpu k) (.eq (.var "op") (.lit 0)) = true := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv; local_pc hp
    · have hcv : Cond.eval (s.cpu k) (.eq (.var "op") (.lit 0)) = false := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv; local_pc hp
  · by_cases hc : (s.cpu k).id = 0 ∧ (s.cpu k).l "dn" < 2098
    · have hcv : Cond.eval (s.cpu k)
          (.and (.eq .cpu (.lit 0)) (.lt (.var "dn") (.sym "KVA_EXTENTS" 2098))) = true := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv; local_pc hp
    · have hcv : Cond.eval (s.cpu k)
          (.and (.eq .cpu (.lit 0)) (.lt (.var "dn") (.sym "KVA_EXTENTS" 2098))) = false := by
        cases hb : Cond.eval (s.cpu k)
            (.and (.eq .cpu (.lit 0)) (.lt (.var "dn") (.sym "KVA_EXTENTS" 2098))) with
        | false => rfl
        | true =>
          simp [Cond.eval, Expr.eval] at hb
          exact absurd ⟨hb.1, of_decide_eq_true hb.2⟩ hc
      qstepb hp hcv; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; take_pc hp
  · qstep hp; local_pc hp
  · by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
    · have hcv : Cond.eval (s.cpu k) (.ne (.var "sv") (.var "tk")) = false := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv
      enter_pc hp
      intro hst
      have hk := h.cpus k
      simp [CpuOK, hp] at hk
      exact ⟨3, by decide, donate_run k rfl hst (by simp [views, view, heldPc, hp])
        (h.dn_max k hk.1.1) hk.1.1 hk.1.2 hk.2⟩
    · have hcv : Cond.eval (s.cpu k) (.ne (.var "sv") (.var "tk")) = true := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega
theorem step_w2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 15 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 37) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 15 .. 37 with hp
  · omega
  · qstep hp; serve_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · by_cases hc : (s.cpu k).id = 0 ∧ (s.cpu k).l "bt" = 0
    · have hcv : Cond.eval (s.cpu k) (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) = true := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv; local_pc hp
    · have hcv : Cond.eval (s.cpu k) (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) = false := by
        cases hb : Cond.eval (s.cpu k) (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) with
        | false => rfl
        | true => simp [Cond.eval, Expr.eval] at hb; exact absurd hb hc
      qstepb hp hcv; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 27: the request is at least a page
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := h.cpus k
    have hn := h7 (by omega)
    have hcv : Cond.eval (s.cpu k) (.eq (.var "npages") (.lit 0)) = false := by
      simp [Cond.eval, Expr.eval]; omega
    qstepb hp hcv; local_pc hp
  · dead_pc hp
  · dead_pc hp
  · qstep hp; local_pc hp
  · qstep hp; take_pc hp
  · qstep hp; local_pc hp
  · by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
    · have hcv : Cond.eval (s.cpu k) (.ne (.var "sv") (.var "tk")) = false := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv
      enter_pc hp
      intro hst
      obtain ⟨-, -, -, -, -, h6, h7, -⟩ := h.cpus k
      have hnb := h6 (by omega)
      exact alloc_run k rfl hst (by simp [views, view, heldPc, hp])
        (by simp [view, heldPc, hnb]) (h7 (by omega))
    · have hcv : Cond.eval (s.cpu k) (.ne (.var "sv") (.var "tk")) = true := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 67 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 88) : Inv (step prog s k v) := by
  have hbk : ¬ critBody (s.cpu k).pc := by unfold critBody; omega
  pc_cases (s.cpu k).pc : 67 .. 88 with hp
  · omega
  · qstep hp; serve_pc hp
  · qstep hp; local_pc hp
  · by_cases hc : (s.cpu k).l "va" = 0
    · have hcv : Cond.eval (s.cpu k) (.ne (.var "va") (.lit 0)) = false := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv; local_pc hp
    · have hcv : Cond.eval (s.cpu k) (.ne (.var "va") (.lit 0)) = true := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv; local_pc hp
  · qstep hp; local_pc hp
  · -- 71: a held run passes the first check
    obtain ⟨-, -, -, -, -, h6, -, h8, -⟩ := h.cpus k
    have hnb := h6 (by omega)
    have hva := h8 (by omega)
    have hr := h.held_run k hbk (r := ((s.cpu k).l "va", (s.cpu k).l "npages"))
      (by simp [view, heldPc, hp, hnb, hva])
    simp only [RunOK] at hr
    have hcv : Cond.eval (s.cpu k) (.or (.eq (.var "npages") (.lit 0)) (.or (.lt (.sym "KVA_PAGES" 134217728) (.var "npages")) (.or (.lt (.var "va") (.sym "KVA_BASE" 18446603885977010176)) (.ne (.mod (.var "va") (.sym "PAGE_SIZE" 4096)) (.lit 0))))) = false := by
      cases hb : Cond.eval (s.cpu k) (.or (.eq (.var "npages") (.lit 0)) (.or (.lt (.sym "KVA_PAGES" 134217728) (.var "npages")) (.or (.lt (.var "va") (.sym "KVA_BASE" 18446603885977010176)) (.ne (.mod (.var "va") (.sym "PAGE_SIZE" 4096)) (.lit 0))))) with
      | false => rfl
      | true =>
        exfalso
        simp [Cond.eval, Expr.eval] at hb
        rcases hb with a | a | a | a
        · omega
        · have := of_decide_eq_true a; omega
        · have := of_decide_eq_true a; omega
        · omega
    qstepb hp hcv; local_pc hp
  · dead_pc hp
  · dead_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 77: and the second
    obtain ⟨-, -, -, -, -, h6, -, h8, h9, h10, h11, -⟩ := h.cpus k
    have hnb := h6 (by omega)
    have hva := h8 (by omega)
    have hlen := h9 (by omega)
    have hoff := h10 (by omega)
    have hroom := h11 hp
    have hr := h.held_run k hbk (r := ((s.cpu k).l "va", (s.cpu k).l "npages"))
      (by simp [view, heldPc, hp, hnb, hva])
    simp only [RunOK] at hr
    have hcv : Cond.eval (s.cpu k) (.lt (.var "room") (.var "off")) = false := by
      cases hb : Cond.eval (s.cpu k) (.lt (.var "room") (.var "off")) with
      | false => rfl
      | true =>
        exfalso
        simp [Cond.eval, Expr.eval] at hb
        have := of_decide_eq_true hb
        omega
    qstepb hp hcv; local_pc hp
  · dead_pc hp
  · dead_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; take_pc hp
  · qstep hp; local_pc hp
  · by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
    · have hcv : Cond.eval (s.cpu k) (.ne (.var "sv") (.var "tk")) = false := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv
      enter_pc hp
      intro hst
      obtain ⟨-, -, -, -, -, h6, -, h8, -, -, -, h12, -⟩ := h.cpus k
      have hnb := h6 (by omega)
      have hva := h8 (by omega)
      exact free_run k rfl hst (by simp [views, view, heldPc, hp])
        (by simp [view, heldPc, hnb, hva]) hnb (h12 (by omega))
    · have hcv : Cond.eval (s.cpu k) (.ne (.var "sv") (.var "tk")) = true := by
        simp [Cond.eval, Expr.eval, hc]
      qstepb hp hcv; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega

theorem step_w4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 148 ≤ (s.cpu k).pc) :
    Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 148 .. 152 with hp
  · omega
  · qstep hp; serve_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · step_halted prog prog_eq h (s.cpu k).pc

/-- Every step of every CPU preserves the invariant. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hb : critBody (s.cpu k).pc
  · exact h.bodyStep k v hb
  · unfold critBody at hb
    by_cases h1 : (s.cpu k).pc < 12
    · exact step_w1 s k v h h1
    · by_cases h2 : (s.cpu k).pc < 37
      · exact step_w2 s k v h (by omega) h2
      · by_cases h3 : (s.cpu k).pc < 88
        · exact step_w3 s k v h (by omega) h3
        · exact step_w4 s k v h (by omega)


theorem inv_init (n : Nat) : Inv (init n) where
  ids := fun _ => rfl
  lock := ⟨Nat.le_refl _, fun c => by simp [init, LockCpu, holding, freshSv, inCrit],
           fun c c' _ hc => by simp [init, holding] at hc⟩
  cpus := fun c => by simp [init, CpuOK]
  run := fun k hb => by simp [init, critBody] at hb
  quiet := fun _ => by
    refine ⟨[], [], ⟨.nil, .nil, by simp⟩, ⟨⟨by simp [imap], by simp [imap]⟩, fun c r hr => ?_,
      fun c c' r r' hcc hr hr' => ?_⟩, ⟨by simp, fun c => by simp [views, view, init]⟩⟩
    · simp [views, view, init, heldPc] at hr
      obtain ⟨-, rfl⟩ := hr
      exact ⟨by simp [RunOK], by simp [imap]⟩
    · simp [views, view, init, heldPc] at hr hr'
      exact absurd (Fin.ext (hr.1.trans hr'.1.symm)) hcc

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

/-! ## The theorems -/

/-- Two held runs are apart, whoever is inside a section. -/
theorem Inv.apart {s : Sys n} (h : Inv s) {c c' : Fin n} (hcc : c ≠ c')
    (hb : ¬ critBody (s.cpu c).pc) (hb' : ¬ critBody (s.cpu c').pc) {r r' : Nat × Nat}
    (hr : (view (s.cpu c)).hold = some r) (hr' : (view (s.cpu c')).hold = some r') : Dj r r' := by
  by_cases hq : ∀ j, ¬ critBody (s.cpu j).pc
  · obtain ⟨L, P, -, hA, -⟩ := h.quiet hq
    exact hA.apart c c' r r' hcc hr hr'
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 hq
    have hj' : critBody (s.cpu j).pc := Classical.not_not.1 hj
    have hjc : c ≠ j := fun e => hb (e ▸ hj')
    have hjc' : c' ≠ j := fun e => hb' (e ▸ hj')
    obtain ⟨m, -, hw⟩ := h.run j hj'
    obtain ⟨g', cj, -, -, L, P, -, hA, -⟩ := hw.exists
    exact hA.apart c c' r r' hcc (by simpa [upd_apply, hjc, views] using hr)
      (by simpa [upd_apply, hjc', views] using hr')

/-- CPU `c` holds the run `r`: `kva_alloc` returned it (its release is
behind) and the `kva_free` that returns it has not entered its
section; or `c` is the boot CPU before its first free and `r` is the
whole area. -/
def Outstanding (s : Sys n) (c : Fin n) (r : Nat × Nat) : Prop :=
  ¬ critBody (s.cpu c).pc ∧ (view (s.cpu c)).hold = some r

/-- No two outstanding runs overlap. -/
theorem runs_disjoint {s : Sys n} (h : Reach prog (init n) s) {c c' : Fin n} (hcc : c ≠ c')
    {r r' : Nat × Nat} (hr : Outstanding s c r) (hr' : Outstanding s c' r') : Dj r r' :=
  (inv_reach h).apart hcc hr.1 hr'.1 hr.2 hr'.2

/-- An outstanding run is a run of the area: at least a page, inside
[KVA_BASE, KVA_BASE + KVA_SIZE), page aligned. -/
theorem run_in_area {s : Sys n} (h : Reach prog (init n) s) {c : Fin n} {r : Nat × Nat}
    (hr : Outstanding s c r) : RunOK r :=
  (inv_reach h).held_run c hr.1 hr.2

/-- With no CPU inside a section's body, the free extents are the
chain from `head`, at most KVA_EXTENTS of them, each a run of the
area that ends strictly below the next (so no two overlap and no two
are adjacent: every freed run has merged with its neighbours), and
no outstanding run meets one. -/
theorem extents_merged {s : Sys n} (h : Reach prog (init n) s)
    (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    ∃ L, Chain (Nxt s.g) (s.g "head" 0) L ∧ L.length ≤ 2098 ∧
      (∀ e, e ∈ L → RunOK (ivOf s.g e)) ∧ (imap s.g L).Pairwise Below ∧
      ∀ c r, Outstanding s c r → ∀ e, e ∈ L → Dj r (ivOf s.g e) := by
  obtain ⟨L, P, hS, hA, hR⟩ := (inv_reach h).quiet hq
  refine ⟨L, hS.chL, hS.length_le hR, fun e he => hA.ivs.ok _ (List.mem_map.2 ⟨e, he, rfl⟩),
    hA.ivs.sorted, fun c r hr e he => (hA.held c r hr.2).2 _ (List.mem_map.2 ⟨e, he, rfl⟩)⟩

/-- The link word is a function, so the chain from `head` is the one
list. -/
theorem Nxt_functional {g : Store} {a b b' : Nat} (h1 : Nxt g a b) (h2 : Nxt g a b') : b = b' :=
  h1.symm.trans h2

/-- No two CPUs are inside a section at once. -/
theorem lock_exclusive {s : Sys n} (h : Reach prog (init n) s) {i j : Fin n} (hij : i ≠ j) :
    ¬ (inCrit (s.cpu i).pc ∧ inCrit (s.cpu j).pc) :=
  fun ⟨hi, hj⟩ => (inv_reach h).lock.mutex hij hi hj

/-- No CPU is ever at four of the five bad paths: a zero-page
request, a free of what is not a run of the area (two checks), a
free that meets the extent below or the one above. -/
theorem bad_dead {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) :
    (s.cpu k).pc ≠ 28 ∧ (s.cpu k).pc ≠ 72 ∧ (s.cpu k).pc ≠ 78 ∧ (s.cpu k).pc ≠ 106 ∧
    (s.cpu k).pc ≠ 113 := by
  have hI := inv_reach h
  have hk := hI.cpus k
  unfold CpuOK at hk
  have hd := hk.2.2.2.2.2.2.2.2.2.2.2.2
  have hbody : ¬ (critBody (s.cpu k).pc ∧ deadPc (s.cpu k).pc) := by
    rintro ⟨hb, hdd⟩
    obtain ⟨m, -, hw⟩ := hI.run k hb
    cases m with
    | zero => exact relPc_not_body hw.1 hb
    | succ m =>
      obtain ⟨r, he, -⟩ := hw.succ
      exact (exec1_body he).2 hdd
  refine ⟨fun e => hd (by omega), fun e => hd (by omega), fun e => hd (by omega), fun e => ?_,
    fun e => ?_⟩
  · exact hbody ⟨by unfold critBody; omega, by unfold deadPc; omega⟩
  · exact hbody ⟨by unfold critBody; omega, by unfold deadPc; omega⟩

/-! ## The section bound -/

/-- The bound on a section, in model steps: the kvaregion lock class's
(concurrency/LOCKORDER), at most CORE_MAX. Seven steps for each
extent the walk passes, KVA_EXTENTS at most, and thirty around it. -/
def KVAREGION_MAX : Nat := 30 + 7 * 2098

/-- Running CPU `k` alone for the choices `vs`. -/
def runK (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runK k (step prog s k v) vs

/-- `k` is inside a section at every state the run passes through,
the start included and the end excluded. -/
def allIn (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => inCrit (s.cpu k).pc ∧ allIn k (step prog s k v) vs

/-- The release leaves the section. -/
theorem rel_leaves {s : Sys n} {k : Fin n} (v : Nat) (h : relPc (s.cpu k).pc) :
    ¬ inCrit ((step prog s k v).cpu k).pc := by
  rcases h with hp | hp | hp <;> qstep hp <;> simp [inCrit]

/-- A run that needs `m` steps to its release stays in the section
for no more than `m`. -/
theorem run_len {k : Fin n} : ∀ (vs : List Nat) (s : Sys n) (m : Nat),
    Wp m s.g (s.cpu k) (fun _ c' => relPc c'.pc) → allIn k s vs →
    inCrit ((runK k s vs).cpu k).pc → vs.length ≤ m
  | [], _, _, _, _, _ => Nat.zero_le _
  | v :: vs, s, m, hw, hin, hend => by
    have hnext : inCrit ((step prog s k v).cpu k).pc := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin.2.1
    cases m with
    | zero => exact absurd hnext (rel_leaves v hw)
    | succ m =>
      obtain ⟨r, he, hw'⟩ := hw.succ
      have := run_len vs (step prog s k v) m (by rw [exec1_step he v]; simpa using hw') hin.2
        (by simpa [runK] using hend)
      simp only [List.length_cons]; omega

/-- A CPU inside a section leaves it within `KVAREGION_MAX` of its own
steps: a run of `k` alone that stays in the section is that short. -/
theorem section_bounded {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : inCrit ((runK k s vs).cpu k).pc) : vs.length ≤ KVAREGION_MAX := by
  cases vs with
  | nil => exact Nat.zero_le _
  | cons v vs =>
    have hc := hin.1
    by_cases hb : critBody (s.cpu k).pc
    · obtain ⟨m, hm, hw⟩ := (inv_reach h).run k hb
      have := run_len (v :: vs) s m (Wp.mono (fun _ _ hp => hp.1) hw) hin hend
      unfold KVAREGION_MAX; unfold BODY_MAX at hm; omega
    · have hr : relPc (s.cpu k).pc := by
        unfold inCrit at hc; unfold critBody at hb; unfold relPc; omega
      have := run_len (v :: vs) s 0 hr hin hend
      omega

/-! ## A freed run is free -/

/-- A CPU at the exit of free's spin with its ticket served enters
the section by its next step, whatever the choice; from there its own
steps, at most `KVAREGION_MAX`, bring it to the release, and unless
the pool was empty the run it gave back is then inside one extent of
the free list. With `extents_merged` (the list at a release is
sorted with no two extents adjacent) that is the merge: the run is
part of an extent that touches neither neighbour. -/
theorem free_merges {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 84) (hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk")
    (hpool : s.g "pool" 0 ≠ 0) (v : Nat) :
    ((step prog s k v).cpu k).pc = 88 ∧
    ∃ m, m ≤ KVAREGION_MAX ∧ Wp m (step prog s k v).g ((step prog s k v).cpu k)
      (fun g' c' => relPc c'.pc ∧ FreeAt g' ((s.cpu k).l "va") ((s.cpu k).l "npages")) := by
  have hI := inv_reach h
  have hq : ∀ j, ¬ critBody (s.cpu j).pc := by
    intro j hbj
    by_cases hj : j = k
    · subst hj; unfold critBody at hbj; omega
    · obtain ⟨-, h2, h3⟩ := hI.lock
      have hkh : holding (s.cpu k).pc := by unfold holding; omega
      have hkf : freshSv (s.cpu k).pc := by unfold freshSv; omega
      have := h3 j k hj (inCrit_holding (critBody_inCrit hbj)) hkh
      have := (h2 j).2.2 (critBody_inCrit hbj)
      have := (h2 k).1 hkh
      have := (h2 k).2.1 hkf
      omega
  have hst := hI.quiet hq
  obtain ⟨-, -, -, -, -, h6, -, h8, -, -, -, h12, -⟩ := hI.cpus k
  have hnb := h6 (by omega)
  have hva := h8 (by omega)
  have hcv : Cond.eval (s.cpu k) (.ne (.var "sv") (.var "tk")) = false := by
    simp [Cond.eval, Expr.eval, hsv]
  have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 88 } } := by
    qstepb hp hcv
  rw [e]
  simp only [upd_same, true_and]
  obtain ⟨m, hm, hw⟩ := free_run_cov k (c := { s.cpu k with pc := 88 }) rfl hst
    (by simp [views, view, heldPc, hp]) (by simp [view, heldPc, hnb, hva]) hnb (h12 (by omega))
  exact ⟨m, by unfold KVAREGION_MAX; unfold BODY_MAX at hm; omega,
    Wp.mono (fun g' c' hpst => ⟨hpst.1.1, hpst.2 hpool⟩) hw⟩

/-- info: 'VM.KvaRegion.free_merges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_merges

/-- info: 'VM.KvaRegion.runs_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runs_disjoint

/-- info: 'VM.KvaRegion.run_in_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_in_area

/-- info: 'VM.KvaRegion.extents_merged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extents_merged

/-- info: 'VM.KvaRegion.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

/-- info: 'VM.KvaRegion.bad_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bad_dead

/-- info: 'VM.KvaRegion.section_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

end VM.KvaRegion
