-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import vm.slot_arena_inv

/-!
# vm/slot_arena_step.lean

The slot arena's invariant over every state of any number of CPUs,
for every instance, and the theorems.

`Inv` is the thread cache's (threads/thread_alloc_step.lean): each
CPU has its index; the lock's tickets (`LockInv`,
concurrency/corelock.lean's invariant over this program); each CPU's
facts by pc outside the sections' bodies (`CpuOK`); `Stable` when no
CPU is inside a body and, for a CPU that is, the run to its release
that vm/slot_arena_inv.lean describes.

The step theorem has four kinds of step. A CPU inside a body takes
the first step of its run (`Inv.bodyStep`); a CPU whose ticket is
served enters a body (`Inv.enter`); the fill's claim gives a slot to
its claimer outside the lock, with a CPU perhaps inside a section,
whose run goes on as it was because no run reads `given`
(`Inv.claimStep`, `Wp.claim`); every other step moves no view and
writes no word `Stable` reads (`Inv.quietStep`).

What is proved, of every state reached from `init n` for any `n` and
any instance `A` (its base, its slot size, its count), under every
interleaving:

* `slot_once`: a slot is in at most one hand, whoever is inside a
  section. A slot is in a hand from the fill's claim of it, or the
  release of the alloc that returned it, to the entry of the free
  that puts it back.
* `held_slot`: a slot in a hand is a slot of the arena, 1 to the
  count.
* `arena_ok`: with no CPU inside a body, the free slots are a chain
  from the head with no repeats, each a slot of the arena; a slot of
  the arena is marked in (`a->in[i]` 1) exactly when it is on the
  list; no slot in a hand is on it; and a slot of the arena that was
  given and is not on the list is in a hand. The list holds exactly
  the slots not out.
* `bad_dead`: no CPU is ever at slot_arena_bad_free: every free in
  the test is of a slot of the arena that is out, and the free's test
  of `a->in[i]` reads "out" for exactly the slots off the list
  (`arena_ok`), so a free of a slot on the list, or of a number that
  is not a slot, is the bad path in the C.
* `lock_exclusive`: no two CPUs are inside a section.
* `section_bounded`: a CPU inside a section leaves it within
  `SLOTARENA_MAX = 10` of its own steps, whatever the count.
* `va_slot`, `va_apart`: a holder's address is its slot's, `base +
  (slot - 1) * size`, the stretch `[va, va + size)` inside `[base,
  base + count * size)`, and two holders' stretches do not meet.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace VM.SlotArena
open Model

variable {n : Nat} {A : Arena}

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
def views (s : Sys n) : Fin n → Nat := fun c => view (s.cpu c)

structure Inv (A : Arena) (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  lock  : LockInv s
  cpus  : ∀ c, CpuOK A (s.cpu c)
  /-- A CPU inside a section's body reaches its release alone, soon,
  with everything in order there. -/
  run   : ∀ k, critBody (s.cpu k).pc →
    ∃ m, m ≤ BODY_MAX ∧ Wp A m s.g (s.cpu k) (Post A (views s) k)
  /-- With no CPU inside a body, everything is in order now. -/
  quiet : (∀ k, ¬ critBody (s.cpu k).pc) → Stable A.count s.g (views s)

theorem CpuOK_body {c : Cpu} (h : critBody c.pc) : CpuOK A c := by
  unfold critBody at h
  unfold CpuOK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hh <;> omega

theorem views_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) :
    views { s with g := g', cpu := upd s.cpu k c' } = upd (views s) k (view c') := by
  funext j
  by_cases hj : j = k <;> simp [views, upd_apply, hj]

theorem Post_upd (V : Fin n → Nat) (k : Fin n) (v : Nat) : Post A (upd V k v) k = Post A V k := by
  funext g' c'; simp only [Post, upd_upd]

theorem upd_comm {α β : Type} [DecidableEq α] (f : α → β) {a b : α} (hab : a ≠ b) (x y : β) :
    upd (upd f a x) b y = upd (upd f b y) a x := by
  funext z
  by_cases h1 : z = a
  · have h2 : z ≠ b := fun e => hab (h1.symm.trans e)
    simp [upd_apply, h1, hab]
  · by_cases h2 : z = b
    · simp [upd_apply, h2, Ne.symm hab]
    · simp [upd_apply, h1, h2]

theorem Post.agree {V : Fin n → Nat} {k : Fin n} (g g2 : Store) (c : Cpu)
    (ha : Agree g g2) (h : Post A V k g c) : Post A V k g2 c :=
  ⟨h.1, h.2.1, h.2.2.agree ha⟩

/-- A CPU inside a section's body takes the next step of its run. -/
theorem Inv.bodyStep {s : Sys n} (h : Inv A s) (k : Fin n) (v : Nat)
    (hb : critBody (s.cpu k).pc) : Inv A (step (prog A) s k v) := by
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
        exact critBody_inCrit (exec1_body he')
    have hlk := h.lock.2.1 k
    have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc :=
      fun j hj hbj => h.lock.mutex hj (critBody_inCrit hbj) hin
    have hpost : Post A (views { s with g := r.1, cpu := upd s.cpu k r.2 }) k = Post A (views s) k := by
      rw [views_upd, Post_upd]
    refine ⟨fun c => ?_, ?_, fun c => ?_, fun j hbj => ?_, fun hq => ?_⟩
    · by_cases hc : c = k
      · subst hc; simpa [hfid] using h.ids c
      · simpa [upd_apply, hc] using h.ids c
    · refine h.lock.local k r.1 r.2 (hfg _ _ (by decide)) (hfg _ _ (by decide))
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
            exact absurd (exec1_body he') hb'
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
        exact absurd (exec1_body he') hb'

/-- A step outside the sections' bodies that moves no view and writes
no word `Stable` reads. -/
theorem Inv.quietStep {s : Sys n} (h : Inv A s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK A c')
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc)
    (hv : view c' = view (s.cpu k)) (hag : Agree s.g g') :
    Inv A { s with g := g', cpu := upd s.cpu k c' } := by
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

/-- The fill's claim: a slot of the arena that was not given is, in
its claimer's hand. A CPU inside a body goes on as it was: no run
reads `given`. -/
theorem Inv.claimStep {s : Sys n} (h : Inv A s) (k : Fin n) (c' : Cpu) {u : Nat}
    (hlock : LockInv { s with g := s.g.set "given" u 1, cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK A c')
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc)
    (h0 : s.g "given" u = 0) (hu : 1 ≤ u ∧ u ≤ A.count) (hk : view (s.cpu k) = 0)
    (hv : view c' = u) :
    Inv A { s with g := s.g.set "given" u 1, cpu := upd s.cpu k c' } := by
  have hkv : views s k = 0 := hk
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
      rw [views_upd, hv]
      refine ⟨m, hm, Wp.mono ?_ (Wp.claim h0 hw)⟩
      rintro g1 c1 ⟨g0, rfl, hg0, hr, hc, hS⟩
      refine ⟨hr, hc, ?_⟩
      have := hS.claim k hg0 hu.1 hu.2 (by simpa [upd_apply, Ne.symm hj] using hkv)
      rwa [upd_comm _ hj] at this
  · rw [views_upd, hv]
    refine (h.quiet fun j => ?_).claim k h0 hu.1 hu.2 hkv
    by_cases hj : j = k
    · subst hj; exact hb
    · have := hq j; simpa [upd_apply, hj] using this

/-- The step that enters a section's body: no CPU was inside one, so
`Stable` holds, and the section's sequential theorem gives the run. -/
theorem Inv.enter {s : Sys n} (h : Inv A s) (k : Fin n) (c' : Cpu)
    (hlock : LockInv { s with cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hv : view c' = view (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : critBody c'.pc)
    (hrun : Stable A.count s.g (views s) →
      ∃ m, m ≤ BODY_MAX ∧ Wp A m s.g c' (Post A (views s) k)) :
    Inv A { s with cpu := upd s.cpu k c' } := by
  have hV : views { s with cpu := upd s.cpu k c' } = views s := by
    rw [views_upd, hv]; exact upd_self' _ _
  have hothers : ∀ j, j ≠ k → ¬ critBody (s.cpu j).pc := by
    intro j hj hbj
    refine hlock.mutex hj ?_ ?_
    · simpa [upd_apply, hj] using critBody_inCrit hbj
    · simpa using critBody_inCrit hb'
  have hst : Stable A.count s.g (views s) := h.quiet fun j => by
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

/-- The simp set that evaluates one step at a known pc. -/
macro "qstep" hp:ident : tactic =>
  `(tactic| simp [step, $hp:ident, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at])

set_option hygiene false in
/-- This CPU's ticket after a step that writes no lock word. -/
macro "lock_close" hp:ident : tactic =>
  `(tactic| (
      have hl := h.lock.2.1 k
      (simp [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl ⊢) <;> omega))

set_option hygiene false in
/-- This CPU's facts at the new pc. -/
macro "cpu_close" hp:ident : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (simp [CpuOK, $hp:ident, upd_apply] at hk ⊢) <;> first | assumption | omega | grind))

set_option hygiene false in
/-- This CPU's view did not move. -/
macro "view_close" hp:ident : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (simp [CpuOK, $hp:ident] at hk)
      (simp [view, heldPc, $hp:ident, upd_apply]) <;> grind))

set_option hygiene false in
/-- A step outside the sections that writes no shared word. -/
macro "local_pc" hp:ident : tactic =>
  `(tactic| (
      refine Inv.quietStep h k _ _ (h.lock.local k _ _ rfl rfl ?_ ?_) rfl ?_ ?_ ?_ ?_
        (Agree.refl _)
      · lock_close $hp
      · simp [holding, $hp:ident, upd_apply]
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

theorem step_w1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv A s)
    (hhi : (s.cpu k).pc < 20) :
    Inv A (step (prog A) s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 20 with hp
  · omega
  · br_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · -- 7: the fill's claim of a slot
    have hk := h.cpus k
    simp [CpuOK, hp] at hk
    by_cases hc : s.g "given" ((s.cpu k).l "u") = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.claimStep h k _ (h.lock.local k _ _ (by simp [Store.set_def])
        (by simp [Store.set_def]) ?_ ?_) rfl ?_ (by simp [critBody, hp]) (by simp [critBody]) hc
        hk.2 ?_ ?_
      · lock_close hp
      · simp [holding, hp, upd_apply]
      · simp [CpuOK, upd_apply]; exact hk
      · simp [view, heldPc, hp]
      · simp [view, upd_apply]
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · -- 14: a ticket
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.take k _ ?_ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (Agree.set (by simp [stName]) _ _)
    · simp [upd_apply]
    · simp [freshSv]
    · simp [inCrit]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · -- 16: the ticket is served: into the section
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · local_pc hp
    · refine Inv.enter h k _ (h.lock.local k _ _ rfl rfl ?_ ?_) rfl ?_ (by simp [critBody, hp])
        (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · simp [holding, hp, upd_apply]
      · view_close hp
      · skip
        have hk := h.cpus k
        simp [CpuOK, hp] at hk
        have e : views s k = (s.cpu k).l "i" := by simp [views, view, heldPc, hp]
        exact ⟨9, by decide, push_run20 k rfl (by rw [← e, upd_self']; exact hS) hk⟩
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega
theorem step_w2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv A s) (hlo : 31 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 42) :
    Inv A (step (prog A) s k v) := by
  pc_cases (s.cpu k).pc : 31 .. 42 with hp
  · omega
  · -- 31: the release
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.serve k _ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (Agree.set (by simp [stName]) _ _)
    · simp [inCrit, hp]
    · simp [holding]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 36: a ticket
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.take k _ ?_ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (Agree.set (by simp [stName]) _ _)
    · simp [upd_apply]
    · simp [freshSv]
    · simp [inCrit]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · -- 38: the ticket is served: into the section
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · local_pc hp
    · refine Inv.enter h k _ (h.lock.local k _ _ rfl rfl ?_ ?_) rfl ?_ (by simp [critBody, hp])
        (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · simp [holding, hp, upd_apply]
      · view_close hp
      · skip
        have e : views s k = 0 := by simp [views, view, heldPc, hp]
        exact pop_run k rfl (by rw [← e, upd_self']; exact hS)
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega
theorem step_w3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv A s) (hlo : 48 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 61) :
    Inv A (step (prog A) s k v) := by
  pc_cases (s.cpu k).pc : 48 .. 61 with hp
  · omega
  · -- 48: the release
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.serve k _ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (Agree.set (by simp [stName]) _ _)
    · simp [inCrit, hp]
    · simp [holding]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 55: a ticket
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.take k _ ?_ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (Agree.set (by simp [stName]) _ _)
    · simp [upd_apply]
    · simp [freshSv]
    · simp [inCrit]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · -- 57: the ticket is served: into the section
    simp [step, hp, execInstr]
    split <;> rename_i hc <;> simp [Cond.eval, Expr.eval] at hc
    · local_pc hp
    · refine Inv.enter h k _ (h.lock.local k _ _ rfl rfl ?_ ?_) rfl ?_ (by simp [critBody, hp])
        (by simp [critBody]) (fun hS => ?_)
      · lock_close hp
      · simp [holding, hp, upd_apply]
      · view_close hp
      · skip
        have hk := h.cpus k
        simp [CpuOK, hp] at hk
        have e : views s k = (s.cpu k).l "i" := by simp [views, view, heldPc, hp]
        exact ⟨9, by decide, push_run61 k rfl (by rw [← e, upd_self']; exact hS) hk.1⟩
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega
theorem step_w4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv A s) (hlo : 72 ≤ (s.cpu k).pc) :
    Inv A (step (prog A) s k v) := by
  pc_cases (s.cpu k).pc : 72 .. 76 with hp
  · omega
  · -- 72: the release
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.serve k _ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (Agree.set (by simp [stName]) _ _)
    · simp [inCrit, hp]
    · simp [holding]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · have hnone : (prog A)[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact h
/-- Every step of every CPU preserves the invariant. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv A s) :
    Inv A (step (prog A) s k v) := by
  by_cases hb : critBody (s.cpu k).pc
  · exact h.bodyStep k v hb
  · unfold critBody at hb
    by_cases h1 : (s.cpu k).pc < 20
    · exact step_w1 s k v h h1
    · by_cases h2 : (s.cpu k).pc < 42
      · exact step_w2 s k v h (by omega) h2
      · by_cases h3 : (s.cpu k).pc < 61
        · exact step_w3 s k v h (by omega) h3
        · exact step_w4 s k v h (by omega)

theorem inv_init (A : Arena) (n : Nat) : Inv A (init n) where
  ids := fun _ => rfl
  lock := ⟨Nat.le_refl _, fun c => by simp [init, LockCpu, holding, freshSv, inCrit],
           fun c c' _ hc => by simp [init, holding] at hc⟩
  cpus := fun c => by simp [init, CpuOK]
  run := fun k hb => by simp [init, critBody] at hb
  quiet := fun _ => by
    refine ⟨[], .nil, List.nodup_nil, fun t ht => by simp at ht, fun i _ _ => by simp [init],
      fun j hj => ?_, fun j hj => ?_, fun i j _ hi => ?_, fun i _ _ hg _ => ?_⟩ <;>
      simp [views, view, heldPc, init] at *

theorem inv_reach {s : Sys n} (h : Reach (prog A) (init n) s) : Inv A s :=
  Reach.inv (inv_init A n) (fun s k v hs => inv_step s k v hs) h


/-! ## The theorems -/

/-- A run ends somewhere. -/
theorem Wp.exists {post : Store → Cpu → Prop} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp A m g c post → ∃ g' c', post g' c'
  | 0, g, c, h => ⟨g, c, h⟩
  | m + 1, _, _, h => by
    obtain ⟨r, -, hw⟩ := h.succ
    exact Wp.exists hw

/-- CPU `c` has slot `i` in its hand: the fill claimed it or
slot_arena_alloc returned it (its release is behind), and the free
that puts it back has not entered its section. -/
def Handed (c : Cpu) (i : Nat) : Prop := ¬ critBody c.pc ∧ view c = i ∧ i ≠ 0

/-- `Stable` of some memory under the views of every CPU outside a
body, whoever is inside one: now, or at the release of the one CPU
inside a body. -/
theorem stable_some {s : Sys n} (h : Reach (prog A) (init n) s) :
    ∃ g V, Stable A.count g V ∧ ∀ c, ¬ critBody (s.cpu c).pc → V c = views s c := by
  have hi := inv_reach h
  by_cases hq : ∀ j, ¬ critBody (s.cpu j).pc
  · exact ⟨s.g, views s, hi.quiet hq, fun _ _ => rfl⟩
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 hq
    have hj' : critBody (s.cpu j).pc := Classical.not_not.1 hj
    obtain ⟨m, -, hw⟩ := hi.run j hj'
    obtain ⟨g', cj, -, -, hS⟩ := hw.exists
    refine ⟨g', _, hS, fun c hc => ?_⟩
    have hjc : c ≠ j := fun e => hc (e ▸ hj')
    simp [upd_apply, hjc]

/-- A slot is out at most once: no two CPUs have one slot in hand,
whoever is inside a section. -/
theorem slot_once {s : Sys n} (h : Reach (prog A) (init n) s) {c c' : Fin n} (hcc : c ≠ c')
    {i i' : Nat} (ht : Handed (s.cpu c) i) (ht' : Handed (s.cpu c') i') : i ≠ i' := by
  obtain ⟨g, V, hS, hV⟩ := stable_some h
  obtain ⟨hb, hv, h0⟩ := ht
  obtain ⟨hb', hv', -⟩ := ht'
  have e : V c = i := (hV c hb).trans hv
  have e' : V c' = i' := (hV c' hb').trans hv'
  have := hS.held_apart hcc (by rw [e]; exact h0)
  rwa [e, e'] at this

/-- A slot in a hand is a slot of the arena. -/
theorem held_slot {s : Sys n} (h : Reach (prog A) (init n) s) {c : Fin n} {i : Nat}
    (ht : Handed (s.cpu c) i) : 1 ≤ i ∧ i ≤ A.count := by
  obtain ⟨g, V, hS, hV⟩ := stable_some h
  obtain ⟨hb, hv, h0⟩ := ht
  have e : V c = i := (hV c hb).trans hv
  have := hS.held_in c (by rw [e]; exact h0)
  rw [e] at this
  exact ⟨this.1, this.2.1⟩

/-- With no CPU inside a section's body the arena is in order: the
free slots are a chain from the head with no repeats, each a slot of
the arena; a slot of the arena is marked in exactly when it is on the
list; a slot in a hand is not on it; and a slot of the arena that was
given and is not on the list is in a hand. -/
theorem arena_ok {s : Sys n} (h : Reach (prog A) (init n) s) (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    ∃ L : List Nat, Chain (Nxt s.g) (s.g "sa_head" 0) L ∧ L.Nodup ∧
      (∀ i, i ∈ L → 1 ≤ i ∧ i ≤ A.count) ∧
      (∀ i, 1 ≤ i → i ≤ A.count → (s.g "sa_in" i = 1 ↔ i ∈ L) ∧ (s.g "sa_in" i = 0 ↔ i ∉ L)) ∧
      (∀ c i, Handed (s.cpu c) i → i ∉ L) ∧
      (∀ i, 1 ≤ i → i ≤ A.count → s.g "given" i = 1 → i ∉ L → ∃ c, Handed (s.cpu c) i) := by
  obtain ⟨L, hL⟩ := (inv_reach h).quiet hq
  refine ⟨L, hL.ch, hL.nd, fun i hi => ⟨(hL.inA i hi).1, (hL.inA i hi).2.1⟩,
    fun i h1 h2 => ?_, fun c i ⟨_, hv, h0⟩ => ?_, fun i h1 h2 hg hnl => ?_⟩
  · rw [hL.mark i h1 h2]
    by_cases hm : i ∈ L <;> simp [hm]
  · have := hL.heldNL c (by show view (s.cpu c) ≠ 0; rw [hv]; exact h0)
    rwa [show views s c = i from hv] at this
  · obtain ⟨c, hc⟩ := hL.cover i h1 h2 hg hnl
    exact ⟨c, hq c, hc, by omega⟩

/-- No CPU is ever at slot_arena_bad_free. -/
theorem bad_dead {s : Sys n} (h : Reach (prog A) (init n) s) (k : Fin n) :
    ¬ badPc (s.cpu k).pc := by
  intro hbad
  have hb : critBody (s.cpu k).pc := by unfold badPc at hbad; unfold critBody; omega
  obtain ⟨m, -, hw⟩ := (inv_reach h).run k hb
  cases m with
  | zero => have := hw.1; unfold relPc at this; unfold badPc at hbad; omega
  | succ m =>
    obtain ⟨r, he, -⟩ := hw.succ
    unfold exec1 at he
    rcases hbad with hp | hp | hp | hp <;> simp [hp, critBody, seqOK] at he

/-- No two CPUs are inside a section at once. -/
theorem lock_exclusive {s : Sys n} (h : Reach (prog A) (init n) s) {i j : Fin n} (hij : i ≠ j) :
    ¬ (inCrit (s.cpu i).pc ∧ inCrit (s.cpu j).pc) :=
  fun hh => (inv_reach h).lock.mutex hij hh.1 hh.2

/-! ## The section bound -/

/-- The bound on a section, in model steps, its release included: the
slotarena lock class's (concurrency/LOCKORDER). A body is at most
`BODY_MAX` = 9 to the release, whatever the count. -/
def SLOTARENA_MAX : Nat := 10

/-- Running CPU `k` alone for the choices `vs`. -/
def runK (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runK k (step (prog A) s k v) vs

/-- `k` is inside a section at every state the run passes through,
the start included and the end excluded. -/
def allIn (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => inCrit (s.cpu k).pc ∧ allIn k (step (prog A) s k v) vs

/-- The release leaves the section. -/
theorem rel_leaves {s : Sys n} {k : Fin n} (v : Nat) (h : relPc (s.cpu k).pc) :
    ¬ inCrit ((step (prog A) s k v).cpu k).pc := by
  rcases h with hp | hp | hp <;> qstep hp <;> simp [inCrit]

/-- A run that needs `m` steps to its release stays in the section
for no more than `m`. -/
theorem run_len {k : Fin n} : ∀ (vs : List Nat) (s : Sys n) (m : Nat),
    Wp A m s.g (s.cpu k) (fun _ c' => relPc c'.pc) → allIn (A := A) k s vs →
    inCrit ((runK (A := A) k s vs).cpu k).pc → vs.length ≤ m
  | [], _, _, _, _, _ => Nat.zero_le _
  | v :: vs, s, m, hw, hin, hend => by
    have hnext : inCrit ((step (prog A) s k v).cpu k).pc := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin.2.1
    cases m with
    | zero => exact absurd hnext (rel_leaves v hw)
    | succ m =>
      obtain ⟨r, he, hw'⟩ := hw.succ
      have := run_len vs (step (prog A) s k v) m (by rw [exec1_step he v]; simpa using hw') hin.2
        (by simpa [runK] using hend)
      simp only [List.length_cons]; omega

/-- A CPU inside a section leaves it within `SLOTARENA_MAX` of its own
steps: a run of `k` alone that stays in the section is shorter, for
every instance. -/
theorem section_bounded {s : Sys n} (h : Reach (prog A) (init n) s) (k : Fin n) (vs : List Nat)
    (hin : allIn (A := A) k s vs) (hend : inCrit ((runK (A := A) k s vs).cpu k).pc) :
    vs.length + 1 ≤ SLOTARENA_MAX := by
  cases vs with
  | nil => unfold SLOTARENA_MAX; simp
  | cons v vs =>
    have hc := hin.1
    by_cases hb : critBody (s.cpu k).pc
    · obtain ⟨m, hm, hw⟩ := (inv_reach h).run k hb
      have := run_len (v :: vs) s m (Wp.mono (fun _ _ hp => hp.1) hw) hin hend
      unfold SLOTARENA_MAX; unfold BODY_MAX at hm; omega
    · have hr : relPc (s.cpu k).pc := by
        unfold inCrit at hc; unfold critBody at hb; unfold relPc; omega
      have := run_len (A := A) (v :: vs) s 0 hr hin hend
      simp at this

/-! ## The addresses -/

/-- A holder past its address has its slot's: `base + (slot - 1) *
size`. -/
theorem va_slot {s : Sys n} (h : Reach (prog A) (init n) s) (c : Fin n)
    (hp : 53 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 60) :
    Handed (s.cpu c) ((s.cpu c).l "i") ∧
      (s.cpu c).l "va" = A.base + ((s.cpu c).l "i" - 1) * A.size := by
  have hk := (inv_reach h).cpus c
  unfold CpuOK at hk
  refine ⟨⟨by unfold critBody; omega,
    by simp only [view, heldPc]; split <;> (try split) <;> omega, hk.2.2.2.1 (by omega)⟩,
    hk.2.2.2.2.2 hp⟩

theorem slot_end {S i j : Nat} (hi : 1 ≤ i) (hij : i ≤ j) : (i - 1) * S + S ≤ j * S := by
  have e : (i - 1) * S + S = i * S := by
    have : i = (i - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.succ_mul]
  rw [e]; exact Nat.mul_le_mul_right S hij

/-- A holder's stretch is inside the arena's, and two holders'
stretches do not meet. -/
theorem va_apart {s : Sys n} (h : Reach (prog A) (init n) s) {c c' : Fin n} (hcc : c ≠ c')
    (hp : 53 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 60) (hp' : 53 ≤ (s.cpu c').pc ∧ (s.cpu c').pc ≤ 60) :
    A.base ≤ (s.cpu c).l "va" ∧ (s.cpu c).l "va" + A.size ≤ A.base + A.count * A.size ∧
      ((s.cpu c).l "va" + A.size ≤ (s.cpu c').l "va" ∨
        (s.cpu c').l "va" + A.size ≤ (s.cpu c).l "va") := by
  obtain ⟨ht, hv⟩ := va_slot h c hp
  obtain ⟨ht', hv'⟩ := va_slot h c' hp'
  have hne := slot_once h hcc ht ht'
  obtain ⟨h1, h2⟩ := held_slot h ht
  obtain ⟨h1', -⟩ := held_slot h ht'
  rw [hv, hv']
  refine ⟨by omega, by have := slot_end (S := A.size) h1 h2; omega, ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · left; have := slot_end (S := A.size) h1 (show (s.cpu c).l "i" ≤ (s.cpu c').l "i" - 1 by omega)
    omega
  · right; have := slot_end (S := A.size) h1' (show (s.cpu c').l "i" ≤ (s.cpu c).l "i" - 1 by omega)
    omega

/-- info: 'VM.SlotArena.slot_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slot_once

/-- info: 'VM.SlotArena.arena_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arena_ok

/-- info: 'VM.SlotArena.bad_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bad_dead

/-- info: 'VM.SlotArena.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

/-- info: 'VM.SlotArena.section_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

/-- info: 'VM.SlotArena.va_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms va_apart

end VM.SlotArena
