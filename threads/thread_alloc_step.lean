-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import threads.thread_alloc_inv

/-!
# threads/thread_alloc_step.lean

The thread cache's invariant over every state of any number of CPUs,
and the theorems.

`Inv` is the region allocator's (vm/kva_region_step.lean): each CPU
has its index; the lock's tickets (`LockInv`, concurrency/corelock.lean's
invariant over this program); each CPU's facts by pc outside the
sections' bodies (`CpuOK`); `Stable` when no CPU is inside a body
and, for a CPU that is, the run to its release that
thread_alloc_inv.lean describes.

The step theorem has the same three kinds of step and one more. A
CPU inside a body takes the first step of its run (`Inv.bodyStep`);
a CPU whose ticket is served enters a body (`Inv.enter`); every
other step moves no view and writes no word of the cache
(`Inv.quietStep`), or is a holder's write to its own record's link
(`Inv.outside` at 90). The one more is `unit_new`'s claim
(`Inv.claimStep`): a record comes into a hand outside the lock, with
a CPU perhaps inside a section. That CPU's run goes on as it was
because it touches only records that were made (`Wp`'s second
conjunct), which the new one was not (`Wp.claim`).

The take's and the drops' sections (34 to 38, 78 to 80, 112 to 114)
write the live count and no word of the cache. They are inside the
lock (`inCrit`, `holding`) and not bodies (`critBody`): their steps
are quiet steps here, each its own case, `Stable` holds across them,
and what they do to the count is thread_alloc_cap.lean's. Their
length is `cnt_len`, and `section_bounded` is of all six sections.

What is proved, of every state reached from `init n` for any `n`,
under every interleaving:

* `handed_once`: a record is in at most one hand, whoever is inside
  a section. A record is in a hand from the step of `unit_new` that
  made it, or the release of the pop that returned it, to the entry
  of the push that caches it.
* `cache_ok`: with no CPU inside a body, the cached units are a
  chain from the head with no repeats, no record in a hand is among
  them, and `thread_cache_free` is the chain's length.
* `lock_exclusive`: no two CPUs are inside a section.
* `section_bounded`: a CPU inside a section leaves it within
  `TCACHE_MAX = 8` of its own steps.
* `refill_may_block`: thread_alloc is at `thread_unit_new()`, the
  one call under it that takes a lock that blocks, only with
  `thread_may_block()` true: creation never blocks where its caller
  may not.

What is not proved: anything of a record's other words, which
`thread_unit_reset` zeroes and the lifetime and scheduler proofs
read as their initial state (arch/x86_64/INVARIANTS.md,
"threads/thread_alloc_unit.c"); that a unit's turnstile and stack
are its own (the slab's and the stack cache's statements, and
turnstile_step.lean's `ownership`). The x86-TSO form is
thread_alloc_tso.lean, which reads `view_step`, below: outside the
sections a CPU's hand stays as it was or takes a record that was not
made.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace Threads.Alloc
open Model

variable {cap : Nat}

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


/-! ## The invariant -/

/-- Every CPU's view. -/
def views (s : Sys n) : Fin n → Nat := fun c => view (s.cpu c)

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  lock  : LockInv s
  cpus  : ∀ c, CpuOK (s.cpu c)
  /-- A CPU inside a section's body reaches its release alone, soon,
  touching no record in another's hand, with everything in order
  there. -/
  run   : ∀ k, critBody (s.cpu k).pc →
    ∃ m, m ≤ BODY_MAX ∧ Wp (Others (views s) k) m s.g (s.cpu k) (Post (views s) k)
  /-- With no CPU inside a body, everything is in order now. -/
  quiet : (∀ k, ¬ critBody (s.cpu k).pc) → Stable s.g (views s)

theorem CpuOK_body {c : Cpu} (h : critBody c.pc) : CpuOK c := by
  unfold critBody at h
  unfold CpuOK
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hh <;> omega

theorem views_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) :
    views { s with g := g', cpu := upd s.cpu k c' } = upd (views s) k (view c') := by
  funext j
  by_cases hj : j = k <;> simp [views, upd_apply, hj]

theorem Others_upd (V : Fin n → Nat) (k : Fin n) (v : Nat) :
    Others (upd V k v) k = Others V k := by
  funext i
  refine propext ⟨fun ⟨j, hjk, hj, hi⟩ => ⟨j, hjk, by simpa [upd_apply, hjk] using hj, hi⟩,
    fun ⟨j, hjk, hj, hi⟩ => ⟨j, hjk, by simpa [upd_apply, hjk] using hj, hi⟩⟩

theorem Post_upd (V : Fin n → Nat) (k : Fin n) (v : Nat) : Post (upd V k v) k = Post V k := by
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

/-- `Stable` reads memory only through what `Agree` keeps, when the
records it lets differ are in hands. -/
theorem Stable.agree {g g2 : Store} {V : Fin n → Nat} {F : Nat → Prop} (h : Stable g V)
    (ha : Agree F g g2) (hF : ∀ o, F o → ∃ j, V j = o) : Stable g2 V :=
  h.congr (ha.1 0) (fun o ho => ha.2.2.1 o fun hf => by
      obtain ⟨j, hj⟩ := hF o hf; exact ho j hj)
    ha.2.2.2 (ha.2.1 0)

theorem Post.agree {V : Fin n → Nat} {k : Fin n} (g g2 : Store) (c : Cpu)
    (ha : Agree (Others V k) g g2) (h : Post V k g c) : Post V k g2 c :=
  ⟨h.1, h.2.1, h.2.2.agree ha fun o ⟨j, hjk, hj, _⟩ => ⟨j, by simpa [upd_apply, hjk] using hj⟩⟩

/-- A word that is not the cache's and not `born`. -/
theorem Agree.other {F : Nat → Prop} {g : Store} {x : String} {i v : Nat}
    (h1 : x ≠ "chead") (h2 : x ≠ "cfree") (h3 : x ≠ "cnext") (h4 : x ≠ "born") :
    Agree F g (g.set x i v) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j _ => ?_, fun f hf => ?_⟩ <;>
    simp [Store.set_def, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
  exact hf

theorem Agree.refl {F : Nat → Prop} (g : Store) : Agree F g g :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ h => h⟩

/-- A held record's link written by its holder. -/
theorem Agree.scribble {V : Fin n → Nat} {j k : Fin n} {g : Store} {o x : Nat} (hkj : k ≠ j)
    (hk : V k = o) (ho : o ≠ 0) : Agree (Others V j) g (g.set "cnext" o x) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_, fun f hf => ?_⟩ <;> simp [Store.set_def]
  · intro e; exact absurd ⟨k, hkj, hk.trans e.symm, e ▸ ho⟩ hi
  · exact hf

theorem Stable.scribble {g : Store} {V : Fin n → Nat} (h : Stable g V) {k : Fin n} {o x : Nat}
    (hk : V k = o) : Stable (g.set "cnext" o x) V :=
  h.congr (by simp [Store.set_def])
    (fun o' ho' => by
      have : o' ≠ o := fun e => ho' k (hk.trans e.symm)
      simp [Store.set_def, this])
    (by simp [Store.set_def]) (by simp [Store.set_def])

/-- A CPU inside a section's body takes the next step of its run. -/
theorem Inv.bodyStep {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hb : critBody (s.cpu k).pc) : Inv (step (prog cap) s k v) := by
  obtain ⟨m, hm, hw⟩ := h.run k hb
  cases m with
  | zero => exact absurd hb (relPc_not_body hw.1)
  | succ m =>
    obtain ⟨r, he, -, hw'⟩ := hw.succ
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
    have hpost : Post (views { s with g := r.1, cpu := upd s.cpu k r.2 }) k = Post (views s) k := by
      rw [views_upd, Post_upd]
    have hoth : Others (views { s with g := r.1, cpu := upd s.cpu k r.2 }) k
        = Others (views s) k := by rw [views_upd, Others_upd]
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

/-- A step outside the sections' bodies that moves no view. `hag`:
what a CPU inside a body sees of it; `hst`: what it does to the
cache. -/
theorem Inv.outside {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c')
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc) (hv : view c' = view (s.cpu k))
    (hst : Stable s.g (views s) → Stable g' (views s))
    (hag : ∀ j, j ≠ k → Agree (Others (views s) j) s.g g') :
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
      exact ⟨m, hm, Wp.congr Post.agree (hag j hj) hw⟩
  · rw [hV]
    refine hst (h.quiet fun j => ?_)
    by_cases hj : j = k
    · subst hj; exact hb
    · have := hq j; simpa [upd_apply, hj] using this

/-- A step outside the bodies that writes no word of the cache and
moves no view. -/
theorem Inv.quietStep {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c')
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc)
    (hv : view c' = view (s.cpu k)) (hag : ∀ F, Agree F s.g g') :
    Inv { s with g := g', cpu := upd s.cpu k c' } :=
  h.outside k g' c' hlock hid hok hb hb' hv
    (fun hS => hS.agree (hag fun _ => False) fun _ hf => hf.elim) (fun _ _ => hag _)

/-- `unit_new`'s step: a record that was not made is, in its maker's
hand. A CPU inside a body goes on as it was: its run touches only
records that were made. -/
theorem Inv.claimStep {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) {u : Nat}
    (hlock : LockInv { s with g := s.g.set "born" u 1, cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hok : CpuOK c')
    (hb : ¬ critBody (s.cpu k).pc) (hb' : ¬ critBody c'.pc)
    (h0 : s.g "born" u = 0) (hk : view (s.cpu k) = 0) (hv : view c' = u) :
    Inv { s with g := s.g.set "born" u 1, cpu := upd s.cpu k c' } := by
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
      refine ⟨m, hm, Wp.monoF ?_ (Wp.mono ?_ (Wp.claim h0 hw))⟩
      · rintro i ⟨a, haj, ha, hi⟩
        by_cases hak : a = k
        · subst hak; exact Or.inr (by simpa using ha.symm)
        · exact Or.inl ⟨a, haj, by simpa [upd_apply, hak] using ha, hi⟩
      · rintro g1 c1 ⟨g0, rfl, hg0, hr, hc, hS⟩
        refine ⟨hr, hc, ?_⟩
        have := hS.claim k hg0 (by simpa [upd_apply, Ne.symm hj] using hkv)
        rwa [upd_comm _ hj] at this
  · rw [views_upd, hv]
    refine (h.quiet fun j => ?_).claim k h0 hkv
    by_cases hj : j = k
    · subst hj; exact hb
    · have := hq j; simpa [upd_apply, hj] using this

/-- The step that enters a section's body: no CPU was inside one, so
`Stable` holds, and the section's sequential theorem gives the run. -/
theorem Inv.enter {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hlock : LockInv { s with cpu := upd s.cpu k c' })
    (hid : c'.id = (s.cpu k).id) (hv : view c' = view (s.cpu k))
    (hb : ¬ critBody (s.cpu k).pc) (hb' : critBody c'.pc)
    (hrun : Stable s.g (views s) →
      ∃ m, m ≤ BODY_MAX ∧ Wp (Others (views s) k) m s.g c' (Post (views s) k)) :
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
        (fun _ => Agree.refl _)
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

theorem step_w1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hhi : (s.cpu k).pc < 18) :
    Inv (step (prog cap) s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 18 with hp
  · omega
  · br_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 6: unit_new's claim of a record
    have hk := h.cpus k
    simp [CpuOK, hp] at hk
    by_cases hc : s.g "born" ((s.cpu k).l "u") = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.claimStep h k _ (h.lock.local k _ _ (by simp [Store.set_def])
        (by simp [Store.set_def]) ?_ ?_) rfl ?_ (by simp [critBody, hp]) (by simp [critBody]) hc ?_ ?_
      · lock_close hp
      · simp [holding, hp, upd_apply]
      · simp [CpuOK, upd_apply]; exact hk
      · simp [view, heldPc, hp, hk]
      · simp [view, upd_apply]
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · -- 12: a ticket
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.take k _ ?_ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [upd_apply]
    · simp [freshSv]
    · simp [inCrit]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · -- 14: the ticket is served: into the section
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
        have e : views s k = (s.cpu k).l "t" := by simp [views, view, heldPc, hp]
        exact ⟨5, by decide, push_run18 k rfl (by rw [← e, upd_self']; exact hS) hk⟩
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega
theorem step_w2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 23 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 36) :
    Inv (step (prog cap) s k v) := by
  pc_cases (s.cpu k).pc : 23 .. 36 with hp
  · omega
  · -- 23: the release
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.serve k _ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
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
  · -- 28: a ticket
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.take k _ ?_ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [upd_apply]
    · simp [freshSv]
    · simp [inCrit]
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
  · br_pc hp
  · omega
theorem step_w3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 36 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 48) :
    Inv (step (prog cap) s k v) := by
  pc_cases (s.cpu k).pc : 36 .. 48 with hp
  · omega
  · -- 36: one more live thread
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (by simp [Store.set_def])
      (by simp [Store.set_def]) ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · lock_close hp
    · simp [holding, hp, upd_apply]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · -- 38: the release
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.serve k _ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [inCrit, hp]
    · simp [holding]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · -- 42: a ticket
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.take k _ ?_ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [upd_apply]
    · simp [freshSv]
    · simp [inCrit]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · -- 44: the ticket is served: into the section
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
theorem step_w4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 56 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 77) :
    Inv (step (prog cap) s k v) := by
  pc_cases (s.cpu k).pc : 56 .. 77 with hp
  · omega
  · -- 56: the release
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.serve k _ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [inCrit, hp]
    · simp [holding]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 64: unit_new's claim of a record
    have hk := h.cpus k
    simp [CpuOK, hp] at hk
    by_cases hc : s.g "born" ((s.cpu k).l "u") = 0
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      refine Inv.claimStep h k _ (h.lock.local k _ _ (by simp [Store.set_def])
        (by simp [Store.set_def]) ?_ ?_) rfl ?_ (by simp [critBody, hp]) (by simp [critBody]) hc ?_ ?_
      · lock_close hp
      · simp [holding, hp, upd_apply]
      · simp [CpuOK, upd_apply]; exact hk
      · simp [view, heldPc, hp, hk]
      · simp [view, upd_apply]
    · simp [step, hp, execInstr, Expr.eval, Ref.eval, Ref.at, hc]
      local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · -- 72: a ticket
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.take k _ ?_ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [upd_apply]
    · simp [freshSv]
    · simp [inCrit]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega
theorem step_w5 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 77 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 98) :
    Inv (step (prog cap) s k v) := by
  pc_cases (s.cpu k).pc : 77 .. 98 with hp
  · omega
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 79: the place given back
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (by simp [Store.set_def])
      (by simp [Store.set_def]) ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · lock_close hp
    · simp [holding, hp, upd_apply]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- 80: the release
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.serve k _ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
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
  · br_pc hp
  · qstep hp; local_pc hp
  · br_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 90: the record's link written while it is out of the cache
    have hk := h.cpus k
    simp [CpuOK, hp] at hk
    have hh : views s k = (s.cpu k).l "t" := by simp [views, view, heldPc, hp]
    qstep hp
    refine Inv.outside h k _ _ (h.lock.local k _ _ (by simp [Store.set_def])
      (by simp [Store.set_def]) ?_ ?_) rfl ?_ (by simp [critBody, hp]) (by simp [critBody]) ?_
      (fun hS => hS.scribble hh) (fun j hj => Agree.scribble (fun e => hj e.symm) hh hk)
    · lock_close hp
    · simp [holding, hp, upd_apply]
    · cpu_close hp
    · view_close hp
  · qstep hp; local_pc hp
  · -- 92: a ticket
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.take k _ ?_ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [upd_apply]
    · simp [freshSv]
    · simp [inCrit]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · -- 94: the ticket is served: into the section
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
        have e : views s k = (s.cpu k).l "t" := by simp [views, view, heldPc, hp]
        exact ⟨5, by decide, push_run98 k rfl (by rw [← e, upd_self']; exact hS) hk⟩
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · omega
theorem step_w6 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 103 ≤ (s.cpu k).pc) :
    Inv (step (prog cap) s k v) := by
  pc_cases (s.cpu k).pc : 103 .. 119 with hp
  · omega
  · -- 103: the release
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.serve k _ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [inCrit, hp]
    · simp [holding]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · -- 106: a ticket
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.take k _ ?_ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [upd_apply]
    · simp [freshSv]
    · simp [inCrit]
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
  · -- 113: one live thread fewer
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (by simp [Store.set_def])
      (by simp [Store.set_def]) ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · lock_close hp
    · simp [holding, hp, upd_apply]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · -- 114: the release
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.serve k _ ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · simp [inCrit, hp]
    · simp [holding]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · -- 116: the count of recycled records
    qstep hp
    refine Inv.quietStep h k _ _ (h.lock.local k _ _ (by simp [Store.set_def])
      (by simp [Store.set_def]) ?_ ?_) rfl ?_ ?_ ?_ ?_
      (fun _ => Agree.other (by decide) (by decide) (by decide) (by decide))
    · lock_close hp
    · simp [holding, hp, upd_apply]
    · cpu_close hp
    · simp [critBody, hp]
    · simp [critBody]
    · view_close hp
  · qstep hp; local_pc hp
  · qstep hp; local_pc hp
  · have hnone : (prog cap)[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact h
/-- Every step of every CPU preserves the invariant. -/
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step (prog cap) s k v) := by
  by_cases hb : critBody (s.cpu k).pc
  · exact h.bodyStep k v hb
  · unfold critBody at hb
    by_cases h1 : (s.cpu k).pc < 18
    · exact step_w1 s k v h h1
    · by_cases h2 : (s.cpu k).pc < 36
      · exact step_w2 s k v h (by omega) h2
      · by_cases h3 : (s.cpu k).pc < 48
        · exact step_w3 s k v h (by omega) h3
        · by_cases h4 : (s.cpu k).pc < 77
          · exact step_w4 s k v h (by omega) h4
          · by_cases h5 : (s.cpu k).pc < 98
            · exact step_w5 s k v h (by omega) h5
            · exact step_w6 s k v h (by omega)

theorem inv_init (n : Nat) : Inv (init n) where
  ids := fun _ => rfl
  lock := ⟨Nat.le_refl _, fun c => by simp [init, LockCpu, holding, freshSv, inCrit],
           fun c c' _ hc => by simp [init, holding] at hc⟩
  cpus := fun c => by simp [init, CpuOK]
  run := fun k hb => by simp [init, critBody] at hb
  quiet := fun _ => by
    refine ⟨[], .nil, List.nodup_nil, fun t ht => by simp at ht, fun j hj => ?_, fun j hj => ?_,
      fun i j _ hi => ?_, rfl⟩ <;> simp [views, view, heldPc, init] at *

theorem inv_reach {s : Sys n} (h : Reach (prog cap) (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

/-! ## The theorems -/

/-- A run ends somewhere. -/
theorem Wp.exists {F : Nat → Prop} {post : Store → Cpu → Prop} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp F m g c post → ∃ g' c', post g' c'
  | 0, g, c, h => ⟨g, c, h⟩
  | m + 1, _, _, h => by
    obtain ⟨r, -, -, hw⟩ := h.succ
    exact Wp.exists hw

/-- CPU `c` has record `t` in its hand: `unit_new` made it or
`thread_alloc`'s pop returned it (its release is behind), and the
push that caches it has not entered its section. -/
def Handed (c : Cpu) (t : Nat) : Prop := ¬ critBody c.pc ∧ view c = t ∧ t ≠ 0

/-- A record is handed out once: no two CPUs have one record in
hand, whoever is inside a section. -/
theorem handed_once {s : Sys n} (h : Reach (prog cap) (init n) s) {c c' : Fin n} (hcc : c ≠ c')
    {t t' : Nat} (ht : Handed (s.cpu c) t) (ht' : Handed (s.cpu c') t') : t ≠ t' := by
  have hi := inv_reach h
  obtain ⟨hb, hv, h0⟩ := ht
  obtain ⟨hb', hv', -⟩ := ht'
  by_cases hq : ∀ j, ¬ critBody (s.cpu j).pc
  · have := (hi.quiet hq).held_apart hcc (by show view (s.cpu c) ≠ 0; rw [hv]; exact h0)
    show t ≠ t'
    rw [← hv, ← hv']; exact this
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 hq
    have hj' : critBody (s.cpu j).pc := Classical.not_not.1 hj
    have hjc : c ≠ j := fun e => hb (e ▸ hj')
    have hjc' : c' ≠ j := fun e => hb' (e ▸ hj')
    obtain ⟨m, -, hw⟩ := hi.run j hj'
    obtain ⟨g', cj, -, -, hS⟩ := hw.exists
    have := hS.held_apart hcc (by simpa [upd_apply, hjc, views, hv] using h0)
    simpa [upd_apply, hjc, hjc', views, hv, hv'] using this

/-- With no CPU inside a section's body the cache is in order
(`Stable`): the cached units are a chain from the head with no
repeats, each a record that was made; a record in a hand is not
cached; the count is the chain's length. -/
theorem cache_ok {s : Sys n} (h : Reach (prog cap) (init n) s) (hq : ∀ k, ¬ critBody (s.cpu k).pc) :
    ∃ L : List Nat, Chain (Nxt s.g) (s.g "chead" 0) L ∧ L.Nodup ∧
      (∀ c t, Handed (s.cpu c) t → t ∉ L) ∧ s.g "cfree" 0 = L.length := by
  obtain ⟨L, hL⟩ := (inv_reach h).quiet hq
  refine ⟨L, hL.ch, hL.nd, fun c t ⟨_, hv, h0⟩ => ?_, hL.cnt⟩
  have := hL.heldNL c (by show view (s.cpu c) ≠ 0; rw [hv]; exact h0)
  rwa [show views s c = t from hv] at this

/-- No two CPUs are inside a section at once. -/
theorem lock_exclusive {s : Sys n} (h : Reach (prog cap) (init n) s) {i j : Fin n} (hij : i ≠ j) :
    ¬ (inCrit (s.cpu i).pc ∧ inCrit (s.cpu j).pc) :=
  fun hh => (inv_reach h).lock.mutex hij hh.1 hh.2

/-- Creation never blocks where its caller may not: `thread_alloc`
reaches `unit_new`, the one call of it that can block (61 to 68),
only with `thread_may_block()` true. Its other instructions take the
core lock and nothing else. -/
theorem refill_may_block {s : Sys n} (h : Reach (prog cap) (init n) s) (k : Fin n)
    (hp : 61 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 68) : (s.cpu k).l "mb" ≠ 0 :=
  ((inv_reach h).cpus k).2.2.2 hp

/-! ## The section bound -/

/-- The bound on a section, in model steps: the tcache lock class's
(concurrency/LOCKORDER), at most CORE_MAX. -/
def TCACHE_MAX : Nat := 8

/-- Running CPU `k` alone for the choices `vs`. -/
def runK (cap : Nat) (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runK cap k (step (prog cap) s k v) vs

/-- `k` is inside a section at every state the run passes through,
the start included and the end excluded. -/
def allIn (cap : Nat) (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => inCrit (s.cpu k).pc ∧ allIn cap k (step (prog cap) s k v) vs

/-- The release leaves the section. -/
theorem rel_leaves {s : Sys n} {k : Fin n} (v : Nat) (h : relPc (s.cpu k).pc) :
    ¬ inCrit ((step (prog cap) s k v).cpu k).pc := by
  rcases h with hp | hp | hp <;> qstep hp <;> simp [inCrit]

/-- A run that needs `m` steps to its release stays in the section
for no more than `m`. -/
theorem run_len {k : Fin n} {F : Nat → Prop} : ∀ (vs : List Nat) (s : Sys n) (m : Nat),
    Wp F m s.g (s.cpu k) (fun _ c' => relPc c'.pc) → allIn cap k s vs →
    inCrit ((runK cap k s vs).cpu k).pc → vs.length ≤ m
  | [], _, _, _, _, _ => Nat.zero_le _
  | v :: vs, s, m, hw, hin, hend => by
    have hnext : inCrit ((step (prog cap) s k v).cpu k).pc := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin.2.1
    cases m with
    | zero => exact absurd hnext (rel_leaves v hw)
    | succ m =>
      obtain ⟨r, he, -, hw'⟩ := hw.succ
      have := run_len vs (step (prog cap) s k v) m (by rw [exec1_step he v]; simpa using hw') hin.2
        (by simpa [runK] using hend)
      simp only [List.length_cons]; omega

/-- Inside a section that writes the live count alone: the take's
(34 to 38) or a drop's (78 to 80, 112 to 114). -/
def cntSec (pc : Nat) : Prop :=
  (34 ≤ pc ∧ pc ≤ 38) ∨ (78 ≤ pc ∧ pc ≤ 80) ∨ (112 ≤ pc ∧ pc ≤ 114)

/-- The steps such a section has left, its release included: the pcs
only rise. -/
def crank (pc : Nat) : Nat :=
  if pc ≤ 38 then 39 - pc else if pc ≤ 80 then 81 - pc else 115 - pc

/-- A step inside a count's section leaves it or is nearer its end. -/
theorem cnt_step {s : Sys n} {k : Fin n} (v : Nat) (h : cntSec (s.cpu k).pc)
    (hin : inCrit ((step (prog cap) s k v).cpu k).pc) :
    cntSec ((step (prog cap) s k v).cpu k).pc ∧
      crank ((step (prog cap) s k v).cpu k).pc < crank (s.cpu k).pc := by
  have hpc : (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 36 ∨ (s.cpu k).pc = 37 ∨
      (s.cpu k).pc = 38 ∨ (s.cpu k).pc = 78 ∨ (s.cpu k).pc = 79 ∨ (s.cpu k).pc = 80 ∨
      (s.cpu k).pc = 112 ∨ (s.cpu k).pc = 113 ∨ (s.cpu k).pc = 114 := by
    unfold cntSec at h; omega
  revert hin
  rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
    simp [step, hp, execInstr, cntSec, crank, inCrit] <;> (try split) <;> simp

/-- A run of `k` alone inside a count's section is no longer than
what the section has left. -/
theorem cnt_len {k : Fin n} : ∀ (vs : List Nat) (s : Sys n), cntSec (s.cpu k).pc →
    allIn cap k s vs → inCrit ((runK cap k s vs).cpu k).pc → vs.length ≤ crank (s.cpu k).pc
  | [], _, _, _, _ => Nat.zero_le _
  | v :: vs, s, hs, hin, hend => by
    have hnext : inCrit ((step (prog cap) s k v).cpu k).pc := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin.2.1
    obtain ⟨hs', hlt⟩ := cnt_step v hs hnext
    have := cnt_len vs (step (prog cap) s k v) hs' hin.2 (by simpa [runK] using hend)
    simp only [List.length_cons]; omega

/-- A CPU inside a section leaves it within `TCACHE_MAX` of its own
steps: a run of `k` alone that stays in the section is that short. -/
theorem section_bounded {s : Sys n} (h : Reach (prog cap) (init n) s) (k : Fin n) (vs : List Nat)
    (hin : allIn cap k s vs) (hend : inCrit ((runK cap k s vs).cpu k).pc) : vs.length ≤ TCACHE_MAX := by
  cases vs with
  | nil => exact Nat.zero_le _
  | cons v vs =>
    have hc := hin.1
    by_cases hb : critBody (s.cpu k).pc
    · obtain ⟨m, hm, hw⟩ := (inv_reach h).run k hb
      have := run_len (v :: vs) s m (Wp.mono (fun _ _ hp => hp.1) hw) hin hend
      unfold TCACHE_MAX; unfold BODY_MAX at hm; omega
    · by_cases hr : relPc (s.cpu k).pc
      · have := run_len (F := fun _ => False) (v :: vs) s 0 hr hin hend
        omega
      · have hs : cntSec (s.cpu k).pc := by
          unfold inCrit at hc; unfold critBody at hb; unfold relPc at hr; unfold cntSec; omega
        have := cnt_len (v :: vs) s hs hin hend
        have : crank (s.cpu k).pc ≤ 5 := by
          unfold cntSec at hs; unfold crank; split <;> (try split) <;> omega
        unfold TCACHE_MAX; omega

/-- info: 'Threads.Alloc.handed_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handed_once

/-- info: 'Threads.Alloc.cache_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cache_ok

/-- info: 'Threads.Alloc.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

/-- info: 'Threads.Alloc.refill_may_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refill_may_block

/-- info: 'Threads.Alloc.section_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

/-! ## How a hand changes outside the sections

For the x86-TSO form (thread_alloc_tso.lean): a step of a CPU outside
the sections' bodies leaves its hand as it was, or is `unit_new`'s
claim of a record that was not made. -/

set_option hygiene false in
macro "vstep" hp:ident : tactic =>
  `(tactic| (
      have hk := h.cpus k
      (try simp [CpuOK, $hp:ident] at hk)
      (simp [step, $hp:ident, execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar, Ref.at, view,
        heldPc, upd_apply]) <;> (try split) <;> (try simp_all) <;> (try omega) <;> (try grind)))

theorem view_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hb : ¬ critBody (s.cpu k).pc) :
    view ((step (prog cap) s k v).cpu k) = view (s.cpu k) ∨
      (view (s.cpu k) = 0 ∧ s.g "born" (view ((step (prog cap) s k v).cpu k)) = 0) := by
  pc_cases (s.cpu k).pc : 0 .. 119 with hp
  · omega
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · exact absurd (by unfold critBody; omega) hb
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · vstep hp
  · have : step (prog cap) s k v = s := by
      unfold step
      have : (prog cap)[(s.cpu k).pc]? = none := by
        rw [List.getElem?_eq_none_iff, prog_eq]; simpa using hp
      rw [this]
    rw [this]; exact Or.inl rfl

/-! ## A hand, step by step: the interface with the lifetime theorem

threads/thread_life_thm.lean assumes of the cache that an exited
thread's record "is not in the cache before thread_free", and of a
creation that it names a record `thread_alloc` returned, which is
then not an exited, unrecycled thread's. `handed_once` and `cache_ok`
are that of one state. These are the same of a run: a record in a
hand stays in it, whatever any CPU does, until its holder's own push
enters its section (`hand_kept`), and a record that comes into a hand
is in no other (`hand_new`). So from the hand-out to the holder's
`thread_free` (the reaper's, with the zombie off both lists:
`recycle_unlisted`) no `thread_alloc` returns the record. -/

/-- A section's body is entered from its acquire's test of the
ticket. -/
theorem enter_pc (s : Sys n) (k : Fin n) (v : Nat) (hb : ¬ critBody (s.cpu k).pc)
    (hb' : critBody ((step (prog cap) s k v).cpu k).pc) :
    (s.cpu k).pc = 14 ∨ (s.cpu k).pc = 44 ∨ (s.cpu k).pc = 94 := by
  pc_cases (s.cpu k).pc : 0 .. 119 with hp
  all_goals first
    | omega
    | exact absurd (by unfold critBody; omega) hb
    | (exfalso; revert hb'
       simp [step, hp, execInstr, critBody, upd_apply]
       try (split <;> simp)
       done)
    | (exfalso
       have : step (prog cap) s k v = s := by
         unfold step
         have : (prog cap)[(s.cpu k).pc]? = none := by
           rw [List.getElem?_eq_none_iff, prog_eq]; simpa using hp
         rw [this]
       rw [this] at hb'; exact hb hb')

/-- A step of one CPU leaves another's registers as they were. -/
theorem step_other (s : Sys n) (k j : Fin n) (v : Nat) (hjk : j ≠ k) :
    (step (prog cap) s k v).cpu j = s.cpu j := by
  unfold step
  rcases hins : (prog cap)[(s.cpu k).pc]? with _ | ins
  · rfl
  · cases ins <;> simp [upd_apply, hjk]

/-- A record in a hand stays in that hand through any step of any
CPU, until its holder enters a push's section with it: the pop's
section is entered with no record in hand. -/
theorem hand_kept {s : Sys n} (h : Reach (prog cap) (init n) s) {c : Fin n} {t : Nat}
    (ht : Handed (s.cpu c) t) (k : Fin n) (v : Nat) :
    Handed ((step (prog cap) s k v).cpu c) t ∨
      (k = c ∧ ((s.cpu c).pc = 14 ∨ (s.cpu c).pc = 94) ∧
        critBody ((step (prog cap) s k v).cpu c).pc) := by
  obtain ⟨hb, hv, h0⟩ := ht
  by_cases hkc : c = k
  · subst hkc
    by_cases hb' : critBody ((step (prog cap) s c v).cpu c).pc
    · refine Or.inr ⟨rfl, ?_, hb'⟩
      rcases enter_pc s c v hb hb' with e | e | e
      · exact Or.inl e
      · exact absurd (by simp [view, heldPc, e] : view (s.cpu c) = 0) (hv ▸ h0)
      · exact Or.inr e
    · refine Or.inl ⟨hb', ?_, h0⟩
      rcases view_step s c v (inv_reach h) hb with e | ⟨e, -⟩
      · rw [e]; exact hv
      · exact absurd (hv ▸ e) h0
  · rw [step_other s k c v hkc]
    exact Or.inl ⟨hb, hv, h0⟩

/-- A record that is in a CPU's hand after its step is in no other
CPU's hand before it: `thread_alloc` returns no record another holds. -/
theorem hand_new {s : Sys n} (h : Reach (prog cap) (init n) s) (k : Fin n) (v : Nat) {t : Nat}
    (ht : Handed ((step (prog cap) s k v).cpu k) t) {c : Fin n} (hck : c ≠ k) :
    ¬ Handed (s.cpu c) t := fun hc =>
  handed_once (Reach.next k v h) hck (by rw [step_other s k c v hck]; exact hc) ht rfl

/-- info: 'Threads.Alloc.hand_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_kept

/-- info: 'Threads.Alloc.hand_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_new

end Threads.Alloc
