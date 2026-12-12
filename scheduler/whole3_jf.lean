-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_j

/-!
# scheduler/whole3_jf.lean

The third family's twin of scheduler/whole2_jf.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

scheduler/whole3_j.lean's invariant and its step theorem beside a
second source: something that is not one of this program's CPUs and
works on the run queues under their locks while the program steps
(a requeue called from a thread's own code, PLAN.md, "Lending", (d);
a second program over this one).

`JQ` reads its one excuse, a tail word behind its chain, off this
program's CPUs, and so is false while anything else is between a
link and its tail store. `JQF s Q F` takes the excuse from a source
`F` as well (`Src`: the lists whose tail it has left behind, and the
tickets it holds), and asks that the source be consistent with the
locks (`FLock`: its tickets are no CPU's and have been issued, and
it leaves a tail behind only in a queue whose served ticket it
holds). Nothing else of `JQ` changes: the lock invariant is of this
program's CPUs' tickets and holds as it stands.

    JQF_step      every step of the program keeps `JQF` at the same
                  source: the source does not move while a CPU
                  steps
    JQF_none      with no source it is `JQ`
    JQ_step_none  whole3_j.lean's `JQ_step`, as that instance
    JQF.nofs      the source has left no tail behind in a queue a
                  CPU is inside

What a step of the source itself keeps is the source's module to
prove: it changes `F`, and the store under the lock it holds.

The proofs are whole3_j.lean's, its `stale` excuse read through `St`
and the three clauses of `FLock` carried beside the lock invariant
(`FLock.local`, `FLock.take`, `FLock.serve`). whole3_j.lean is not
changed and nothing over it rebuilds; its own step proofs are now
this module's at `Src.none`, and can be replaced by `JQ_step_none`
when that module is next split (it would import this one's
definitions, so the definitions would move first).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo

variable {n : Nat} {s : Sys n}

/-! ## A second source -/

/-- What something that is not one of this program's CPUs may hold of
the run queues while the program steps: the lists whose tail word it
has left behind the chain, the tickets it holds, by queue, and the
threads it has taken off a list and not yet put on another (`moving`,
which `JQF` does not read: scheduler/whole3_rf.lean's relation
does). -/
structure Src where
  stale  : Nat → Prop
  held   : Nat → Nat → Prop
  moving : Nat → Prop

/-- No second source. -/
def Src.none : Src := ⟨fun _ => False, fun _ _ => False, fun _ => False⟩

/-- FIFO `i`'s tail word may be behind its chain: a CPU of this
program is between its link and its tail store, or the second source
says so. -/
def St (cpu : Fin n → Cpu) (F : Src) (i : Nat) : Prop := (∃ c, stale (cpu c) i) ∨ F.stale i

/-- The second source against the locks: its tickets are no CPU's,
it leaves a tail behind only inside the section of that queue (it
holds the ticket being served), and its tickets have been issued. -/
def FLock (s : Sys n) (F : Src) : Prop :=
  (∀ c, holding (s.cpu c) → ¬ F.held (lq (s.cpu c)) (ltk (s.cpu c))) ∧
  (∀ q j, j < 4 → F.stale (q * 4 + j) → F.held q (s.g "lk_owner" q)) ∧
  (∀ q t, F.held q t → t < s.g "lk_next" q)

/-- `JQ` beside a second source: the tail clause takes its excuse
too, and the source is consistent with the locks. -/
structure JQF (s : Sys n) (Q : Nat → List Nat) (F : Src) : Prop where
  lock : LockInv s
  qs   : QS s.g Q (St s.cpu F)
  cpu  : ∀ c, QC s.g Q (s.cpu c)
  off  : ∀ c τ, popped (s.cpu c) τ → ∀ i, τ ∉ Q i
  one  : ∀ c c' τ, popped (s.cpu c) τ → popped (s.cpu c') τ → c = c'
  ctx  : ∀ t, ¬ jreg (s.ctx t).pc
  fl   : FLock s F

variable {F : Src}

/-- With no second source it is `JQ`. -/
theorem JQF_none {Q : Nat → List Nat} : JQF s Q Src.none ↔ JQ s Q := by
  constructor
  · intro h
    exact ⟨h.lock, h.qs.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun i hi => hi.elim id False.elim), h.cpu, h.off, h.one, h.ctx⟩
  · intro h
    exact ⟨h.lock, h.qs.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i hi => Or.inl hi),
      h.cpu, h.off, h.one, h.ctx,
      ⟨fun _ _ hh => hh, fun _ _ _ hh => hh.elim, fun _ _ hh => hh.elim⟩⟩

/-- Staleness of the others, and the source's, is theirs. -/
theorem staleF_upd {k : Fin n} {c' : Cpu} (hk : ∀ i, stale (s.cpu k) i → stale c' i) (i : Nat) :
    St s.cpu F i → St (upd s.cpu k c') F i := by
  rintro (⟨c, hc⟩ | hF)
  · by_cases hck : c = k
    · subst hck; exact Or.inl ⟨c, by simp only [upd_same]; exact hk i hc⟩
    · exact Or.inl ⟨c, by simp only [upd_ne _ _ _ _ hck]; exact hc⟩
  · exact Or.inr hF

/-- Two CPUs inside lock sections are at different FIFOs. -/
theorem JQF.cr_ne {Q : Nat → List Nat} (h : JQF s Q F) {c k : Fin n} (hck : c ≠ k) {i i' : Nat}
    (hc : crIdx (s.cpu c) i) (hk : crIdx (s.cpu k) i') : i ≠ i' := by
  obtain ⟨hci, j, hj, rfl⟩ := hc
  obtain ⟨hki, j', hj', rfl⟩ := hk
  intro e
  exact hck (h.lock.mutex c k hci hki (idx_inj hj hj' e).1)

/-- The source has left no tail behind in a queue a CPU is inside. -/
theorem JQF.nofs {Q : Nat → List Nat} (h : JQF s Q F) {c : Fin n} {i : Nat}
    (hc : crIdx (s.cpu c) i) : ¬ F.stale i := by
  obtain ⟨hci, j, hj, rfl⟩ := hc
  intro hF
  have h1 := h.fl.2.1 _ j hj hF
  rw [← (h.lock.2.1 c).2.2 hci] at h1
  exact h.fl.1 c (holding_of_inCrit hci) h1

/-- The source's clauses after a step that leaves the lock words
alone and keeps the stepping CPU's ticket. -/
theorem FLock.local (h : FLock s F) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (ho : ∀ q, g' "lk_owner" q = s.g "lk_owner" q) (hn : ∀ q, g' "lk_next" q = s.g "lk_next" q)
    (hhold : holding c' → holding (s.cpu k) ∧ ltk c' = ltk (s.cpu k) ∧ lq c' = lq (s.cpu k)) :
    FLock ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) F := by
  obtain ⟨f1, f2, f3⟩ := h
  refine ⟨fun c hc => ?_, fun q j hj hF => ?_, fun q t ht => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc
      rw [htk, hqq]; exact f1 c hk
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact f1 c hc
  · show F.held q (g' "lk_owner" q); rw [ho]; exact f2 q j hj hF
  · show t < g' "lk_next" q; rw [hn]; exact f3 q t ht

/-- Taking a ticket: the source holds none that has not been issued. -/
theorem FLock.take (h : FLock s F) (k : Fin n) (c' : Cpu) (ctx' : Nat → Ctxt)
    (q : Nat) (hq' : lq c' = q) (htk : ltk c' = s.g "lk_next" q) :
    FLock ({ g := s.g.set "lk_next" q (s.g "lk_next" q + 1),
             cpu := upd s.cpu k c', ctx := ctx' } : Sys n) F := by
  subst hq'
  obtain ⟨f1, f2, f3⟩ := h
  refine ⟨fun c hc => ?_, fun q j hj hF => ?_, fun q t ht => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc ⊢
      intro hh; have := f3 _ _ hh; omega
    · simp only [upd_ne _ _ _ _ hck] at hc ⊢; exact f1 c hc
  · simpa [Store.set_def] using f2 q j hj hF
  · have := f3 q t ht
    by_cases e : q = lq c'
    · subst e; simp [Store.set_def]; omega
    · simpa [Store.set_def, e] using this

/-- Serving the next ticket: the source was not inside that queue. -/
theorem FLock.serve (h : FLock s F) (hl : LockInv s) (k : Fin n) (c' : Cpu) (ctx' : Nat → Ctxt)
    (q : Nat) (hq' : lq (s.cpu k) = q) (hc : inCrit (s.cpu k)) (hnh : ¬ holding c') :
    FLock ({ g := s.g.set "lk_owner" q (s.g "lk_owner" q + 1),
             cpu := upd s.cpu k c', ctx := ctx' } : Sys n) F := by
  subst hq'
  obtain ⟨f1, f2, f3⟩ := h
  have hkc : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k)) := (hl.2.1 k).2.2 hc
  refine ⟨fun c hc1 => ?_, fun q j hj hF => ?_, fun q t ht => ?_⟩
  · by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc1; exact absurd hc1 hnh
    · simp only [upd_ne _ _ _ _ hck] at hc1 ⊢; exact f1 c hc1
  · have h1 := f2 q j hj hF
    by_cases e : q = lq (s.cpu k)
    · subst e; rw [← hkc] at h1; exact absurd h1 (f1 k (holding_of_inCrit hc))
    · simpa [Store.set_def, e] using h1
  · simpa [Store.set_def] using f3 q t ht

set_option hygiene false in
/-- The source's clauses after a step that leaves the lock words alone. -/
macro "fl_same " hp:ident : tactic =>
  `(tactic| (refine h.fl.local k _ _ _ (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def]) ?_
             simp [holding, lq, ltk, $hp:ident, upd_apply]))

/-! ## Steps that leave the queue words alone -/

/-- A step of CPU `k` alone that writes no queue word and keeps `k`'s
ticket, staleness and FIFO witness. -/
theorem JQF.local {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (c' : Cpu) (g' : Store)
    (ctx' : Nat → Ctxt) (hg : Jsame s.g g') (hctx : ∀ t, ¬ jreg (ctx' t).pc)
    (hlk : LockCpu (s.g "lk_owner" (lq c')) (s.g "lk_next" (lq c')) c')
    (hhold : holding c' → holding (s.cpu k) ∧ ltk c' = ltk (s.cpu k) ∧ lq c' = lq (s.cpu k))
    (hstale : ∀ i, stale (s.cpu k) i → stale c' i)
    (hpop : ∀ τ, popped c' τ → popped (s.cpu k) τ)
    (hcpu : QC g' Q c') :
    JQF ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) Q F where
  lock := h.lock.local k c' g' ctx' hg.own hg.nxt hlk hhold
  qs := h.qs.congr hg.head hg.next hg.tail (staleF_upd hstale)
  fl := h.fl.local k c' g' ctx' hg.own hg.nxt hhold
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hcpu
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).congr (fun i _ => hg.head i) (fun i _ => hg.tail i) (fun _ _ => rfl)
        (fun hp => by rw [hg.next]; exact (h.cpu c).nx0 hp) (fun _ => hg.next _)
  off := fun c τ hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact h.off c τ (hpop τ hc)
    · simp only [upd_ne _ _ _ _ hck] at hc; exact h.off c τ hc
  one := fun c c'' τ h1 h2 => by
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact h.one _ _ τ (hpop τ h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact h.one _ _ τ h1 (hpop τ h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.one _ _ τ h1 h2
  ctx := hctx

/-- A step from outside the enqueues and the pick to outside them. -/
theorem JQF.frame {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (c' : Cpu) (g' : Store)
    (ctx' : Nat → Ctxt) (hg : Jsame s.g g') (hctx : ∀ t, ¬ jreg (ctx' t).pc)
    (hk : ¬ jreg (s.cpu k).pc) (hk' : ¬ jreg c'.pc) :
    JQF ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) Q F :=
  h.local k c' g' ctx' hg hctx (LockCpu.of_out hk') (fun hh => absurd (jreg_of_holding hh) hk')
    (fun _ hs => absurd (jreg_of_stale hs) hk) (fun _ hp => absurd (jreg_of_popped hp) hk')
    (QC.of_out hk')

/-! ## How a step changes the witness -/

/-! ## The enqueue's and the pick's own steps -/

set_option hygiene false in
/-- After the step is computed: the witness is unchanged and the
step is local to `k`. -/
macro "jf_rest " hp:ident : tactic =>
  `(tactic| (refine ⟨Q, ?_, by simp [Qrel, $hp:ident]⟩
             refine JQF.local h k _ _ _ ?_ h.ctx ?_ ?_ ?_ ?_ ?_
             · first
               | exact Jsame.same
               | (constructor <;> intro _ <;> simp [Store.set_def]; done)
               | (constructor <;> intro _ <;> split <;> simp [Store.set_def])
             · lk2_k $hp
             · simp [holding, lq, ltk, $hp:ident, upd_apply]
             · intro i; simp [stale, $hp:ident, upd_apply]
             · intro τ; simp [popped, $hp:ident, upd_apply] <;> omega
             · qc2_k $hp))

set_option hygiene false in
/-- A step inside an enqueue or the pick that writes no queue word. -/
macro "jf_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             jf_rest $hp))

set_option hygiene false in
/-- A branch, one way: `hc` decides its condition. -/
macro "jf_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true]
             jf_rest $hp))

set_option hygiene false in
/-- A branch on a conjunction, one way (the scan's test, since Linear
PEB-726; scheduler/whole3_j.lean's `j2_branch2`). -/
macro "jf_branch2 " hp:ident hc:ident hw:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, $hw:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true,
                        Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, and_true, and_false,
                        true_and, false_and]
             jf_rest $hp))

/-! ## The steps that write a queue word -/

theorem JQF.mk2 {Q Q' : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (c' : Cpu) (g' : Store)
    (hlock : LockInv ({ g := g', cpu := upd s.cpu k c', ctx := s.ctx } : Sys n))
    (hqs : QS g' Q' (St (upd s.cpu k c') F))
    (hoth : ∀ c, c ≠ k → QC g' Q' (s.cpu c))
    (hk : QC g' Q' c')
    (hoff : ∀ c τ, c ≠ k → popped (s.cpu c) τ → ∀ i, τ ∉ Q' i)
    (hpk : ∀ τ, popped c' τ → (∀ i, τ ∉ Q' i) ∧ ∀ c, c ≠ k → ¬ popped (s.cpu c) τ)
    (hfl : FLock ({ g := g', cpu := upd s.cpu k c', ctx := s.ctx } : Sys n) F) :
    JQF ({ g := g', cpu := upd s.cpu k c', ctx := s.ctx } : Sys n) Q' F where
  lock := hlock
  qs := hqs
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hk
    · simp only [upd_ne _ _ _ _ hck]; exact hoth c hck
  off := fun c τ hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact (hpk τ hc).1
    · simp only [upd_ne _ _ _ _ hck] at hc; exact hoff c τ hck hc
  one := fun c c'' τ h1 h2 => by
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact absurd h2 ((hpk τ h1).2 c'' hck')
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact absurd h1 ((hpk τ h2).2 c hck)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.one _ _ τ h1 h2
  ctx := h.ctx
  fl := hfl

/-- A found head is on its FIFO. -/
theorem JQF.found_mem {Q : Nat → List Nat} (h : JQF s Q F) {c : Fin n} (hf : found s.g (s.cpu c)) :
    (s.cpu c).l "next" ∈ Q ((s.cpu c).l "pi") := by
  obtain ⟨L, hL⟩ := h.qs.head_ne (i := (s.cpu c).l "pi") (by rw [hf.2.2.2.2]; exact hf.1)
  rw [hL, hf.2.2.2.2]; exact List.mem_cons_self

/-- Taking a ticket: the fetch-add on `lk_next`. -/
theorem JQF.takeStep {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 215 ∨ (s.cpu k).pc = 130) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  rcases hp with hp | hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨Q, JQF.mk2 h k _ _ ?_ ?_ ?_ ?_ (fun c τ _ hc => h.off c τ hc) ?_ ?_, by simp [Qrel, hp]⟩
    · exact h.lock.take k _ s.ctx _ (by simp [lq, upd_apply]) (by simp [freshSv]) (by simp [inCrit])
        (by simp [ltk, upd_apply])
    · exact h.qs.congr (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (staleF_upd (fun i hs => by simp [stale, hp] at hs))
    · exact fun c _ => (h.cpu c).lockw (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    · qc2_k hp
    · intro τ hc; simp [popped] at hc
    · exact h.fl.take k _ s.ctx _ (by simp [lq, upd_apply]) (by simp [ltk, upd_apply]) )

/-- Serving the next ticket: the fetch-add on `lk_owner`. -/
theorem JQF.serveStep {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 235 ∨ (s.cpu k).pc = 158) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  rcases hp with hp | hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨Q, JQF.mk2 h k _ _ ?_ ?_ ?_ ?_ (fun c τ _ hc => h.off c τ hc) ?_ ?_, by simp [Qrel, hp]⟩
    · exact h.lock.serve k _ s.ctx _ (by simp [lq, hp]) (by simp [inCrit, hp]) (by simp [holding])
    · exact h.qs.congr (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (staleF_upd (fun i hs => by simp [stale, hp] at hs))
    · exact fun c _ => (h.cpu c).lockw (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    · qc2_k hp
    · intro τ hc; simp [popped] at hc
    · exact h.fl.serve h.lock k _ s.ctx _ (by simp [lq, hp]) (by simp [inCrit, hp]) (by simp [holding]) )

/-- `qnext[et] = THREAD_NONE`: the insert's first store. -/
theorem JQF.link0Step {Q : Nat → List Nat} (h : JQF s Q F) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 96 ∨ (s.cpu k).pc = 222) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  have hfk := hf k (by unfold siteWin; omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨Q, JQF.mk2 h k _ _ ?_ ?_ ?_ ?_ (fun c τ _ hc => h.off c τ hc) ?_ ?_, by simp [Qrel, hp]⟩
    · lk2_same hp
    · exact (h.qs.link0 hfk.2.1).congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (staleF_upd (fun i hs => by simp [stale, hp] at hs))
    · intro c hck
      refine (h.cpu c).congr (fun _ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
        (fun _ _ => rfl) (fun hp' => ?_) (fun hp' => ?_)
      · have := (h.cpu c).nx0 hp'
        by_cases e : (s.cpu c).l "et" = (s.cpu k).l "et" <;> simp [Store.set_def, e, this]
      · have hm := h.found_mem ((h.cpu c).fnd (Or.inr (Or.inr hp')))
        have hne : (s.cpu c).l "next" ≠ (s.cpu k).l "et" := fun e => hfk.2.1 _ (e ▸ hm)
        simp [Store.set_def, hne]
    · qc2_k hp
    · intro τ hc; simp [popped] at hc
    · fl_same hp )

/-- `qhead[ei] = et`: the insert into an empty FIFO. -/
theorem JQF.headStep {Q : Nat → List Nat} (h : JQF s Q F) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 226) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  have hfk := hf k (by unfold siteWin; omega)
  have hq := h.cpu k
  have hcr := hq.cr_ei (by omega)
  have hd0 := hq.hd0 (by omega)
  have hn0 := hq.nx0 (by omega)
  have hQe : Q ((s.cpu k).l "ei") = [] := h.qs.head_zero hd0
  have hrel : ∀ τ, onQ (upd Q ((s.cpu k).l "ei") [(s.cpu k).l "et"]) τ ↔
      (onQ Q τ ∨ τ = (s.cpu k).l "et") := by
    intro τ; constructor
    · rintro ⟨i, hi⟩
      by_cases e : i = (s.cpu k).l "ei"
      · subst e; rw [upd_same] at hi; exact Or.inr (by simpa using hi)
      · rw [upd_ne _ _ _ _ e] at hi; exact Or.inl ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | e)
      · have hne : i ≠ (s.cpu k).l "ei" := fun e => by rw [e, hQe] at hi; simp at hi
        exact ⟨i, by rw [upd_ne _ _ _ _ hne]; exact hi⟩
      · exact ⟨(s.cpu k).l "ei", by rw [upd_same, e]; simp⟩
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨upd Q ((s.cpu k).l "ei") [(s.cpu k).l "et"], JQF.mk2 h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      by simp [Qrel, hp]; exact hrel⟩
    · lk2_same hp
    · refine (h.qs.headStore hn0 hfk.1 hfk.2.1).congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
      rintro i (hst | rfl)
      · exact staleF_upd (fun i hs => by simp [stale, hp] at hs) i hst
      · exact Or.inl ⟨k, by simp [stale, upd_same]⟩
    · intro c hck
      refine (h.cpu c).congr (fun i hi => ?_) (fun _ _ => by simp [Store.set_def])
        (fun i hi => upd_ne _ _ _ _ (h.cr_ne hck hi hcr))
        (fun hp' => by simpa [Store.set_def] using (h.cpu c).nx0 hp') (fun _ => by simp [Store.set_def])
      have := h.cr_ne hck hi hcr
      simp [Store.set_def, this]
    · qc2_k hp
    · intro c τ hck hc i
      by_cases e : i = (s.cpu k).l "ei"
      · subst e; rw [upd_same]
        intro hm
        have e2 : τ = (s.cpu k).l "et" := by simpa using hm
        exact hfk.2.2 c (e2 ▸ hc)
      · rw [upd_ne _ _ _ _ e]; exact h.off c τ hc i
    · intro τ hc; simp [popped] at hc
    · fl_same hp )

/-- `qnext[el] = et`: the insert at the tail of a non-empty FIFO. -/
theorem JQF.tailLinkStep {Q : Nat → List Nat} (h : JQF s Q F) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  have hfk := hf k (by unfold siteWin; omega)
  have hq := h.cpu k
  have hcr := hq.cr_ei (by omega)
  have hdN := hq.hdN (by omega)
  have hn0 := hq.nx0 (by omega)
  obtain ⟨L, hL⟩ := h.qs.head_ne hdN
  obtain ⟨a, ha⟩ := getLast?_of_ne_nil (L := Q ((s.cpu k).l "ei")) (by rw [hL]; simp)
  have hns : ¬ St s.cpu F ((s.cpu k).l "ei") := by
    rintro (⟨c, hc⟩ | hF)
    · by_cases hck : c = k
      · subst hck; unfold stale at hc; omega
      · have hcc := (h.cpu c).cr_ei (by unfold stale at hc; omega)
        rw [hc.1] at hcc
        exact h.cr_ne hck hcc hcr rfl
    · exact h.nofs hcr hF
  have hel : (s.cpu k).l "el" = a := by rw [hq.el (by omega)]; exact h.qs.tail _ a ha hns
  have ham : a ∈ Q ((s.cpu k).l "ei") := mem_of_getLast? ha
  have hrel : ∀ τ, onQ (upd Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"])) τ ↔
      (onQ Q τ ∨ τ = (s.cpu k).l "et") := by
    intro τ; constructor
    · rintro ⟨i, hi⟩
      by_cases e : i = (s.cpu k).l "ei"
      · subst e; rw [upd_same] at hi
        rcases List.mem_append.1 hi with hi | hi
        · exact Or.inl ⟨_, hi⟩
        · exact Or.inr (by simpa using hi)
      · rw [upd_ne _ _ _ _ e] at hi; exact Or.inl ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | e)
      · by_cases e : i = (s.cpu k).l "ei"
        · subst e; exact ⟨_, by rw [upd_same]; exact List.mem_append.2 (Or.inl hi)⟩
        · exact ⟨i, by rw [upd_ne _ _ _ _ e]; exact hi⟩
      · exact ⟨(s.cpu k).l "ei", by rw [upd_same, e]; simp⟩
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    rw [hel]
    refine ⟨upd Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]),
      JQF.mk2 h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_, by simp [Qrel, hp]; exact hrel⟩
    · lk2_same hp
    · refine (h.qs.tailLink ha hn0 hfk.1 hfk.2.1).congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
      rintro i (hst | rfl)
      · exact staleF_upd (fun i hs => by simp [stale, hp] at hs) i hst
      · exact Or.inl ⟨k, by simp [stale, upd_same]⟩
    · intro c hck
      refine (h.cpu c).congr (fun _ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
        (fun i hi => upd_ne _ _ _ _ (h.cr_ne hck hi hcr)) (fun hp' => ?_) (fun hp' => ?_)
      · have hne : (s.cpu c).l "et" ≠ a := fun e =>
          (hf c (by unfold siteWin; omega)).2.1 _ (e ▸ ham)
        simpa [Store.set_def, hne] using (h.cpu c).nx0 hp'
      · have hfc := (h.cpu c).fnd (Or.inr (Or.inr hp'))
        have hm := h.found_mem hfc
        have hne : (s.cpu c).l "next" ≠ a := fun e =>
          h.cr_ne hck (hfc.cr (by omega)) hcr (h.qs.disj _ _ _ hm (e ▸ ham))
        simp [Store.set_def, hne]
    · clear hrel hel hns ham ha hL hn0 hdN hcr hfk hf hq
      qc2_k hp
    · intro c τ hck hc i
      by_cases e : i = (s.cpu k).l "ei"
      · subst e; rw [upd_same]
        intro hm
        rcases List.mem_append.1 hm with hm | hm
        · exact h.off c τ hc _ hm
        · have e2 : τ = (s.cpu k).l "et" := by simpa using hm
          exact hfk.2.2 c (e2 ▸ hc)
      · rw [upd_ne _ _ _ _ e]; exact h.off c τ hc i
    · intro τ hc; simp [popped] at hc
    · fl_same hp )

/-- `qtail[ei] = et`: the insert's last store. -/
theorem JQF.tailStep {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 105 ∨ (s.cpu k).pc = 231) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  have hq := h.cpu k
  have hcr := hq.cr_ei (by omega)
  have hlast := hq.last (by omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨Q, JQF.mk2 h k _ _ ?_ ?_ ?_ ?_ (fun c τ _ hc => h.off c τ hc) ?_ ?_, by simp [Qrel, hp]⟩
    · lk2_same hp
    · refine h.qs.tailStore hlast ?_
      rintro j hj (⟨c, hc⟩ | hF)
      · by_cases hck : c = k
        · subst hck; exact absurd hc.1 (Ne.symm hj)
        · exact Or.inl ⟨c, by simp only [upd_ne _ _ _ _ hck]; exact hc⟩
      · exact Or.inr hF
    · intro c hck
      refine (h.cpu c).congr (fun _ _ => by simp [Store.set_def]) (fun i hi => ?_)
        (fun _ _ => rfl) (fun hp' => by simpa [Store.set_def] using (h.cpu c).nx0 hp')
        (fun _ => by simp [Store.set_def])
      have := h.cr_ne hck hi hcr
      simp [Store.set_def, this]
    · qc2_k hp
    · intro τ hc; simp [popped] at hc
    · fl_same hp )

/-- `qhead[pi] = nx`: the pop. -/
theorem JQF.popStep {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 149) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  have hq := h.cpu k
  have hfn := hq.fnd (Or.inr (Or.inr hp))
  have hcr := hfn.cr (by omega)
  have hnx := hq.nx hp
  have hm := h.found_mem hfn
  obtain ⟨L, hL⟩ := h.qs.head_ne (i := (s.cpu k).l "pi") (by rw [hfn.2.2.2.2]; exact hfn.1)
  rw [hfn.2.2.2.2] at hL
  have hnd := h.qs.nodup ((s.cpu k).l "pi")
  rw [hL] at hnd
  have hnL : (s.cpu k).l "next" ∉ L := (List.nodup_cons.1 hnd).1
  have hrel : ∀ τ, onQ (upd Q ((s.cpu k).l "pi") (Q ((s.cpu k).l "pi")).tail) τ ↔
      (onQ Q τ ∧ τ ≠ (s.cpu k).l "next") := by
    intro τ; constructor
    · rintro ⟨i, hi⟩
      by_cases e : i = (s.cpu k).l "pi"
      · subst e; rw [upd_same, hL] at hi
        exact ⟨⟨_, by rw [hL]; exact List.mem_cons_of_mem _ hi⟩, fun e => hnL (e ▸ hi)⟩
      · rw [upd_ne _ _ _ _ e] at hi
        exact ⟨⟨i, hi⟩, fun e2 => e (h.qs.disj _ _ _ hi (e2 ▸ hm))⟩
    · rintro ⟨⟨i, hi⟩, hne⟩
      by_cases e : i = (s.cpu k).l "pi"
      · subst e; rw [hL] at hi
        rcases List.mem_cons.1 hi with e2 | hi
        · exact absurd e2 hne
        · exact ⟨_, by rw [upd_same, hL]; exact hi⟩
      · exact ⟨i, by rw [upd_ne _ _ _ _ e]; exact hi⟩
  step_simp hp prog_eq with [progL]
  rw [hnx]
  refine ⟨upd Q ((s.cpu k).l "pi") (Q ((s.cpu k).l "pi")).tail, JQF.mk2 h k _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    by simp [Qrel, hp]; exact hrel⟩
  · lk2_same hp
  · exact (h.qs.pop hfn.2.2.2.2 hfn.1).congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (staleF_upd (fun i hs => by simp [stale, hp] at hs))
  · intro c hck
    refine (h.cpu c).congr (fun i hi => ?_) (fun _ _ => by simp [Store.set_def])
      (fun i hi => upd_ne _ _ _ _ (h.cr_ne hck hi hcr))
      (fun hp' => by simpa [Store.set_def] using (h.cpu c).nx0 hp') (fun _ => by simp [Store.set_def])
    have := h.cr_ne hck hi hcr
    simp [Store.set_def, this]
  · qc2_k hp
  · intro c τ hck hc i
    by_cases e : i = (s.cpu k).l "pi"
    · subst e; rw [upd_same]; exact fun hmt => h.off c τ hc _ (List.mem_of_mem_tail hmt)
    · rw [upd_ne _ _ _ _ e]; exact h.off c τ hc i
  · intro τ hc
    have e : τ = (s.cpu k).l "next" := by simp [popped] at hc; exact hc.1.symm
    subst e
    refine ⟨fun i => ?_, fun c hck hpc => h.off c _ hpc _ hm⟩
    by_cases e : i = (s.cpu k).l "pi"
    · subst e; rw [upd_same, hL]; exact hnL
    · rw [upd_ne _ _ _ _ e]; exact fun hi => e (h.qs.disj _ _ _ hi hm)
  · fl_same hp

/-! ## The loop's own steps -/

/-- The switch: the saved context resumes after it, outside the
enqueues and the pick, and so does the one switched to. -/
theorem JQF.switchStep {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 192) : ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  step_simp hp prog_eq with [progL]
  have hc' : ∀ t, ¬ jreg (upd s.ctx ((s.cpu k).l "cur") { pc := 192 + 1, l := (s.cpu k).l } t).pc := by
    intro t
    by_cases e : t = (s.cpu k).l "cur"
    · rw [e]; simp [jreg]
    · simp only [upd_ne _ _ _ _ e]; exact h.ctx t
  refine ⟨Q, ?_, by simp [Qrel, hp]⟩
  exact JQF.frame h k _ _ _ Jsame.same hc' (by simp [jreg, hp]) (hc' _)

/-- A context prepared at ENTRY. -/
theorem JQF.ctxinitStep {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 28) : ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  step_simp hp prog_eq with [progL]
  have hc' : ∀ t, ¬ jreg (upd s.ctx ((s.cpu k).l "t") { pc := 193, l := (s.cpu k).l } t).pc := by
    intro t
    by_cases e : t = (s.cpu k).l "t"
    · rw [e]; simp [jreg]
    · simp only [upd_ne _ _ _ _ e]; exact h.ctx t
  refine ⟨Q, ?_, by simp [Qrel, hp]⟩
  exact JQF.frame h k _ _ _ Jsame.same hc' (by simp [jreg, hp]) (by simp [jreg])

set_option hygiene false in
/-- After a step outside the enqueues and the pick is computed. -/
macro "jf_out_rest " hp:ident : tactic =>
  `(tactic| (refine ⟨Q, ?_, by simp [Qrel, $hp:ident]⟩
             refine JQF.frame h k _ _ _ ?_ h.ctx (by simp [jreg, $hp:ident]) (by simp [jreg])
             first
             | exact Jsame.same
             | (constructor <;> intro _ <;> simp [Store.set_def]; done)
             | (constructor <;> intro _ <;> split <;> simp [Store.set_def])))

set_option hygiene false in
macro "jf_out " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             jf_out_rest $hp))

set_option hygiene false in
macro "jf_outb " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true]
             jf_out_rest $hp))

set_option hygiene false in
/-- The same for a test of two facts (the drain's loop test, and its
test for another pass). -/
macro "jf_outb2 " hp:ident hc:ident hb:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, $hb:ident, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                        beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true,
                        Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
                        Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
                        true_or, or_true, false_or, or_false, true_and, and_true]
             jf_out_rest $hp))

/-! ## The step theorem, by window -/

set_option maxHeartbeats 4000000 in
/-- The arrival's enqueue. -/
theorem JQF_step_A {Q : Nat → List Nat} (h : JQF s Q F) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hr : 32 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 61) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 32 .. 62 with hp
  · omega
  · jf_local hp   -- 32
  · by_cases hc : v < 4   -- 33
    · jf_branch hp hc
    · jf_branch hp hc
  · by_cases hc : v < 2   -- 34
    · jf_branch hp hc
    · jf_branch hp hc
  · by_cases hc : (s.cpu k).l "pin" = 1   -- 35
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 36
  · jf_local hp   -- 37
  · jf_local hp   -- 38
  · jf_local hp   -- 39
  · exact h.takeStep k v (Or.inl hp)   -- 40
  · jf_local hp   -- 41
  · by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"   -- 42
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 43
  · jf_local hp   -- 44
  · jf_local hp   -- 45
  · jf_local hp   -- 46
  · exact h.link0Step hf k v (Or.inl hp)   -- 47
  · jf_local hp   -- 48
  · by_cases hc : (s.cpu k).l "eh" = 0   -- 49
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 50
  · exact h.headStep hf k v (Or.inl hp)   -- 51
  · jf_local hp   -- 52
  · jf_local hp   -- 53
  · jf_local hp   -- 54
  · exact h.tailLinkStep hf k v (Or.inl hp)   -- 55
  · exact h.tailStep k v (Or.inl hp)   -- 56
  · jf_local hp   -- 57
  · jf_local hp   -- 58
  · jf_local hp   -- 59
  · exact h.serveStep k v (Or.inl hp)   -- 60
  · jf_local hp   -- 61
  · omega

set_option maxHeartbeats 4000000 in
/-- The drain's enqueue. -/
theorem JQF_step_B {Q : Nat → List Nat} (h : JQF s Q F) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hr : 81 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 110) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 81 .. 111 with hp
  · omega
  · jf_local hp   -- 81
  · by_cases hc : v < 4   -- 82
    · jf_branch hp hc
    · jf_branch hp hc
  · by_cases hc : v < 2   -- 83
    · jf_branch hp hc
    · jf_branch hp hc
  · by_cases hc : (s.cpu k).l "pin" = 1   -- 84
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 85
  · jf_local hp   -- 86
  · jf_local hp   -- 87
  · jf_local hp   -- 88
  · exact h.takeStep k v (Or.inr (Or.inl hp))   -- 89
  · jf_local hp   -- 90
  · by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"   -- 91
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 92
  · jf_local hp   -- 93
  · jf_local hp   -- 94
  · jf_local hp   -- 95
  · exact h.link0Step hf k v (Or.inr (Or.inl hp))   -- 96
  · jf_local hp   -- 97
  · by_cases hc : (s.cpu k).l "eh" = 0   -- 98
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 99
  · exact h.headStep hf k v (Or.inr (Or.inl hp))   -- 100
  · jf_local hp   -- 101
  · jf_local hp   -- 102
  · jf_local hp   -- 103
  · exact h.tailLinkStep hf k v (Or.inr (Or.inl hp))   -- 104
  · exact h.tailStep k v (Or.inr (Or.inl hp))   -- 105
  · jf_local hp   -- 106
  · jf_local hp   -- 107
  · jf_local hp   -- 108
  · exact h.serveStep k v (Or.inr (Or.inl hp))   -- 109
  · jf_local hp   -- 110
  · omega

set_option maxHeartbeats 4000000 in
/-- The pick. -/
theorem JQF_step_P {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hr : 130 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 158) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 130 .. 159 with hp
  · omega
  · exact h.takeStep k v (Or.inr (Or.inr (Or.inr (hp))))   -- 130
  · jf_local hp   -- 131
  · by_cases hc : (s.cpu k).l "ps" = (s.cpu k).l "pk"   -- 132
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 133
  · jf_local hp   -- 134
  · jf_local hp   -- 135
  · jf_local hp   -- 136
  · jf_local hp   -- 137
  · by_cases hc : (s.cpu k).l "pp" < 4   -- 138
    · by_cases hw : (s.cpu k).l "pp" < (s.cpu k).l "lw" + 1
      · jf_branch2 hp hc hw
      · jf_branch2 hp hc hw
    · jf_branch hp hc
  · jf_local hp   -- 139
  · jf_local hp   -- 140
  · by_cases hc : (s.cpu k).l "next" = 0   -- 141
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 142
  · jf_local hp   -- 143
  · jf_local hp   -- 144
  · jf_local hp   -- 145
  · jf_local hp   -- 146
  · by_cases hc : (s.cpu k).l "next" = 0   -- 147
    · jf_branch hp hc
    · obtain ⟨_, hf2, hf3, hf4, hf5⟩ :=
        (((h.cpu k).scan (by omega)).resolve_right (fun hz => by have := hz.1; omega)).resolve_left hc
      jf_branch hp hc
  · jf_local hp   -- 148
  · exact h.popStep k v hp   -- 149
  · by_cases hc : (s.cpu k).l "nx" = 0   -- 150
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 151
  · jf_local hp   -- 152
  · jf_local hp   -- 153
  · jf_local hp   -- 154
  · by_cases hc : (s.cpu k).l "next" = 0   -- 155
    · jf_branch hp hc
    · jf_branch hp hc
  · by_cases hc : s.g "state" ((s.cpu k).l "next") = 2   -- 156
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 157
  · exact h.serveStep k v (Or.inr (Or.inr (Or.inr (hp))))   -- 158
  · omega

set_option maxHeartbeats 4000000 in
/-- The yielder's enqueue. -/
theorem JQF_step_C {Q : Nat → List Nat} (h : JQF s Q F) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hr : 207 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 236) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 207 .. 237 with hp
  · omega
  · jf_local hp   -- 207
  · by_cases hc : v < 4   -- 208
    · jf_branch hp hc
    · jf_branch hp hc
  · by_cases hc : v < 2   -- 209
    · jf_branch hp hc
    · jf_branch hp hc
  · by_cases hc : (s.cpu k).l "pin" = 1   -- 210
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 211
  · jf_local hp   -- 212
  · jf_local hp   -- 213
  · jf_local hp   -- 214
  · exact h.takeStep k v (Or.inr (Or.inr (Or.inl hp)))   -- 215
  · jf_local hp   -- 216
  · by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"   -- 217
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 218
  · jf_local hp   -- 219
  · jf_local hp   -- 220
  · jf_local hp   -- 221
  · exact h.link0Step hf k v (Or.inr (Or.inr (hp)))   -- 222
  · jf_local hp   -- 223
  · by_cases hc : (s.cpu k).l "eh" = 0   -- 224
    · jf_branch hp hc
    · jf_branch hp hc
  · jf_local hp   -- 225
  · exact h.headStep hf k v (Or.inr (Or.inr (hp)))   -- 226
  · jf_local hp   -- 227
  · jf_local hp   -- 228
  · jf_local hp   -- 229
  · exact h.tailLinkStep hf k v (Or.inr (Or.inr (hp)))   -- 230
  · exact h.tailStep k v (Or.inr (Or.inr (hp)))   -- 231
  · jf_local hp   -- 232
  · jf_local hp   -- 233
  · jf_local hp   -- 234
  · exact h.serveStep k v (Or.inr (Or.inr (Or.inl hp)))   -- 235
  · jf_local hp   -- 236
  · omega

set_option maxHeartbeats 4000000 in
/-- Outside the enqueues and the pick: the loop's own code and the wake list's. -/
theorem JQF_step_o1 {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hr : 0 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 31) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 0 .. 32 with hp
  · omega
  · jf_out hp   -- 0
  · jf_out hp   -- 1
  · jf_out hp   -- 2
  · jf_out hp   -- 3
  · jf_out hp   -- 4
  · jf_out hp   -- 5
  · jf_out hp   -- 6
  · jf_out hp   -- 7
  · jf_out hp   -- 8
  · by_cases hc : (s.cpu k).l "op" = 1   -- 9
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 10
  · by_cases hc : (s.cpu k).l "self" = (s.cpu k).l "idl"   -- 11
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 12
  · jf_out hp   -- 13
  · jf_out hp   -- 14
  · jf_out hp   -- 15
  · jf_out hp   -- 16
  · jf_out hp   -- 17
  · jf_out hp   -- 18
  · jf_out hp   -- 19
  · jf_out hp   -- 20
  · jf_out hp   -- 21
  · by_cases hc : (s.cpu k).l "more" = 1   -- 22
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 23
  · jf_out hp   -- 24
  · by_cases hc : s.g "state" ((s.cpu k).l "t") = 0   -- 25
    · jf_outb hp hc
    · jf_outb hp hc
  · by_cases hc : (s.cpu k).l "old" = 0   -- 26
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 27
  · exact h.ctxinitStep k v hp   -- 28
  · jf_out hp   -- 29
  · jf_out hp   -- 30
  · by_cases hc : (s.cpu k).l "kind" = 0   -- 31
    · jf_outb hp hc
    · jf_outb hp hc
  · omega

set_option maxHeartbeats 4000000 in
theorem JQF_step_o2 {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hr : 62 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 80) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 62 .. 81 with hp
  · omega
  · jf_out hp   -- 62
  · jf_out hp   -- 63
  · jf_out hp   -- 64
  · jf_out hp   -- 65
  · jf_out hp   -- 66
  · jf_out hp   -- 67
  · jf_out hp   -- 68
  · jf_out hp   -- 69
  · jf_out hp   -- 70
  · by_cases hc : (s.cpu k).l "wr" = 0   -- 71
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 72
  · jf_out hp   -- 73
  · jf_out hp   -- 74
  · jf_out hp   -- 75
  · by_cases hc : (s.cpu k).l "wc" = 0   -- 76
    · jf_outb hp hc
    · by_cases hb : (s.cpu k).l "wi" < 2
      · jf_outb2 hp hc hb
      · jf_outb2 hp hc hb
  · jf_out hp   -- 77
  · by_cases hc : (s.cpu k).l "wn" = 65   -- 78
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 79
  · jf_out hp   -- 80
  · omega

set_option maxHeartbeats 4000000 in
theorem JQF_step_o3 {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hr : 111 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 129) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 111 .. 130 with hp
  · omega
  · jf_out hp   -- 111
  · jf_out hp   -- 112
  · jf_out hp   -- 113
  · jf_out hp   -- 114
  · by_cases hc : (s.cpu k).l "wc" = 0   -- 115
    · by_cases hb : (s.cpu k).l "wr" = 0
      · jf_outb2 hp hc hb
      · jf_outb2 hp hc hb
    · by_cases hb : (s.cpu k).l "wr" = 0
      · jf_outb2 hp hc hb
      · jf_outb2 hp hc hb
  · jf_out hp   -- 116
  · jf_out hp   -- 117
  · jf_out hp   -- 118
  · jf_out hp   -- 119
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- 120
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 121
  · jf_out hp   -- 122
  · jf_out hp   -- 123
  · jf_out hp   -- 124
  · jf_out hp   -- 125
  · jf_out hp   -- 126
  · by_cases hc : (s.cpu k).l "rnd" < (s.cpu k).l "lim"   -- 127
    · jf_outb hp hc
    · jf_outb hp hc
  · by_cases hc : (s.cpu k).l "next" = 0   -- 128
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 129
  · omega

set_option maxHeartbeats 4000000 in
theorem JQF_step_o4 {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hr : 159 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 206) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 159 .. 207 with hp
  · omega
  · jf_out hp   -- 159
  · jf_out hp   -- 160
  · jf_out hp   -- 161
  · by_cases hc : (s.cpu k).l "rnd" = 1   -- 162
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 163
  · jf_out hp   -- 164
  · jf_out hp   -- 165
  · jf_out hp   -- 166
  · jf_out hp   -- 167
  · by_cases hc : (s.cpu k).l "next" = 0   -- 168
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 169
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- 170
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 171
  · jf_out hp   -- 172
  · by_cases hc : (s.cpu k).l "st" = 1   -- 173
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 174
  · jf_out hp   -- 175
  · by_cases hc : (s.cpu k).l "keep" = 1   -- 176
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 177
  · jf_out hp   -- 178
  · jf_out hp   -- 179
  · jf_out hp   -- 180
  · jf_out hp   -- 181
  · jf_out hp   -- 182
  · jf_out hp   -- 183
  · jf_out hp   -- 184
  · jf_out hp   -- 185
  · by_cases hc : (s.cpu k).l "dosw" = 1   -- 186
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 187
  · jf_out hp   -- 188
  · jf_out hp   -- 189
  · jf_out hp   -- 190
  · jf_out hp   -- 191
  · exact h.switchStep k v hp   -- 192
  · by_cases hc : (s.cpu k).l "fresh" = 1   -- 193
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 194
  · jf_out hp   -- 195
  · jf_out hp   -- 196
  · jf_out hp   -- 197
  · jf_out hp   -- 198
  · jf_out hp   -- 199
  · jf_out hp   -- 200
  · jf_out hp   -- 201
  · by_cases hc : (s.cpu k).l "p" = (s.cpu k).l "idl"   -- 202
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 203
  · jf_out hp   -- 204
  · by_cases hc : (s.cpu k).l "pst" = 1   -- 205
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 206
  · omega

set_option maxHeartbeats 4000000 in
theorem JQF_step_o5 {Q : Nat → List Nat} (h : JQF s Q F) (k : Fin n) (v : Nat)
    (hr : 237 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 248) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 237 .. 249 with hp
  · omega
  · jf_out hp   -- 237
  · jf_out hp   -- 238
  · jf_out hp   -- 239
  · jf_out hp   -- 240
  · jf_out hp   -- 241
  · by_cases hc : (s.cpu k).l "lk" = 0   -- 242
    · jf_outb hp hc
    · jf_outb hp hc
  · jf_out hp   -- 243
  · jf_out hp   -- 244
  · jf_out hp   -- 245
  · jf_out hp   -- 246
  · jf_out hp   -- 247
  · jf_out hp   -- 248
  · omega

/-- Every step keeps the queue invariant, given callers that enqueue
only what is on no queue; `Qrel` says what the step did to the
witness. -/
theorem JQF_step {Q : Nat → List Nat} (h : JQF s Q F) (hf : Fresh s Q) (k : Fin n) (v : Nat) :
    ∃ Q', JQF (step prog s k v) Q' F ∧ Qrel s k Q Q' := by
  by_cases h1 : (s.cpu k).pc ≤ 31
  · exact JQF_step_o1 h k v ⟨Nat.zero_le _, h1⟩
  by_cases h2 : (s.cpu k).pc ≤ 61
  · exact JQF_step_A h hf k v ⟨by omega, h2⟩
  by_cases h3 : (s.cpu k).pc ≤ 80
  · exact JQF_step_o2 h k v ⟨by omega, h3⟩
  by_cases h4 : (s.cpu k).pc ≤ 110
  · exact JQF_step_B h hf k v ⟨by omega, h4⟩
  by_cases h5 : (s.cpu k).pc ≤ 129
  · exact JQF_step_o3 h k v ⟨by omega, h5⟩
  by_cases h6 : (s.cpu k).pc ≤ 158
  · exact JQF_step_P h k v ⟨by omega, h6⟩
  by_cases h7 : (s.cpu k).pc ≤ 206
  · exact JQF_step_o4 h k v ⟨by omega, h7⟩
  by_cases h8 : (s.cpu k).pc ≤ 236
  · exact JQF_step_C h hf k v ⟨by omega, h8⟩
  by_cases h9 : (s.cpu k).pc ≤ 248
  · exact JQF_step_o5 h k v ⟨by omega, h9⟩
  have hnone : prog[(s.cpu k).pc]? = none := by
    apply List.getElem?_eq_none; rw [prog_length]; omega
  refine ⟨Q, by simp only [step, hnone]; exact h, ?_⟩
  unfold Qrel
  split
  · omega
  · split
    · omega
    · rfl

/-- The invariant holds initially, of the empty FIFOs. -/
theorem JQF_init (hF : FLock (init n) F) : JQF (init n) (fun _ => []) F where
  lock := ⟨fun _ => Nat.le_refl _, fun c => LockCpu.of_out (by simp [init, jreg]),
    fun c c' _ hc => by simp [init, holding] at hc⟩
  qs := ⟨fun _ => .nil, fun _ => List.nodup_nil, fun _ _ _ hm => by simp at hm,
    fun _ _ hl => by simp at hl⟩
  cpu := fun c => QC.of_out (by simp [init, jreg])
  off := fun _ _ _ _ => by simp
  one := fun c c' τ hc => by simp [init, popped] at hc
  ctx := fun t => by simp [init, jreg]
  fl := hF

/-- **whole3_j.lean's step theorem is the instance with no source.** -/
theorem JQ_step_none {Q : Nat → List Nat} (h : JQ s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  obtain ⟨Q', h', hq⟩ := JQF_step (JQF_none.2 h) hf k v
  exact ⟨Q', JQF_none.1 h', hq⟩

/-- info: 'Scheduler.Whole3.JQF_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms JQF_step

end Scheduler.Whole3
