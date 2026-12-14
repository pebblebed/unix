-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext

/-!
# files/fscontext_umask.lean

A context's umask set (PLAN.md, w2c): `e = fscontext_umask(fc, mask)`,
one exchange of the context's `umask` word, the old value answered,
as Linux's umask(2) is `xchg(&current->fs->umask, mask)`. Emitted
into files/fscontext.c beside the context's other operations
(files/fscontext_gen.lean).

The word is files/fscontext.lean's own: a new context's is 022, a
copy's is its source's, read under the source's lock (so fork and
clone without CLONE_FS inherit it, and exec, which keeps the
context, keeps it); create and mkdir read it with no lock
(files/calls.c, trusted: a load of the word, which no clause reads).

The printer and the concurrent test use the same `umaskS`.
`umask_step` gives its entire effect. The test may call it after
each round on the CPU's own context (abstract pc 205). The lock's
private local `m` is distinct from the argument `mask`.

`inv_reach` includes the exchange. `refines` and `refines_lend`
carry that invariant to the programs with the previous and hand-off
lock bodies respectively. For the previous lock, `fscontext_tso`
carries the SC result to the drained view of every x86-TSO run.
`umask_tso` gives the exchange at that view and excludes a pending
store by another CPU to the same word.
-/

set_option warningAsError true

namespace Files.Fsc
open Model

variable {n : Nat}

/-- One SC step of the emitted body, for arbitrary arguments. Only
the indexed word changes in memory. The caller advances past the
body with the previous value in `e`. -/
theorem umask_step (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 0) :
    (compile umaskS 0).length = 1 ∧ step (compile umaskS 0) s k v =
      { s with g := s.g.set "umask" ((s.cpu k).l "fc") ((s.cpu k).l "mask"),
               cpu := upd s.cpu k { s.cpu k with
                 pc := (s.cpu k).pc + 1
                 l := upd (s.cpu k).l "e" (s.g "umask" ((s.cpu k).l "fc")) } } := by
  refine ⟨rfl, ?_⟩
  have hi : (compile umaskS 0)[(s.cpu k).pc]? =
      some (.xchg "e" (umaskOf (.var "fc")) (.var "mask")) := by rw [hp]; rfl
  rw [step_plain hi rfl]
  rfl

/-- info: 'Files.Fsc.umask_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms umask_step

/-- At the exchange the caller has a share of a live context. -/
theorem Inv.umask_live {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 205) :
    s.g "clive" ((s.cpu k).l "fc") = 1 ∧
    1 ≤ (heldC (s.cpu k)).count ((s.cpu k).l "fc") := by
  have hl := h.loc k
  rw [hl.fcSh (.inr hp)]
  have hn := hl.tabSh (by omega)
  have hc := count_tab (c := s.cpu k) (by omega)
  exact ⟨h.live_of_share (by omega) hl.bTab k hc, hc⟩

/-- info: 'Files.Fsc.Inv.umask_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv.umask_live

/-- An exchange of a context's umask keeps the invariant: no clause
reads the word. -/
theorem Inv_umask {s : Sys n} (h : Inv s) (t x : Nat) :
    Inv { g := s.g.set "umask" t x, cpu := s.cpu, ctx := s.ctx } := by
  have w : ∀ w', w' ≠ "umask" → ∀ i, (s.g.set "umask" t x) w' i = s.g w' i :=
    fun w' hw i => by simp [Store.set_def, hw]
  have wc := w "current" (by decide)
  have wo := w "owner" (by decide)
  have ws := w "slot" (by decide)
  have wr := w "refs" (by decide)
  have wl := w "clive" (by decide)
  have wv := w "vcnt" (by decide)
  have wb := w "box" (by decide)
  refine
    { ids := h.ids
      loc := h.loc
      glob := fun c => ?_
      excl := h.excl
      vcount := fun x hx => by
        simp only [wv]; rw [countBelow_congr _ (fun j _ => ws j)]; exact h.vcount x hx
      ccount := fun t' ht => by simp only [wr, wb]; exact h.ccount t' ht
      boxB := by simp only [wb]; exact h.boxB
      clive1 := fun t' => by simp only [wl]; exact h.clive1 t'
      dead := fun t' h1 h2 h3 => by simp only [wl, wr, ws] at h3 ⊢; exact h.dead t' h1 h2 h3
      nz := fun t' h1 h2 h3 => by
        simp only [wl] at h3
        simp only [full, ws]
        exact h.nz t' h1 h2 h3 }
  have g := h.glob c
  show GlobOK (s.g.set "umask" t x) (s.cpu c)
  exact
    { cur := fun hp => by rw [wc]; exact g.cur hp
      holds := fun hp => by rw [wo]; exact g.holds hp
      flRefs := fun hp => by rw [wr]; exact g.flRefs hp
      fr0 := fun hp hz => by rw [ws]; exact g.fr0 hp hz
      fr1 := fun hp hz => by rw [ws]; exact g.fr1 hp hz
      fl0 := fun hp => by rw [ws]; exact g.fl0 hp
      fl1 := fun hp => by rw [ws]; exact g.fl1 hp
      alT := fun hp => by simp only [wl, wr, ws]; exact g.alT hp
      cpS0 := fun hp => by rw [ws]; exact g.cpS0 hp
      cpS1 := fun hp => by rw [ws]; exact g.cpS1 hp
      cwF := fun hp => by rw [ws]; exact g.cwF hp
      rtF := fun hp => by rw [ws]; exact g.rtF hp
      scF := fun hp => by rw [ws]; exact g.scF hp
      tdTop := fun hp => by simp only [wr, wl]; exact g.tdTop hp
      tdF0 := fun hp => by rw [ws]; exact g.tdF0 hp
      tdZ0 := fun hp => by rw [ws]; exact g.tdZ0 hp
      tdF1 := fun hp => by rw [ws]; exact g.tdF1 hp
      tdZ1 := fun hp => by rw [ws]; exact g.tdZ1 hp }

/-- info: 'Files.Fsc.Inv_umask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Inv_umask

end Files.Fsc
