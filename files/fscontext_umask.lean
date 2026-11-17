-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext

/-!
# files/fscontext_umask.lean

A context's umask set (PLAN.md, w2c): `e = fscontext_umask(fc, m)`,
one exchange of the context's `umask` word, the old value answered,
as Linux's umask(2) is `xchg(&current->fs->umask, mask)`. Emitted
into files/fscontext.c beside the context's other operations
(files/fscontext_gen.lean).

The word is files/fscontext.lean's own: a new context's is 022, a
copy's is its source's, read under the source's lock (so fork and
clone without CLONE_FS inherit it, and exec, which keeps the
context, keeps it); create and mkdir read it with no lock
(files/calls.c, trusted: a load of the word, which no clause reads).

What is proved here, of the program files/fscontext.lean proves its
invariant of: no clause of that invariant reads a context's umask
(`Inv_umask`): an exchange of a umask, by any CPU at any instant,
keeps `Inv`. With `inv_step` that is the invariant of the program
and any number of these exchanges interleaved with it, at every
instant. That is the abstract program's invariant; carrying it to
fscontext_inv.lean's program with the lock's real bodies with the
exchange inside is argued, not restated (the exchange takes no lock
and writes a word that program's refinement keeps as it is). The exchange is a read-modify-write, so under x86-TSO it is
ordered with every other access (model/TSO.lean: an RMW drains its
CPU's buffer); the program's two plain stores of a umask are of a
context no other CPU can reach yet (fscontext_tso.lean), which no
exchange can name. That composition is argued here, not stated as a
theorem of x86-TSO runs.
-/

set_option warningAsError true

namespace Files.Fsc
open Model

/-- `e = fscontext_umask(fc, m)`. -/
def umaskS : Stmt := .xchg "e" (umaskOf (v "fc")) (v "m")

variable {n : Nat}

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
