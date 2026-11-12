-- Copyright 2026 Pebblebed Management Company, LLC.
import model.SeqRegion
import devices.tty.ldisc_take

/-!
# devices/tty/ldisc_latch.lean

A read goes by the VMIN and VTIME of its call. Proof only.

`tty_ldisc_take` is handed `vmin` and `vtime` by its caller and reads
neither from the terminal (PLAN.md, Status, the ruling of 2026-11-12:
as the reference kernel does, whose read takes them once, when the
call begins). ldisc_take.lean's `take_tr` is of a call whose two
arguments are the terminal's own. `take_latched` is of any call: the
state, the bytes and the answer are `Spec.take`'s at the terminal's
settings with those two replaced by the arguments (`Tio.read`), and
the terminal's settings are as they were.

How: the function names no word of `cc` (`take_cc`, a check of its
text), so it runs the same, instruction for instruction, in the
memory that differs from the real one in the two words VMIN and VTIME
alone (model/SeqRegion.lean, `Exec.off`), and there the arguments are
the terminal's own.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty
open Model Model.Seq

variable {id : Nat}

/-- The settings' control characters. -/
def isCC (x : String) : Bool := x == "cc"

/-- `tty_ldisc_take` reads and writes no control character. -/
theorem take_cc : noName isCC take = true := by decide +kernel

theorem WF.read {t : Tio} {s : St} (h : WF t s) (vm vt : Nat) : WF (t.read vm vt) s :=
  ⟨h.ring, h.lines, h.edit, h.canon, h.raw⟩

/-- What `take` is entered with: a well-formed terminal, the count
asked, whether the timer has run out, and the call's VMIN and VTIME. -/
def TakePreL (t : Tio) (s : St) (log : List Nat) (n ex vm vt : Nat) (g : Store) (l : Loc) : Prop :=
  Good g ∧ absTio g = t ∧ absSt g = s ∧ logOf g = log ∧ l "n" = n ∧ l "expired" = ex ∧
    l "vmin" = vm ∧ l "vtime" = vt

/-- What it ends with: the specification's state, bytes and answer for
the settings the read goes by; the terminal's settings untouched. -/
def TakePostL (t : Tio) (s : St) (log : List Nat) (n ex vm vt : Nat) (g : Store) (l : Loc) : Prop :=
  Good g ∧ absTio g = t ∧ absSt g = (Spec.take (t.read vm vt) s n (ex != 0)).1 ∧ logOf g = log ∧
    (List.range (l "got")).map (g "buf") = (Spec.take (t.read vm vt) s n (ex != 0)).2.1 ∧
    (g "readyout" 0 != 0) = (Spec.take (t.read vm vt) s n (ex != 0)).2.2

/-- `tty_ldisc_take` is `Spec.take` at the settings in force with the
VMIN and VTIME of the call. -/
theorem take_latched {t : Tio} {s : St} {log : List Nat} {n ex vm vt : Nat} :
    Tr bounds id TAKE_MAX (TakePreL t s log n ex vm vt) take (TakePostL t s log n ex vm vt) := by
  intro g l ⟨hg, ht, hs, hlog, hn, hex, hvm, hvt⟩
  subst ht hs hlog
  -- the memory in which the call's two arguments are the terminal's own
  let g2 : Store := (g.set "cc" 6 vm).set "cc" 5 vt
  have hoff : ∀ x, isCC x = false → g2 x = g x := by
    intro x hx
    have hne : x ≠ "cc" := by simpa [isCC] using hx
    funext i; simp [g2, Store.set_def, hne]
  have htio2 : absTio g2 = (absTio g).read vm vt := by
    simp [absTio, Tio.read, hoff "ifl" (by decide), hoff "lfl" (by decide), g2, Store.set_def]
  have hst2 : absSt g2 = absSt g := by
    simp [absSt, hoff "in" (by decide), hoff "head" (by decide), hoff "len" (by decide),
      hoff "edit" (by decide), hoff "ll" (by decide), hoff "lh" (by decide), hoff "nl" (by decide)]
  have hlog2 : logOf g2 = logOf g := by
    simp [logOf, hoff "on" (by decide), hoff "olog" (by decide)]
  have hg2 : Good g2 :=
    ⟨by rw [hoff "head" (by decide)]; exact hg.head, by rw [hoff "lh" (by decide)]; exact hg.lh,
      by rw [htio2, hst2]; exact hg.wf.read vm vt⟩
  obtain ⟨g2', l', m, e2, hm, hq⟩ :=
    take_tr (id := id) (t := (absTio g).read vm vt) (s := absSt g) (log := logOf g) (n := n)
      (ex := ex) g2 l ⟨hg2, htio2, hst2, hlog2, hn, hex, hvm, hvt⟩
  obtain ⟨g', e1, ha⟩ := (e2.off isCC take_cc).2 g (fun x i hx => by rw [hoff x hx])
  have hcc : ∀ i, g' "cc" i = g "cc" i := fun i => (e1.off isCC take_cc).1 "cc" i (by decide)
  have hw : ∀ x, isCC x = false → g' x = g2' x := fun x hx => funext fun i => ha x i hx
  obtain ⟨hgd, htio, hst, hlg, hbytes, hready⟩ := hq
  have hst' : absSt g' = absSt g2' := by
    simp [absSt, hw "in" (by decide), hw "head" (by decide), hw "len" (by decide),
      hw "edit" (by decide), hw "ll" (by decide), hw "lh" (by decide), hw "nl" (by decide)]
  have hlog' : logOf g' = logOf g2' := by
    simp [logOf, hw "on" (by decide), hw "olog" (by decide)]
  have htio' : absTio g' = absTio g := by
    have h2 := htio
    simp only [absTio, Tio.read, Tio.mk.injEq] at h2
    simp only [absTio, hw "ifl" (by decide), hw "lfl" (by decide), hcc, Tio.mk.injEq]
    simp [h2]
  refine ⟨g', l', m, e1, hm, ?_, htio', ?_, ?_, ?_, ?_⟩
  · exact ⟨by rw [hw "head" (by decide)]; exact hgd.head,
      by rw [hw "lh" (by decide)]; exact hgd.lh, by
        rw [htio', hst', hst]
        have := hgd.wf
        rw [htio, hst] at this
        exact ⟨this.ring, this.lines, this.edit, this.canon, this.raw⟩⟩
  · rw [hst', hst]
  · rw [hlog', hlg]
  · rw [hw "buf" (by decide)]; exact hbytes
  · rw [hw "readyout" (by decide)]; exact hready

/-- info: 'Devices.Tty.take_latched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms take_latched

end Devices.Tty
