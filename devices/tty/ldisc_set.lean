-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.tty_rw

/-!
# devices/tty/ldisc_set.lean

New settings are the settings asked for. Proof only; beside
devices/tty/ldisc_lock.lean, whose `SectPost` says of a change of
settings only that some settings `t1` now stand (`∃ t1`), and which
three modules read as it is.

TCSETS's copy (ldisc_lock.lean, `storeTio`) stores each of the
twenty-one words the discipline reads (`tioWords`) from a local chosen
before the lock was taken, `s0` to `s20`; then the mode's fix-up
(ldisc.lean, `mode`) moves the edit mark and may empty the lines, and
writes none of the twenty-one. So after the call:

* `Words`: each word of `tioWords` holds what its local held at the
  call's entry, all of its value, not only whether it is zero;
* the settings are `tioOf` of those locals, a function of them alone;
* the input is `Spec.mode` between ICANON as it was and as `tioOf`
  says it now is, and the echo is as it was (`SetPost`).

What is proved:

* `setTio_set`: that, as a triple on ldisc_lock.lean's `setTio`, from
  well-formed memory `g0` and locals `l0`;
* `sect_set`, `sect_spec_set`: the section entered with `op` = 3 ends
  in `SetPost`, and `SectPost`'s clause for `op` = 3 holds with
  `tioOf l0` for its `t1`, as a theorem beside `SectPost`;
* `run_set`, `section_set`: the same of ldisc_lock.lean's program,
  the run alone (`run_spec`'s) and on any number of CPUs
  (`section_spec`'s, with the same run);
* `run_spec5`: tty_rw.lean's tty_ioctl, a request of TCSETS's three:
  its call of the copy and the fix-up, pcs 457 to 490 of `progR`
  (`call5_emb`; the flush of TCSETSF is before it, at 451), ends in
  `SetPost` of the memory and the locals at 457. tty_rw.lean's
  `run_enter5` is the same run with `Good` alone.

The check of it on executions is devices/tty/tty_rw_sim.lean's
`setPostB`, at every run of pcs 457 to 490.
-/

set_option warningAsError true

namespace Devices.Tty.Set
open Model Model.Seq Devices.Tty Devices.Tty.Lock

/-- Each word of the settings holds what its local holds. The indices
are named constants, so the CPU the reference is read on does not
matter. -/
def Words (g : Store) (l : Loc) : Prop :=
  ∀ p ∈ tioWords, g p.1.name (p.1.eval ⟨0, 0, l⟩) = l p.2

/-- The settings TCSETS asks for, as the call's locals hold them. -/
def tioOf (l : Loc) : Tio :=
  { igncr := l "s0" != 0, icrnl := l "s1" != 0, inlcr := l "s2" != 0,
    isig := l "s3" != 0, icanon := l "s4" != 0, echo := l "s5" != 0,
    echoe := l "s6" != 0, echok := l "s7" != 0, echonl := l "s8" != 0,
    noflsh := l "s9" != 0, echoctl := l "s10" != 0, echoke := l "s11" != 0,
    vintr := l "s12", vquit := l "s13", verase := l "s14", vkill := l "s15",
    veof := l "s16", vtime := l "s17", vmin := l "s18", vsusp := l "s19", veol := l "s20" }

/-- What new settings leave, of the memory `g0` and the locals `l0`
the call was entered with. -/
def SetPost (g0 : Store) (l0 : Loc) (g : Store) : Prop :=
  Good g ∧ Words g l0 ∧
    Mem (tioOf l0) (Spec.mode (absSt g0) (absTio g0).icanon (tioOf l0).icanon) (logOf g0) g

/-- The settings are those the words say. -/
theorem absTio_words {g : Store} {l : Loc} (h : Words g l) : absTio g = tioOf l := by
  simp only [Words, tioWords, List.forall_mem_cons, iflag, lflag, ccAt, Ref.at, Ref.eval,
    Expr.eval] at h
  simp [absTio, tioOf, h]

/-- The settings' arrays. -/
def SW (x : String) : Bool := x == "ifl" || x == "lfl" || x == "cc"

theorem tioWords_SW : ∀ p ∈ tioWords, SW p.1.name = true := by decide

/-- The mode's fix-up names none of them. -/
theorem mode_off : noName SW mode = true := by decide

theorem words_keep {g g' : Store} {l : Loc} (hk : ∀ x i, SW x = true → g' x i = g x i)
    (h : Words g l) : Words g' l := by
  intro p hp
  rw [hk _ _ (tioWords_SW p hp)]
  exact h p hp

variable {id : Nat}

/-- New settings, then the mode's fix-up: the settings asked for, the
input fixed up between ICANON as it was and as it is asked to be. -/
theorem setTio_set (g0 : Store) (l0 : Loc) :
    Tr bounds id (setPre.size + mode.size) (fun g l => Good g ∧ g = g0 ∧ l = l0) setTio
      (fun g _ => SetPost g0 l0 g) := by
  intro g l ⟨hg, he, hl⟩
  subst he hl
  have h1 : wp bounds id setPre (fun g1 l1 =>
      Mem (absTio g1) (absSt g) (logOf g) g1 ∧ (l1 "was" != 0) = (absTio g).icanon ∧
        (l1 "now" != 0) = (absTio g1).icanon ∧ Words g1 l) g l := by
    wp_simp [setPre, storeTio, tioWords]
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [absSt, absTio, logOf, set_other, Store.set_def, hg.head, hg.lh, Words,
        tioWords, iflag, lflag, ccAt, Ref.at, Ref.eval, Expr.eval]
  obtain ⟨g1, l1, m1, e1, hm1, hq, hw, hn, hW⟩ := wp_sound _ _ g l h1
  have ht : absTio g1 = tioOf l := absTio_words hW
  obtain ⟨g2, l2, m2, e2, hm2, hq2⟩ := mode_tr (id := id) g1 l1 ⟨hq, hw, hn⟩
  have hk := (Exec.off SW e2 mode_off).1
  rw [ht] at hq2
  exact ⟨g2, l2, m1 + m2, .seq e1 e2, by omega, Mem.good hq2 (mode_wf hg.wf),
    words_keep hk hW, hq2⟩

/-- The section entered with `op` = 3 is the settings asked for. -/
theorem sect_set (g0 : Store) (l0 : Loc) :
    Tr bounds id SECT (fun g l => Good g ∧ g = g0 ∧ l = l0 ∧ l0 "op" = 3) sect
      (fun g _ => SetPost g0 l0 g) := by
  refine (Tr.ite_false (N := INPUT_MAX + 6) ?_ (Tr.ite_false (N := INPUT_MAX + 4) ?_
    (Tr.ite_false (N := INPUT_MAX + 2) ?_ (Tr.ite_true (N := INPUT_MAX) ?_ ?_)))).mono
    (by decide)
  all_goals first
    | exact ((setTio_set g0 l0).pre fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩).mono (by decide)
    | (intro g l ⟨_, _, hl, h3⟩; subst hl; simp [Cond.eval, Expr.eval, h3])

/-- `SectPost`, and for `op` = 3 its clause with `tioOf l0` for the
`t1` it says exists, the words besides: the section is `Spec` with the
settings asked for. -/
theorem sect_spec_set (g0 : Store) (l0 : Loc) :
    Tr bounds id SECT (fun g l => Good g ∧ g = g0 ∧ l = l0) sect
      (fun g l => SectPost g0 l0 g l ∧ (l0 "op" = 3 → SetPost g0 l0 g)) := by
  by_cases h3 : l0 "op" = 3
  · intro g l hp
    obtain ⟨g', l', m, e, hm, hq⟩ := sect_set g0 l0 g l ⟨hp.1, hp.2.1, hp.2.2, h3⟩
    exact ⟨g', l', m, e, hm, ⟨hq.1, fun h => by omega, fun h => by omega, fun h => by omega,
      fun _ => ⟨tioOf l0, hq.2.2⟩, fun h => by omega⟩, fun _ => hq⟩
  · exact (sect_spec g0 l0).post fun _ _ h => ⟨h, fun e => absurd e h3⟩

/-! ## In ldisc_lock.lean's program -/

/-- `run_spec`'s run, with the settings asked for. -/
theorem run_set {g : Store} {idn : Nat} {l : Loc} (hg : Good g) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progA m g ⟨34, idn, l⟩ = some (g', c') ∧
      c'.pc = 383 ∧ SectPost g l g' c'.l ∧ (l "op" = 3 → SetPost g l g') := by
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (sect_spec_set (id := idn) g l).flat 38 0 sect_emb g l ⟨hg, rfl, rfl⟩
  rw [sect_len] at hr
  have h1 : frun bounds progA 1 g ⟨34, idn, l⟩ = some (g, ⟨37, idn, l⟩) := by
    rw [frun_one (c := ⟨34, idn, l⟩) at_34 rfl]; rfl
  have h2 : frun bounds progA 1 g ⟨37, idn, l⟩ = some (g, ⟨38, idn, l⟩) := by
    rw [frun_one (c := ⟨37, idn, l⟩) at_37 rfl]; rfl
  exact ⟨1 + 1 + m, g', ⟨383, idn, l'⟩, by omega, frun_add (frun_add h1 h2) hr, rfl, hq.1,
    hq.2⟩

/-- `section_spec`, with the settings asked for: on any number of
CPUs, a CPU that has just taken the lock to set the settings
(`op` = 3) leaves the twenty-one words as its locals had them, and
that run is what happens whatever the other CPUs do. -/
theorem section_set {n : Nat} {s t : Sys n} (h : Reach progA (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 34) (ht : Reach progA s t) :
    ∃ m g' c', m ≤ SECT + 2 ∧ frun bounds progA m s.g (s.cpu k) = some (g', c') ∧
      c'.pc = 383 ∧ SectPost s.g (s.cpu k).l g' c'.l ∧
      ((s.cpu k).l "op" = 3 → SetPost s.g (s.cpu k).l g') ∧
      ((∃ i gi, i ≤ m ∧ frun bounds progA i s.g (s.cpu k) = some (gi, t.cpu k) ∧
          AgreeOff DW gi t.g) ∨
       (∃ u, Reach progA s u ∧ Reach progA u t ∧ u.cpu k = c' ∧ AgreeOff DW g' u.g)) := by
  have hg := enter_good h k (Or.inl hp)
  obtain ⟨m, g', c', hm, hr, hpc, hq, hs⟩ :=
    run_set (g := s.g) (idn := (s.cpu k).id) (l := (s.cpu k).l) hg
  have hc : (⟨34, (s.cpu k).id, (s.cpu k).l⟩ : Cpu) = s.cpu k := by
    rw [← hp]
  rw [hc] at hr
  exact ⟨m, g', c', hm, hr, hpc, hq, hs,
    (follows (I := fun s => Inv s) closedA exit_stops (fun s j v hs => inv_step s j v hs)
      (fun s j hs hS hjk => inv_out hs hS hjk) (reach_inv h) (Or.inl (by rw [hp]; decide)) hr hpc
      ht).2⟩

/-! ## In tty_rw.lean's tty_ioctl -/

/-- tty_ioctl's copy and fix-up, entered at pc 457 (a request of
TCSETS's three, past TCSETSF's flush, under the lock): the run to its
end at 490 leaves the settings the call's locals ask for. -/
theorem run_spec5 {g : Store} {c : Cpu} (hp : c.pc = 457) (hg : Good g) :
    ∃ m g' c', m ≤ setPre.size + mode.size ∧ frun bounds RW.progP5 m g c = some (g', c') ∧
      c'.pc = 490 ∧ SetPost g c.l g' := by
  obtain ⟨pc, idn, l⟩ := c
  simp only at hp
  subst hp
  obtain ⟨g', l', m, hm, hr, hq⟩ :=
    (setTio_set (id := idn) g l).flat 457 0 RW.call5_emb g l ⟨hg, rfl, rfl⟩
  rw [RW.call5_len] at hr
  exact ⟨m, g', ⟨490, idn, l'⟩, hm, hr, rfl, hq⟩

/-- info: 'Devices.Tty.Set.section_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_set

/-- info: 'Devices.Tty.Set.run_spec5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_spec5

end Devices.Tty.Set
