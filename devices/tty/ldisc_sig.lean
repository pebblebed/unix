-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.ldisc

/-!
# devices/tty/ldisc_sig.lean

The keyboard's signals, on the specification: what `Spec.input`
reports in its `sig`, which tty_ldisc_input is proved to store in the
caller's result word (ldisc_input.lean, `input_tr`; on n CPUs,
ldisc_real.lean, `section_spec`). Proof only.

* `sig_iff`: a byte reports a signal exactly when, after ICRNL, IGNCR
  and INLCR, it is the interrupt, quit or suspend character, not 0,
  and ISIG is set (`isSig`); `sig_isig`: with ISIG clear, none.
* `sig_which`: the signal is SIGINT (2) for the interrupt character,
  SIGQUIT (3) for the quit character, SIGTSTP (20) for the suspend
  character, in that order where two are the same byte; `sig_cases`:
  and nothing else is ever reported.
* `sig_state`: such a byte is not queued; the input is flushed
  unless NOFLSH, in which case it is as it was; and no reader is
  woken by it, there being nothing new to read.

What is not here, and is tty.c's three lines after the call, trusted,
over proc's interface (devices/INVARIANTS.md, Relies): the foreground
group read as one word under the terminal's lock, and, the lock
released, `proc_send_pgrp(pgrp, sig)` when both are not 0. The
job-control checks on read, write and the settings are proc's
`proc_tty_check`, asked before the lock.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.Spec

theorem disc_sig {t : Tio} {s : St} {c : Nat} (h : isSig t c) :
    (disc t s c).2.1.sig = (if c = t.vintr then 2 else if c = t.vquit then 3 else 20) ∧
    (disc t s c).2.1.wake = false ∧
    (disc t s c).1 = (if t.noflsh then s else ⟨[], 0, []⟩) := by
  unfold disc
  simp only [h, ↓reduceIte, and_self]

theorem disc_nosig {t : Tio} {s : St} {c : Nat} (h : ¬ isSig t c) : (disc t s c).2.1.sig = 0 := by
  generalize hd : disc t s c = d
  unfold disc at hd
  simp only [h, ↓reduceIte] at hd
  repeat' split at hd
  all_goals (subst hd; rfl)

/-- The signal a byte reports is the specification's for the mapped
byte. -/
theorem input_sig {t : Tio} {s : St} {c : Nat} :
    (input t s c).2.sig = match mapc t c with
      | none => 0
      | some c1 => (disc t s c1).2.1.sig := by
  unfold input
  cases mapc t c <;> rfl

/-- A byte reports a signal exactly when, mapped, it is the interrupt,
quit or suspend character under ISIG. -/
theorem sig_iff {t : Tio} {s : St} {c : Nat} :
    (input t s c).2.sig ≠ 0 ↔ ∃ c1, mapc t c = some c1 ∧ isSig t c1 := by
  rw [input_sig]
  cases hm : mapc t c with
  | none => simp
  | some c1 =>
    by_cases h : isSig t c1
    · simp only [(disc_sig (s := s) h).1]
      refine ⟨fun _ => ⟨c1, rfl, h⟩, fun _ => ?_⟩
      split
      · omega
      · split <;> omega
    · simp only [disc_nosig h]
      exact ⟨fun h0 => absurd rfl h0, fun ⟨c2, e, h2⟩ => by cases e; exact absurd h2 h⟩

/-- With ISIG clear no byte reports a signal. -/
theorem sig_isig {t : Tio} {s : St} {c : Nat} (h : t.isig = false) : (input t s c).2.sig = 0 := by
  cases h0 : (input t s c).2.sig with
  | zero => rfl
  | succ k =>
    obtain ⟨c1, _, h1, _⟩ := sig_iff.1 (by rw [h0]; omega : (input t s c).2.sig ≠ 0)
    rw [h] at h1; cases h1

/-- Which signal: SIGINT, SIGQUIT or SIGTSTP, by the character. -/
theorem sig_which {t : Tio} {s : St} {c c1 : Nat} (hm : mapc t c = some c1) (h : isSig t c1) :
    (input t s c).2.sig = (if c1 = t.vintr then 2 else if c1 = t.vquit then 3 else 20) := by
  rw [input_sig, hm]; exact (disc_sig h).1

/-- Nothing else is ever reported. -/
theorem sig_cases {t : Tio} {s : St} {c : Nat} :
    (input t s c).2.sig = 0 ∨ (input t s c).2.sig = 2 ∨ (input t s c).2.sig = 3 ∨
      (input t s c).2.sig = 20 := by
  rw [input_sig]
  cases hm : mapc t c with
  | none => exact Or.inl rfl
  | some c1 =>
    by_cases h : isSig t c1
    · simp only [(disc_sig (s := s) h).1]
      split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (disc_nosig h)

/-- A signal's byte is not queued: the input is flushed, or with
NOFLSH as it was, and no reader is woken. -/
theorem sig_state {t : Tio} {s : St} {c c1 : Nat} (hm : mapc t c = some c1) (h : isSig t c1) :
    (input t s c).1 = (if t.noflsh then s else ⟨[], 0, []⟩) ∧ (input t s c).2.wake = false := by
  unfold input
  simp only [hm]
  exact ⟨(disc_sig h).2.2, (disc_sig h).2.1⟩

/-- info: 'Devices.Tty.Spec.sig_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sig_iff

end Devices.Tty.Spec
