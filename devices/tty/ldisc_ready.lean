-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.ldisc

/-!
# devices/tty/ldisc_ready.lean

When a read becomes possible, on the specification: the half of "no
lost wakeup" that is the discipline's own (devices/INVARIANTS.md).
Proof only.

`Spec.ready t s n` is whether a read of `n` bytes is answered now,
its timer not run out, `t` being the settings the read goes by: the
terminal's, with the VMIN and VTIME of the read's call (`Tio.read`). A reader that found it false sleeps; so every
operation after which it may be true must report a wake. Proved:

* `input_keeps`: a byte for which `Spec.input` reports no wake leaves
  every read that was not ready not ready;
* `take_keeps`, `flush_keeps`: so do another reader's read, whatever
  it took, and a flush; `take_unready`: a read that was not answered
  is not ready in the state it leaves, whether its timer had run out
  or not;
* `readable_ready`: what poll reports readable, a read of any size
  takes at once.

New settings are the fourth operation, and there no such statement
holds: `mode_wakes`, a terminal with nothing queued in which a read
that was waiting is ready after TCSETS. So the terminal wakes its
readers on every change of settings, queue empty or not (tty.c's
ioctl; it tested the queue's length until 2026-11-12). Since the
ruling of that day (PLAN.md, Status) a read keeps the VMIN and VTIME
of its call, as the reference kernel's does, so a change of VMIN is
no longer a change a waiting read sees; ICANON it does see, which is
`mode_wakes`'s case, and the wake is what the reference kernel does.

What is not here: VTIME running out, which makes a read ready with
no operation of the discipline's at all; that wake is the wait's own
timeout, on the callout.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.Spec

/-- A read of `n` bytes is answered now, the timer not run out. -/
def ready (t : Tio) (s : St) (n : Nat) : Bool := (take t s n false).2.2

theorem ready_canon {t : Tio} {s : St} {n : Nat} (hc : t.icanon = true) :
    ready t s n = decide (s.lines ≠ []) := by
  unfold ready take
  cases h : s.lines <;> simp [hc]

theorem ready_raw {t : Tio} {s : St} {n : Nat} (hc : t.icanon = false) :
    ready t s n = (decide (s.ring.length ≠ 0 ∧ min t.vmin n ≤ s.ring.length) ||
      decide (min t.vmin n = 0 ∧ t.vtime = 0)) := by
  unfold ready take
  simp only [hc, Bool.false_eq_true, ↓reduceIte, or_false]
  split <;> rename_i h
  · simp only [decide_eq_true h, Bool.true_or]
  · simp only [decide_eq_false h, Bool.false_or]

theorem push_some {s s1 : St} {c : Nat} :
    push s c = some s1 ↔ s.ring.length ≠ 4096 ∧ s1 = { s with ring := s.ring ++ [c] } := by
  unfold push; split <;> simp [eq_comm, *]

theorem push_none {s : St} {c : Nat} : push s c = none ↔ s.ring.length = 4096 := by
  unfold push; split <;> simp [*]

theorem disc_lines {t : Tio} {s : St} {c : Nat} (hc : t.icanon = true) (hl : s.lines = [])
    (hw : (disc t s c).2.1.wake = false) : (disc t s c).1.lines = [] := by
  generalize hd : disc t s c = d at hw ⊢
  unfold disc at hd
  repeat' split at hd
  all_goals (subst hd; simp_all [complete, push_some, push_none])

theorem disc_ring {t : Tio} {s : St} {c : Nat} (hc : t.icanon = false)
    (hw : (disc t s c).2.1.wake = false) : (disc t s c).1.ring.length ≤ s.ring.length := by
  generalize hd : disc t s c = d at hw ⊢
  unfold disc at hd
  repeat' split at hd
  all_goals (subst hd; simp_all [complete, push_some, push_none])

/-- In canonical mode a byte that reports no wake leaves no line. -/
theorem input_lines {t : Tio} {s : St} {c : Nat} (hc : t.icanon = true) (hl : s.lines = [])
    (hw : (input t s c).2.wake = false) : (input t s c).1.lines = [] := by
  unfold input at hw ⊢
  cases hm : mapc t c with
  | none => simpa [hm] using hl
  | some c1 =>
    simp only [hm] at hw ⊢
    exact disc_lines hc hl hw

/-- In raw mode a byte that reports no wake queues nothing. -/
theorem input_ring {t : Tio} {s : St} {c : Nat} (hc : t.icanon = false)
    (hw : (input t s c).2.wake = false) : (input t s c).1.ring.length ≤ s.ring.length := by
  unfold input at hw ⊢
  cases hm : mapc t c with
  | none => simp [hm]
  | some c1 =>
    simp only [hm] at hw ⊢
    exact disc_ring hc hw

/-- A byte that reports no wake makes no read possible: for a reader
that goes by the settings `u`, the terminal's `t` but for the VMIN and
VTIME of its call. -/
theorem input_keeps {t u : Tio} {s : St} {c n : Nat} (hu : u.icanon = t.icanon)
    (h : ready u s n = false) (hw : (input t s c).2.wake = false) :
    ready u (input t s c).1 n = false := by
  by_cases hc : t.icanon = true
  · have hcu : u.icanon = true := hu.trans hc
    rw [ready_canon hcu] at h ⊢
    have hl : s.lines = [] := by simpa using h
    simp [input_lines hc hl hw]
  · have hc' : t.icanon = false := by simpa using hc
    have hcu : u.icanon = false := hu.trans hc'
    rw [ready_raw hcu] at h ⊢
    have := input_ring (c := c) hc' hw
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    exact ⟨fun h2 => h.1 ⟨by omega, by omega⟩, h.2⟩

/-- Another read, whatever it took and whatever VMIN and VTIME it
goes by, makes no read possible. -/
theorem take_keeps {t u : Tio} {s : St} {n n' : Nat} {ex : Bool} (hu : u.icanon = t.icanon)
    (h : ready u s n = false) : ready u (take t s n' ex).1 n = false := by
  by_cases hc : t.icanon = true
  · have hcu : u.icanon = true := hu.trans hc
    rw [ready_canon hcu] at h ⊢
    have hl : s.lines = [] := by simpa using h
    simp [take, hc, hl]
  · have hc' : t.icanon = false := by simpa using hc
    have hcu : u.icanon = false := hu.trans hc'
    rw [ready_raw hcu] at h ⊢
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    refine ⟨fun h2 => h.1 ?_, h.2⟩
    have hle : (take t s n' ex).1.ring.length ≤ s.ring.length := by
      unfold take
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      split <;> simp
    exact ⟨by omega, by omega⟩

/-- A read that is not answered leaves the state one in which it is
not ready, its timer run out or not. -/
theorem take_unready {t : Tio} {s : St} {n : Nat} {ex : Bool}
    (h : (take t s n ex).2.2 = false) : ready t (take t s n ex).1 n = false := by
  by_cases hc : t.icanon = true
  · rw [ready_canon hc]
    unfold take at h ⊢
    cases hl : s.lines with
    | nil => simp [hc, hl]
    | cons L rest => simp [hc, hl] at h
  · have hc' : t.icanon = false := by simpa using hc
    rw [ready_raw hc']
    unfold take at h ⊢
    simp only [hc', Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · simp at h
    · rename_i hcond
      simp only [decide_eq_false_iff_not] at h
      simp only [hcond, ↓reduceIte, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun h2 => hcond ⟨h2.1, Or.inl h2.2⟩, fun h2 => h ⟨h2.1, Or.inl h2.2⟩⟩

/-- A flush makes no read possible. -/
theorem flush_keeps {t : Tio} {s : St} {n : Nat} (h : ready t s n = false) :
    ready t (flush s) n = false := by
  by_cases hc : t.icanon = true
  · rw [ready_canon hc]; simp [flush]
  · have hc' : t.icanon = false := by simpa using hc
    rw [ready_raw hc'] at h ⊢
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    exact ⟨by simp [flush], h.2⟩

/-- What poll reports readable, a read of any size takes at once. -/
theorem readable_ready {t : Tio} {s : St} {n : Nat} (h : readable t s = true) :
    ready t s n = true := by
  unfold readable at h
  by_cases hc : t.icanon = true
  · rw [ready_canon hc]
    simp only [hc, ↓reduceIte, decide_eq_true_eq] at h
    simpa using fun e => h (by simp [e])
  · have hc' : t.icanon = false := by simpa using hc
    rw [ready_raw hc']
    simp only [hc', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl ⟨h.1, by omega⟩

/-- New settings can make a waiting read possible with nothing queued:
canonical, no line, a read of eight bytes waiting whose call began
with VMIN and VTIME 0; ICANON cleared, and the read answers 0. -/
theorem mode_wakes : ∃ (t t' : Tio) (s : St) (n : Nat), s.ring = [] ∧ ready t s n = false ∧
    ready t' (mode s t.icanon t'.icanon) n = true :=
  ⟨{ igncr := false, icrnl := true, inlcr := false, isig := true, icanon := true, echo := true,
     echoe := true, echok := true, echonl := false, noflsh := false, echoctl := true,
     echoke := true, vintr := 3, vquit := 28, verase := 127, vkill := 21, veof := 4, vsusp := 26,
     veol := 0, vmin := 0, vtime := 0 },
   { igncr := false, icrnl := true, inlcr := false, isig := true, icanon := false, echo := true,
     echoe := true, echok := true, echonl := false, noflsh := false, echoctl := true,
     echoke := true, vintr := 3, vquit := 28, verase := 127, vkill := 21, veof := 4, vsusp := 26,
     veol := 0, vmin := 0, vtime := 0 },
   ⟨[], 0, []⟩, 8, rfl, by decide, by decide⟩

/-- info: 'Devices.Tty.Spec.input_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms input_keeps

end Devices.Tty.Spec
