-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_bytes

/-!
# files/pipe2_wake.lean

The pipe's second program (files/pipe2.lean): the wake owed to a
sleeper, and what a read, a write and a poll decide on. The fourth layer
of the invariant, as files/pipe_wake.lean is the first program's
(PLAN.md, p3, step 2b): its statement and the instructions a table
covers. files/pipe2_wake_step.lean has the others and
files/pipe2_wakeup.lean the theorems of the reachable states.

A sleeper is a CPU in `sleepq_wait`'s loop: it read its channel's
sequence word under the pipe's lock (`sq`), released the lock (a peek
and a write of pipe 1's file the call mutex too), and loops until the
word is no longer `sq` (or a signal). A wake counts the word up. The
words a wait decides on are read through `wv` (`Wc g c`, the pipe `p`
names): the count of records, len, the counts of ends, the oldest
record's slot and the records' fills. The invariant `WI`:

* a reader in a wait (the peek's or the socket read's, `slpR`) whose
  word is still `sq` has no record to read and a write end open
  (`RB`), or some CPU owes its channel a wake (`oweR`): a writer from
  its store of the count of records to its wake, the closer of a write
  end from its store of the count to its wake;
* a writer in its wait (`slpW`) has a read end open and less room than
  it needs, or no free slot and no merge into the newest record
  (`WB`, `MG`), or some CPU owes its channel a wake (`oweW`): a commit
  from its store of len to its wake, a socket's read once it has taken
  bytes or an empty record to its wake, the closer of a read end; a
  faulted write in its wait (`slpF`): a read end open, no free slot and
  no merge (`FB`), or a wake owed;
* each CPU's facts at its pc (`WkOK`, printed by
  files/pipe2_wake_tables.py, which checks them, the waits and the
  debts on executions): under the lock, what a test decided on is the
  words; a poll's answer is what its loads said.

What is here: `WI_init`; `WkOK.frame`; `WI.gen`, the lemma a step goes
through; `WI.quiet`, the instructions `quiet4_table` covers.
-/

set_option warningAsError true
namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec
variable {n : Nat} {s : Sys n}

/-! ## The words a wait decides on -/

structure WV where
  rcnt : Nat
  len : Nat
  readers : Nat
  writers : Nat
  rhead : Nat
  rfill : Nat → Nat

def wv (g : Store) (p : Nat) : WV where
  rcnt := g "rcnt" p
  len := g "len" p
  readers := g "readers" p
  writers := g "writers" p
  rhead := g "rhead" p
  rfill := fun x => g "rfill" (p * 16 + x % 16)

def Wc (g : Store) (c : Cpu) : WV := wv g (c.l "p")

/-- A write of `n` bytes merges into the newest record. -/
def MG (w : WV) (n : Nat) : Prop := n < 4096 ∧ w.rcnt ≠ 0 ∧ w.rfill (w.rhead + (w.rcnt - 1)) + n ≤ 4096
/-- A reader is right to sleep: no record, a write end open. -/
def RB (w : WV) : Prop := w.rcnt = 0 ∧ w.writers ≠ 0
/-- A writer is: a read end open, and less room than it needs, or no
free slot and no merge. -/
def WB (w : WV) (need n : Nat) : Prop :=
  w.readers ≠ 0 ∧ (4096 - w.len < need ∨ (¬ MG w n ∧ w.rcnt = 16))
/-- A faulted write is: a read end open, no free slot and no merge. -/
def FB (w : WV) (n : Nat) : Prop := w.readers ≠ 0 ∧ ¬ MG w n ∧ w.rcnt = 16

/-! ## The facts -/

/-- Each CPU's facts at its pc (printed by files/pipe2_wake_tables.py). -/
structure WkOK (g : Store) (c : Cpu) : Prop where
  pk1 : inR [(121, 125), (129, 131), (135, 136)] c.pc = true →
    (Wc g c).rcnt = 0
  pk2 : inR [(123, 125), (129, 131), (135, 136)] c.pc = true →
    c.l "wr" = (Wc g c).writers
  pk3 : inR [(124, 125)] c.pc = true →
    (c.l "wr" = 0) ∨ (c.l "first" = 0)
  pk4 : inR [(129, 131), (135, 136)] c.pc = true →
    c.l "wr" ≠ 0
  pk5 : inR [(136, 148)] c.pc = true →
    c.l "sq" ≤ g "rseq" (c.l "p")
  cm1 : inR [(196, 197)] c.pc = true →
    c.l "rc" = (Wc g c).rcnt
  sk0 : inR [(582, 583)] c.pc = true →
    c.l "got" = 0
  sk1 : inR [(584, 611)] c.pc = true →
    (c.l "rc" ≤ c.l "rc0") ∧ ((c.l "got" ≠ 0) → (c.l "rc0" ≠ 0))
  sk2 : inR [(584, 584), (611, 611)] c.pc = true →
    c.l "rc" = (Wc g c).rcnt
  sk3 : inR [(590, 609)] c.pc = true →
    (c.l "t" = 0) → (c.l "rl" = c.l "t")
  sk9 : inR [(608, 609)] c.pc = true →
    (c.l "rc0" ≠ 0) ∧ ((c.l "rl" = c.l "t") → (c.l "rc" < c.l "rc0"))
  sk4 : inR [(620, 623), (627, 629), (633, 635)] c.pc = true →
    (Wc g c).rcnt = 0
  sk5 : inR [(621, 623), (627, 629), (633, 635)] c.pc = true →
    c.l "wr" = (Wc g c).writers
  sk6 : inR [(622, 623)] c.pc = true →
    c.l "wr" = 0
  sk7 : inR [(627, 629), (633, 635)] c.pc = true →
    c.l "wr" ≠ 0
  sk8 : inR [(634, 644)] c.pc = true →
    c.l "sq" ≤ g "rseq" (c.l "p")
  wr1 : inR [(339, 341), (350, 369), (376, 376), (411, 438)] c.pc = true →
    c.l "rd" = (Wc g c).readers
  wr2 : inR [(340, 341)] c.pc = true →
    c.l "rd" = 0
  wr3 : inR [(350, 369), (376, 376), (411, 438)] c.pc = true →
    c.l "rd" ≠ 0
  wr4 : inR [(364, 366), (411, 435)] c.pc = true →
    (c.l "mg" = 0) → (¬ (MG (Wc g c) (c.l "n")))
  wr7 : inR [(357, 366)] c.pc = true →
    c.l "rc" = (Wc g c).rcnt
  wr8 : inR [(358, 363)] c.pc = true →
    c.l "mg" = 0
  wr9 : inR [(359, 363)] c.pc = true →
    (c.l "n" < 4096) ∧ (c.l "rc" ≠ 0)
  wr10 : inR [(360, 363)] c.pc = true →
    c.l "rh" = (Wc g c).rhead
  wr11 : inR [(361, 363)] c.pc = true →
    c.l "lt" = ((c.l "rh" + (c.l "rc" - 1)) % 16)
  wr12 : inR [(362, 363)] c.pc = true →
    c.l "lf" = (Wc g c).rfill (c.l "lt")
  wr13 : inR [(363, 364)] c.pc = true →
    MG (Wc g c) (c.l "n")
  wr14 : inR [(351, 366)] c.pc = true →
    c.l "ln" = (Wc g c).len
  wr15 : inR [(352, 366)] c.pc = true →
    c.l "room" = (4096 - c.l "ln")
  wr5 : inR [(367, 367), (376, 376)] c.pc = true →
    WB (Wc g c) (c.l "need") (c.l "n")
  wr6 : inR [(377, 391)] c.pc = true →
    c.l "sq" ≤ g "wseq" (c.l "p")
  wf1 : inR [(253, 255), (260, 272), (276, 283), (288, 290), (294, 296)] c.pc = true →
    c.l "rd" = (Wc g c).readers
  wf2 : inR [(254, 255)] c.pc = true →
    c.l "rd" = 0
  wf3 : inR [(260, 272), (276, 283), (288, 290), (294, 296)] c.pc = true →
    c.l "rd" ≠ 0
  wf4 : inR [(268, 270), (276, 276), (288, 290), (294, 296)] c.pc = true →
    (c.l "mg" = 0) → (¬ (MG (Wc g c) (c.l "n")))
  wf0 : inR [(261, 270)] c.pc = true →
    c.l "rc" = (Wc g c).rcnt
  wf9 : inR [(262, 266)] c.pc = true →
    c.l "mg" = 0
  wf10 : inR [(263, 266)] c.pc = true →
    (c.l "n" < 4096) ∧ (c.l "rc" ≠ 0)
  wf11 : inR [(264, 266)] c.pc = true →
    c.l "rh" = (Wc g c).rhead
  wf12 : inR [(265, 266)] c.pc = true →
    c.l "lt" = ((c.l "rh" + (c.l "rc" - 1)) % 16)
  wf13 : inR [(266, 266)] c.pc = true →
    c.l "lf" = (Wc g c).rfill (c.l "lt")
  wf14 : inR [(267, 268)] c.pc = true →
    MG (Wc g c) (c.l "n")
  wf5 : inR [(271, 274)] c.pc = true →
    c.l "mg" ≠ 0
  wf6 : inR [(276, 276)] c.pc = true →
    c.l "mg" = 0
  wf7 : inR [(288, 288), (294, 294)] c.pc = true →
    FB (Wc g c) (c.l "n")
  wf8 : inR [(295, 309)] c.pc = true →
    c.l "sq" ≤ g "wseq" (c.l "p")
  cl1 : inR [(453, 478)] c.pc = true →
    c.l "rdr" = 1
  cl2 : inR [(485, 510)] c.pc = true →
    c.l "rdr" = 0
  cl3 : inR [(466, 467), (473, 473), (498, 499), (505, 505)] c.pc = true →
    c.l "rdr" = 0
  cl4 : inR [(463, 464), (471, 471), (495, 496), (503, 503)] c.pc = true →
    c.l "rdr" ≠ 0
  pr1 : inR [(525, 527)] c.pc = true →
    c.l "rc" = (Wc g c).rcnt
  pr2 : inR [(526, 527)] c.pc = true →
    c.l "wr" = (Wc g c).writers
  pr3 : inR [(529, 529)] c.pc = true →
    c.l "ev" = 0
  pr4 : inR [(530, 530)] c.pc = true →
    (c.l "ev" = 0) ∧ (c.l "rc" ≠ 0)
  pr5 : inR [(531, 531)] c.pc = true →
    (c.l "ev" = 1) ∧ (c.l "rc" ≠ 0)
  pr6 : inR [(532, 532)] c.pc = true →
    ((c.l "rc" ≠ 0) → (c.l "ev" = 1)) ∧ ((c.l "rc" = 0) → (c.l "ev" = 0))
  pr7 : inR [(533, 533)] c.pc = true →
    (((c.l "rc" ≠ 0) → (c.l "ev" = 1)) ∧ ((c.l "rc" = 0) → (c.l "ev" = 0))) ∧ (c.l "wr" = 0)
  pr8 : inR [(534, 534)] c.pc = true →
    (((c.l "rc" ≠ 0) → (c.l "ev" = 17)) ∧ ((c.l "rc" = 0) → (c.l "ev" = 16))) ∧ (c.l "wr" = 0)
  pr9 : inR [(535, 535)] c.pc = true →
    ((c.l "rc" ≠ 0) → (((c.l "wr" = 0) → (c.l "ev" = 17)) ∧ ((c.l "wr" ≠ 0) → (c.l "ev" = 1)))) ∧ ((c.l "rc" = 0) → (((c.l "wr" = 0) → (c.l "ev" = 16)) ∧ ((c.l "wr" ≠ 0) → (c.l "ev" = 0))))
  pw1 : inR [(550, 553)] c.pc = true →
    c.l "ln" = (Wc g c).len
  pw2 : inR [(551, 553)] c.pc = true →
    c.l "rc" = (Wc g c).rcnt
  pw3 : inR [(552, 553)] c.pc = true →
    c.l "rd" = (Wc g c).readers
  pw4 : inR [(555, 555)] c.pc = true →
    c.l "ev" = 0
  pw5 : inR [(556, 556)] c.pc = true →
    (c.l "ev" = 0) ∧ ((c.l "ln" < 4096) ∧ (c.l "rc" < 16))
  pw6 : inR [(557, 557)] c.pc = true →
    (c.l "ev" = 4) ∧ ((c.l "ln" < 4096) ∧ (c.l "rc" < 16))
  pw7 : inR [(558, 558)] c.pc = true →
    (((c.l "ln" < 4096) ∧ (c.l "rc" < 16)) → (c.l "ev" = 4)) ∧ ((¬ ((c.l "ln" < 4096) ∧ (c.l "rc" < 16))) → (c.l "ev" = 0))
  pw8 : inR [(559, 559)] c.pc = true →
    ((((c.l "ln" < 4096) ∧ (c.l "rc" < 16)) → (c.l "ev" = 4)) ∧ ((¬ ((c.l "ln" < 4096) ∧ (c.l "rc" < 16))) → (c.l "ev" = 0))) ∧ (c.l "rd" = 0)
  pw9 : inR [(560, 560)] c.pc = true →
    ((((c.l "ln" < 4096) ∧ (c.l "rc" < 16)) → (c.l "ev" = 12)) ∧ ((¬ ((c.l "ln" < 4096) ∧ (c.l "rc" < 16))) → (c.l "ev" = 8))) ∧ (c.l "rd" = 0)
  pw10 : inR [(561, 561)] c.pc = true →
    (((c.l "ln" < 4096) ∧ (c.l "rc" < 16)) → (((c.l "rd" = 0) → (c.l "ev" = 12)) ∧ ((c.l "rd" ≠ 0) → (c.l "ev" = 4)))) ∧ ((¬ ((c.l "ln" < 4096) ∧ (c.l "rc" < 16))) → (((c.l "rd" = 0) → (c.l "ev" = 8)) ∧ ((c.l "rd" ≠ 0) → (c.l "ev" = 0))))

/-- Owes the readers of pipe `p` a wake: a writer from its store of the
count of records (or the merge path from its last store) to its wake, a
faulted write's empty record, the closer of a write end from its store
of the count to its wake. -/
def oweR (c : Cpu) (p : Nat) : Prop :=
  c.l "p" = p ∧ inR [(282, 284), (436, 439), (500, 502), (505, 505)] c.pc = true

/-- Owes the writers of pipe `p` a wake: a commit from its store of len
to its wake, the closer of a read end, a socket's read in its take and,
once it has taken something, to its wake. -/
def oweW (c : Cpu) (p : Nat) : Prop :=
  c.l "p" = p ∧ (inR [(191, 201), (465, 465), (468, 471), (601, 609)] c.pc = true ∨
    (inR [(584, 600), (610, 614)] c.pc = true ∧ (c.l "got" ≠ 0 ∨ c.l "rc" < c.l "rc0")))

/-- In a wait on the read channel, the word loaded; on the write
channel, a write's and a faulted write's. -/
def slpR (pc : Nat) : Bool := inR [(136, 148), (634, 644)] pc
def slpW (pc : Nat) : Bool := inR [(377, 391)] pc
def slpF (pc : Nat) : Bool := inR [(295, 309)] pc

/-- The wake's invariant. -/
structure WI (s : Sys n) : Prop where
  cpu : ∀ c, WkOK s.g (s.cpu c)
  slr : ∀ c, slpR (s.cpu c).pc = true → s.g "rseq" ((s.cpu c).l "p") = (s.cpu c).l "sq" →
    RB (Wc s.g (s.cpu c)) ∨ ∃ x, oweR (s.cpu x) ((s.cpu c).l "p")
  slw : ∀ c, slpW (s.cpu c).pc = true → s.g "wseq" ((s.cpu c).l "p") = (s.cpu c).l "sq" →
    WB (Wc s.g (s.cpu c)) ((s.cpu c).l "need") ((s.cpu c).l "n") ∨
      ∃ x, oweW (s.cpu x) ((s.cpu c).l "p")
  slf : ∀ c, slpF (s.cpu c).pc = true → s.g "wseq" ((s.cpu c).l "p") = (s.cpu c).l "sq" →
    FB (Wc s.g (s.cpu c)) ((s.cpu c).l "n") ∨ ∃ x, oweW (s.cpu x) ((s.cpu c).l "p")

theorem WI_init : WI (init n) where
  cpu := fun c => by constructor <;> simp [init, inR]
  slr := fun c hr => by simp [init, slpR, inR] at hr
  slw := fun c hr => by simp [init, slpW, inR] at hr
  slf := fun c hr => by simp [init, slpF, inR] at hr

/-! ## Another CPU's facts -/

/-- Every pc of the ranges holds the pipe's lock, or nothing reaches it. -/
def rngHeld (R : List (Nat × Nat)) : Bool :=
  R.all fun r => (List.range (r.2 + 1 - r.1)).all fun d => deadPc (r.1 + d) || heldPc (r.1 + d)

theorem held_rng {R : List (Nat × Nat)} {pc : Nat} (hR : rngHeld R = true) (hr : inR R pc = true)
    (hal : deadPc pc = false) : heldPc pc = true := by
  simp only [inR, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨r, hm, h1, h2⟩ := hr
  have := List.all_eq_true.1 (List.all_eq_true.1 hR r hm) (pc - r.1)
    (List.mem_range.2 (by omega))
  rw [show r.1 + (pc - r.1) = pc by omega, hal] at this
  simpa using this

/-- A CPU's facts survive a step that leaves its pipe's words as they
were while it holds the lock, and counts no sequence word down. -/
theorem WkOK.frame {g g' : Store} {c : Cpu} (h : WkOK g c) (hal : deadPc c.pc = false)
    (hW : heldPc c.pc = true → Wc g' c = Wc g c)
    (hs : g "rseq" (c.l "p") ≤ g' "rseq" (c.l "p") ∧ g "wseq" (c.l "p") ≤ g' "wseq" (c.l "p")) :
    WkOK g' c := by
  exact {
    pk1 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.pk1 hr,
    pk2 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.pk2 hr,
    pk3 := h.pk3,
    pk4 := h.pk4,
    pk5 := fun hr => Nat.le_trans (h.pk5 hr) hs.1,
    cm1 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.cm1 hr,
    sk0 := h.sk0,
    sk1 := h.sk1,
    sk2 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.sk2 hr,
    sk3 := h.sk3,
    sk9 := h.sk9,
    sk4 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.sk4 hr,
    sk5 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.sk5 hr,
    sk6 := h.sk6,
    sk7 := h.sk7,
    sk8 := fun hr => Nat.le_trans (h.sk8 hr) hs.1,
    wr1 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wr1 hr,
    wr2 := h.wr2,
    wr3 := h.wr3,
    wr4 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wr4 hr,
    wr7 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wr7 hr,
    wr8 := h.wr8,
    wr9 := h.wr9,
    wr10 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wr10 hr,
    wr11 := h.wr11,
    wr12 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wr12 hr,
    wr13 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wr13 hr,
    wr14 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wr14 hr,
    wr15 := h.wr15,
    wr5 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wr5 hr,
    wr6 := fun hr => Nat.le_trans (h.wr6 hr) hs.2,
    wf1 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wf1 hr,
    wf2 := h.wf2,
    wf3 := h.wf3,
    wf4 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wf4 hr,
    wf0 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wf0 hr,
    wf9 := h.wf9,
    wf10 := h.wf10,
    wf11 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wf11 hr,
    wf12 := h.wf12,
    wf13 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wf13 hr,
    wf14 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wf14 hr,
    wf5 := h.wf5,
    wf6 := h.wf6,
    wf7 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.wf7 hr,
    wf8 := fun hr => Nat.le_trans (h.wf8 hr) hs.2,
    cl1 := h.cl1,
    cl2 := h.cl2,
    cl3 := h.cl3,
    cl4 := h.cl4,
    pr1 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.pr1 hr,
    pr2 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.pr2 hr,
    pr3 := h.pr3,
    pr4 := h.pr4,
    pr5 := h.pr5,
    pr6 := h.pr6,
    pr7 := h.pr7,
    pr8 := h.pr8,
    pr9 := h.pr9,
    pw1 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.pw1 hr,
    pw2 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.pw2 hr,
    pw3 := fun hr => by rw [hW (held_rng (by decide) hr hal)]; exact h.pw3 hr,
    pw4 := h.pw4,
    pw5 := h.pw5,
    pw6 := h.pw6,
    pw7 := h.pw7,
    pw8 := h.pw8,
    pw9 := h.pw9,
    pw10 := h.pw10
  }

/-! ## The lemma a step goes through -/

theorem sr_of {g : Store} {c : Cpu} (h : WkOK g c) (hr : slpR c.pc = true) :
    c.l "sq" ≤ g "rseq" (c.l "p") := by
  by_cases h1 : inR [(136, 148)] c.pc = true
  · exact h.pk5 h1
  · exact h.sk8 (by simp only [slpR, inR, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr h1 ⊢; omega)

theorem WI.gen (h : WI s) (hal : ∀ c, deadPc (s.cpu c).pc = false) (k : Fin n) (c' : Cpu)
    (g' : Store)
    (hfr : ∀ c, c ≠ k → heldPc (s.cpu c).pc = true → Wc g' (s.cpu c) = Wc s.g (s.cpu c))
    (hseq : ∀ P, s.g "rseq" P ≤ g' "rseq" P ∧ s.g "wseq" P ≤ g' "wseq" P)
    (hown : WkOK g' c')
    (hkR : slpR c'.pc = true → g' "rseq" (c'.l "p") = c'.l "sq" →
      RB (Wc g' c') ∨ ∃ x, oweR (upd s.cpu k c' x) (c'.l "p"))
    (hkW : slpW c'.pc = true → g' "wseq" (c'.l "p") = c'.l "sq" →
      WB (Wc g' c') (c'.l "need") (c'.l "n") ∨ ∃ x, oweW (upd s.cpu k c' x) (c'.l "p"))
    (hkF : slpF c'.pc = true → g' "wseq" (c'.l "p") = c'.l "sq" →
      FB (Wc g' c') (c'.l "n") ∨ ∃ x, oweW (upd s.cpu k c' x) (c'.l "p"))
    (hoR : ∀ c, c ≠ k → slpR (s.cpu c).pc = true →
      g' "rseq" ((s.cpu c).l "p") = s.g "rseq" ((s.cpu c).l "p") →
      (RB (Wc s.g (s.cpu c)) → RB (Wc g' (s.cpu c)) ∨ oweR c' ((s.cpu c).l "p")) ∧
      (oweR (s.cpu k) ((s.cpu c).l "p") → oweR c' ((s.cpu c).l "p")))
    (hoW : ∀ c, c ≠ k → slpW (s.cpu c).pc = true →
      g' "wseq" ((s.cpu c).l "p") = s.g "wseq" ((s.cpu c).l "p") →
      (WB (Wc s.g (s.cpu c)) ((s.cpu c).l "need") ((s.cpu c).l "n") →
        WB (Wc g' (s.cpu c)) ((s.cpu c).l "need") ((s.cpu c).l "n") ∨
          oweW c' ((s.cpu c).l "p")) ∧
      (oweW (s.cpu k) ((s.cpu c).l "p") → oweW c' ((s.cpu c).l "p")))
    (hoF : ∀ c, c ≠ k → slpF (s.cpu c).pc = true →
      g' "wseq" ((s.cpu c).l "p") = s.g "wseq" ((s.cpu c).l "p") →
      (FB (Wc s.g (s.cpu c)) ((s.cpu c).l "n") →
        FB (Wc g' (s.cpu c)) ((s.cpu c).l "n") ∨ oweW c' ((s.cpu c).l "p")) ∧
      (oweW (s.cpu k) ((s.cpu c).l "p") → oweW c' ((s.cpu c).l "p"))) :
    WI { s with g := g', cpu := upd s.cpu k c' } where
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hown
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).frame (hal c) (hfr c hck) (hseq _)
  slr := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hkR
    · simp only [upd_ne _ _ _ _ hck]
      intro hr hprem
      have hsr := sr_of (h.cpu c) hr
      have hsq := (hseq ((s.cpu c).l "p")).1
      obtain ⟨hA, hB⟩ := hoR c hck hr (by omega)
      have hk1 : oweR c' ((s.cpu c).l "p") → ∃ x, oweR (upd s.cpu k c' x) ((s.cpu c).l "p") :=
        fun ho => ⟨k, by rw [upd_same]; exact ho⟩
      rcases h.slr c hr (by omega) with hc | ⟨x, hx⟩
      · rcases hA hc with hc' | ho
        · exact Or.inl hc'
        · exact Or.inr (hk1 ho)
      · by_cases hxk : x = k
        · rw [hxk] at hx; exact Or.inr (hk1 (hB hx))
        · exact Or.inr ⟨x, by rw [upd_ne _ _ _ _ hxk]; exact hx⟩
  slw := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hkW
    · simp only [upd_ne _ _ _ _ hck]
      intro hr hprem
      have hsr := (h.cpu c).wr6 hr
      have hsq := (hseq ((s.cpu c).l "p")).2
      obtain ⟨hA, hB⟩ := hoW c hck hr (by omega)
      have hk1 : oweW c' ((s.cpu c).l "p") → ∃ x, oweW (upd s.cpu k c' x) ((s.cpu c).l "p") :=
        fun ho => ⟨k, by rw [upd_same]; exact ho⟩
      rcases h.slw c hr (by omega) with hc | ⟨x, hx⟩
      · rcases hA hc with hc' | ho
        · exact Or.inl hc'
        · exact Or.inr (hk1 ho)
      · by_cases hxk : x = k
        · rw [hxk] at hx; exact Or.inr (hk1 (hB hx))
        · exact Or.inr ⟨x, by rw [upd_ne _ _ _ _ hxk]; exact hx⟩
  slf := fun c => by
    by_cases hck : c = k
    · subst hck; simpa [upd_same] using hkF
    · simp only [upd_ne _ _ _ _ hck]
      intro hr hprem
      have hsr := (h.cpu c).wf8 hr
      have hsq := (hseq ((s.cpu c).l "p")).2
      obtain ⟨hA, hB⟩ := hoF c hck hr (by omega)
      have hk1 : oweW c' ((s.cpu c).l "p") → ∃ x, oweW (upd s.cpu k c' x) ((s.cpu c).l "p") :=
        fun ho => ⟨k, by rw [upd_same]; exact ho⟩
      rcases h.slf c hr (by omega) with hc | ⟨x, hx⟩
      · rcases hA hc with hc' | ho
        · exact Or.inl hc'
        · exact Or.inr (hk1 ho)
      · by_cases hxk : x = k
        · rw [hxk] at hx; exact Or.inr (hk1 (hB hx))
        · exact Or.inr ⟨x, by rw [upd_ne _ _ _ _ hxk]; exact hx⟩

/-! ## A step that writes none of its words -/

/-- The words the wake's invariant reads. -/
def wkWord (w : String) : Bool :=
  ["rcnt", "len", "readers", "writers", "rhead", "rfill", "rseq", "wseq"].contains w

theorem wv_words {g g' : Store} (P : Nat) (h : ∀ w i, wkWord w = true → g' w i = g w i) :
    wv g' P = wv g P := by
  unfold wv
  rw [h "rcnt" P rfl, h "len" P rfl, h "readers" P rfl, h "writers" P rfl, h "rhead" P rfl]
  congr 1; funext x; exact h _ _ rfl

/-- What each fact reads, by its range (printed by
files/pipe2_wake_tables.py). -/
def checks4 : List (List (Nat × Nat) × List String) :=
  [([(121, 125), (129, 131), (135, 136)], ["p"]),
   ([(123, 125), (129, 131), (135, 136)], ["p", "wr"]),
   ([(124, 125)], ["first", "wr"]),
   ([(129, 131), (135, 136)], ["wr"]),
   ([(136, 148)], ["p", "sq"]),
   ([(196, 197)], ["p", "rc"]),
   ([(582, 583)], ["got"]),
   ([(584, 611)], ["got", "rc", "rc0"]),
   ([(584, 584), (611, 611)], ["p", "rc"]),
   ([(590, 609)], ["rl", "t"]),
   ([(608, 609)], ["rc", "rc0", "rl", "t"]),
   ([(620, 623), (627, 629), (633, 635)], ["p"]),
   ([(621, 623), (627, 629), (633, 635)], ["p", "wr"]),
   ([(622, 623)], ["wr"]),
   ([(627, 629), (633, 635)], ["wr"]),
   ([(634, 644)], ["p", "sq"]),
   ([(339, 341), (350, 369), (376, 376), (411, 438)], ["p", "rd"]),
   ([(340, 341)], ["rd"]),
   ([(350, 369), (376, 376), (411, 438)], ["rd"]),
   ([(364, 366), (411, 435)], ["mg", "n", "p"]),
   ([(357, 366)], ["p", "rc"]),
   ([(358, 363)], ["mg"]),
   ([(359, 363)], ["n", "rc"]),
   ([(360, 363)], ["p", "rh"]),
   ([(361, 363)], ["lt", "rc", "rh"]),
   ([(362, 363)], ["lf", "lt", "p"]),
   ([(363, 364)], ["n", "p"]),
   ([(351, 366)], ["ln", "p"]),
   ([(352, 366)], ["ln", "room"]),
   ([(367, 367), (376, 376)], ["n", "need", "p"]),
   ([(377, 391)], ["p", "sq"]),
   ([(253, 255), (260, 272), (276, 283), (288, 290), (294, 296)], ["p", "rd"]),
   ([(254, 255)], ["rd"]),
   ([(260, 272), (276, 283), (288, 290), (294, 296)], ["rd"]),
   ([(268, 270), (276, 276), (288, 290), (294, 296)], ["mg", "n", "p"]),
   ([(261, 270)], ["p", "rc"]),
   ([(262, 266)], ["mg"]),
   ([(263, 266)], ["n", "rc"]),
   ([(264, 266)], ["p", "rh"]),
   ([(265, 266)], ["lt", "rc", "rh"]),
   ([(266, 266)], ["lf", "lt", "p"]),
   ([(267, 268)], ["n", "p"]),
   ([(271, 274)], ["mg"]),
   ([(276, 276)], ["mg"]),
   ([(288, 288), (294, 294)], ["n", "p"]),
   ([(295, 309)], ["p", "sq"]),
   ([(453, 478)], ["rdr"]),
   ([(485, 510)], ["rdr"]),
   ([(466, 467), (473, 473), (498, 499), (505, 505)], ["rdr"]),
   ([(463, 464), (471, 471), (495, 496), (503, 503)], ["rdr"]),
   ([(525, 527)], ["p", "rc"]),
   ([(526, 527)], ["p", "wr"]),
   ([(529, 529)], ["ev"]),
   ([(530, 530)], ["ev", "rc"]),
   ([(531, 531)], ["ev", "rc"]),
   ([(532, 532)], ["ev", "rc"]),
   ([(533, 533)], ["ev", "rc", "wr"]),
   ([(534, 534)], ["ev", "rc", "wr"]),
   ([(535, 535)], ["ev", "rc", "wr"]),
   ([(550, 553)], ["ln", "p"]),
   ([(551, 553)], ["p", "rc"]),
   ([(552, 553)], ["p", "rd"]),
   ([(555, 555)], ["ev"]),
   ([(556, 556)], ["ev", "ln", "rc"]),
   ([(557, 557)], ["ev", "ln", "rc"]),
   ([(558, 558)], ["ev", "ln", "rc"]),
   ([(559, 559)], ["ev", "ln", "rc", "rd"]),
   ([(560, 560)], ["ev", "ln", "rc", "rd"]),
   ([(561, 561)], ["ev", "ln", "rc", "rd"])]

/-- An instruction the wake's invariant does not see: it writes none of
its words, keeps every fact's locals and a sleeper's, starts no wait,
and leaves no debt unpaid. -/
def edge4 (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
  (match ins.wref? with
    | some r => !wkWord r.name
    | none => true) &&
  (succs pc ins).all fun q =>
    (checks4.all fun t => keepL ins (inR t.1) t.2 pc q) &&
    keepL ins slpR ["sq", "p"] pc q &&
    keepL ins slpW ["sq", "p", "need", "n"] pc q &&
    keepL ins slpF ["sq", "p", "n"] pc q &&
    stayL ins (inR [(282, 284), (436, 439), (500, 502), (505, 505)]) ["p"] pc q &&
    stayL ins (inR [(191, 201), (465, 465), (468, 471), (601, 609)]) ["p"] pc q &&
    stayL ins (inR [(584, 600), (610, 614)]) ["p", "got", "rc", "rc0"] pc q

/-- The instructions with a case of their own (printed by
files/pipe2_wake_tables.py), in files/pipe2_wake_step.lean. -/
def special4 (pc : Nat) : Bool :=
  [11, 12, 13, 16, 17, 95, 122, 123, 135, 191, 195, 196, 197, 201, 252, 253, 260, 261, 262, 263,
   264, 265, 266, 267, 270, 276, 280, 281, 284, 294, 338, 339, 350, 351, 356, 357, 358, 359, 360,
   361, 362, 363, 366, 376, 424, 429, 434, 435, 439, 452, 462, 464, 467, 470, 471, 473, 484, 494,
   496, 499, 502, 503, 505, 524, 525, 528, 529, 530, 531, 532, 533, 534, 549, 550, 551, 554, 555,
   556, 557, 558, 559, 560, 581, 583, 588, 589, 600, 601, 604, 605, 606, 607, 609, 610, 611, 614,
   620, 621, 633].contains pc

set_option maxRecDepth 100000 in
theorem quiet4_table :
    allPcs prog (fun pc ins => special4 pc || deadPc pc || edge4 pc ins) = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
theorem WI.quiet (hI : Inv s) (h : WI s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (he : edge4 (s.cpu k).pc ins = true) :
    WI (step prog s k v) := by
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
    constructor
    · rintro a b rfl; simp [edge4] at he
    · rintro t p rfl; simp [edge4] at he
  rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
  simp only [edge4, Bool.and_eq_true] at he
  obtain ⟨⟨-, hwr⟩, hall⟩ := he
  have hall' := List.all_eq_true.1 hall _ (exec_pc_succs s.g (s.cpu k) v ins)
  simp only [Bool.and_eq_true] at hall'
  obtain ⟨⟨⟨⟨⟨⟨hall', hk1⟩, hk2⟩, hk3⟩, hs1⟩, hs2⟩, hs3⟩ := hall'
  have hch : ∀ t ∈ checks4, keepL ins (inR t.1) t.2 (s.cpu k).pc
      (execInstr s.g (s.cpu k) v ins).2.pc = true := fun t ht => List.all_eq_true.1 hall' t ht
  have hw : ∀ w i, wkWord w = true → (execInstr s.g (s.cpu k) v ins).1 w i = s.g w i := by
    intro w i hlw
    refine exec_g_frame ins _ _ v (fun r hr e => ?_)
    rw [hr] at hwr
    simp only [Bool.not_eq_true'] at hwr
    rw [e.1, hwr] at hlw; cases hlw
  have hwv : ∀ P, wv (execInstr s.g (s.cpu k) v ins).1 P = wv s.g P := fun P => wv_words P hw
  have hrs : ∀ i, (execInstr s.g (s.cpu k) v ins).1 "rseq" i = s.g "rseq" i := fun i => hw _ i rfl
  have hws : ∀ i, (execInstr s.g (s.cpu k) v ins).1 "wseq" i = s.g "wseq" i := fun i => hw _ i rfl
  have hk := h.cpu k
  have hstR : ∀ P, oweR (s.cpu k) P → oweR (execInstr s.g (s.cpu k) v ins).2 P := by
    rintro P ⟨e, hr⟩
    obtain ⟨hq, hx⟩ := stayL_use hs1 hr s.g (s.cpu k) v
    exact ⟨by rw [hx "p" (by simp)]; exact e, hq⟩
  have hstW : ∀ P, oweW (s.cpu k) P → oweW (execInstr s.g (s.cpu k) v ins).2 P := by
    rintro P ⟨e, hr | ⟨hr, ht⟩⟩
    · obtain ⟨hq, hx⟩ := stayL_use hs2 hr s.g (s.cpu k) v
      exact ⟨by rw [hx "p" (by simp)]; exact e, Or.inl hq⟩
    · obtain ⟨hq, hx⟩ := stayL_use hs3 hr s.g (s.cpu k) v
      exact ⟨by rw [hx "p" (by simp)]; exact e, Or.inr ⟨hq, by
        rw [hx "got" (by simp), hx "rc" (by simp), hx "rc0" (by simp)]; exact ht⟩⟩
  refine h.gen (fun c => (hI.cpu c).alive) k _ _ (fun c _ _ => by simp only [Wc, hwv])
    (fun P => ⟨Nat.le_of_eq (hrs P).symm, Nat.le_of_eq (hws P).symm⟩) ?_ ?_ ?_ ?_
    (fun c _ _ _ => ⟨fun hc => Or.inl (by simpa only [Wc, hwv] using hc), hstR _⟩)
    (fun c _ _ _ => ⟨fun hc => Or.inl (by simpa only [Wc, hwv] using hc), hstW _⟩)
    (fun c _ _ _ => ⟨fun hc => Or.inl (by simpa only [Wc, hwv] using hc), hstW _⟩)
  · exact {
      pk1 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(121, 125), (129, 131), (135, 136)], ["p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pk1 hp
        simpa only [Wc, hx "p" (by simp), hwv, hrs, hws] using this,
      pk2 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(123, 125), (129, 131), (135, 136)], ["p", "wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pk2 hp
        simpa only [Wc, hx "p" (by simp), hx "wr" (by simp), hwv, hrs, hws] using this,
      pk3 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(124, 125)], ["first", "wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pk3 hp
        simpa only [Wc, hx "first" (by simp), hx "wr" (by simp), hwv, hrs, hws] using this,
      pk4 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(129, 131), (135, 136)], ["wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pk4 hp
        simpa only [Wc, hx "wr" (by simp), hwv, hrs, hws] using this,
      pk5 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(136, 148)], ["p", "sq"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pk5 hp
        simpa only [Wc, hx "p" (by simp), hx "sq" (by simp), hwv, hrs, hws] using this,
      cm1 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(196, 197)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.cm1 hp
        simpa only [Wc, hx "p" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      sk0 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(582, 583)], ["got"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk0 hp
        simpa only [Wc, hx "got" (by simp), hwv, hrs, hws] using this,
      sk1 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(584, 611)], ["got", "rc", "rc0"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk1 hp
        simpa only [Wc, hx "got" (by simp), hx "rc" (by simp), hx "rc0" (by simp), hwv, hrs, hws] using this,
      sk2 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(584, 584), (611, 611)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk2 hp
        simpa only [Wc, hx "p" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      sk3 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(590, 609)], ["rl", "t"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk3 hp
        simpa only [Wc, hx "rl" (by simp), hx "t" (by simp), hwv, hrs, hws] using this,
      sk9 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(608, 609)], ["rc", "rc0", "rl", "t"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk9 hp
        simpa only [Wc, hx "rc" (by simp), hx "rc0" (by simp), hx "rl" (by simp), hx "t" (by simp), hwv, hrs, hws] using this,
      sk4 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(620, 623), (627, 629), (633, 635)], ["p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk4 hp
        simpa only [Wc, hx "p" (by simp), hwv, hrs, hws] using this,
      sk5 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(621, 623), (627, 629), (633, 635)], ["p", "wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk5 hp
        simpa only [Wc, hx "p" (by simp), hx "wr" (by simp), hwv, hrs, hws] using this,
      sk6 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(622, 623)], ["wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk6 hp
        simpa only [Wc, hx "wr" (by simp), hwv, hrs, hws] using this,
      sk7 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(627, 629), (633, 635)], ["wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk7 hp
        simpa only [Wc, hx "wr" (by simp), hwv, hrs, hws] using this,
      sk8 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(634, 644)], ["p", "sq"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.sk8 hp
        simpa only [Wc, hx "p" (by simp), hx "sq" (by simp), hwv, hrs, hws] using this,
      wr1 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(339, 341), (350, 369), (376, 376), (411, 438)], ["p", "rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr1 hp
        simpa only [Wc, hx "p" (by simp), hx "rd" (by simp), hwv, hrs, hws] using this,
      wr2 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(340, 341)], ["rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr2 hp
        simpa only [Wc, hx "rd" (by simp), hwv, hrs, hws] using this,
      wr3 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(350, 369), (376, 376), (411, 438)], ["rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr3 hp
        simpa only [Wc, hx "rd" (by simp), hwv, hrs, hws] using this,
      wr4 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(364, 366), (411, 435)], ["mg", "n", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr4 hp
        simpa only [Wc, hx "mg" (by simp), hx "n" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      wr7 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(357, 366)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr7 hp
        simpa only [Wc, hx "p" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      wr8 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(358, 363)], ["mg"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr8 hp
        simpa only [Wc, hx "mg" (by simp), hwv, hrs, hws] using this,
      wr9 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(359, 363)], ["n", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr9 hp
        simpa only [Wc, hx "n" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      wr10 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(360, 363)], ["p", "rh"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr10 hp
        simpa only [Wc, hx "p" (by simp), hx "rh" (by simp), hwv, hrs, hws] using this,
      wr11 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(361, 363)], ["lt", "rc", "rh"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr11 hp
        simpa only [Wc, hx "lt" (by simp), hx "rc" (by simp), hx "rh" (by simp), hwv, hrs, hws] using this,
      wr12 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(362, 363)], ["lf", "lt", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr12 hp
        simpa only [Wc, hx "lf" (by simp), hx "lt" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      wr13 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(363, 364)], ["n", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr13 hp
        simpa only [Wc, hx "n" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      wr14 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(351, 366)], ["ln", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr14 hp
        simpa only [Wc, hx "ln" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      wr15 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(352, 366)], ["ln", "room"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr15 hp
        simpa only [Wc, hx "ln" (by simp), hx "room" (by simp), hwv, hrs, hws] using this,
      wr5 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(367, 367), (376, 376)], ["n", "need", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr5 hp
        simpa only [Wc, hx "n" (by simp), hx "need" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      wr6 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(377, 391)], ["p", "sq"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wr6 hp
        simpa only [Wc, hx "p" (by simp), hx "sq" (by simp), hwv, hrs, hws] using this,
      wf1 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(253, 255), (260, 272), (276, 283), (288, 290), (294, 296)], ["p", "rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf1 hp
        simpa only [Wc, hx "p" (by simp), hx "rd" (by simp), hwv, hrs, hws] using this,
      wf2 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(254, 255)], ["rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf2 hp
        simpa only [Wc, hx "rd" (by simp), hwv, hrs, hws] using this,
      wf3 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(260, 272), (276, 283), (288, 290), (294, 296)], ["rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf3 hp
        simpa only [Wc, hx "rd" (by simp), hwv, hrs, hws] using this,
      wf4 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(268, 270), (276, 276), (288, 290), (294, 296)], ["mg", "n", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf4 hp
        simpa only [Wc, hx "mg" (by simp), hx "n" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      wf0 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(261, 270)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf0 hp
        simpa only [Wc, hx "p" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      wf9 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(262, 266)], ["mg"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf9 hp
        simpa only [Wc, hx "mg" (by simp), hwv, hrs, hws] using this,
      wf10 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(263, 266)], ["n", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf10 hp
        simpa only [Wc, hx "n" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      wf11 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(264, 266)], ["p", "rh"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf11 hp
        simpa only [Wc, hx "p" (by simp), hx "rh" (by simp), hwv, hrs, hws] using this,
      wf12 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(265, 266)], ["lt", "rc", "rh"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf12 hp
        simpa only [Wc, hx "lt" (by simp), hx "rc" (by simp), hx "rh" (by simp), hwv, hrs, hws] using this,
      wf13 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(266, 266)], ["lf", "lt", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf13 hp
        simpa only [Wc, hx "lf" (by simp), hx "lt" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      wf14 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(267, 268)], ["n", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf14 hp
        simpa only [Wc, hx "n" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      wf5 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(271, 274)], ["mg"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf5 hp
        simpa only [Wc, hx "mg" (by simp), hwv, hrs, hws] using this,
      wf6 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(276, 276)], ["mg"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf6 hp
        simpa only [Wc, hx "mg" (by simp), hwv, hrs, hws] using this,
      wf7 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(288, 288), (294, 294)], ["n", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf7 hp
        simpa only [Wc, hx "n" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      wf8 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(295, 309)], ["p", "sq"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.wf8 hp
        simpa only [Wc, hx "p" (by simp), hx "sq" (by simp), hwv, hrs, hws] using this,
      cl1 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(453, 478)], ["rdr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.cl1 hp
        simpa only [Wc, hx "rdr" (by simp), hwv, hrs, hws] using this,
      cl2 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(485, 510)], ["rdr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.cl2 hp
        simpa only [Wc, hx "rdr" (by simp), hwv, hrs, hws] using this,
      cl3 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(466, 467), (473, 473), (498, 499), (505, 505)], ["rdr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.cl3 hp
        simpa only [Wc, hx "rdr" (by simp), hwv, hrs, hws] using this,
      cl4 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(463, 464), (471, 471), (495, 496), (503, 503)], ["rdr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.cl4 hp
        simpa only [Wc, hx "rdr" (by simp), hwv, hrs, hws] using this,
      pr1 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(525, 527)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pr1 hp
        simpa only [Wc, hx "p" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      pr2 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(526, 527)], ["p", "wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pr2 hp
        simpa only [Wc, hx "p" (by simp), hx "wr" (by simp), hwv, hrs, hws] using this,
      pr3 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(529, 529)], ["ev"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pr3 hp
        simpa only [Wc, hx "ev" (by simp), hwv, hrs, hws] using this,
      pr4 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(530, 530)], ["ev", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pr4 hp
        simpa only [Wc, hx "ev" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      pr5 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(531, 531)], ["ev", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pr5 hp
        simpa only [Wc, hx "ev" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      pr6 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(532, 532)], ["ev", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pr6 hp
        simpa only [Wc, hx "ev" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      pr7 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(533, 533)], ["ev", "rc", "wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pr7 hp
        simpa only [Wc, hx "ev" (by simp), hx "rc" (by simp), hx "wr" (by simp), hwv, hrs, hws] using this,
      pr8 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(534, 534)], ["ev", "rc", "wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pr8 hp
        simpa only [Wc, hx "ev" (by simp), hx "rc" (by simp), hx "wr" (by simp), hwv, hrs, hws] using this,
      pr9 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(535, 535)], ["ev", "rc", "wr"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pr9 hp
        simpa only [Wc, hx "ev" (by simp), hx "rc" (by simp), hx "wr" (by simp), hwv, hrs, hws] using this,
      pw1 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(550, 553)], ["ln", "p"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw1 hp
        simpa only [Wc, hx "ln" (by simp), hx "p" (by simp), hwv, hrs, hws] using this,
      pw2 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(551, 553)], ["p", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw2 hp
        simpa only [Wc, hx "p" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      pw3 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(552, 553)], ["p", "rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw3 hp
        simpa only [Wc, hx "p" (by simp), hx "rd" (by simp), hwv, hrs, hws] using this,
      pw4 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(555, 555)], ["ev"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw4 hp
        simpa only [Wc, hx "ev" (by simp), hwv, hrs, hws] using this,
      pw5 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(556, 556)], ["ev", "ln", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw5 hp
        simpa only [Wc, hx "ev" (by simp), hx "ln" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      pw6 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(557, 557)], ["ev", "ln", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw6 hp
        simpa only [Wc, hx "ev" (by simp), hx "ln" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      pw7 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(558, 558)], ["ev", "ln", "rc"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw7 hp
        simpa only [Wc, hx "ev" (by simp), hx "ln" (by simp), hx "rc" (by simp), hwv, hrs, hws] using this,
      pw8 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(559, 559)], ["ev", "ln", "rc", "rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw8 hp
        simpa only [Wc, hx "ev" (by simp), hx "ln" (by simp), hx "rc" (by simp), hx "rd" (by simp), hwv, hrs, hws] using this,
      pw9 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(560, 560)], ["ev", "ln", "rc", "rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw9 hp
        simpa only [Wc, hx "ev" (by simp), hx "ln" (by simp), hx "rc" (by simp), hx "rd" (by simp), hwv, hrs, hws] using this,
      pw10 := fun hr => by
        obtain ⟨hp, hx⟩ := keepL_use (hch ([(561, 561)], ["ev", "ln", "rc", "rd"]) (by decide)) hr s.g (s.cpu k) v
        have := hk.pw10 hp
        simpa only [Wc, hx "ev" (by simp), hx "ln" (by simp), hx "rc" (by simp), hx "rd" (by simp), hwv, hrs, hws] using this
    }
  · intro hr hs
    obtain ⟨hp, hx⟩ := keepL_use hk1 hr s.g (s.cpu k) v
    rw [hx "p" (by simp), hx "sq" (by simp), hrs] at hs
    rcases h.slr k hp hs with hc | ⟨x, hx'⟩
    · exact Or.inl (by simpa only [Wc, hx "p" (by simp), hwv] using hc)
    · refine Or.inr ⟨x, ?_⟩
      rw [hx "p" (by simp)]
      by_cases hxk : x = k
      · subst hxk; rw [upd_same]; exact hstR _ hx'
      · rw [upd_ne _ _ _ _ hxk]; exact hx'
  · intro hr hs
    obtain ⟨hp, hx⟩ := keepL_use hk2 hr s.g (s.cpu k) v
    rw [hx "p" (by simp), hx "sq" (by simp), hws] at hs
    rcases h.slw k hp hs with hc | ⟨x, hx'⟩
    · exact Or.inl (by simpa only [Wc, hx "p" (by simp), hx "need" (by simp), hx "n" (by simp),
        hwv] using hc)
    · refine Or.inr ⟨x, ?_⟩
      rw [hx "p" (by simp)]
      by_cases hxk : x = k
      · subst hxk; rw [upd_same]; exact hstW _ hx'
      · rw [upd_ne _ _ _ _ hxk]; exact hx'
  · intro hr hs
    obtain ⟨hp, hx⟩ := keepL_use hk3 hr s.g (s.cpu k) v
    rw [hx "p" (by simp), hx "sq" (by simp), hws] at hs
    rcases h.slf k hp hs with hc | ⟨x, hx'⟩
    · exact Or.inl (by simpa only [Wc, hx "p" (by simp), hx "n" (by simp), hwv] using hc)
    · refine Or.inr ⟨x, ?_⟩
      rw [hx "p" (by simp)]
      by_cases hxk : x = k
      · subst hxk; rw [upd_same]; exact hstW _ hx'
      · rw [upd_ne _ _ _ _ hxk]; exact hx'

end Files.Pipe2
