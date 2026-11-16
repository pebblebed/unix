-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.sigtake

/-!
# proc/sigtake_step.lean

proc/sigtake.lean's program, proved: the invariant of every reachable
state of any number of CPUs, and the theorems read off it.

* `take_own`, `take_group`: where `sig_take` clears a pending cell,
  the signal is pending in that set and not in the taker's mask (a
  blocked signal stays pending), it is the lowest such of the set,
  and the group's is taken only when none of the thread's own is
  deliverable.
* `sender_own`, `sender_group`: at each clear, the sender the take
  hands out (`fr`) is the slot's content for that signal, the
  thread's own (`tf`) or the group's (`gf`), read under the lock in
  the clear's section (`writes_locked` covers the slots' reads).
* `take_none`: `sig_take` answers 0 only when no signal is
  deliverable to the thread: a pending signal it does not block is
  never passed over. SIGKILL and SIGSTOP are in no mask
  (`unblockable`), so neither is ever passed over.
* `post_group_slot`, `post_thread_slot`: a send (sig_post_group,
  sig_post_thread) writes the sender's slot only while the signal's
  cell is clear, by proc_lock's holder: a second send while the
  signal is pending keeps the first's sender.
* `lock_exclusive`, `writes_locked`: every write of a pending cell, a
  sender's slot or a handler is by proc_lock's holder, and there is
  one holder. So the
  cell `sig_take` clears was set when it was read and was cleared by
  no other since: a pending signal is taken once.
* `outcome_drop`, `outcome_default`, `outcome_handler`: a signal is
  dropped as ignored only when its handler is SIG_IGN, or SIG_DFL
  and its default is to be ignored, and never SIGKILL or SIGSTOP; a
  handler is entered only for a handler's address and never for
  SIGKILL or SIGSTOP.
* `init_spared`, `init_drop`: the first process (pid 1) is never
  given a signal's default action, SIGKILL and SIGSTOP excepted
  (dropped for it at the send, proc/proc.c); a signal it would take
  by default is dropped, and only one whose action is SIG_DFL.
* `fault_handled`, `fault_reset`: a fault's signal (sig_fault_action)
  is handled only for a handler's address and a signal the thread
  does not block, never SIGKILL or SIGSTOP; SA_RESETHAND's reset is
  made only then, by the lock's holder.
* `action_put`, `unblockable`: rt_sigaction stores an action only for
  a signal that is neither; in every reachable state both have
  SIG_DFL.
* `scan_index`, `taken_index`, `scan_next`: every cell read or
  written is a signal's, the arrays indexed by the signal taken are
  indexed inside, and the scans' counter does not wrap.

The invariant. `Loc` is what a CPU's locals say by its pc alone, and
is proc/exec_stack.lean's kind of clause, closed the same way.
`CpuOK` adds what the locals say of memory: while the thread scans
under the lock, the cells below its counter are not deliverable
(`scan_o`, `scan_g`), what it read is what is there (`lpd_o` and the
like, `lfr_o`, `lfr_g` of a sender's slot, and `lps_g`, `lps_t` of
the cell a send sets, `lbl_f` of the mask a fault's action reads), and what it found is deliverable and the lowest (`found_o`,
`found_g`). These survive another CPU's step because that CPU does
not hold the lock and so writes no pending cell (`mutex`), and
writes no cell of this thread's mask (`CpuOK.set`).

A hundred and twenty-two pcs: ninety by one tactic (`plain_pc`: no
shared word written, every clause carried), nine stores by the
holder by another (`held_store`), and twenty-three by name.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Sigtake
open Model

/-! ## The invariant -/

variable {n : Nat} {s : Sys n}

/-- Signal `s'` is deliverable to thread `id` from its own pending
set: pending there and not in its mask. -/
def Down (g : Store) (id s' : Nat) : Prop :=
  g "tp" (id * 65 + s') ≠ 0 ∧ g "mk" (id * 65 + s') = 0

/-- And from the group's. -/
def Dgrp (g : Store) (id s' : Nat) : Prop :=
  g "gp" s' ≠ 0 ∧ g "mk" (id * 65 + s') = 0

/-- This CPU's thread owns proc_lock: from the successful CAS to the
release. -/
def holdsA (c : Cpu) : Prop :=
  (c.pc = 18 ∧ c.l "old" = 0) ∨ c.pc = 19 ∨ (22 ≤ c.pc ∧ c.pc ≤ 120)

/-- What a CPU's locals say by its pc alone. -/
def Loc (c : Cpu) : Prop :=
  (14 ≤ c.pc ∧ c.pc ≤ 120 → c.l "l" = 1) ∧
  (c.pc = 15 → c.l "me" = c.id) ∧
  (16 ≤ c.pc ∧ c.pc ≤ 21 → c.l "self" = c.id + 1) ∧
  (c.pc = 9 ∨ c.pc = 10 → 1 ≤ c.l "sig" ∧ c.l "sig" ≤ 64 ∧ c.l "sig" ≠ 9 ∧ c.l "sig" ≠ 19) ∧
  (24 ≤ c.pc ∧ c.pc ≤ 26 → c.l "sg" = 0) ∧
  (25 ≤ c.pc ∧ c.pc ≤ 26 → c.l "own" = 0) ∧
  (27 ≤ c.pc ∧ c.pc ≤ 73 → c.l "sg" ≤ 64 ∧ (c.l "own" = 0 ∨ (c.l "own" = 1 ∧ 1 ≤ c.l "sg"))) ∧
  (27 ≤ c.pc ∧ c.pc ≤ 35 → 1 ≤ c.l "s" ∧ c.l "s" ≤ 65) ∧
  (28 ≤ c.pc ∧ c.pc ≤ 34 → c.l "s" ≤ 64) ∧
  ((28 ≤ c.pc ∧ c.pc ≤ 31) ∨ c.pc = 34 → c.l "sg" = 0 ∧ c.l "own" = 0) ∧
  (c.pc = 32 → c.l "own" = 0 ∧ c.l "sg" = c.l "s") ∧
  (c.pc = 33 → c.l "own" = 1) ∧
  (c.pc = 27 ∨ c.pc = 35 ∨ c.pc = 36 → c.l "own" = 0 → c.l "sg" = 0) ∧
  (c.pc = 31 → c.l "pd" ≠ 0 ∧ c.l "bl" = 0) ∧
  (c.pc = 34 → c.l "pd" = 0 ∨ c.l "bl" ≠ 0) ∧
  (37 ≤ c.pc ∧ c.pc ≤ 46 → c.l "own" = 0) ∧
  (c.pc = 37 → c.l "sg" = 0) ∧
  (38 ≤ c.pc ∧ c.pc ≤ 45 → 1 ≤ c.l "s" ∧ c.l "s" ≤ 65) ∧
  (39 ≤ c.pc ∧ c.pc ≤ 44 → c.l "s" ≤ 64) ∧
  ((39 ≤ c.pc ∧ c.pc ≤ 42) ∨ c.pc = 44 → c.l "sg" = 0) ∧
  (c.pc = 42 → c.l "pd" ≠ 0 ∧ c.l "bl" = 0) ∧
  (c.pc = 44 → c.l "pd" = 0 ∨ c.l "bl" ≠ 0) ∧
  (48 ≤ c.pc ∧ c.pc ≤ 72 → 1 ≤ c.l "sg") ∧
  (50 ≤ c.pc ∧ c.pc ≤ 52 → c.l "own" = 1) ∧
  (c.pc = 53 ∨ c.pc = 54 → c.l "own" = 0) ∧
  (57 ≤ c.pc ∧ c.pc ≤ 72 → (c.l "sg" = 9 ∨ c.l "sg" = 19 → c.l "h" = 0)) ∧
  (c.pc = 58 ∨ c.pc = 59 → c.l "sg" ≠ 9 ∧ c.l "sg" ≠ 19 ∧
    (c.l "h" = 1 ∨ (c.l "h" = 0 ∧ (c.l "sg" = 17 ∨ c.l "sg" = 18 ∨ c.l "sg" = 23 ∨ c.l "sg" = 28)))) ∧
  (c.pc = 61 ∨ c.pc = 62 → c.l "h" = 0 ∧
    (c.l "sg" = 9 ∨ (c.l "sg" ≠ 17 ∧ c.l "sg" ≠ 18 ∧ c.l "sg" ≠ 23 ∧ c.l "sg" ≠ 28))) ∧
  (c.pc = 60 → c.l "sg" = 9 ∨ (c.l "h" ≠ 1 ∧
    (c.l "h" ≠ 0 ∨ (c.l "sg" ≠ 17 ∧ c.l "sg" ≠ 18 ∧ c.l "sg" ≠ 23 ∧ c.l "sg" ≠ 28)))) ∧
  (63 ≤ c.pc ∧ c.pc ≤ 67 → c.l "h" ≠ 0 ∧ c.l "h" ≠ 1 ∧ c.l "sg" ≠ 9 ∧ c.l "sg" ≠ 19) ∧
  (c.pc = 59 → c.l "act" = 1) ∧
  (c.pc = 62 → c.l "act" = 2) ∧
  (68 ≤ c.pc ∧ c.pc ≤ 70 → c.l "act" = 2 → c.l "h" = 0) ∧
  (c.pc = 70 → c.l "ini" ≠ 0 ∧ c.l "act" = 2 ∧ c.l "sg" ≠ 9 ∧ c.l "sg" ≠ 19) ∧
  (c.pc = 71 ∨ c.pc = 72 → c.l "act" = 2 → c.l "ini" = 0 ∨ c.l "sg" = 9 ∨ c.l "sg" = 19) ∧
  (77 ≤ c.pc ∧ c.pc ≤ 85 → 1 ≤ c.l "sig" ∧ c.l "sig" ≤ 64) ∧
  (79 ≤ c.pc ∧ c.pc ≤ 83 → (c.l "has_act" ≠ 0 → c.l "sig" ≠ 9 ∧ c.l "sig" ≠ 19)) ∧
  (c.pc = 81 ∨ c.pc = 82 → c.l "has_act" ≠ 0) ∧
  (88 ≤ c.pc ∧ c.pc ≤ 119 → 1 ≤ c.l "sig" ∧ c.l "sig" ≤ 64) ∧
  (c.pc = 91 ∨ c.pc = 92 ∨ c.pc = 99 ∨ c.pc = 100 → c.l "pd" = 0) ∧
  (c.pc = 111 ∨ c.pc = 112 → (c.l "sig" = 9 ∨ c.l "sig" = 19 → c.l "h" = 0)) ∧
  (113 ≤ c.pc ∧ c.pc ≤ 117 → c.l "h" ≠ 0 ∧ c.l "h" ≠ 1 ∧ c.l "bl" = 0 ∧ c.l "sig" ≠ 9 ∧
    c.l "sig" ≠ 19)

structure CpuOK (g : Store) (c : Cpu) : Prop where
  loc : Loc c
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  holds : holdsA c → g "owner" 1 = c.id + 1
  /-- What was read of the cell under the scan. -/
  lpd_o : c.pc = 29 ∨ c.pc = 30 ∨ c.pc = 31 ∨ c.pc = 34 → c.l "pd" = g "tp" (c.id * 65 + c.l "s")
  lbl_o : c.pc = 30 ∨ c.pc = 31 ∨ c.pc = 34 →
    1 ≤ c.l "s" ∧ c.l "s" ≤ 64 ∧ c.l "bl" = g "mk" (c.id * 65 + c.l "s")
  lpd_g : c.pc = 40 ∨ c.pc = 41 ∨ c.pc = 42 ∨ c.pc = 44 → c.l "pd" = g "gp" (c.l "s")
  lbl_g : c.pc = 41 ∨ c.pc = 42 ∨ c.pc = 44 →
    1 ≤ c.l "s" ∧ c.l "s" ≤ 64 ∧ c.l "bl" = g "mk" (c.id * 65 + c.l "s")
  /-- What was read of the sender's slot at the clear: the thread's
  own, and the group's. -/
  lfr_o : c.pc = 51 → c.l "fr" = g "tf" (c.id * 65 + c.l "sg")
  lfr_g : c.pc = 54 → c.l "fr" = g "gf" (c.l "sg")
  /-- What a send read of the cell it sets: the group's, and a
  thread's. -/
  lps_g : 90 ≤ c.pc ∧ c.pc ≤ 92 → c.l "pd" = g "gp" (c.l "sig")
  lps_t : 98 ≤ c.pc ∧ c.pc ≤ 100 → c.l "pd" = g "tp" (c.l "to" * 65 + c.l "sig")
  /-- What a fault's action read of the thread's mask. -/
  lbl_f : 112 ≤ c.pc ∧ c.pc ≤ 117 →
    1 ≤ c.l "sig" ∧ c.l "sig" ≤ 64 ∧ c.l "bl" = g "mk" (c.id * 65 + c.l "sig")
  /-- The thread's own signals below `s` are not deliverable. -/
  scan_o : 27 ≤ c.pc ∧ c.pc ≤ 35 ∧ c.l "sg" = 0 →
    ∀ s', 1 ≤ s' → s' < c.l "s" → s' ≤ 64 → ¬ Down g c.id s'
  /-- One of its own was found: deliverable, and the lowest. -/
  found_o : c.pc = 32 ∨ ((c.pc = 27 ∨ c.pc = 33 ∨ c.pc = 35 ∨ c.pc = 36 ∨ (47 ≤ c.pc ∧ c.pc ≤ 51)) ∧
      c.l "own" = 1) →
    1 ≤ c.l "sg" ∧ c.l "sg" ≤ 64 ∧ Down g c.id (c.l "sg") ∧
    ∀ s', 1 ≤ s' → s' < c.l "sg" → ¬ Down g c.id s'
  /-- None of its own is deliverable. -/
  none_o : (c.pc = 36 ∧ c.l "sg" = 0) ∨ (37 ≤ c.pc ∧ c.pc ≤ 46) ∨
      (47 ≤ c.pc ∧ c.pc ≤ 54 ∧ c.l "own" = 0) →
    ∀ s', 1 ≤ s' → s' ≤ 64 → ¬ Down g c.id s'
  scan_g : 38 ≤ c.pc ∧ c.pc ≤ 45 ∧ c.l "sg" = 0 →
    ∀ s', 1 ≤ s' → s' < c.l "s" → s' ≤ 64 → ¬ Dgrp g c.id s'
  found_g : 37 ≤ c.pc ∧ c.pc ≤ 54 ∧ c.l "own" = 0 ∧ c.l "sg" ≠ 0 →
    1 ≤ c.l "sg" ∧ c.l "sg" ≤ 64 ∧ Dgrp g c.id (c.l "sg") ∧
    ∀ s', 1 ≤ s' → s' < c.l "sg" → ¬ Dgrp g c.id s'
  none_g : (c.pc = 46 ∨ c.pc = 47) ∧ c.l "sg" = 0 →
    ∀ s', 1 ≤ s' → s' ≤ 64 → ¬ Dgrp g c.id s'

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  /-- SIGKILL and SIGSTOP have no handler and are in no mask. -/
  hd9 : s.g "hd" 9 = 0
  hd19 : s.g "hd" 19 = 0
  mk9 : ∀ t, s.g "mk" (t * 65 + 9) = 0 ∧ s.g "mk" (t * 65 + 19) = 0

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor
    case loc => simp [Loc, init]
    all_goals (intro hh; simp [init, holdsA] at hh ⊢)
  hd9 := rfl
  hd19 := rfl
  mk9 := fun _ => ⟨rfl, rfl⟩

/-- Another CPU's step keeps this CPU's clauses if it leaves alone
this CPU's `current` word and its mask's cells and, while this CPU
holds the lock, the owner word, the pending cells and the senders'
slots. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsA c → g' "owner" 1 = g "owner" 1)
    (htp : holdsA c → ∀ i, g' "tp" i = g "tp" i)
    (hgp : holdsA c → ∀ i, g' "gp" i = g "gp" i)
    (htf : holdsA c → ∀ i, g' "tf" i = g "tf" i)
    (hgf : holdsA c → ∀ i, g' "gf" i = g "gf" i)
    (hmk : ∀ s', 1 ≤ s' → s' ≤ 64 → g' "mk" (c.id * 65 + s') = g "mk" (c.id * 65 + s')) :
    CpuOK g' c where
  loc := h.loc
  cur := fun hp => by rw [hcur]; exact h.cur hp
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  lpd_o := fun hh => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    rw [htp hA]; exact h.lpd_o hh
  lbl_o := fun hh => by
    obtain ⟨a, b, e⟩ := h.lbl_o hh
    exact ⟨a, b, by rw [hmk _ a b]; exact e⟩
  lpd_g := fun hh => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    rw [hgp hA]; exact h.lpd_g hh
  lbl_g := fun hh => by
    obtain ⟨a, b, e⟩ := h.lbl_g hh
    exact ⟨a, b, by rw [hmk _ a b]; exact e⟩
  lfr_o := fun hh => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    rw [htf hA]; exact h.lfr_o hh
  lfr_g := fun hh => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    rw [hgf hA]; exact h.lfr_g hh
  lps_g := fun hh => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    rw [hgp hA]; exact h.lps_g hh
  lps_t := fun hh => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    rw [htp hA]; exact h.lps_t hh
  lbl_f := fun hh => by
    obtain ⟨a, b, e⟩ := h.lbl_f hh
    exact ⟨a, b, by rw [hmk _ a b]; exact e⟩
  scan_o := fun hh s' h1 h2 h3 => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    have := h.scan_o hh s' h1 h2 h3
    unfold Down at this ⊢; rw [htp hA, hmk _ h1 h3]; exact this
  found_o := fun hh => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    obtain ⟨a, b, d, e⟩ := h.found_o hh
    refine ⟨a, b, ?_, fun s' h1 h2 => ?_⟩
    · unfold Down at d ⊢; rw [htp hA, hmk _ a b]; exact d
    · have := e s' h1 h2
      unfold Down at this ⊢; rw [htp hA, hmk _ h1 (by omega)]; exact this
  none_o := fun hh s' h1 h2 => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    have := h.none_o hh s' h1 h2
    unfold Down at this ⊢; rw [htp hA, hmk _ h1 h2]; exact this
  scan_g := fun hh s' h1 h2 h3 => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    have := h.scan_g hh s' h1 h2 h3
    unfold Dgrp at this ⊢; rw [hgp hA, hmk _ h1 h3]; exact this
  found_g := fun hh => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    obtain ⟨a, b, d, e⟩ := h.found_g hh
    refine ⟨a, b, ?_, fun s' h1 h2 => ?_⟩
    · unfold Dgrp at d ⊢; rw [hgp hA, hmk _ a b]; exact d
    · have := e s' h1 h2
      unfold Dgrp at this ⊢; rw [hgp hA, hmk _ h1 (by omega)]; exact this
  none_g := fun hh s' h1 h2 => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    have := h.none_g hh s' h1 h2
    unfold Dgrp at this ⊢; rw [hgp hA, hmk _ h1 h2]; exact this

/-- A store by another CPU: to a word of no clause, or to another's
`current` or mask, or to a word only the lock's holder reads while
this CPU does not hold it. -/
theorem CpuOK.set {g : Store} {c : Cpu} (h : CpuOK g c) (nm : String) (i v : Nat)
    (hcur : nm = "current" → i ≠ c.id)
    (hown : nm = "owner" → ¬ holdsA c) (htp : nm = "tp" → ¬ holdsA c)
    (hgp : nm = "gp" → ¬ holdsA c)
    (htf : nm = "tf" → ¬ holdsA c) (hgf : nm = "gf" → ¬ holdsA c)
    (hmk : nm = "mk" → ∀ s', 1 ≤ s' → s' ≤ 64 → i ≠ c.id * 65 + s') :
    CpuOK (g.set nm i v) c := by
  refine h.frame ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Store.set_def]; split
    · rename_i e; exact absurd e.2.symm (hcur e.1.symm)
    · rfl
  · intro hA; simp only [Store.set_def]; split
    · rename_i e; exact absurd hA (hown e.1.symm)
    · rfl
  · intro hA j; simp only [Store.set_def]; split
    · rename_i e; exact absurd hA (htp e.1.symm)
    · rfl
  · intro hA j; simp only [Store.set_def]; split
    · rename_i e; exact absurd hA (hgp e.1.symm)
    · rfl
  · intro hA j; simp only [Store.set_def]; split
    · rename_i e; exact absurd hA (htf e.1.symm)
    · rfl
  · intro hA j; simp only [Store.set_def]; split
    · rename_i e; exact absurd hA (hgf e.1.symm)
    · rfl
  · intro s' h1 h2; simp only [Store.set_def]; split
    · rename_i e; exact absurd e.2.symm (hmk e.1.symm s' h1 h2)
    · rfl

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- Two holders of proc_lock are one CPU. -/
theorem mutex (h : Inv s) (c c' : Fin n) (hc : holdsA (s.cpu c)) (hc' : holdsA (s.cpu c')) :
    c = c' := by
  have h1 := (h.cpu c).holds hc
  have h2 := (h.cpu c').holds hc'
  rw [h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

/-! ## The step -/

set_option hygiene false in
/-- Rewrite the step at the pc `hp` names. The expressions are opened
after the branch is split (`evals`): a `decide` or an `if` whose
proposition is rewritten under it keeps its instance over the old
one, and then no lemma matches it and `split` cannot split
(HACKING.md). -/
macro "sstep" : tactic =>
  `(tactic| (simp only [step, prog_eq, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
      execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar, Ref.scalar_name,
      Ref.eval_at, Ref.at_name, eq_self, ite_true]))

/-- Open the expressions, in the goal and in the branch's hypothesis. -/
macro "evals" : tactic => `(tactic| (try simp only [Expr.eval] at *))

set_option hygiene false in
/-- The mover's locals at its pc, as facts. -/
macro "loc_facts" : tactic =>
  `(tactic| (have hl := hk.loc
             simp only [Loc, hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
               and_false, true_implies, false_implies, implies_true, and_self, or_self,
               or_false, false_or, or_true, true_or] at hl))

/-- The mover's `Loc` after its step: proc/exec_stack.lean's closer,
from the point where the step is rewritten. -/
macro "loc_tail" : tactic =>
  `(tactic| (
      simp only [Loc, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                 false_and, and_false, true_implies, false_implies, implies_true, and_self,
                 or_self, or_false, false_or, or_true, true_or]
        <;> (try simp only [upd_apply, String.reduceEq, ite_true, ite_false] at *)
        <;> (try split)
        <;> (try simp only [and_true, true_and])
        <;> (first | omega | trivial)))

set_option hygiene false in
/-- A clause the step neither establishes nor needs to argue: its
premise is false at the new pc, or it held before with the same
conclusion. -/
macro "carry " f:ident : tactic =>
  `(tactic| (
      intro hh
      (try simp only [hp, holdsA, upd_apply, String.reduceEq, ite_true, ite_false, Nat.reduceAdd,
                      Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
                      or_false, false_or, or_true, true_or, and_self, or_self, Store.set_def] at hh ⊢)
        <;> first
          | (exfalso; omega)
          | (refine hk.$f ?_ <;> (first | omega | (simp only [hp, holdsA, eq_self, true_or, or_true, true_and, and_true] <;> omega)))
          | (intros; exfalso; omega)))

macro "carry_any" : tactic =>
  `(tactic| first
      | carry cur | carry holds | carry lpd_o | carry lbl_o | carry lpd_g | carry lbl_g
      | carry lfr_o | carry lfr_g | carry lps_g | carry lps_t | carry lbl_f
      | carry scan_o | carry found_o | carry none_o | carry scan_g | carry found_g | carry none_g)

set_option hygiene false in
/-- A pc that writes no shared word and whose clauses all carry. -/
macro "plain_pc" : tactic =>
  `(tactic| (
      have hk := h.cpu k
      loc_facts
      sstep
      (try split) <;> (
        evals
        refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
        by_cases hck : c = k
        · rw [hck]; simp only [upd_same]
          constructor
          case loc => loc_tail
          all_goals carry_any
        · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c)))


set_option hygiene false in
/-- The same normal form, for a clause argued by hand: the goal's,
and the premise's. -/
macro "nfg" : tactic =>
  `(tactic| simp only [hp, holdsA, upd_apply, String.reduceEq, ite_true, ite_false, Nat.reduceAdd,
      Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
      or_false, false_or, or_true, true_or, and_self, or_self, Store.set_def])
set_option hygiene false in
macro "nfh" : tactic =>
  `(tactic| simp only [hp, holdsA, upd_apply, String.reduceEq, ite_true, ite_false, Nat.reduceAdd,
      Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
      or_false, false_or, or_true, true_or, and_self, or_self, Store.set_def] at hh)

set_option hygiene false in
/-- A clause of the memory invariant under a store to another word. -/
macro "mem_other" : tactic =>
  `(tactic| (simp only [Store.set_def, String.reduceEq, false_and, ite_false]
             first | exact h.hd9 | exact h.hd19 | exact h.mk9))

set_option hygiene false in
/-- The mover after its step, every clause carried. -/
macro "mover_carry" : tactic =>
  `(tactic| (rw [hck]; simp only [upd_same]
             constructor
             case loc => loc_tail
             all_goals carry_any))

set_option hygiene false in
/-- Another CPU when the lock's holder stores: it does not hold. -/
macro "other_unheld" : tactic =>
  `(tactic| (simp only [upd_ne _ _ _ _ hck]
             have hnA : ¬ holdsA (s.cpu c) := fun hA => hck (mutex h c k hA hkA)
             exact (h.cpu c).set _ _ _ (by simp) (fun _ => hnA) (fun _ => hnA) (fun _ => hnA) (fun _ => hnA)
               (fun _ => hnA) (by simp)))

set_option hygiene false in
/-- A store by the lock's holder to a pending cell or the owner word:
no clause of the mover's survives its pc, no other CPU holds. -/
macro "held_store" : tactic =>
  `(tactic| (
      have hk := h.cpu k
      have hkA : holdsA (s.cpu k) := Or.inr (Or.inr (by omega))
      loc_facts
      sstep
      evals
      refine ⟨ids_upd' h k _ rfl, fun c => ?_, ?_, ?_, ?_⟩
      · by_cases hck : c = k
        · mover_carry
        · other_unheld
      · mem_other
      · mem_other
      · mem_other))
theorem st0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ?_, ?_, ?_⟩
  · by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      case loc => loc_tail
      case cur => intro _; simp only [Store.set_def, and_self, ite_true]
      all_goals carry_any
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).set _ _ _ (fun _ => (id_ne h hck).symm) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp)
  · mem_other
  · mem_other
  · mem_other

theorem st1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 1) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ?_, ?_, ?_⟩
  · by_cases hck : c = k
    · mover_carry
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).set _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · mem_other
  · mem_other
  · mem_other

theorem st2 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 2) :
    Inv (step prog s k v) := by plain_pc

theorem st3 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 3) :
    Inv (step prog s k v) := by plain_pc

theorem st4 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 4) :
    Inv (step prog s k v) := by plain_pc

theorem st5 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 5) :
    Inv (step prog s k v) := by plain_pc

theorem st6 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 6) :
    Inv (step prog s k v) := by plain_pc

theorem st7 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 7) :
    Inv (step prog s k v) := by plain_pc

theorem st8 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 8) :
    Inv (step prog s k v) := by plain_pc

theorem st9 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 9) :
    Inv (step prog s k v) := by plain_pc

theorem st10 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 10) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ?_, ?_, ?_⟩
  · by_cases hck : c = k
    · mover_carry
    · simp only [upd_ne _ _ _ _ hck]
      have hne := id_ne h hck
      exact (h.cpu c).set _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun _ s' h1 h2 => by omega)
  · mem_other
  · mem_other
  · intro t
    simp only [Store.set_def, eq_self, true_and]
    constructor
    · split
      · omega
      · exact (h.mk9 t).1
    · split
      · omega
      · exact (h.mk9 t).2

theorem st11 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 11) :
    Inv (step prog s k v) := by plain_pc

theorem st12 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 12) :
    Inv (step prog s k v) := by plain_pc

theorem st13 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 13) :
    Inv (step prog s k v) := by plain_pc

theorem st14 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 14) :
    Inv (step prog s k v) := by plain_pc

theorem st15 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 15) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  have hc1 := hk.cur (by omega)
  rw [← hl.2] at hc1
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · mover_carry
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st16 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 16) :
    Inv (step prog s k v) := by plain_pc

theorem st17 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 17) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  obtain ⟨hl1, hl2⟩ := hl
  sstep
  evals
  simp only [hl1, hl2]
  by_cases e : s.g "owner" 1 = 0
  · simp only [e, ite_true]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_, ?_, ?_, ?_⟩
    · by_cases hck : c = k
      · rw [hck]; simp only [upd_same]
        constructor
        case loc => loc_tail
        case holds => intro _; simp only [Store.set_def, and_self, ite_true]
        all_goals carry_any
      · simp only [upd_ne _ _ _ _ hck]
        have hnA : ¬ holdsA (s.cpu c) := fun hA => by
          have := (h.cpu c).holds hA; omega
        exact (h.cpu c).set _ _ _ (by simp) (fun _ => hnA) (by simp) (by simp) (by simp) (by simp)
          (by simp)
    · mem_other
    · mem_other
    · mem_other
  · simp only [e, ite_false]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
    by_cases hck : c = k
    · mover_carry
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st18 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 18) :
    Inv (step prog s k v) := by plain_pc

theorem st19 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 19) :
    Inv (step prog s k v) := by plain_pc

theorem st20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 20) :
    Inv (step prog s k v) := by plain_pc

theorem st21 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 21) :
    Inv (step prog s k v) := by plain_pc

theorem st22 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 22) :
    Inv (step prog s k v) := by plain_pc

theorem st23 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 23) :
    Inv (step prog s k v) := by plain_pc

theorem st24 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 24) :
    Inv (step prog s k v) := by plain_pc

theorem st25 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 25) :
    Inv (step prog s k v) := by plain_pc

theorem st26 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 26) :
    Inv (step prog s k v) := by plain_pc

theorem st27 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 27) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  split <;> (
    evals
    refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      case loc => loc_tail
      case none_o =>
        first
          | carry none_o
          | (intro hh s' h1 h2
             nfh
             exact hk.scan_o (by omega) s' h1 (by omega) h2)
      all_goals carry_any
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c)

theorem st28 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 28) :
    Inv (step prog s k v) := by plain_pc

theorem st29 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 29) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case lbl_o => intro _; nfg; omega
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st30 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) := by plain_pc

theorem st31 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 31) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  have e1 := hk.lpd_o (by omega)
  have e2 := (hk.lbl_o (by omega)).2.2
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case found_o =>
      intro _
      nfg
      refine ⟨by omega, by omega, ?_, fun s' h1 h2 => hk.scan_o (by omega) s' h1 h2 (by omega)⟩
      unfold Down; rw [← e1, ← e2]; omega
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st32 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 32) :
    Inv (step prog s k v) := by plain_pc

theorem st33 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 33) :
    Inv (step prog s k v) := by plain_pc

theorem st34 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 34) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  have e1 := hk.lpd_o (by omega)
  have e2 := (hk.lbl_o (by omega)).2.2
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case scan_o =>
      intro hh s' h1 h2 h3
      nfh
      simp only [upd_apply, String.reduceEq, ite_true] at h2
      by_cases e : s' < (s.cpu k).l "s"
      · exact hk.scan_o (by omega) s' h1 e h3
      · have es : s' = (s.cpu k).l "s" := by omega
        rw [es]; unfold Down; rw [← e1, ← e2]; omega
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st35 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 35) :
    Inv (step prog s k v) := by plain_pc

theorem st36 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 36) :
    Inv (step prog s k v) := by plain_pc

theorem st37 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 37) :
    Inv (step prog s k v) := by plain_pc

theorem st38 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 38) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  split <;> (
    evals
    refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      case loc => loc_tail
      case none_g =>
        first
          | carry none_g
          | (intro hh s' h1 h2
             nfh
             exact hk.scan_g (by omega) s' h1 (by omega) h2)
      all_goals carry_any
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c)

theorem st39 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 39) :
    Inv (step prog s k v) := by plain_pc

theorem st40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 40) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case lbl_g => intro _; nfg; omega
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st41 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 41) :
    Inv (step prog s k v) := by plain_pc

theorem st42 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 42) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  have e1 := hk.lpd_g (by omega)
  have e2 := (hk.lbl_g (by omega)).2.2
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case found_g =>
      intro _
      nfg
      refine ⟨by omega, by omega, ?_, fun s' h1 h2 => hk.scan_g (by omega) s' h1 h2 (by omega)⟩
      unfold Dgrp; rw [← e1, ← e2]; omega
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st43 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 43) :
    Inv (step prog s k v) := by plain_pc

theorem st44 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 44) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  have e1 := hk.lpd_g (by omega)
  have e2 := (hk.lbl_g (by omega)).2.2
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case scan_g =>
      intro hh s' h1 h2 h3
      nfh
      simp only [upd_apply, String.reduceEq, ite_true] at h2
      by_cases e : s' < (s.cpu k).l "s"
      · exact hk.scan_g (by omega) s' h1 e h3
      · have es : s' = (s.cpu k).l "s" := by omega
        rw [es]; unfold Dgrp; rw [← e1, ← e2]; omega
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st45 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 45) :
    Inv (step prog s k v) := by plain_pc

theorem st46 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 46) :
    Inv (step prog s k v) := by plain_pc

theorem st47 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 47) :
    Inv (step prog s k v) := by plain_pc

theorem st48 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 48) :
    Inv (step prog s k v) := by plain_pc

theorem st49 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 49) :
    Inv (step prog s k v) := by plain_pc

theorem st50 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 50) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case lfr_o => intro _; nfg
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st51 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 51) :
    Inv (step prog s k v) := by held_store

theorem st52 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 52) :
    Inv (step prog s k v) := by plain_pc

theorem st53 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 53) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case lfr_g => intro _; nfg
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st54 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 54) :
    Inv (step prog s k v) := by held_store

theorem st55 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 55) :
    Inv (step prog s k v) := by plain_pc

theorem st56 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 56) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  have f9 : (s.cpu k).l "sg" = 9 → s.g "hd" ((s.cpu k).l "sg") = 0 := fun e => by rw [e]; exact h.hd9
  have f19 : (s.cpu k).l "sg" = 19 → s.g "hd" ((s.cpu k).l "sg") = 0 := fun e => by
    rw [e]; exact h.hd19
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · mover_carry
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st57 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 57) :
    Inv (step prog s k v) := by plain_pc

theorem st58 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 58) :
    Inv (step prog s k v) := by plain_pc

theorem st59 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 59) :
    Inv (step prog s k v) := by plain_pc

theorem st60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 60) :
    Inv (step prog s k v) := by plain_pc

theorem st61 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 61) :
    Inv (step prog s k v) := by plain_pc

theorem st62 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 62) :
    Inv (step prog s k v) := by plain_pc

theorem st63 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 63) :
    Inv (step prog s k v) := by plain_pc

theorem st64 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 64) :
    Inv (step prog s k v) := by plain_pc

theorem st65 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 65) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hkA : holdsA (s.cpu k) := Or.inr (Or.inr (by omega))
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ?_, ?_, ?_⟩
  · by_cases hck : c = k
    · mover_carry
    · other_unheld
  · simp only [Store.set_def, eq_self, true_and]; split
    · rfl
    · exact h.hd9
  · simp only [Store.set_def, eq_self, true_and]; split
    · rfl
    · exact h.hd19
  · mem_other

theorem st66 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 66) :
    Inv (step prog s k v) := by plain_pc

theorem st67 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 67) :
    Inv (step prog s k v) := by plain_pc

theorem st68 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 68) :
    Inv (step prog s k v) := by plain_pc

theorem st69 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 69) :
    Inv (step prog s k v) := by plain_pc

theorem st70 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 70) :
    Inv (step prog s k v) := by plain_pc

theorem st71 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 71) :
    Inv (step prog s k v) := by plain_pc

theorem st72 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 72) :
    Inv (step prog s k v) := by plain_pc

theorem st73 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 73) :
    Inv (step prog s k v) := by plain_pc

theorem st74 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 74) :
    Inv (step prog s k v) := by plain_pc

theorem st75 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 75) :
    Inv (step prog s k v) := by plain_pc

theorem st76 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 76) :
    Inv (step prog s k v) := by plain_pc

theorem st77 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 77) :
    Inv (step prog s k v) := by plain_pc

theorem st78 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 78) :
    Inv (step prog s k v) := by plain_pc

theorem st79 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 79) :
    Inv (step prog s k v) := by plain_pc

theorem st80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 80) :
    Inv (step prog s k v) := by plain_pc

theorem st81 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 81) :
    Inv (step prog s k v) := by plain_pc

theorem st82 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 82) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hkA : holdsA (s.cpu k) := Or.inr (Or.inr (by omega))
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ?_, ?_, ?_⟩
  · by_cases hck : c = k
    · mover_carry
    · other_unheld
  · simp only [Store.set_def, eq_self, true_and]; split
    · omega
    · exact h.hd9
  · simp only [Store.set_def, eq_self, true_and]; split
    · omega
    · exact h.hd19
  · mem_other

theorem st83 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 83) :
    Inv (step prog s k v) := by plain_pc

theorem st84 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 84) :
    Inv (step prog s k v) := by plain_pc

theorem st85 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 85) :
    Inv (step prog s k v) := by plain_pc

theorem st86 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 86) :
    Inv (step prog s k v) := by plain_pc

theorem st87 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 87) :
    Inv (step prog s k v) := by plain_pc

theorem st88 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 88) :
    Inv (step prog s k v) := by plain_pc

theorem st89 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 89) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case lps_g => intro _; nfg
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st90 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 90) :
    Inv (step prog s k v) := by plain_pc

theorem st91 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 91) :
    Inv (step prog s k v) := by plain_pc

theorem st92 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 92) :
    Inv (step prog s k v) := by held_store

theorem st93 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 93) :
    Inv (step prog s k v) := by plain_pc

theorem st94 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 94) :
    Inv (step prog s k v) := by held_store

theorem st95 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 95) :
    Inv (step prog s k v) := by plain_pc

theorem st96 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 96) :
    Inv (step prog s k v) := by plain_pc

theorem st97 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 97) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case lps_t => intro _; nfg
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st98 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 98) :
    Inv (step prog s k v) := by plain_pc

theorem st99 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 99) :
    Inv (step prog s k v) := by plain_pc

theorem st100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 100) :
    Inv (step prog s k v) := by held_store

theorem st101 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 101) :
    Inv (step prog s k v) := by plain_pc

theorem st102 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 102) :
    Inv (step prog s k v) := by held_store

theorem st103 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 103) :
    Inv (step prog s k v) := by plain_pc

theorem st104 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 104) :
    Inv (step prog s k v) := by plain_pc

theorem st105 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 105) :
    Inv (step prog s k v) := by held_store

theorem st106 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 106) :
    Inv (step prog s k v) := by held_store

theorem st107 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 107) :
    Inv (step prog s k v) := by plain_pc

theorem st108 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 108) :
    Inv (step prog s k v) := by plain_pc

theorem st109 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 109) :
    Inv (step prog s k v) := by plain_pc

theorem st110 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 110) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  have f9 : (s.cpu k).l "sig" = 9 → s.g "hd" ((s.cpu k).l "sig") = 0 := fun e => by rw [e]; exact h.hd9
  have f19 : (s.cpu k).l "sig" = 19 → s.g "hd" ((s.cpu k).l "sig") = 0 := fun e => by
    rw [e]; exact h.hd19
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · mover_carry
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st111 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 111) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, h.hd9, h.hd19, h.mk9⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case lbl_f => intro _; nfg; omega
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st112 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 112) :
    Inv (step prog s k v) := by plain_pc

theorem st113 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 113) :
    Inv (step prog s k v) := by plain_pc

theorem st114 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 114) :
    Inv (step prog s k v) := by plain_pc

theorem st115 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 115) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have hkA : holdsA (s.cpu k) := Or.inr (Or.inr (by omega))
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_, ?_, ?_, ?_⟩
  · by_cases hck : c = k
    · mover_carry
    · other_unheld
  · simp only [Store.set_def, eq_self, true_and]; split
    · rfl
    · exact h.hd9
  · simp only [Store.set_def, eq_self, true_and]; split
    · rfl
    · exact h.hd19
  · mem_other

theorem st116 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 116) :
    Inv (step prog s k v) := by plain_pc

theorem st117 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 117) :
    Inv (step prog s k v) := by plain_pc

theorem st118 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 118) :
    Inv (step prog s k v) := by plain_pc

theorem st119 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 119) :
    Inv (step prog s k v) := by plain_pc

theorem st120 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 120) :
    Inv (step prog s k v) := by held_store

theorem st121 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 121) :
    Inv (step prog s k v) := by plain_pc


/-! ## The invariant of every reachable state -/

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h122 : 122 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  pc_cases (s.cpu k).pc : 122 with hp
  · exact st0 s k v h hp
  · exact st1 s k v h hp
  · exact st2 s k v h hp
  · exact st3 s k v h hp
  · exact st4 s k v h hp
  · exact st5 s k v h hp
  · exact st6 s k v h hp
  · exact st7 s k v h hp
  · exact st8 s k v h hp
  · exact st9 s k v h hp
  · exact st10 s k v h hp
  · exact st11 s k v h hp
  · exact st12 s k v h hp
  · exact st13 s k v h hp
  · exact st14 s k v h hp
  · exact st15 s k v h hp
  · exact st16 s k v h hp
  · exact st17 s k v h hp
  · exact st18 s k v h hp
  · exact st19 s k v h hp
  · exact st20 s k v h hp
  · exact st21 s k v h hp
  · exact st22 s k v h hp
  · exact st23 s k v h hp
  · exact st24 s k v h hp
  · exact st25 s k v h hp
  · exact st26 s k v h hp
  · exact st27 s k v h hp
  · exact st28 s k v h hp
  · exact st29 s k v h hp
  · exact st30 s k v h hp
  · exact st31 s k v h hp
  · exact st32 s k v h hp
  · exact st33 s k v h hp
  · exact st34 s k v h hp
  · exact st35 s k v h hp
  · exact st36 s k v h hp
  · exact st37 s k v h hp
  · exact st38 s k v h hp
  · exact st39 s k v h hp
  · exact st40 s k v h hp
  · exact st41 s k v h hp
  · exact st42 s k v h hp
  · exact st43 s k v h hp
  · exact st44 s k v h hp
  · exact st45 s k v h hp
  · exact st46 s k v h hp
  · exact st47 s k v h hp
  · exact st48 s k v h hp
  · exact st49 s k v h hp
  · exact st50 s k v h hp
  · exact st51 s k v h hp
  · exact st52 s k v h hp
  · exact st53 s k v h hp
  · exact st54 s k v h hp
  · exact st55 s k v h hp
  · exact st56 s k v h hp
  · exact st57 s k v h hp
  · exact st58 s k v h hp
  · exact st59 s k v h hp
  · exact st60 s k v h hp
  · exact st61 s k v h hp
  · exact st62 s k v h hp
  · exact st63 s k v h hp
  · exact st64 s k v h hp
  · exact st65 s k v h hp
  · exact st66 s k v h hp
  · exact st67 s k v h hp
  · exact st68 s k v h hp
  · exact st69 s k v h hp
  · exact st70 s k v h hp
  · exact st71 s k v h hp
  · exact st72 s k v h hp
  · exact st73 s k v h hp
  · exact st74 s k v h hp
  · exact st75 s k v h hp
  · exact st76 s k v h hp
  · exact st77 s k v h hp
  · exact st78 s k v h hp
  · exact st79 s k v h hp
  · exact st80 s k v h hp
  · exact st81 s k v h hp
  · exact st82 s k v h hp
  · exact st83 s k v h hp
  · exact st84 s k v h hp
  · exact st85 s k v h hp
  · exact st86 s k v h hp
  · exact st87 s k v h hp
  · exact st88 s k v h hp
  · exact st89 s k v h hp
  · exact st90 s k v h hp
  · exact st91 s k v h hp
  · exact st92 s k v h hp
  · exact st93 s k v h hp
  · exact st94 s k v h hp
  · exact st95 s k v h hp
  · exact st96 s k v h hp
  · exact st97 s k v h hp
  · exact st98 s k v h hp
  · exact st99 s k v h hp
  · exact st100 s k v h hp
  · exact st101 s k v h hp
  · exact st102 s k v h hp
  · exact st103 s k v h hp
  · exact st104 s k v h hp
  · exact st105 s k v h hp
  · exact st106 s k v h hp
  · exact st107 s k v h hp
  · exact st108 s k v h hp
  · exact st109 s k v h hp
  · exact st110 s k v h hp
  · exact st111 s k v h hp
  · exact st112 s k v h hp
  · exact st113 s k v h hp
  · exact st114 s k v h hp
  · exact st115 s k v h hp
  · exact st116 s k v h hp
  · exact st117 s k v h hp
  · exact st118 s k v h hp
  · exact st119 s k v h hp
  · exact st120 s k v h hp
  · exact st121 s k v h hp
  · omega

theorem take_inv {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The theorems -/

/-- No two CPUs hold proc_lock. -/
theorem lock_exclusive {s : Sys n} (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : holdsA (s.cpu c)) (hc' : holdsA (s.cpu c')) : c = c' :=
  mutex (take_inv h) c c' hc hc'

/-- The pcs that write a pending cell, a sender's slot or a handler:
sig_take's two clears (inside sig_thread_take and sig_group_take)
and its reset, rt_sigaction's store, the sends' slots and cells
(sig_post_group, sig_post_thread), the cancel, and a fault's reset
(sig_fault_action). -/
def WritePc (pc : Nat) : Prop :=
  pc = 51 ∨ pc = 54 ∨ pc = 65 ∨ pc = 82 ∨ pc = 92 ∨ pc = 94 ∨ pc = 100 ∨ pc = 102 ∨
    pc = 105 ∨ pc = 106 ∨ pc = 115

/-- The pcs that read a sender's slot: sig_take's two takes, the
thread's own and the group's. -/
def SlotPc (pc : Nat) : Prop :=
  pc = 50 ∨ pc = 53

/-- Every such write, and every read of a sender's slot, is by the
lock's holder: with `lock_exclusive`, a pending cell and a handler
are sixty-four words each under proc_lock, a cell read set and
cleared by one holder was cleared by no other in between, and the
slot is read in the same section as the clear it goes with. -/
theorem writes_locked {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : WritePc (s.cpu c).pc ∨ SlotPc (s.cpu c).pc) :
    holdsA (s.cpu c) ∧ s.g "owner" 1 = (s.cpu c).id + 1 := by
  have hA : holdsA (s.cpu c) := Or.inr (Or.inr (by unfold WritePc SlotPc at hs; omega))
  exact ⟨hA, ((take_inv h).cpu c).holds hA⟩

/-- A CPU's local facts at a pc. -/
macro "at_loc " h:ident c:ident hs:ident : tactic =>
  `(tactic| (
      have hl := ((take_inv $h).cpu $c).loc
      simp only [Loc, $hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self, or_self,
                 or_false, false_or, or_true, true_or] at hl))

/-- The clear of a thread's own pending cell: the signal is one,
pending for the thread and not in its mask (a blocked signal stays
pending), and no lower signal of its own is deliverable. -/
theorem take_own {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hs : (s.cpu c).pc = 51) :
    1 ≤ (s.cpu c).l "sg" ∧ (s.cpu c).l "sg" ≤ 64 ∧ Down s.g (s.cpu c).id ((s.cpu c).l "sg") ∧
    ∀ s', 1 ≤ s' → s' < (s.cpu c).l "sg" → ¬ Down s.g (s.cpu c).id s' := by
  at_loc h c hs
  exact ((take_inv h).cpu c).found_o (by omega)

/-- The clear of the group's pending cell: the signal is one,
pending for the group and not in the taker's mask, no lower signal
of the group's is deliverable to it, and none of the thread's own is
deliverable at all: its own go first. -/
theorem take_group {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hs : (s.cpu c).pc = 54) :
    1 ≤ (s.cpu c).l "sg" ∧ (s.cpu c).l "sg" ≤ 64 ∧ Dgrp s.g (s.cpu c).id ((s.cpu c).l "sg") ∧
    (∀ s', 1 ≤ s' → s' < (s.cpu c).l "sg" → ¬ Dgrp s.g (s.cpu c).id s') ∧
    ∀ s', 1 ≤ s' → s' ≤ 64 → ¬ Down s.g (s.cpu c).id s' := by
  at_loc h c hs
  obtain ⟨a, b, d, e⟩ := ((take_inv h).cpu c).found_g (by omega)
  exact ⟨a, b, d, e, ((take_inv h).cpu c).none_o (by omega)⟩

/-- At the clear of a thread's own cell, the sender the take hands
out (`fr`, which sig_thread_take copies to out->from) is the thread's
slot for the signal as it is: read under the lock, in the section of
the clear. -/
theorem sender_own {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hs : (s.cpu c).pc = 51) :
    (s.cpu c).l "fr" = s.g "tf" ((s.cpu c).id * 65 + (s.cpu c).l "sg") :=
  ((take_inv h).cpu c).lfr_o hs

/-- And at the clear of the group's cell, the group's slot. -/
theorem sender_group {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hs : (s.cpu c).pc = 54) :
    (s.cpu c).l "fr" = s.g "gf" ((s.cpu c).l "sg") :=
  ((take_inv h).cpu c).lfr_g hs

/-- A send to the group writes the sender's slot only while the
signal's cell is clear, and by proc_lock's holder: a second send
while the signal is pending keeps the first's sender, which the take
then hands out (`sender_group`). -/
theorem post_group_slot {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 92) :
    holdsA (s.cpu c) ∧ s.g "owner" 1 = (s.cpu c).id + 1 ∧ 1 ≤ (s.cpu c).l "sig" ∧
    (s.cpu c).l "sig" ≤ 64 ∧ s.g "gp" ((s.cpu c).l "sig") = 0 := by
  at_loc h c hs
  have hA : holdsA (s.cpu c) := Or.inr (Or.inr (by omega))
  have e := ((take_inv h).cpu c).lps_g (by omega)
  exact ⟨hA, ((take_inv h).cpu c).holds hA, by omega, by omega, by rw [← e]; omega⟩

/-- And a send to a thread (`to`), its own slot and cell. -/
theorem post_thread_slot {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 100) :
    holdsA (s.cpu c) ∧ s.g "owner" 1 = (s.cpu c).id + 1 ∧ 1 ≤ (s.cpu c).l "sig" ∧
    (s.cpu c).l "sig" ≤ 64 ∧ s.g "tp" ((s.cpu c).l "to" * 65 + (s.cpu c).l "sig") = 0 := by
  at_loc h c hs
  have hA : holdsA (s.cpu c) := Or.inr (Or.inr (by omega))
  have e := ((take_inv h).cpu c).lps_t (by omega)
  exact ⟨hA, ((take_inv h).cpu c).holds hA, by omega, by omega, by rw [← e]; omega⟩

/-- sig_take finds none only when none is deliverable: no pending
signal the thread does not block is passed over. -/
theorem take_none {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 47) (h0 : (s.cpu c).l "sg" = 0) :
    ∀ s', 1 ≤ s' → s' ≤ 64 → ¬ Down s.g (s.cpu c).id s' ∧ ¬ Dgrp s.g (s.cpu c).id s' := by
  at_loc h c hs
  intro s' h1 h2
  exact ⟨((take_inv h).cpu c).none_o (by omega) s' h1 h2,
         ((take_inv h).cpu c).none_g (by omega) s' h1 h2⟩

/-- A cell read by the scans is a signal's. -/
theorem scan_index {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 28 ∨ (s.cpu c).pc = 29 ∨ (s.cpu c).pc = 39 ∨ (s.cpu c).pc = 40) :
    1 ≤ (s.cpu c).l "s" ∧ (s.cpu c).l "s" ≤ 64 := by
  rcases hs with hs | hs | hs | hs <;> (at_loc h c hs; omega)

/-- The scans' counter does not wrap. -/
theorem scan_next {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 34 ∨ (s.cpu c).pc = 44) : (s.cpu c).l "s" + 1 ≤ 65 := by
  rcases hs with hs | hs <;> (at_loc h c hs; omega)

/-- The signal taken indexes the senders' and the actions' arrays. -/
theorem taken_index {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : 48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 72) :
    1 ≤ (s.cpu c).l "sg" ∧ (s.cpu c).l "sg" ≤ 64 := by
  pc_cases (s.cpu c).pc : 48 .. 73 with hp
  all_goals first
    | omega
    | (at_loc h c hp; omega)

/-- A signal is dropped as ignored only if its handler is SIG_IGN,
or SIG_DFL and the signal is ignored by default; never SIGKILL or
SIGSTOP. The first process's other drop is `init_drop`'s. -/
theorem outcome_drop {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hs : (s.cpu c).pc = 58) :
    (s.cpu c).l "sg" ≠ 9 ∧ (s.cpu c).l "sg" ≠ 19 ∧
    ((s.cpu c).l "h" = 1 ∨ ((s.cpu c).l "h" = 0 ∧ ((s.cpu c).l "sg" = 17 ∨ (s.cpu c).l "sg" = 18 ∨
      (s.cpu c).l "sg" = 23 ∨ (s.cpu c).l "sg" = 28))) := by
  at_loc h c hs; omega

/-- The first process takes no signal by its default action: at the
end of sig_take's taken path, where its outcome is made, a group the
take found to be pid 1 (`ini`, sig_is_init's answer) has the default
only for SIGKILL or SIGSTOP, which proc/proc.c drops for it as they
are sent, so neither reaches its take. -/
theorem init_spared {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 72) (hi : (s.cpu c).l "ini" ≠ 0) :
    (s.cpu c).l "act" ≠ 2 ∨ (s.cpu c).l "sg" = 9 ∨ (s.cpu c).l "sg" = 19 := by
  at_loc h c hs; omega

/-- The first process's drop is of a signal whose action is SIG_DFL,
never SIGKILL or SIGSTOP. -/
theorem init_drop {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hs : (s.cpu c).pc = 70) :
    (s.cpu c).l "ini" ≠ 0 ∧ (s.cpu c).l "h" = 0 ∧ (s.cpu c).l "sg" ≠ 9 ∧
    (s.cpu c).l "sg" ≠ 19 := by
  at_loc h c hs; omega

/-- The default action is taken only for SIG_DFL. -/
theorem outcome_default {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 61) : (s.cpu c).l "h" = 0 := by
  at_loc h c hs; omega

/-- A handler is entered only for a handler's address, and never for
SIGKILL or SIGSTOP: neither is caught. -/
theorem outcome_handler {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 67) :
    (s.cpu c).l "h" ≠ 0 ∧ (s.cpu c).l "h" ≠ 1 ∧ (s.cpu c).l "sg" ≠ 9 ∧ (s.cpu c).l "sg" ≠ 19 := by
  at_loc h c hs; omega

/-- rt_sigaction stores an action only for a signal, and never for
SIGKILL or SIGSTOP. -/
theorem action_put {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hs : (s.cpu c).pc = 82) :
    1 ≤ (s.cpu c).l "sig" ∧ (s.cpu c).l "sig" ≤ 64 ∧ (s.cpu c).l "sig" ≠ 9 ∧
    (s.cpu c).l "sig" ≠ 19 := by
  at_loc h c hs; omega

/-- A fault's signal is handled (sig_fault_action's `hdl` set to 1)
only for a handler's address and a signal the faulting thread does
not block, and never for SIGKILL or SIGSTOP (`unblockable`: they
have SIG_DFL). The mask's cell is the thread's own, written by no
other CPU, so it is unblocked in memory as it was when read. -/
theorem fault_handled {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 117) :
    (s.cpu c).l "h" ≠ 0 ∧ (s.cpu c).l "h" ≠ 1 ∧ 1 ≤ (s.cpu c).l "sig" ∧ (s.cpu c).l "sig" ≤ 64 ∧
    (s.cpu c).l "sig" ≠ 9 ∧ (s.cpu c).l "sig" ≠ 19 ∧
    s.g "mk" ((s.cpu c).id * 65 + (s.cpu c).l "sig") = 0 := by
  at_loc h c hs
  have e := (((take_inv h).cpu c).lbl_f (by omega)).2.2
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by rw [← e]; omega⟩

/-- A fault's SA_RESETHAND reset stores SIG_DFL for a signal, by the
lock's holder (`writes_locked`), only when the fault is handled. -/
theorem fault_reset {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 115) :
    holdsA (s.cpu c) ∧ (s.cpu c).l "h" ≠ 0 ∧ (s.cpu c).l "h" ≠ 1 ∧ 1 ≤ (s.cpu c).l "sig" ∧
    (s.cpu c).l "sig" ≤ 64 ∧ s.g "mk" ((s.cpu c).id * 65 + (s.cpu c).l "sig") = 0 := by
  at_loc h c hs
  have e := (((take_inv h).cpu c).lbl_f (by omega)).2.2
  exact ⟨Or.inr (Or.inr (by omega)), by omega, by omega, by omega, by omega, by rw [← e]; omega⟩

/-- In every reachable state SIGKILL and SIGSTOP have the default
action and are in no thread's mask. -/
theorem unblockable {s : Sys n} (h : Reach prog (init n) s) :
    s.g "hd" 9 = 0 ∧ s.g "hd" 19 = 0 ∧ ∀ t, s.g "mk" (t * 65 + 9) = 0 ∧ s.g "mk" (t * 65 + 19) = 0 :=
  ⟨(take_inv h).hd9, (take_inv h).hd19, (take_inv h).mk9⟩

/-- info: 'Proc.Sigtake.take_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms take_inv
/-- info: 'Proc.Sigtake.take_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms take_group

end Proc.Sigtake
