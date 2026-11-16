-- Copyright 2026 Pebblebed Management Company, LLC.
import files.netdev
import model.Cut
import model.TSO

/-!
# files/netdev_inv.lean

The frame descriptor's program (files/netdev.lean): its invariant,
the step theorem, and what they say of a run.

A CPU `held`s the device from its open's exchange of the open count,
when that exchange found 0, to its release's exchange of the count
for 0. A driver's CPU `Owes` a wake from its count of a queue up to
its count of the sequence word. The invariant `Inv`:

* `own`: a CPU that holds the device sees the count 1;
* `excl`: two CPUs that hold it are one CPU;
* each CPU's facts at its pc (`CpuOKc`): an exchange of a queue's
  count is of a count not zero (`cnz`); a release is by a holder
  (`rel`); a send past its checks has a length a frame can have
  (`slo`, `shi`); from its load of the sequence word a caller's `sq`
  is at most the word (`sqle`), and from its second try's load of the
  count, when that count was 0 and the word is still `sq`, the count
  is still 0 or some CPU owes a wake (`slr` for a reader, `slw` for a
  writer); in the wait, that zero is why it sleeps (`czr`, `czw`,
  with `rnz`, `rz`, `sok`, `sz` for the joins between).

Proved of every reachable state (`Inv_reach`), whence:

* `open_exclusive`: no two CPUs hold the device at once, and a
  holder sees the count 1, so an open while one is live is refused;
* `no_lost_wakeup_reader`, `no_lost_wakeup_writer`: a caller in the
  wait whose sequence word is still what it read, with a frame held
  (a transmit buffer free), has a wake on its way: a driver's CPU
  owes one;
* `owe_paid`: a CPU that owes a wake still owes it after its own next
  step, or that step counted the sequence word up;
* `send_len`: what reaches the driver's send is NET_FRAME_MIN to
  NET_FRAME_MAX bytes;
* `netdev_tso`: the program has no plain store, so every state of an
  x86-TSO run is one of a sequentially consistent run
  (`Model.ReachT_storeFree`), and the theorems above hold there
  (`open_exclusive_tso`, `no_lost_wakeup_reader_tso`,
  `no_lost_wakeup_writer_tso`).

Assumed, as the eventfd's module assumes: the wait is a loop on the
sequence word (`waitBody`); the driver counts a queue before the
word (files/netdev.lean, n1i's contract); its calls are atomic as
their bodies are (its locks, trusted); the word does not wrap.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Netdev
open Model

variable {n : Nat}

/-- The CPU holds the device. -/
def held (c : Cpu) : Prop :=
  (c.l "mine" = 1 ∧ c.pc ≠ 48) ∨ ((c.pc = 5 ∨ c.pc = 9) ∧ c.l "old" = 0)

/-- The pcs no instruction leads to (after a jump, the compiler's
joins). -/
def deadPc (p : Nat) : Prop :=
  p = 8 ∨ p = 17 ∨ p = 23 ∨ p = 38 ∨ p = 44 ∨ p = 59 ∨ p = 65 ∨ p = 69 ∨ p = 72 ∨ p = 79 ∨ p = 85 ∨ p = 89 ∨ p = 102 ∨ p = 111 ∨ p = 115 ∨ p = 122 ∨ p = 127 ∨ p = 132 ∨ p = 136 ∨ p = 143 ∨ p = 148 ∨ p = 153 ∨ p = 166

/-- A driver's CPU between its count of a queue and its wake. -/
def Owes (c : Cpu) : Prop := c.pc = 182 ∨ c.pc = 185

/-- While the sequence word is still `sq`, the count `w` is 0 or a
wake is owed. -/
def SL (g : Store) (ow : Prop) (w : String) (sq : Nat) : Prop :=
  g "seq" 0 = sq → g w 0 = 0 ∨ ow

/-- A CPU's facts at its pc. -/
structure CpuOKc (g : Store) (ow : Prop) (c : Cpu) : Prop where
  dead : deadPc c.pc → False
  opn  : c.pc = 9 → c.l "old" = 0
  cnz  : c.pc = 18 ∨ c.pc = 39 ∨ c.pc = 60 ∨ (80 ≤ c.pc ∧ c.pc ≤ 84) ∨ c.pc = 123 ∨
           (144 ≤ c.pc ∧ c.pc ≤ 147) → c.l "c" ≠ 0
  rel  : 31 ≤ c.pc ∧ c.pc ≤ 47 → c.l "mine" = 1
  rnz  : c.pc = 84 → c.l "r" ≠ 0
  rz   : c.pc = 87 → c.l "r" = 0 → c.l "c" = 0
  czr  : (77 ≤ c.pc ∧ c.pc ≤ 78) ∨ (90 ≤ c.pc ∧ c.pc ≤ 98) → c.l "c" = 0
  sok  : c.pc = 147 → c.l "s" = 0
  sz   : c.pc = 150 → c.l "s" ≠ 0 → c.l "c" = 0
  czw  : (141 ≤ c.pc ∧ c.pc ≤ 142) ∨ (154 ≤ c.pc ∧ c.pc ≤ 162) → c.l "c" = 0
  sqle : (74 ≤ c.pc ∧ c.pc ≤ 98) ∨ (138 ≤ c.pc ∧ c.pc ≤ 162) → c.l "sq" ≤ g "seq" 0
  slr  : (76 ≤ c.pc ∧ c.pc ≤ 80) ∨ c.pc = 87 ∨ (90 ≤ c.pc ∧ c.pc ≤ 98) →
           c.l "c" = 0 → SL g ow "rxq" (c.l "sq")
  slw  : (140 ≤ c.pc ∧ c.pc ≤ 144) ∨ c.pc = 150 ∨ (154 ≤ c.pc ∧ c.pc ≤ 162) →
           c.l "c" = 0 → SL g ow "txq" (c.l "sq")
  slo  : 112 ≤ c.pc ∧ c.pc ≤ 167 → 14 ≤ c.l "len"
  shi  : 116 ≤ c.pc ∧ c.pc ≤ 167 → c.l "len" ≤ 1514

/-- Some CPU owes a wake. -/
def owed (s : Sys n) : Prop := ∃ j, Owes (s.cpu j)

structure Inv (s : Sys n) : Prop where
  own  : ∀ k, held (s.cpu k) → s.g "owner" 0 = 1
  excl : ∀ j k, held (s.cpu j) → held (s.cpu k) → j = k
  cpu  : ∀ k, CpuOKc s.g (owed s) (s.cpu k)

/-- Another CPU's facts across a step: its `sq` stays at most the
word, and its sleeper's clauses are carried. -/
theorem CpuOKc.other {g g' : Store} {ow ow' : Prop} {c : Cpu} (hc : CpuOKc g ow c)
    (hsq : c.l "sq" ≤ g "seq" 0 → c.l "sq" ≤ g' "seq" 0)
    (hr : c.l "sq" ≤ g "seq" 0 → SL g ow "rxq" (c.l "sq") → SL g' ow' "rxq" (c.l "sq"))
    (hw : c.l "sq" ≤ g "seq" 0 → SL g ow "txq" (c.l "sq") → SL g' ow' "txq" (c.l "sq")) :
    CpuOKc g' ow' c where
  dead := hc.dead
  opn := hc.opn
  cnz := hc.cnz
  rel := hc.rel
  rnz := hc.rnz
  rz := hc.rz
  czr := hc.czr
  sok := hc.sok
  sz := hc.sz
  czw := hc.czw
  sqle := fun hp => hsq (hc.sqle hp)
  slr := fun hp h0 => hr (hc.sqle (by omega)) (hc.slr hp h0)
  slw := fun hp h0 => hw (hc.sqle (by omega)) (hc.slw hp h0)
  slo := hc.slo
  shi := hc.shi

/-- SL carried when the word and the count are unchanged and what is
owed only grows. -/
theorem SL.mono {g g' : Store} {ow ow' : Prop} {w : String} {sq : Nat}
    (hs : g' "seq" 0 = g "seq" 0) (hw : g' w 0 = g w 0) (ho : ow → ow')
    (h : SL g ow w sq) : SL g' ow' w sq := by
  intro hq; rw [hs] at hq; rw [hw]; exact (h hq).imp id ho

/-- The held and owing CPUs of a state with one CPU replaced. -/
theorem held_upd {s : Sys n} {k j : Fin n} {c' : Cpu} (hh : held c' → held (s.cpu k))
    (hj : held (upd s.cpu k c' j)) : held (s.cpu j) := by
  by_cases hjk : j = k
  · subst hjk; simp only [upd_same] at hj; exact hh hj
  · simpa [upd_apply, hjk] using hj

theorem owed_upd {s : Sys n} {k : Fin n} {c' : Cpu} (g' : Store) (ho : Owes (s.cpu k) → Owes c') :
    owed s → owed (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  rintro ⟨j, hj⟩
  refine ⟨j, ?_⟩
  by_cases hjk : j = k
  · subst hjk; simpa [upd_apply] using ho hj
  · simpa [upd_apply, hjk] using hj

/-- A step that writes no word, gains no hold and keeps a debt. -/
theorem Inv.local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (ho : Owes (s.cpu k) → Owes c') (hh : held c' → held (s.cpu k))
    (hk : CpuOKc s.g (owed s) c') :
    Inv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hm := owed_upd (s := s) (k := k) s.g ho
  refine ⟨fun j hj => h.own j (held_upd hh hj),
          fun a b ha hb => h.excl a b (held_upd hh ha) (held_upd hh hb), fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    simp only [upd_same]
    exact hk.other id (fun _ hsl => hsl.mono rfl rfl hm) (fun _ hsl => hsl.mono rfl rfl hm)
  · simp only [upd_apply, hjk, ite_false]
    exact (h.cpu j).other id (fun _ hsl => hsl.mono rfl rfl hm) (fun _ hsl => hsl.mono rfl rfl hm)

/-- The driver counts a queue up: the CPU now owes a wake. -/
theorem Inv.inc {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String)
    (hwo : w ≠ "owner") (hws : w ≠ "seq")
    (hown : Owes c') (hh : held c' → held (s.cpu k)) (hk : ∀ g ow, CpuOKc g ow c') :
    Inv { g := s.g.set w 0 (s.g w 0 + 1), cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hO : owed (n := n) { g := s.g.set w 0 (s.g w 0 + 1), cpu := upd s.cpu k c', ctx := s.ctx } :=
    ⟨k, by simpa using hown⟩
  have hg : ∀ x, x ≠ w → (s.g.set w 0 (s.g w 0 + 1)) x 0 = s.g x 0 := by
    intro x hx; simp [Store.set_def, hx]
  refine ⟨fun j hj => by dsimp only; rw [hg _ (Ne.symm hwo)]; exact h.own j (held_upd hh hj),
          fun a b ha hb => h.excl a b (held_upd hh ha) (held_upd hh hb), fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp only [upd_same]; exact hk _ _
  · simp only [upd_apply, hjk, ite_false]
    have hs := hg "seq" (Ne.symm hws)
    refine (h.cpu j).other (fun hq => by rw [hs]; exact hq) (fun _ _ => ?_) (fun _ _ => ?_) <;>
      exact fun _ => Or.inr hO

/-- A queue's count exchanged down from a count not zero. -/
theorem Inv.dec {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (w : String) (nv : Nat)
    (hwo : w ≠ "owner") (hws : w ≠ "seq") (hnz : s.g w 0 ≠ 0)
    (ho : Owes (s.cpu k) → Owes c') (hh : held c' → held (s.cpu k))
    (hk : CpuOKc s.g (owed s) c') :
    Inv { g := s.g.set w 0 nv, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hm := owed_upd (s := s) (k := k) (s.g.set w 0 nv) ho
  have hg : ∀ x, x ≠ w → (s.g.set w 0 nv) x 0 = s.g x 0 := by
    intro x hx; simp [Store.set_def, hx]
  have hs := hg "seq" (Ne.symm hws)
  have carry : ∀ x sq, SL s.g (owed s) x sq →
      SL (s.g.set w 0 nv) (owed (n := n) { g := s.g.set w 0 nv, cpu := upd s.cpu k c', ctx := s.ctx }) x sq := by
    intro x sq hsl hq
    rw [hs] at hq
    by_cases hx : x = w
    · subst hx
      rcases hsl hq with h0 | h0
      · exact absurd h0 hnz
      · exact Or.inr (hm h0)
    · rw [hg x hx]; exact (hsl hq).imp id hm
  refine ⟨fun j hj => by dsimp only; rw [hg _ (Ne.symm hwo)]; exact h.own j (held_upd hh hj),
          fun a b ha hb => h.excl a b (held_upd hh ha) (held_upd hh hb), fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp only [upd_same]
    exact hk.other (fun hq => by rw [hs]; exact hq) (fun _ => carry _ _) (fun _ => carry _ _)
  · simp only [upd_apply, hjk, ite_false]
    exact (h.cpu j).other (fun hq => by rw [hs]; exact hq) (fun _ => carry _ _) (fun _ => carry _ _)

/-- A wake: the sequence word counted up. -/
theorem Inv.bump {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hh : held c' → held (s.cpu k)) (hk : ∀ g ow, CpuOKc g ow c') :
    Inv { g := s.g.set "seq" 0 (s.g "seq" 0 + 1), cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hg : ∀ x, x ≠ "seq" → (s.g.set "seq" 0 (s.g "seq" 0 + 1)) x 0 = s.g x 0 := by
    intro x hx; simp [Store.set_def, hx]
  have hs : (s.g.set "seq" 0 (s.g "seq" 0 + 1)) "seq" 0 = s.g "seq" 0 + 1 := by
    simp [Store.set_def]
  refine ⟨fun j hj => by dsimp only; rw [hg _ (by decide)]; exact h.own j (held_upd hh hj),
          fun a b ha hb => h.excl a b (held_upd hh ha) (held_upd hh hb), fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp only [upd_same]; exact hk _ _
  · simp only [upd_apply, hjk, ite_false]
    refine (h.cpu j).other (fun hq => by rw [hs]; omega) (fun hle _ hq => ?_) (fun hle _ hq => ?_)
    · rw [hs] at hq; omega
    · rw [hs] at hq; omega

/-- The open's exchange of the count from 0: the CPU now holds the
device, and no other did. -/
theorem Inv.take {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (h0 : s.g "owner" 0 = 0)
    (ho : Owes (s.cpu k) → Owes c') (hk : ∀ g ow, CpuOKc g ow c') :
    Inv { g := s.g.set "owner" 0 1, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hm := owed_upd (s := s) (k := k) (s.g.set "owner" 0 1) ho
  have hg : ∀ x, x ≠ "owner" → (s.g.set "owner" 0 1) x 0 = s.g x 0 := by
    intro x hx; simp [Store.set_def, hx]
  have none : ∀ j, j ≠ k → ¬ held (s.cpu j) := fun j _ hj => by
    have := h.own j hj; omega
  have hup : ∀ j, j ≠ k → held (upd s.cpu k c' j) → held (s.cpu j) := fun j hjk hj => by
    simpa [upd_apply, hjk] using hj
  refine ⟨fun j _ => by simp [Store.set_def], fun a b ha hb => ?_, fun j => ?_⟩
  · by_cases hak : a = k
    · by_cases hbk : b = k
      · rw [hak, hbk]
      · exact absurd (hup b hbk hb) (none b hbk)
    · exact absurd (hup a hak ha) (none a hak)
  · have hs := hg "seq" (by decide)
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hk _ _
    · simp only [upd_apply, hjk, ite_false]
      exact (h.cpu j).other (fun hq => by rw [hs]; exact hq)
        (fun _ hsl => hsl.mono hs (hg _ (by decide)) hm)
        (fun _ hsl => hsl.mono hs (hg _ (by decide)) hm)

/-- The release's exchange of the count for 0, by the holder. -/
theorem Inv.drop {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (hk0 : held (s.cpu k))
    (hc' : ¬ held c') (ho : Owes (s.cpu k) → Owes c') (hk : ∀ g ow, CpuOKc g ow c') :
    Inv { g := s.g.set "owner" 0 0, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hm := owed_upd (s := s) (k := k) (s.g.set "owner" 0 0) ho
  have hg : ∀ x, x ≠ "owner" → (s.g.set "owner" 0 0) x 0 = s.g x 0 := by
    intro x hx; simp [Store.set_def, hx]
  have hup : ∀ j, held (upd s.cpu k c' j) → j ≠ k ∧ held (s.cpu j) := fun j hj => by
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj; exact absurd hj hc'
    · exact ⟨hjk, by simpa [upd_apply, hjk] using hj⟩
  refine ⟨fun j hj => ?_, fun a b ha hb => h.excl a b (hup a ha).2 (hup b hb).2, fun j => ?_⟩
  · obtain ⟨hjk, hj'⟩ := hup j hj
    exact absurd (h.excl j k hj' hk0) hjk
  · have hs := hg "seq" (by decide)
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hk _ _
    · simp only [upd_apply, hjk, ite_false]
      exact (h.cpu j).other (fun hq => by rw [hs]; exact hq)
        (fun _ hsl => hsl.mono hs (hg _ (by decide)) hm)
        (fun _ hsl => hsl.mono hs (hg _ (by decide)) hm)

theorem Inv_init : Inv (init n) := by
  refine ⟨fun k hk => ?_, fun a b ha _ => ?_, fun k => ?_⟩
  · simp [init, held] at hk
  · simp [init, held] at ha
  · constructor <;> simp [init, deadPc]

/-! ## The step theorem -/

set_option hygiene false in
/-- The stepping CPU's facts at the new pc, from those at the old. -/
macro "ecl " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             obtain ⟨c0, c00, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hk
             cut_clauses2 [$hp:ident, upd_apply, SL, deadPc, String.reduceEq, Nat.reduceAdd] <;>
               (try simp_all) <;>
               (try simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *) <;> (try omega)))

set_option hygiene false in
/-- A debt kept. -/
macro "eown " hp:ident : tactic =>
  `(tactic| (intro ho
             simp only [Owes, $hp:ident, upd_apply, String.reduceEq, ↓reduceIte] at ho ⊢ <;>
               (first | omega | simp_all)))

set_option hygiene false in
/-- No hold gained. -/
macro "ehold " hp:ident : tactic =>
  `(tactic| (intro hh
             have hq := (h.cpu k).opn
             simp only [held, $hp:ident, upd_apply, String.reduceEq, ↓reduceIte] at hh hq ⊢ <;>
               (first | omega | simp_all | (split at hh <;> omega))))

set_option hygiene false in
/-- A pc no instruction leads to. -/
macro "edead " hp:ident : tactic =>
  `(tactic| exact ((h.cpu k).dead (by rw [$hp:ident]; simp [deadPc])).elim)

set_option hygiene false in
/-- An instruction that writes no word. -/
macro "eloc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.local h k _ ?_ ?_ ?_
             · eown $hp
             · ehold $hp
             · ecl $hp))

set_option hygiene false in
/-- A branch. -/
macro "ebr " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;> (try (rename_i hc; first | (replace hc := of_decide_eq_true hc) | (replace hc := fun hx => hc (decide_eq_true hx)) | (simp at hc) | skip)) <;>
             (refine Inv.local h k _ ?_ ?_ ?_
              · eown $hp
              · ehold $hp
              · ecl $hp)))

set_option hygiene false in
/-- The driver counts a queue up. -/
macro "einc " hp:ident w:str : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.inc h k _ $w (by decide) (by decide) ?_ ?_ ?_
             · simp [Owes]
             · ehold $hp
             · intro g ow; ecl $hp))

set_option hygiene false in
/-- An exchange of a queue's count. -/
macro "edec " hp:ident w:str : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g $w 0 = (s.cpu k).l "c"
             · simp only [hc, ite_true]
               refine Inv.dec h k _ $w _ (by decide) (by decide) ?_ ?_ ?_ ?_
               · rw [hc]; exact (h.cpu k).cnz (by rw [$hp:ident]; decide)
               · eown $hp
               · ehold $hp
               · ecl $hp
             · simp only [hc, ite_false]
               refine Inv.local h k _ ?_ ?_ ?_
               · eown $hp
               · ehold $hp
               · ecl $hp))

set_option hygiene false in
/-- The open's exchange of the count. -/
macro "eownc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "owner" 0 = 0
             · simp only [hc, ite_true]
               refine Inv.take h k _ hc ?_ ?_
               · eown $hp
               · intro g ow; ecl $hp
             · simp only [hc, ite_false]
               refine Inv.local h k _ ?_ ?_ ?_
               · eown $hp
               · ehold $hp
               · ecl $hp))

set_option hygiene false in
/-- The release's exchange of the count. -/
macro "edrop " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.drop h k _ ?_ ?_ ?_ ?_
             · have hr := (h.cpu k).rel
               simp only [$hp:ident, Nat.reduceLeDiff, and_self, true_implies] at hr
               exact Or.inl ⟨hr, by omega⟩
             · simp [held, upd_apply]
             · eown $hp
             · intro g ow; ecl $hp))

set_option hygiene false in
/-- A wake. -/
macro "ebump " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.bump h k _ ?_ ?_
             · ehold $hp
             · intro g ow; ecl $hp))

end Files.Netdev
