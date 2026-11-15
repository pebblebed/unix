-- Copyright 2026 Pebblebed Management Company, LLC.
import files.eventfd
import model.Cut
import model.TSO

/-!
# files/eventfd_inv.lean

The eventfd's program (files/eventfd.lean): its invariant, the step
theorem, and what they say of a run. files/eventfd_sim.py checks the
same clauses on executions.

A CPU `Owes` eventfd `e` a wake from the exchange of the count that
succeeded to its count of the sequence word. The invariant `Inv`:

* `max`: a count is at most EFD_MAX;
* each CPU's facts at its pc (`CpuOKc`): a read's exchange is of a
  count not zero and what it returns is that count (`cnz`, `rret`); a
  write's exchange has room for its value (`wroom`); from its load of
  the sequence word a caller's `sq` is at most the word (`sqle`), and
  from its second load of the count, while the word is still `sq`,
  the count is what that load read or some CPU owes the eventfd a
  wake (`sl`); in the wait, that count is why it sleeps: zero for a
  reader, no room for a writer's value (`czr`, `czw`).

Proved of every reachable state (`Inv_reach`), whence:

* `count_le`: a count never passes EFD_MAX, so the C's subtraction
  from EFD_MAX and its sum do not wrap;
* `count_step`: a step changes a count only as an exchange that
  succeeded: a read's, of the count it loaded, not zero, for zero; a
  write's, of the count it loaded for that plus its value;
* `read_ret`: what a read returns as a count is the count it
  exchanged for zero, not zero;
* `no_lost_wakeup_reader`, `no_lost_wakeup_writer`: a caller in
  `sleepq_wait`'s loop whose sequence word is still what it read,
  with a count to read (room for its value), has a wake on its way:
  some CPU owes the eventfd one;
* `owe_paid`: a CPU that owes a wake still owes it after its own
  next step, or that step counted the sequence word up;
* `eventfd_tso`: every state an x86-TSO run reaches is one a
  sequentially consistent run reaches, with every store buffer
  empty: the program has no plain store (`storeFree`). So the
  theorems above are theorems of x86-TSO runs (`count_le_tso`,
  `no_lost_wakeup_reader_tso`, `no_lost_wakeup_writer_tso`).

Assumed, as the pipe's module assumes: the wait is a loop on the
sequence word (`waitBody`) and the wake its count (`wake`); a
sequence word does not wrap (2^64 wakes of one eventfd).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Eventfd
open Model

variable {n : Nat}

/-- The CPU has exchanged `e`'s count and not yet counted its
sequence word up. -/
def Owes (c : Cpu) (e : Nat) : Prop :=
  c.l "e" = e ∧ (c.pc = 11 ∨ c.pc = 73 ∨ ((c.pc = 10 ∨ c.pc = 72) ∧ c.l "old" = c.l "c"))

/-- While the sequence word is still `sq`, the count is `cv` or a
wake is owed. -/
def SLc (g : Store) (ow : Nat → Prop) (e sq cv : Nat) : Prop :=
  g "seq" e = sq → g "count" e = cv ∨ ow e

/-- A CPU's facts at its pc, over the memory and who owes a wake. -/
structure CpuOKc (g : Store) (ow : Nat → Prop) (c : Cpu) : Prop where
  cnz   : 9 ≤ c.pc ∧ c.pc ≤ 13 → c.l "c" ≠ 0
  rret  : c.pc = 13 → c.l "r" = c.l "c"
  wroom : 71 ≤ c.pc ∧ c.pc ≤ 72 → c.l "v" ≤ EMAX - c.l "c"
  sqle  : (21 ≤ c.pc ∧ c.pc ≤ 31) ∨ (54 ≤ c.pc ∧ c.pc ≤ 64) → c.l "sq" ≤ g "seq" (c.l "e")
  sl    : (22 ≤ c.pc ∧ c.pc ≤ 31) ∨ (55 ≤ c.pc ∧ c.pc ≤ 64) →
            SLc g ow (c.l "e") (c.l "sq") (c.l "c")
  czr   : 23 ≤ c.pc ∧ c.pc ≤ 31 → c.l "c" = 0
  czw   : 56 ≤ c.pc ∧ c.pc ≤ 64 → EMAX - c.l "c" < c.l "v"

/-- Some CPU owes `e` a wake. -/
def owed (s : Sys n) (e : Nat) : Prop := ∃ j, Owes (s.cpu j) e

structure Inv (s : Sys n) : Prop where
  max : ∀ e, s.g "count" e ≤ EMAX
  cpu : ∀ k, CpuOKc s.g (owed s) (s.cpu k)

/-- Another CPU's facts across a step: its `sq` stays at most the
word, and its sleeper's clause is carried. -/
theorem CpuOKc.other {g g' : Store} {ow ow' : Nat → Prop} {c : Cpu} (hc : CpuOKc g ow c)
    (hsq : c.l "sq" ≤ g "seq" (c.l "e") → c.l "sq" ≤ g' "seq" (c.l "e"))
    (hsl : c.l "sq" ≤ g "seq" (c.l "e") → SLc g ow (c.l "e") (c.l "sq") (c.l "c") →
      SLc g' ow' (c.l "e") (c.l "sq") (c.l "c")) : CpuOKc g' ow' c where
  cnz := hc.cnz
  rret := hc.rret
  wroom := hc.wroom
  sqle := fun hr => hsq (hc.sqle hr)
  sl := fun hr => hsl (hc.sqle (by omega)) (hc.sl hr)
  czr := hc.czr
  czw := hc.czw

/-- A step that writes no word and leaves its CPU owing what it
owed. -/
theorem Inv.local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (ho : ∀ e, Owes (s.cpu k) e → Owes c' e)
    (hk : CpuOKc s.g (owed s) c') :
    Inv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hmono : ∀ e, owed s e → owed (n := n) { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } e := by
    rintro e ⟨j, hj⟩
    refine ⟨j, ?_⟩
    by_cases hjk : j = k
    · subst hjk; simpa [upd_apply] using ho e hj
    · simpa [upd_apply, hjk] using hj
  refine ⟨h.max, fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    simp only [upd_same]
    exact hk.other id (fun _ hsl hq => (hsl hq).imp id (hmono _))
  · simp only [upd_apply, hjk, ite_false]
    exact (h.cpu j).other id (fun _ hsl hq => (hsl hq).imp id (hmono _))

/-- An exchange that succeeded: the count is `nv`, and the CPU owes
the eventfd a wake. -/
theorem Inv.chg {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (nv : Nat) (hnv : nv ≤ EMAX)
    (hown : Owes c' ((s.cpu k).l "e"))
    (hk : ∀ g ow, CpuOKc g ow c') :
    Inv { g := s.g.set "count" ((s.cpu k).l "e") nv, cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun e => ?_, fun j => ?_⟩
  · simp only [Store.set_def]; split
    · exact hnv
    · exact h.max e
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hk _ _
    · simp only [upd_apply, hjk, ite_false]
      refine (h.cpu j).other (by simp [Store.set_def]) (fun _ hsl => ?_)
      intro hq
      by_cases he : (s.cpu j).l "e" = (s.cpu k).l "e"
      · exact Or.inr ⟨k, by simpa [upd_apply, he] using hown⟩
      · simp only [Store.set_def] at hq ⊢
        simp only [he, and_false, ite_false] at hq ⊢
        rcases hsl (by simpa using hq) with h1 | ⟨j0, hj0⟩
        · exact Or.inl h1
        · refine Or.inr ⟨j0, ?_⟩
          have : j0 ≠ k := by
            rintro rfl; exact he hj0.1.symm
          simpa [upd_apply, this] using hj0

/-- A wake: the sequence word counted up. -/
theorem Inv.bump {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hk : ∀ g ow, CpuOKc g ow c') :
    Inv { g := s.g.set "seq" ((s.cpu k).l "e") (s.g "seq" ((s.cpu k).l "e") + 1),
          cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun e => by simpa [Store.set_def] using h.max e, fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp only [upd_same]; exact hk _ _
  · simp only [upd_apply, hjk, ite_false]
    refine (h.cpu j).other ?_ (fun hle hsl => ?_)
    · intro hle; simp only [Store.set_def]; split
      · next hc => rw [hc.2] at hle; omega
      · exact hle
    · intro hq
      by_cases he : (s.cpu j).l "e" = (s.cpu k).l "e"
      · simp only [Store.set_def, he, and_self, ite_true] at hq
        rw [he] at hle; omega
      · simp only [Store.set_def] at hq ⊢
        simp only [he, and_false, ite_false] at hq ⊢
        rcases hsl (by simpa using hq) with h1 | ⟨j0, hj0⟩
        · exact Or.inl (by simpa using h1)
        · refine Or.inr ⟨j0, ?_⟩
          have : j0 ≠ k := by
            rintro rfl; exact he hj0.1.symm
          simpa [upd_apply, this] using hj0

theorem Inv_init : Inv (init n) := by
  refine ⟨fun e => by simp [init, EMAX], fun k => ?_⟩
  constructor <;> simp [init]

theorem EMAX_eq : EMAX = 18446744073709551614 := by decide

set_option hygiene false in
/-- The stepping CPU's facts at the new pc, from those at the old. -/
macro "ecl " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hk
             cut_clauses [$hp:ident, upd_apply, SLc, EMAX_eq, Nat.reduceAdd] <;>
               (try simp_all) <;>
               (try simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *) <;> (try omega)))

set_option hygiene false in
macro "eown " hp:ident : tactic =>
  `(tactic| (intro e ho
             simp only [Owes, $hp:ident, upd_apply, Nat.reduceEqDiff, false_or, or_false,
               and_false, false_and, or_self] at ho ⊢
             (try simp_all)))

set_option hygiene false in
/-- An instruction that writes no word. -/
macro "eloc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.local h k _ ?_ ?_
             · eown $hp
             · ecl $hp))

set_option hygiene false in
/-- A branch. -/
macro "ebr " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;> (try (rename_i hc; first | (replace hc := of_decide_eq_true hc) | (replace hc := fun hx => hc (decide_eq_true hx)) | (simp at hc) | skip)) <;>
             (refine Inv.local h k _ ?_ ?_
              · eown $hp
              · ecl $hp)))

set_option hygiene false in
/-- An exchange of the count. -/
macro "ecas " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             by_cases hc : s.g "count" ((s.cpu k).l "e") = (s.cpu k).l "c"
             · simp only [hc, ite_true]
               refine Inv.chg h k _ _ ?_ ?_ ?_
               · have hm := h.max ((s.cpu k).l "e")
                 have hw := (h.cpu k).wroom
                 simp only [$hp:ident, Nat.reduceLeDiff, true_and, and_true, true_implies,
                   EMAX_eq, false_and, and_false, false_implies, Nat.zero_le] at hw hm ⊢
                 (try omega)
               · simp [Owes, upd_apply, hc]
               · intro g ow; ecl $hp
             · simp only [hc, ite_false]
               refine Inv.local h k _ ?_ ?_
               · eown $hp
               · ecl $hp))

set_option hygiene false in
/-- A wake. -/
macro "ebump " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine Inv.bump h k _ ?_
             intro g ow; ecl $hp))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 89 with hp
  · ebr hp        -- 0
  · eloc hp       -- 1
  · eloc hp       -- 2
  · ebr hp        -- 3
  · ebr hp        -- 4
  · eloc hp       -- 5
  · ebr hp        -- 6
  · eloc hp       -- 7
  · ebr hp        -- 8
  · ecas hp       -- 9
  · ebr hp        -- 10
  · ebump hp      -- 11
  · eloc hp       -- 12
  · eloc hp       -- 13
  · eloc hp       -- 14
  · eloc hp       -- 15
  · ebr hp        -- 16
  · eloc hp       -- 17
  · eloc hp       -- 18
  · eloc hp       -- 19
  · eloc hp       -- 20
  · eloc hp       -- 21
  · ebr hp        -- 22
  · eloc hp       -- 23
  · eloc hp       -- 24
  · ebr hp        -- 25
  · eloc hp       -- 26
  · ebr hp        -- 27
  · eloc hp       -- 28
  · eloc hp       -- 29
  · eloc hp       -- 30
  · eloc hp       -- 31
  · ebr hp        -- 32
  · eloc hp       -- 33
  · eloc hp       -- 34
  · eloc hp       -- 35
  · eloc hp       -- 36
  · eloc hp       -- 37
  · eloc hp       -- 38
  · ebr hp        -- 39
  · eloc hp       -- 40
  · eloc hp       -- 41
  · ebr hp        -- 42
  · eloc hp       -- 43
  · eloc hp       -- 44
  · eloc hp       -- 45
  · ebr hp        -- 46
  · eloc hp       -- 47
  · ebr hp        -- 48
  · ebr hp        -- 49
  · eloc hp       -- 50
  · eloc hp       -- 51
  · eloc hp       -- 52
  · eloc hp       -- 53
  · eloc hp       -- 54
  · ebr hp        -- 55
  · eloc hp       -- 56
  · eloc hp       -- 57
  · ebr hp        -- 58
  · eloc hp       -- 59
  · ebr hp        -- 60
  · eloc hp       -- 61
  · eloc hp       -- 62
  · eloc hp       -- 63
  · eloc hp       -- 64
  · ebr hp        -- 65
  · eloc hp       -- 66
  · eloc hp       -- 67
  · eloc hp       -- 68
  · eloc hp       -- 69
  · eloc hp       -- 70
  · ecas hp       -- 71
  · ebr hp        -- 72
  · ebump hp      -- 73
  · eloc hp       -- 74
  · eloc hp       -- 75
  · eloc hp       -- 76
  · eloc hp       -- 77
  · eloc hp       -- 78
  · eloc hp       -- 79
  · eloc hp       -- 80
  · ebr hp        -- 81
  · eloc hp       -- 82
  · eloc hp       -- 83
  · ebr hp        -- 84
  · eloc hp       -- 85
  · eloc hp       -- 86
  · eloc hp       -- 87
  · eloc hp       -- 88
  · step_halted prog prog_eq h (s.cpu k).pc

theorem Inv_reach {s : Sys n} (hr : Reach prog (init n) s) : Inv s :=
  Reach.inv Inv_init (fun s i v h => Inv_step s i v h) hr

/-! ## What the invariant says of a run -/

/-- A count never passes EFD_MAX. -/
theorem count_le {s : Sys n} (hr : Reach prog (init n) s) (e : Nat) :
    s.g "count" e ≤ 2 ^ 64 - 2 :=
  (Inv_reach hr).max e

/-- What a read returns as a count is the count it exchanged for
zero, and not zero. -/
theorem read_ret {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 13) : (s.cpu k).l "r" = (s.cpu k).l "c" ∧ (s.cpu k).l "c" ≠ 0 :=
  ⟨((Inv_reach hr).cpu k).rret hp, ((Inv_reach hr).cpu k).cnz (by omega)⟩

/-- A reader in the wait whose sequence word is still what it read,
with a count to read, has a wake on its way. -/
theorem no_lost_wakeup_reader {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 23 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 31)
    (hq : s.g "seq" ((s.cpu k).l "e") = (s.cpu k).l "sq")
    (hc : s.g "count" ((s.cpu k).l "e") ≠ 0) :
    ∃ j, Owes (s.cpu j) ((s.cpu k).l "e") := by
  have hk := (Inv_reach hr).cpu k
  rcases hk.sl (by omega) hq with h1 | h1
  · exact absurd (h1.trans (hk.czr hp)) hc
  · exact h1

/-- A writer in the wait whose sequence word is still what it read,
with room for its value, has a wake on its way. -/
theorem no_lost_wakeup_writer {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 56 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 64)
    (hq : s.g "seq" ((s.cpu k).l "e") = (s.cpu k).l "sq")
    (hc : (s.cpu k).l "v" ≤ 2 ^ 64 - 2 - s.g "count" ((s.cpu k).l "e")) :
    ∃ j, Owes (s.cpu j) ((s.cpu k).l "e") := by
  have hk := (Inv_reach hr).cpu k
  rcases hk.sl (by omega) hq with h1 | h1
  · have := hk.czw hp
    rw [h1] at hc
    simp only [EMAX_eq] at this
    omega
  · exact h1

set_option maxRecDepth 20000 in
/-- The debt is paid: a CPU that owes a wake owes it after its own
next step, or that step counted the sequence word up. -/
theorem owe_paid (s : Sys n) (j : Fin n) (v : Nat) (e : Nat) (ho : Owes (s.cpu j) e) :
    Owes ((step prog s j v).cpu j) e ∨
      (step prog s j v).g "seq" e = s.g "seq" e + 1 := by
  obtain ⟨he, hp | hp | ⟨hp | hp, hc⟩⟩ := ho
  · right; step_simp hp prog_eq; simp [Store.set_def, he]
  · right; step_simp hp prog_eq; simp [Store.set_def, he]
  · left; step_simp hp prog_eq; simp [Owes, upd_apply, he, hc]
  · left; step_simp hp prog_eq; simp [Owes, upd_apply, he, hc]

set_option hygiene false in
macro "cs_q " hp:ident : tactic =>
  `(tactic| (left; step_simp $hp prog_eq; all_goals ((try split) <;> simp [Store.set_def])))

set_option hygiene false in
macro "cs_cas " hp:ident : tactic =>
  `(tactic| (have hk := (Inv_reach hr).cpu k
             have h1 := hk.cnz
             have h2 := hk.wroom
             have hm := (Inv_reach hr).max ((s.cpu k).l "e")
             simp only [EMAX_eq] at hm
             simp only [$hp:ident, Nat.reduceLeDiff, true_and, and_true, true_implies,
               EMAX_eq, false_and, and_false, false_implies] at h1 h2
             step_simp $hp prog_eq
             by_cases hc : s.g "count" ((s.cpu k).l "e") = (s.cpu k).l "c"
             · by_cases he : e = (s.cpu k).l "e"
               · right; simp [Store.set_def, hc, he, $hp:ident, EMAX_eq]; (try omega)
               · left; simp [Store.set_def, hc, he]
             · left; simp [Store.set_def, hc]))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- A step changes a count only as an exchange that succeeded: a
read's, of the count it loaded, not zero, for zero; a write's, of the
count it loaded for that plus its value, the sum at most EFD_MAX. -/
theorem count_step {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) (e : Nat) :
    (step prog s k v).g "count" e = s.g "count" e ∨
      (e = (s.cpu k).l "e" ∧ s.g "count" e = (s.cpu k).l "c" ∧
        (((s.cpu k).pc = 9 ∧ (s.cpu k).l "c" ≠ 0 ∧ (step prog s k v).g "count" e = 0) ∨
         ((s.cpu k).pc = 71 ∧ (s.cpu k).l "c" + (s.cpu k).l "v" ≤ 2 ^ 64 - 2 ∧
           (step prog s k v).g "count" e = (s.cpu k).l "c" + (s.cpu k).l "v"))) := by
  pc_cases (s.cpu k).pc : 89 with hp
  · cs_q hp    -- 0
  · cs_q hp    -- 1
  · cs_q hp    -- 2
  · cs_q hp    -- 3
  · cs_q hp    -- 4
  · cs_q hp    -- 5
  · cs_q hp    -- 6
  · cs_q hp    -- 7
  · cs_q hp    -- 8
  · cs_cas hp    -- 9
  · cs_q hp    -- 10
  · cs_q hp    -- 11
  · cs_q hp    -- 12
  · cs_q hp    -- 13
  · cs_q hp    -- 14
  · cs_q hp    -- 15
  · cs_q hp    -- 16
  · cs_q hp    -- 17
  · cs_q hp    -- 18
  · cs_q hp    -- 19
  · cs_q hp    -- 20
  · cs_q hp    -- 21
  · cs_q hp    -- 22
  · cs_q hp    -- 23
  · cs_q hp    -- 24
  · cs_q hp    -- 25
  · cs_q hp    -- 26
  · cs_q hp    -- 27
  · cs_q hp    -- 28
  · cs_q hp    -- 29
  · cs_q hp    -- 30
  · cs_q hp    -- 31
  · cs_q hp    -- 32
  · cs_q hp    -- 33
  · cs_q hp    -- 34
  · cs_q hp    -- 35
  · cs_q hp    -- 36
  · cs_q hp    -- 37
  · cs_q hp    -- 38
  · cs_q hp    -- 39
  · cs_q hp    -- 40
  · cs_q hp    -- 41
  · cs_q hp    -- 42
  · cs_q hp    -- 43
  · cs_q hp    -- 44
  · cs_q hp    -- 45
  · cs_q hp    -- 46
  · cs_q hp    -- 47
  · cs_q hp    -- 48
  · cs_q hp    -- 49
  · cs_q hp    -- 50
  · cs_q hp    -- 51
  · cs_q hp    -- 52
  · cs_q hp    -- 53
  · cs_q hp    -- 54
  · cs_q hp    -- 55
  · cs_q hp    -- 56
  · cs_q hp    -- 57
  · cs_q hp    -- 58
  · cs_q hp    -- 59
  · cs_q hp    -- 60
  · cs_q hp    -- 61
  · cs_q hp    -- 62
  · cs_q hp    -- 63
  · cs_q hp    -- 64
  · cs_q hp    -- 65
  · cs_q hp    -- 66
  · cs_q hp    -- 67
  · cs_q hp    -- 68
  · cs_q hp    -- 69
  · cs_q hp    -- 70
  · cs_cas hp    -- 71
  · cs_q hp    -- 72
  · cs_q hp    -- 73
  · cs_q hp    -- 74
  · cs_q hp    -- 75
  · cs_q hp    -- 76
  · cs_q hp    -- 77
  · cs_q hp    -- 78
  · cs_q hp    -- 79
  · cs_q hp    -- 80
  · cs_q hp    -- 81
  · cs_q hp    -- 82
  · cs_q hp    -- 83
  · cs_q hp    -- 84
  · cs_q hp    -- 85
  · cs_q hp    -- 86
  · cs_q hp    -- 87
  · cs_q hp    -- 88
  · left
    have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]

/-! ## x86-TSO -/

/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem eventfd_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem count_le_tso {T : SysT n} (h : ReachT prog (initT n) T) (e : Nat) :
    T.g "count" e ≤ 2 ^ 64 - 2 :=
  count_le (eventfd_tso h).1 e

theorem no_lost_wakeup_reader_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 23 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 31)
    (hq : T.g "seq" ((T.cpu k).l "e") = (T.cpu k).l "sq")
    (hc : T.g "count" ((T.cpu k).l "e") ≠ 0) :
    ∃ j, Owes (T.cpu j) ((T.cpu k).l "e") :=
  no_lost_wakeup_reader (eventfd_tso h).1 k hp hq hc

theorem no_lost_wakeup_writer_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 56 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 64)
    (hq : T.g "seq" ((T.cpu k).l "e") = (T.cpu k).l "sq")
    (hc : (T.cpu k).l "v" ≤ 2 ^ 64 - 2 - T.g "count" ((T.cpu k).l "e")) :
    ∃ j, Owes (T.cpu j) ((T.cpu k).l "e") :=
  no_lost_wakeup_writer (eventfd_tso h).1 k hp hq hc

/-- info: 'Files.Eventfd.Inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv_reach
/-- info: 'Files.Eventfd.count_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_step
/-- info: 'Files.Eventfd.eventfd_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eventfd_tso

end Files.Eventfd
