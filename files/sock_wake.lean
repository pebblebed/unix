-- Copyright 2026 Pebblebed Management Company, LLC.
import files.sock
import model.Cut
import model.TSO

/-!
# files/sock_wake.lean

No lost wakeup for a waiter on a socket's readiness word, of
files/sock.lean's program (PLAN.md, n2b; doc/sock-survey.md, 2 (b),
"The no-lost-wakeup statement"). files/sock_sim.py checks the same
clauses on executions (`wakeup`, `sqle`, `sl`, `weq`).

A CPU `Owes` slot `i` a wake from its change of `word[i]` (a
notification's exchange that succeeded, a creator's reset, the
abort's or a creator's kill) to its count of `wseq[i]`. The
invariant `WInv`, each CPU's facts at its pc (`WOK`): from its load
of the wait word a waiter's `sq` is at most the word (`sqle`); from
its load of the readiness word, while the wait word is still `sq`,
the readiness word is the one it loaded or some CPU owes the slot a
wake (`sl`); in the wait, the word it loaded is the one it was
asked to sleep on (`weq`).

Proved of every reachable state (`WInv_reach`), whence:

* `no_lost_wakeup`: a waiter in `sleepq_wait`'s loop whose wait word
  is still what it read has the readiness word still the value it
  sleeps on, or a wake on its way. The writer is the notification's
  handler, running in the daemon's write, or the abort: the
  statement is the eventfd's (files/eventfd_inv.lean,
  `no_lost_wakeup_reader`) with the daemon as the source. What it
  cannot say is that the daemon notifies;
* `owe_paid`: a CPU that owes a wake still owes it after its own
  next step, or that step counted the wait word up;
* `word_owed`: a step that changes a slot's readiness word leaves
  its CPU owing that slot a wake. With `owe_paid` this is the
  hypothesis files/epoll_wake.lean and poll make of a file ("every
  store that makes a file ready is followed by the same CPU, before
  anything else of its own, by the count of the file's generation
  and of the poll sequence"): the generation is `wseq[i]`
  (file_ops.gen), counted by `sock_wake`, which then notifies poll
  (files/sock_prims.h, trusted);
* `wseq_mono`: no step lowers a wait word;
* `sock_tso`: every state an x86-TSO run reaches is one a
  sequentially consistent run reaches, with every store buffer
  empty: the program has no plain store. So the theorems here, and
  those of files/sock_inv.lean and files/sock_cover.lean, are
  theorems of x86-TSO runs (`no_lost_wakeup_tso`).

Assumed, as the eventfd's module assumes: the wait is a loop on the
wait word (`waitBody`) and the wake its count (`wake`); a wait word
does not wrap (2^64 changes of one slot's word).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Sock
open Model

variable {n : Nat}

/-- The CPU has changed slot `i`'s readiness word and not yet counted
its wait word up. -/
def Owes (c : Cpu) (i : Nat) : Prop :=
  c.l "i" = i ∧ (c.pc = 13 ∨ c.pc = 21 ∨ c.pc = 58 ∨ c.pc = 99 ∨
    (c.pc = 57 ∧ c.l "old" = c.l "w"))

/-- While the wait word is still `sq`, the readiness word is `w` or
a wake is owed. -/
def SLc (g : Store) (ow : Nat → Prop) (i sq w : Nat) : Prop :=
  g "wseq" i = sq → g "word" i = w ∨ ow i

/-- A CPU's facts at its pc, over the memory and who owes a wake. -/
structure WOK (g : Store) (ow : Nat → Prop) (c : Cpu) : Prop where
  unr  : c.pc ≠ 78
  sqle : 74 ≤ c.pc ∧ c.pc ≤ 87 → c.l "sq" ≤ g "wseq" (c.l "i")
  sl   : 75 ≤ c.pc ∧ c.pc ≤ 87 → SLc g ow (c.l "i") (c.l "sq") (c.l "w")
  weq  : 79 ≤ c.pc ∧ c.pc ≤ 87 → c.l "w" = c.l "w0"

/-- Some CPU owes slot `i` a wake. -/
def owed (s : Sys n) (i : Nat) : Prop := ∃ j, Owes (s.cpu j) i

structure WInv (s : Sys n) : Prop where
  cpu : ∀ k, WOK s.g (owed s) (s.cpu k)

/-- Another CPU's facts across a step. -/
theorem WOK.other {g g' : Store} {ow ow' : Nat → Prop} {c : Cpu} (hc : WOK g ow c)
    (hsq : c.l "sq" ≤ g "wseq" (c.l "i") → c.l "sq" ≤ g' "wseq" (c.l "i"))
    (hsl : c.l "sq" ≤ g "wseq" (c.l "i") → SLc g ow (c.l "i") (c.l "sq") (c.l "w") →
      SLc g' ow' (c.l "i") (c.l "sq") (c.l "w")) : WOK g' ow' c where
  unr := hc.unr
  sqle := fun hr => hsq (hc.sqle hr)
  sl := fun hr => hsl (hc.sqle (by omega)) (hc.sl hr)
  weq := hc.weq

/-- A step that writes neither word of any slot and leaves its CPU
owing what it owed. -/
theorem WInv.local {s : Sys n} (h : WInv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ i, g' "wseq" i = s.g "wseq" i) (hd : ∀ i, g' "word" i = s.g "word" i)
    (ho : ∀ e, Owes (s.cpu k) e → Owes c' e)
    (hk : WOK s.g (owed s) c') :
    WInv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hmono : ∀ e, owed s e → owed (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx } e := by
    rintro e ⟨j, hj⟩
    refine ⟨j, ?_⟩
    by_cases hjk : j = k
    · subst hjk; simpa [upd_apply] using ho e hj
    · simpa [upd_apply, hjk] using hj
  have hcar : ∀ c : Cpu, WOK s.g (owed s) c →
      WOK g' (owed (n := n) { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) c := by
    intro c hc
    refine hc.other (by rw [hw]; exact id) (fun _ hsl hq => ?_)
    rw [hw] at hq; rw [hd]
    exact (hsl hq).imp id (hmono _)
  refine ⟨fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk
    simp only [upd_same]
    exact hcar _ hk
  · simp only [upd_apply, hjk, ite_false]
    exact hcar _ (h.cpu j)

/-- A change of a readiness word: the CPU owes the slot a wake. -/
theorem WInv.chg {s : Sys n} (h : WInv s) (k : Fin n) (c' : Cpu) (nv : Nat)
    (hown : Owes c' ((s.cpu k).l "i"))
    (hk : ∀ g ow, WOK g ow c') :
    WInv { g := s.g.set "word" ((s.cpu k).l "i") nv, cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp only [upd_same]; exact hk _ _
  · simp only [upd_apply, hjk, ite_false]
    refine (h.cpu j).other (by simp [Store.set_def]) (fun _ hsl => ?_)
    intro hq
    by_cases he : (s.cpu j).l "i" = (s.cpu k).l "i"
    · exact Or.inr ⟨k, by simpa [upd_apply, he] using hown⟩
    · simp only [Store.set_def] at hq ⊢
      simp only [he, and_false, ite_false] at hq ⊢
      rcases hsl (by simpa using hq) with h1 | ⟨j0, hj0⟩
      · exact Or.inl h1
      · refine Or.inr ⟨j0, ?_⟩
        by_cases hj0k : j0 = k
        · subst hj0k; exact absurd hj0.1.symm he
        · simpa [upd_apply, hj0k] using hj0

/-- A wake: the wait word counted up. -/
theorem WInv.bump {s : Sys n} (h : WInv s) (k : Fin n) (c' : Cpu)
    (hk : ∀ g ow, WOK g ow c') :
    WInv { g := s.g.set "wseq" ((s.cpu k).l "i") (s.g "wseq" ((s.cpu k).l "i") + 1),
           cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun j => ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp only [upd_same]; exact hk _ _
  · simp only [upd_apply, hjk, ite_false]
    refine (h.cpu j).other ?_ (fun hle hsl => ?_)
    · intro hle; simp only [Store.set_def]; split
      · next hc => rw [hc.2] at hle; omega
      · exact hle
    · intro hq
      by_cases he : (s.cpu j).l "i" = (s.cpu k).l "i"
      · simp only [Store.set_def, he, and_self, ite_true] at hq
        rw [he] at hle; omega
      · simp only [Store.set_def] at hq ⊢
        simp only [he, and_false, ite_false] at hq ⊢
        rcases hsl (by simpa using hq) with h1 | ⟨j0, hj0⟩
        · exact Or.inl (by simpa using h1)
        · refine Or.inr ⟨j0, ?_⟩
          by_cases hj0k : j0 = k
          · subst hj0k; exact absurd hj0.1.symm he
          · simpa [upd_apply, hj0k] using hj0

theorem WInv_init : WInv (init n) := by
  refine ⟨fun k => ?_⟩
  constructor <;> simp [init]

set_option hygiene false in
/-- The stepping CPU's facts at the new pc, from those at the old. -/
macro "wcl " hp:ident : tactic =>
  `(tactic| (have hk := h.cpu k
             obtain ⟨c1, c2, c3, c4⟩ := hk
             cut_clauses [$hp:ident, upd_apply, SLc, Nat.reduceAdd] <;>
               (try simp_all) <;>
               (try simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *) <;> (try omega)))

set_option hygiene false in
macro "wown " hp:ident : tactic =>
  `(tactic| (intro e ho
             simp only [Owes, $hp:ident, upd_apply, Nat.reduceEqDiff, false_or, or_false,
               and_false, false_and, or_self] at ho ⊢
             (try simp_all)))

set_option hygiene false in
/-- An instruction that writes neither word. -/
macro "wloc " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine WInv.local h k _ _ ?_ ?_ ?_ ?_
             · intro i; simp [Store.set_def]
             · intro i; simp [Store.set_def]
             · wown $hp
             · wcl $hp))

set_option hygiene false in
/-- A branch, or a compare-and-swap of a word that is neither. -/
macro "wbr " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             (try split) <;> (try (rename_i hc; first | (replace hc := of_decide_eq_true hc) | (replace hc := fun hx => hc (decide_eq_true hx)) | (simp at hc) | skip)) <;>
             (refine WInv.local h k _ _ ?_ ?_ ?_ ?_
              · intro i; simp [Store.set_def]
              · intro i; simp [Store.set_def]
              · wown $hp
              · wcl $hp)))

set_option hygiene false in
/-- An exchange of the readiness word. -/
macro "wxchg " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine WInv.chg h k _ _ ?_ ?_
             · simp [Owes, upd_apply]
             · intro g ow; wcl $hp))

set_option hygiene false in
/-- A wake. -/
macro "wbump " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             refine WInv.bump h k _ ?_
             intro g ow; wcl $hp))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem WInv_step (s : Sys n) (k : Fin n) (v : Nat) (h : WInv s) : WInv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 104 with hp
  · wbr hp        -- 0
  · wloc hp       -- 1
  · wbr hp        -- 2
  · wbr hp        -- 3
  · wloc hp       -- 4
  · wloc hp       -- 5
  · wbr hp        -- 6
  · (step_simp hp prog_eq        -- 7
     by_cases hc : s.g "st" ((s.cpu k).l "i") = 0
     · simp only [hc, ite_true]
       refine WInv.local h k _ _ ?_ ?_ ?_ ?_
       · intro i; simp [Store.set_def]
       · intro i; simp [Store.set_def]
       · wown hp
       · wcl hp
     · simp only [hc, ite_false]
       refine WInv.local h k _ _ ?_ ?_ ?_ ?_
       · intro i; simp
       · intro i; simp
       · wown hp
       · wcl hp)
  · wbr hp        -- 8
  · wloc hp       -- 9
  · wloc hp       -- 10
  · wbr hp        -- 11
  · wxchg hp      -- 12
  · wbump hp      -- 13
  · wloc hp       -- 14
  · wloc hp       -- 15
  · wloc hp       -- 16
  · wloc hp       -- 17
  · wloc hp       -- 18
  · wbr hp        -- 19
  · wxchg hp      -- 20
  · wbump hp      -- 21
  · wloc hp       -- 22
  · wloc hp       -- 23
  · wloc hp       -- 24
  · wloc hp       -- 25
  · wloc hp       -- 26
  · wloc hp       -- 27
  · wloc hp       -- 28
  · wloc hp       -- 29
  · wloc hp       -- 30
  · wloc hp       -- 31
  · wloc hp       -- 32
  · wloc hp       -- 33
  · wloc hp       -- 34
  · wbr hp        -- 35
  · wloc hp       -- 36
  · wloc hp       -- 37
  · wloc hp       -- 38
  · wbr hp        -- 39
  · wloc hp       -- 40
  · wloc hp       -- 41
  · wloc hp       -- 42
  · wloc hp       -- 43
  · wloc hp       -- 44
  · wloc hp       -- 45
  · wbr hp        -- 46
  · wloc hp       -- 47
  · wloc hp       -- 48
  · wloc hp       -- 49
  · wloc hp       -- 50
  · wloc hp       -- 51
  · wloc hp       -- 52
  · wbr hp        -- 53
  · wloc hp       -- 54
  · wbr hp        -- 55
  · (step_simp hp prog_eq        -- 56
     by_cases hc : s.g "word" ((s.cpu k).l "i") = (s.cpu k).l "w"
     · simp only [hc, ite_true]
       refine WInv.chg h k _ _ ?_ ?_
       · simp [Owes, upd_apply, hc]
       · intro g ow; wcl hp
     · simp only [hc, ite_false]
       refine WInv.local h k _ _ ?_ ?_ ?_ ?_
       · intro i; simp
       · intro i; simp
       · wown hp
       · wcl hp)
  · wbr hp        -- 57
  · wbump hp      -- 58
  · wloc hp       -- 59
  · wloc hp       -- 60
  · wloc hp       -- 61
  · wloc hp       -- 62
  · wloc hp       -- 63
  · wloc hp       -- 64
  · wloc hp       -- 65
  · wloc hp       -- 66
  · wloc hp       -- 67
  · wloc hp       -- 68
  · wbr hp        -- 69
  · wloc hp       -- 70
  · wloc hp       -- 71
  · wbr hp        -- 72
  · wloc hp       -- 73
  · wloc hp       -- 74
  · wbr hp        -- 75
  · wloc hp       -- 76
  · wloc hp       -- 77
  · wloc hp       -- 78
  · wloc hp       -- 79
  · wloc hp       -- 80
  · wbr hp        -- 81
  · wloc hp       -- 82
  · wbr hp        -- 83
  · wloc hp       -- 84
  · wloc hp       -- 85
  · wloc hp       -- 86
  · wloc hp       -- 87
  · wbr hp        -- 88
  · wloc hp       -- 89
  · wloc hp       -- 90
  · wloc hp       -- 91
  · wloc hp       -- 92
  · wloc hp       -- 93
  · wbr hp        -- 94
  · wloc hp       -- 95
  · wloc hp       -- 96
  · wbr hp        -- 97
  · wxchg hp      -- 98
  · wbump hp      -- 99
  · wloc hp       -- 100
  · wloc hp       -- 101
  · wloc hp       -- 102
  · wloc hp       -- 103
  · step_halted prog prog_eq h (s.cpu k).pc

theorem WInv_reach {s : Sys n} (hr : Reach prog (init n) s) : WInv s :=
  Reach.inv WInv_init (fun s i v h => WInv_step s i v h) hr

/-! ## What the invariant says of a run -/

/-- A waiter in the wait whose wait word is still what it read has
the readiness word still the value it sleeps on, or a wake on its
way. -/
theorem no_lost_wakeup {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : 79 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 87)
    (hq : s.g "wseq" ((s.cpu k).l "i") = (s.cpu k).l "sq") :
    s.g "word" ((s.cpu k).l "i") = (s.cpu k).l "w0" ∨
      ∃ j, Owes (s.cpu j) ((s.cpu k).l "i") := by
  have hk := (WInv_reach hr).cpu k
  rcases hk.sl (by omega) hq with h1 | h1
  · exact Or.inl (h1.trans (hk.weq hp))
  · exact Or.inr h1

set_option maxRecDepth 20000 in
/-- The debt is paid: a CPU that owes a wake owes it after its own
next step, or that step counted the wait word up. -/
theorem owe_paid (s : Sys n) (j : Fin n) (v : Nat) (i : Nat) (ho : Owes (s.cpu j) i) :
    Owes ((step prog s j v).cpu j) i ∨
      (step prog s j v).g "wseq" i = s.g "wseq" i + 1 := by
  obtain ⟨he, hp | hp | hp | hp | ⟨hp, hc⟩⟩ := ho
  · right; step_simp hp prog_eq; simp [Store.set_def, he]
  · right; step_simp hp prog_eq; simp [Store.set_def, he]
  · right; step_simp hp prog_eq; simp [Store.set_def, he]
  · right; step_simp hp prog_eq; simp [Store.set_def, he]
  · left; step_simp hp prog_eq; simp [Owes, upd_apply, he, hc]

set_option hygiene false in
macro "wq " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             all_goals ((try split) <;> intro hne <;>
               simp [Store.set_def, Owes, upd_apply] at hne ⊢ <;> (try simp_all) <;> (try omega))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- A step that changes a slot's readiness word leaves its CPU owing
that slot a wake. -/
theorem word_owed (s : Sys n) (k : Fin n) (v : Nat) (i : Nat) :
    (step prog s k v).g "word" i ≠ s.g "word" i → Owes ((step prog s k v).cpu k) i := by
  pc_cases (s.cpu k).pc : 104 with hp
  · wq hp    -- 0
  · wq hp    -- 1
  · wq hp    -- 2
  · wq hp    -- 3
  · wq hp    -- 4
  · wq hp    -- 5
  · wq hp    -- 6
  · (step_simp hp prog_eq    -- 7
     by_cases hc : s.g "st" ((s.cpu k).l "i") = 0 <;> simp [hc, Store.set_def])
  · wq hp    -- 8
  · wq hp    -- 9
  · wq hp    -- 10
  · wq hp    -- 11
  · wq hp    -- 12
  · wq hp    -- 13
  · wq hp    -- 14
  · wq hp    -- 15
  · wq hp    -- 16
  · wq hp    -- 17
  · wq hp    -- 18
  · wq hp    -- 19
  · wq hp    -- 20
  · wq hp    -- 21
  · wq hp    -- 22
  · wq hp    -- 23
  · wq hp    -- 24
  · wq hp    -- 25
  · wq hp    -- 26
  · wq hp    -- 27
  · wq hp    -- 28
  · wq hp    -- 29
  · wq hp    -- 30
  · wq hp    -- 31
  · wq hp    -- 32
  · wq hp    -- 33
  · wq hp    -- 34
  · wq hp    -- 35
  · wq hp    -- 36
  · wq hp    -- 37
  · wq hp    -- 38
  · wq hp    -- 39
  · wq hp    -- 40
  · wq hp    -- 41
  · wq hp    -- 42
  · wq hp    -- 43
  · wq hp    -- 44
  · wq hp    -- 45
  · wq hp    -- 46
  · wq hp    -- 47
  · wq hp    -- 48
  · wq hp    -- 49
  · wq hp    -- 50
  · wq hp    -- 51
  · wq hp    -- 52
  · wq hp    -- 53
  · wq hp    -- 54
  · wq hp    -- 55
  · (step_simp hp prog_eq    -- 56
     by_cases hc : s.g "word" ((s.cpu k).l "i") = (s.cpu k).l "w"
     · by_cases hi : i = (s.cpu k).l "i"
       · intro _; simp [Owes, upd_apply, hc, hi]
       · intro hne; simp [hc, Store.set_def, hi] at hne
     · intro hne; simp [hc] at hne)
  · wq hp    -- 57
  · wq hp    -- 58
  · wq hp    -- 59
  · wq hp    -- 60
  · wq hp    -- 61
  · wq hp    -- 62
  · wq hp    -- 63
  · wq hp    -- 64
  · wq hp    -- 65
  · wq hp    -- 66
  · wq hp    -- 67
  · wq hp    -- 68
  · wq hp    -- 69
  · wq hp    -- 70
  · wq hp    -- 71
  · wq hp    -- 72
  · wq hp    -- 73
  · wq hp    -- 74
  · wq hp    -- 75
  · wq hp    -- 76
  · wq hp    -- 77
  · wq hp    -- 78
  · wq hp    -- 79
  · wq hp    -- 80
  · wq hp    -- 81
  · wq hp    -- 82
  · wq hp    -- 83
  · wq hp    -- 84
  · wq hp    -- 85
  · wq hp    -- 86
  · wq hp    -- 87
  · wq hp    -- 88
  · wq hp    -- 89
  · wq hp    -- 90
  · wq hp    -- 91
  · wq hp    -- 92
  · wq hp    -- 93
  · wq hp    -- 94
  · wq hp    -- 95
  · wq hp    -- 96
  · wq hp    -- 97
  · wq hp    -- 98
  · wq hp    -- 99
  · wq hp    -- 100
  · wq hp    -- 101
  · wq hp    -- 102
  · wq hp    -- 103
  · have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; intro hne; exact absurd rfl hne

set_option hygiene false in
macro "wm " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             all_goals ((try split) <;> simp [Store.set_def] <;> (try split) <;> (try simp_all) <;> (try omega))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- No step lowers a wait word. -/
theorem wseq_mono (s : Sys n) (k : Fin n) (v : Nat) (i : Nat) :
    s.g "wseq" i ≤ (step prog s k v).g "wseq" i := by
  pc_cases (s.cpu k).pc : 104 with hp
  · wm hp    -- 0
  · wm hp    -- 1
  · wm hp    -- 2
  · wm hp    -- 3
  · wm hp    -- 4
  · wm hp    -- 5
  · wm hp    -- 6
  · (step_simp hp prog_eq    -- 7
     by_cases hc : s.g "st" ((s.cpu k).l "i") = 0 <;> simp [hc, Store.set_def])
  · wm hp    -- 8
  · wm hp    -- 9
  · wm hp    -- 10
  · wm hp    -- 11
  · wm hp    -- 12
  · wm hp    -- 13
  · wm hp    -- 14
  · wm hp    -- 15
  · wm hp    -- 16
  · wm hp    -- 17
  · wm hp    -- 18
  · wm hp    -- 19
  · wm hp    -- 20
  · wm hp    -- 21
  · wm hp    -- 22
  · wm hp    -- 23
  · wm hp    -- 24
  · wm hp    -- 25
  · wm hp    -- 26
  · wm hp    -- 27
  · wm hp    -- 28
  · wm hp    -- 29
  · wm hp    -- 30
  · wm hp    -- 31
  · wm hp    -- 32
  · wm hp    -- 33
  · wm hp    -- 34
  · wm hp    -- 35
  · wm hp    -- 36
  · wm hp    -- 37
  · wm hp    -- 38
  · wm hp    -- 39
  · wm hp    -- 40
  · wm hp    -- 41
  · wm hp    -- 42
  · wm hp    -- 43
  · wm hp    -- 44
  · wm hp    -- 45
  · wm hp    -- 46
  · wm hp    -- 47
  · wm hp    -- 48
  · wm hp    -- 49
  · wm hp    -- 50
  · wm hp    -- 51
  · wm hp    -- 52
  · wm hp    -- 53
  · wm hp    -- 54
  · wm hp    -- 55
  · (step_simp hp prog_eq    -- 56
     by_cases hc : s.g "word" ((s.cpu k).l "i") = (s.cpu k).l "w" <;> simp [hc, Store.set_def])
  · wm hp    -- 57
  · wm hp    -- 58
  · wm hp    -- 59
  · wm hp    -- 60
  · wm hp    -- 61
  · wm hp    -- 62
  · wm hp    -- 63
  · wm hp    -- 64
  · wm hp    -- 65
  · wm hp    -- 66
  · wm hp    -- 67
  · wm hp    -- 68
  · wm hp    -- 69
  · wm hp    -- 70
  · wm hp    -- 71
  · wm hp    -- 72
  · wm hp    -- 73
  · wm hp    -- 74
  · wm hp    -- 75
  · wm hp    -- 76
  · wm hp    -- 77
  · wm hp    -- 78
  · wm hp    -- 79
  · wm hp    -- 80
  · wm hp    -- 81
  · wm hp    -- 82
  · wm hp    -- 83
  · wm hp    -- 84
  · wm hp    -- 85
  · wm hp    -- 86
  · wm hp    -- 87
  · wm hp    -- 88
  · wm hp    -- 89
  · wm hp    -- 90
  · wm hp    -- 91
  · wm hp    -- 92
  · wm hp    -- 93
  · wm hp    -- 94
  · wm hp    -- 95
  · wm hp    -- 96
  · wm hp    -- 97
  · wm hp    -- 98
  · wm hp    -- 99
  · wm hp    -- 100
  · wm hp    -- 101
  · wm hp    -- 102
  · wm hp    -- 103
  · have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact Nat.le_refl _

/-! ## x86-TSO -/

/-- The program has no plain store. -/
theorem prog_storeFree : storeFree prog = true := by
  rw [prog_eq]; decide

/-- Every state an x86-TSO run reaches is one a sequentially
consistent run reaches, with every store buffer empty. -/
theorem sock_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.toSC ∧ ∀ j, T.buf j = [] :=
  ReachT_storeFree prog_storeFree h

theorem no_lost_wakeup_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : 79 ≤ (T.cpu k).pc ∧ (T.cpu k).pc ≤ 87)
    (hq : T.g "wseq" ((T.cpu k).l "i") = (T.cpu k).l "sq") :
    T.g "word" ((T.cpu k).l "i") = (T.cpu k).l "w0" ∨
      ∃ j, Owes (T.cpu j) ((T.cpu k).l "i") :=
  no_lost_wakeup (sock_tso h).1 k hp hq

/-- info: 'Files.Sock.WInv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WInv_reach
/-- info: 'Files.Sock.sock_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sock_tso

end Files.Sock
