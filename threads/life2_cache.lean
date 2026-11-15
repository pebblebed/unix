-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_frame
import threads.life2_sched

/-!
# threads/life2_cache.lean

The thread cache's lock in threads/life2.lean's program: the ticket
lock `tc_next`, `tc_owner` that threads/thread_alloc.lean's
`thread_free` and `thread_alloc` take, inlined here five times: at
43..56 (the reaper's push), 57..67 (thread_free's drop of the live
count), 80..92 (thread_alloc's take of a place), 94..110 (the
creation's pop) and 124..134 (the drop of a place no unit was found
for). The five sections, 50..55, 64..66, 87..91, 101..109 and
131..133, exclude each other and themselves (`CL.mutex`).

The live count `clive` is read and written only inside the three
sections that are new with the cap (64, 65; 87, 89; 131, 132), and
nothing in this family reads its value: the cap is proved of the
count by threads/thread_alloc_cap.lean, of thread_alloc.lean's own
program. Here the count's instructions are cases of the lock alone:
each take and drop is the lock's acquire, its section and its
release, by the same lemmas as the push's and the pop's.

This is threads/thread_alloc_step.lean's `LockInv` of this program's
pcs, proved by pc: twenty-five instructions touch the lock's words
or its two locals or move a CPU between its classes, the switch and
the prepared context are not plain instructions, and the other 412
are a check of the program's text (`lkTbl`). The cache's chain, which
thread_alloc_inv.lean proves with the lock by running each section,
is here a clause of the token (threads/life2_tok.lean, `TT.chain`,
`TT.cached`): its members are the token's cached threads, so it is
stated and proved where they are, with this module's exclusion as a
hypothesis.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2
open Model

variable {n : Nat}

/-! ## The lock's classes, words and locals -/

structure LkC where
  /-- Holds a ticket: from the fetch-add to the release. -/
  hold : Bool
  /-- `sv` was just read from the owner word. -/
  fresh : Bool
  /-- Inside a section, its release included. -/
  crit : Bool
  deriving DecidableEq

def lkc (p : Nat) : LkC :=
  { hold := decide ((45 ≤ p ∧ p ≤ 55) ∨ (59 ≤ p ∧ p ≤ 66) ∨ (82 ≤ p ∧ p ≤ 91) ∨
      (96 ≤ p ∧ p ≤ 109) ∨ (126 ≤ p ∧ p ≤ 133)),
    fresh := decide (p = 46 ∨ p = 49 ∨ p = 60 ∨ p = 63 ∨ p = 83 ∨ p = 86 ∨ p = 97 ∨
      p = 100 ∨ p = 127 ∨ p = 130),
    crit := decide ((50 ≤ p ∧ p ≤ 55) ∨ (64 ≤ p ∧ p ≤ 66) ∨ (87 ≤ p ∧ p ≤ 91) ∨
      (101 ≤ p ∧ p ≤ 109) ∨ (131 ≤ p ∧ p ≤ 133)) }

def lkW (w : String) : Bool := w == "tc_next" || w == "tc_owner"
def lkL (x : String) : Bool := x == "tk" || x == "sv"

abbrev LKey := KeyG LkC
abbrev lkey (c : Cpu) : LKey := keyG lkc lkL c

/-- One CPU's ticket against the lock's two words. -/
def LockK (owner next : Nat) (κ : LKey) : Prop :=
  (κ.k.hold = true → owner ≤ κ.l "tk" ∧ κ.l "tk" < next) ∧
  (κ.k.fresh = true → κ.l "sv" ≤ owner) ∧
  (κ.k.crit = true → κ.k.hold = true ∧ κ.l "tk" = owner)

structure LKI (G : Store) (κ : Fin n → LKey) : Prop where
  le : G "tc_owner" 0 ≤ G "tc_next" 0
  cpu : ∀ c, LockK (G "tc_owner" 0) (G "tc_next" 0) (κ c)
  uniq : ∀ c c', c ≠ c' → (κ c).k.hold = true → (κ c').k.hold = true →
    (κ c).l "tk" ≠ (κ c').l "tk"

/-- The lock's invariant. -/
def CL (s : Sys n) : Prop := LKI (gM lkW s.g) (fun c => lkey (s.cpu c))

/-- Inside one of the cache's five sections. -/
def inCache (pc : Nat) : Prop :=
  (50 ≤ pc ∧ pc ≤ 55) ∨ (64 ≤ pc ∧ pc ≤ 66) ∨ (87 ≤ pc ∧ pc ≤ 91) ∨
    (101 ≤ pc ∧ pc ≤ 109) ∨ (131 ≤ pc ∧ pc ≤ 133)

/-- **The cache's sections exclude each other.** -/
theorem CL.mutex {s : Sys n} (h : CL s) {i j : Fin n} (hi : inCache (s.cpu i).pc)
    (hj : inCache (s.cpu j).pc) : i = j := by
  apply Classical.byContradiction
  intro hij
  have hci : (lkey (s.cpu i)).k.crit = true := by simpa [keyG, lkc, inCache] using hi
  have hcj : (lkey (s.cpu j)).k.crit = true := by simpa [keyG, lkc, inCache] using hj
  have h1 := (h.cpu i).2.2 hci
  have h2 := (h.cpu j).2.2 hcj
  exact h.uniq i j hij h1.1 h2.1 (h1.2.trans h2.2.symm)

/-! ## Steps, by what they do to the lock -/

section frames
variable {G : Store} {κ : Fin n → LKey} {k : Fin n} {κ' : LKey}

/-- A step that leaves the lock's words: the CPU's new key satisfies
its clauses, and if it holds a ticket it held the same one. -/
theorem LKI.local (h : LKI G κ) (hK : LockK (G "tc_owner" 0) (G "tc_next" 0) κ')
    (hh : κ'.k.hold = true → (κ k).k.hold = true ∧ κ'.l "tk" = (κ k).l "tk") :
    LKI G (upd κ k κ') where
  le := h.le
  cpu := fun c => by
    rcases updK_cases κ k κ' c with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact hK
    · exact h.cpu c
  uniq := fun c c' hcc hc hc' => by
    rcases updK_cases κ k κ' c with ⟨e1, e⟩ | ⟨n1, e⟩ <;> rw [e] at hc ⊢ <;>
      rcases updK_cases κ k κ' c' with ⟨e1', e'⟩ | ⟨n1', e'⟩ <;> rw [e'] at hc' ⊢
    · exact absurd (e1.trans e1'.symm) hcc
    · rw [(hh hc).2]; exact h.uniq k c' (Ne.symm n1') (hh hc).1 hc'
    · rw [(hh hc').2]; exact h.uniq c k n1 hc (hh hc').1
    · exact h.uniq c c' hcc hc hc'

/-- The fetch-add of the next-ticket word. -/
theorem LKI.take (h : LKI G κ) {x : Nat} (hx : x = G "tc_next" 0 + 1)
    (hk : κ'.k = ⟨true, false, false⟩) (htk : κ'.l "tk" = G "tc_next" 0) :
    LKI (G.set "tc_next" 0 x) (upd κ k κ') where
  le := by have := h.le; subst hx; simp [Store.set_def]; omega
  cpu := fun c => by
    subst hx
    simp only [Store.set_def, String.reduceEq, false_and, and_self, ite_false, ite_true]
    rcases updK_cases κ k κ' c with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · have := h.le
      refine ⟨fun _ => ?_, fun hf => ?_, fun hf => ?_⟩
      · rw [htk]; omega
      · rw [hk] at hf; cases hf
      · rw [hk] at hf; cases hf
    · obtain ⟨a, b, d⟩ := h.cpu c
      exact ⟨fun hh => ⟨(a hh).1, by have := (a hh).2; omega⟩, b, d⟩
  uniq := fun c c' hcc hc hc' => by
    rcases updK_cases κ k κ' c with ⟨e1, e⟩ | ⟨n1, e⟩ <;> rw [e] at hc ⊢ <;>
      rcases updK_cases κ k κ' c' with ⟨e1', e'⟩ | ⟨n1', e'⟩ <;> rw [e'] at hc' ⊢
    · exact absurd (e1.trans e1'.symm) hcc
    · have := ((h.cpu c').1 hc').2; rw [htk]; omega
    · have := ((h.cpu c).1 hc).2; rw [htk]; omega
    · exact h.uniq c c' hcc hc hc'

/-- The release: the fetch-add of the owner word by the CPU in the
section. -/
theorem LKI.serve (h : LKI G κ) {x : Nat} (hx : x = G "tc_owner" 0 + 1)
    (hc : (κ k).k.crit = true) (hk : κ'.k = ⟨false, false, false⟩) :
    LKI (G.set "tc_owner" 0 x) (upd κ k κ') where
  le := by
    obtain ⟨hh, hko⟩ := (h.cpu k).2.2 hc
    have := ((h.cpu k).1 hh).2
    subst hx
    simp [Store.set_def]; omega
  cpu := fun c => by
    subst hx
    simp only [Store.set_def, String.reduceEq, false_and, and_self, ite_false, ite_true]
    obtain ⟨hh, hko⟩ := (h.cpu k).2.2 hc
    rcases updK_cases κ k κ' c with ⟨-, e⟩ | ⟨n1, e⟩ <;> rw [e]
    · refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_⟩ <;> (rw [hk] at hf; cases hf)
    · obtain ⟨a, b, d⟩ := h.cpu c
      refine ⟨fun hc' => ?_, fun hf => ?_, fun hcr => ?_⟩
      · have hne := h.uniq c k n1 hc' hh
        have := a hc'
        omega
      · have := b hf; omega
      · exact absurd ((d hcr).2.trans hko.symm) (h.uniq c k n1 (d hcr).1 hh)
  uniq := fun c c' hcc hc1 hc2 => by
    rcases updK_cases κ k κ' c with ⟨e1, e⟩ | ⟨n1, e⟩ <;> rw [e] at hc1 ⊢ <;>
      rcases updK_cases κ k κ' c' with ⟨e1', e'⟩ | ⟨n1', e'⟩ <;> rw [e'] at hc2 ⊢
    · exact absurd (e1.trans e1'.symm) hcc
    · rw [hk] at hc1; cases hc1
    · rw [hk] at hc2; cases hc2
    · exact h.uniq c c' hcc hc1 hc2

end frames

/-! ## The table -/

/-- The pcs argued by name: the five fetch-adds of a ticket, the
loads of the owner word, the tests that enter a section, the five
releases; and the two instructions that are not plain, the prepared
context and the switch. -/
def lkX : List Nat :=
  [44, 45, 46, 48, 55, 58, 59, 60, 62, 66, 81, 82, 83, 85, 91, 95, 96, 97, 99, 109, 125, 126,
   127, 129, 133, 228, 382]

def lkN : List Nat := (List.range 439).filter (fun p => !lkX.contains p)

set_option maxRecDepth 100000 in
theorem lk_left : leftG (neutralG lkc lkW lkL) = lkX := by decide +kernel

set_option maxRecDepth 100000 in
theorem lkTbl : allAtG (neutralG lkc lkW lkL) lkN = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lkCover : ∀ p, p < 439 → p ∈ lkN ∨ p ∈ lkX := by decide +kernel

/-! ## The step theorem -/

variable {s : Sys n} {k : Fin n} {v : Nat}

set_option hygiene false in
/-- A step that leaves the lock's words. -/
macro "lk_local " hp:ident n:num : tactic =>
  `(tactic| (have hk := h.cpu k
             sstep $hp $n
             unfold CL at h ⊢
             simp only [keyG_upd]
             refine LKI.local h ?_ ?_ <;>
               simp [LockK, keyG, lkc, lkL, lkW, gM, upd_apply, $hp:ident] at hk ⊢ <;> omega))

set_option hygiene false in
/-- The test that enters a section, or goes round. -/
macro "lk_br " hp:ident n:num : tactic =>
  `(tactic| (have hk := h.cpu k
             sstep $hp $n
             unfold CL at h ⊢
             simp only [keyG_upd]
             split <;> rename_i hc <;>
               (try simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.not_eq_true,
                 bne_eq_false_iff_eq] at hc) <;>
               refine LKI.local h ?_ ?_ <;>
               simp [LockK, keyG, lkc, lkL, lkW, gM, upd_apply, $hp:ident] at hk ⊢ <;> omega))

set_option hygiene false in
macro "lk_take " hp:ident n:num : tactic =>
  `(tactic| (sstep $hp $n
             unfold CL at h ⊢
             simp only [keyG_upd]
             rw [gM_set (w := "tc_next") rfl]
             refine LKI.take h ?_ ?_ ?_ <;> simp [keyG, lkc, lkL, lkW, gM, upd_apply, $hp:ident]))

set_option hygiene false in
macro "lk_serve " hp:ident n:num : tactic =>
  `(tactic| (sstep $hp $n
             unfold CL at h ⊢
             simp only [keyG_upd]
             rw [gM_set (w := "tc_owner") rfl]
             refine LKI.serve h ?_ ?_ ?_ <;> simp [keyG, lkc, lkL, lkW, gM, upd_apply, $hp:ident]))

theorem c44 (h : CL s) (hp : (s.cpu k).pc = 44) : CL (step prog s k v) := by lk_take hp 44
theorem c58 (h : CL s) (hp : (s.cpu k).pc = 58) : CL (step prog s k v) := by lk_take hp 58
theorem c81 (h : CL s) (hp : (s.cpu k).pc = 81) : CL (step prog s k v) := by lk_take hp 81
theorem c95 (h : CL s) (hp : (s.cpu k).pc = 95) : CL (step prog s k v) := by lk_take hp 95
theorem c125 (h : CL s) (hp : (s.cpu k).pc = 125) : CL (step prog s k v) := by lk_take hp 125
theorem c55 (h : CL s) (hp : (s.cpu k).pc = 55) : CL (step prog s k v) := by lk_serve hp 55
theorem c66 (h : CL s) (hp : (s.cpu k).pc = 66) : CL (step prog s k v) := by lk_serve hp 66
theorem c91 (h : CL s) (hp : (s.cpu k).pc = 91) : CL (step prog s k v) := by lk_serve hp 91
theorem c109 (h : CL s) (hp : (s.cpu k).pc = 109) : CL (step prog s k v) := by lk_serve hp 109
theorem c133 (h : CL s) (hp : (s.cpu k).pc = 133) : CL (step prog s k v) := by lk_serve hp 133
theorem c45 (h : CL s) (hp : (s.cpu k).pc = 45) : CL (step prog s k v) := by lk_local hp 45
theorem c48 (h : CL s) (hp : (s.cpu k).pc = 48) : CL (step prog s k v) := by lk_local hp 48
theorem c59 (h : CL s) (hp : (s.cpu k).pc = 59) : CL (step prog s k v) := by lk_local hp 59
theorem c62 (h : CL s) (hp : (s.cpu k).pc = 62) : CL (step prog s k v) := by lk_local hp 62
theorem c82 (h : CL s) (hp : (s.cpu k).pc = 82) : CL (step prog s k v) := by lk_local hp 82
theorem c85 (h : CL s) (hp : (s.cpu k).pc = 85) : CL (step prog s k v) := by lk_local hp 85
theorem c96 (h : CL s) (hp : (s.cpu k).pc = 96) : CL (step prog s k v) := by lk_local hp 96
theorem c99 (h : CL s) (hp : (s.cpu k).pc = 99) : CL (step prog s k v) := by lk_local hp 99
theorem c126 (h : CL s) (hp : (s.cpu k).pc = 126) : CL (step prog s k v) := by lk_local hp 126
theorem c129 (h : CL s) (hp : (s.cpu k).pc = 129) : CL (step prog s k v) := by lk_local hp 129
theorem c228 (h : CL s) (hp : (s.cpu k).pc = 228) : CL (step prog s k v) := by lk_local hp 228
theorem c46 (h : CL s) (hp : (s.cpu k).pc = 46) : CL (step prog s k v) := by lk_br hp 46
theorem c60 (h : CL s) (hp : (s.cpu k).pc = 60) : CL (step prog s k v) := by lk_br hp 60
theorem c83 (h : CL s) (hp : (s.cpu k).pc = 83) : CL (step prog s k v) := by lk_br hp 83
theorem c97 (h : CL s) (hp : (s.cpu k).pc = 97) : CL (step prog s k v) := by lk_br hp 97
theorem c127 (h : CL s) (hp : (s.cpu k).pc = 127) : CL (step prog s k v) := by lk_br hp 127

theorem c382 (hF : Sch2 s) (h : CL s) (hp : (s.cpu k).pc = 382) : CL (step prog s k v) := by
  obtain ⟨hne, hent⟩ := hF.swEntry k hp
  sstep hp 382
  simp only [upd_ne _ _ _ _ hne, hent]
  unfold CL at h ⊢
  simp only [keyG_upd]
  refine LKI.local h ?_ ?_ <;> simp [LockK, keyG, lkc]

/-- **The lock's invariant is kept by every step.** -/
theorem CL_step (hF : Sch2 s) (h : CL s) : CL (step prog s k v) := by
  by_cases hlt : (s.cpu k).pc < 439
  · rcases lkCover _ hlt with hN | hX
    · obtain ⟨ins, hins, hn⟩ := allAtG_mem lkTbl hN
      obtain ⟨hg, hk⟩ := neutralG_frame (s := s) (k := k) (v := v) hins hn
      unfold CL at h ⊢
      rw [hg, funext hk]; exact h
    simp only [lkX, List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
      | hp | hp | hp | hp | hp | hp | hp | hp
    · exact c44 h hp
    · exact c45 h hp
    · exact c46 h hp
    · exact c48 h hp
    · exact c55 h hp
    · exact c58 h hp
    · exact c59 h hp
    · exact c60 h hp
    · exact c62 h hp
    · exact c66 h hp
    · exact c81 h hp
    · exact c82 h hp
    · exact c83 h hp
    · exact c85 h hp
    · exact c91 h hp
    · exact c95 h hp
    · exact c96 h hp
    · exact c97 h hp
    · exact c99 h hp
    · exact c109 h hp
    · exact c125 h hp
    · exact c126 h hp
    · exact c127 h hp
    · exact c129 h hp
    · exact c133 h hp
    · exact c228 h hp
    · exact c382 hF h hp
  · have hnone : prog[(s.cpu k).pc]? = none := prog_none (by omega)
    rw [step_none hnone]; exact h

theorem CL_init : CL (init n) := by
  refine ⟨Nat.le_refl _, fun c => ?_, fun c c' _ hc => ?_⟩
  · simp [LockK, keyG, lkc, init]
  · simp [keyG, lkc, init] at hc

/-- The lock's invariant, of every state the program reaches. -/
theorem CL_reach (hn : n ≤ Scheduler.Loop.NCPU) {s : Sys n} (h : Reach prog (init n) s) :
    CL s := by
  induction h with
  | refl => exact CL_init
  | next k v hr ih => exact CL_step (sch2 hn hr) ih

/-- **The cache's lock, of the program with creation and exit.** No
two CPUs are inside the thread cache's sections (the reaper's push,
50..55, thread_free's drop of the live count, 64..66, thread_alloc's
take of a place, 87..91, the creation's pop, 101..109, and the drop
of a place no unit was found for, 131..133) at once. -/
theorem cache_exclusive (hn : n ≤ Scheduler.Loop.NCPU) {s : Sys n}
    (h : Reach prog (init n) s) {i j : Fin n} (hi : inCache (s.cpu i).pc)
    (hj : inCache (s.cpu j).pc) : i = j :=
  (CL_reach hn h).mutex hi hj

/-- info: 'Threads.Life2.cache_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cache_exclusive

end Threads.Life2
