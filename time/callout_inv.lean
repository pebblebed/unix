-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout
import time.callout_list

/-!
# time/callout_inv.lean

The callouts' invariant (time/callout.lean has the program): the
lock's tickets, each CPU's facts by pc, and the shared clauses. Beside
the first family's (time/callout_inv.lean, PLAN.md X12a) it has the
back links (`prev`), the pass's cursor and the hint (`scan`, `scanG`,
`minLe`), and no order: a list is in the order its callouts were set.
time/callout_thm.lean proves it of every reachable state.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-! ## The lock -/

/-- The lock a CPU is at: the arming CPU's in a cancel, its own
elsewhere. -/
def lq (c : Cpu) : Nat := if 135 ≤ c.pc ∧ c.pc ≤ 167 then c.l "cc" else c.l "me"

theorem lq_cc {c : Cpu} (h1 : 135 ≤ c.pc) (h2 : c.pc ≤ 167) : lq c = c.l "cc" := by
  unfold lq; split
  · rfl
  · omega
theorem lq_me {c : Cpu} (h : c.pc < 135 ∨ 167 < c.pc) : lq c = c.l "me" := by
  unfold lq; split
  · omega
  · rfl

/-- Holds a ticket: from the fetch-add to the release. -/
def holding (c : Cpu) : Prop :=
  (22 ≤ c.pc ∧ c.pc ≤ 75) ∨ (95 ≤ c.pc ∧ c.pc ≤ 122) ∨ (138 ≤ c.pc ∧ c.pc ≤ 165)
/-- The owner word was just read. -/
def freshSv (c : Cpu) : Prop :=
  c.pc = 23 ∨ c.pc = 26 ∨ c.pc = 96 ∨ c.pc = 99 ∨ c.pc = 139 ∨ c.pc = 142
/-- Inside the lock section. -/
def inCrit (c : Cpu) : Prop :=
  (27 ≤ c.pc ∧ c.pc ≤ 75) ∨ (100 ≤ c.pc ∧ c.pc ≤ 122) ∨ (143 ≤ c.pc ∧ c.pc ≤ 165)

theorem holding_of_inCrit {c : Cpu} (h : inCrit c) : holding c := by
  unfold inCrit holding at *; omega
theorem holding_of_freshSv {c : Cpu} (h : freshSv c) : holding c := by
  unfold freshSv holding at *; omega

/-- One CPU's ticket, against its lock's two words. -/
def LockCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c → owner ≤ c.l "tk" ∧ c.l "tk" < next) ∧
  (freshSv c → c.l "sv" ≤ owner) ∧
  (inCrit c → c.l "tk" = owner)

def LockInv (s : Sys n) : Prop :=
  (∀ q, s.g "cl_owner" q ≤ s.g "cl_next" q) ∧
  (∀ c, LockCpu (s.g "cl_owner" (lq (s.cpu c))) (s.g "cl_next" (lq (s.cpu c))) (s.cpu c)) ∧
  (∀ c c', c ≠ c' → holding (s.cpu c) → holding (s.cpu c') →
     lq (s.cpu c) = lq (s.cpu c') → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk")

/-- Mutual exclusion per lock. -/
theorem LockInv.mutex (h : LockInv s) (c c' : Fin n)
    (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hq : lq (s.cpu c) = lq (s.cpu c')) : c = c' := by
  by_cases hne : c = c'
  · exact hne
  · have h1 := (h.2.1 c).2.2 hc
    have h2 := (h.2.1 c').2.2 hc'
    have := h.2.2 c c' hne (holding_of_inCrit hc) (holding_of_inCrit hc') hq
    rw [hq] at h1
    exact absurd (h1.trans h2.symm) this

theorem LockCpu.next_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c) :
    LockCpu owner (next + 1) c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, hF, hC⟩
  have := hH hh; omega

theorem LockCpu.owner_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c)
    (hne : holding c → c.l "tk" ≠ owner) : LockCpu (owner + 1) next c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, fun hf => ?_, fun hc => ?_⟩
  · have := hH hh; have := hne hh; omega
  · have := hF hf; omega
  · have := hC hc; have := hne (holding_of_inCrit hc); omega

/-- The lock invariant survives a step that leaves the lock words alone
and keeps `k`'s ticket, if any. -/
theorem LockInv.local (h : LockInv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (ho : ∀ q, g' "cl_owner" q = s.g "cl_owner" q) (hn : ∀ q, g' "cl_next" q = s.g "cl_next" q)
    (hlk : LockCpu (s.g "cl_owner" (lq c')) (s.g "cl_next" (lq c')) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ lq c' = lq (s.cpu k)) :
    LockInv ({ s with g := g', cpu := upd s.cpu k c' } : Sys n) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hq => ?_⟩
  · show g' "cl_owner" q ≤ g' "cl_next" q
    rw [ho, hn]; exact h1 q
  · show LockCpu (g' "cl_owner" _) (g' "cl_next" _) _
    rw [ho, hn]
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hlk
    · simp only [upd_ne _ _ _ _ hck]; exact h2 c
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc
      rw [htk]; exact h3 _ c'' hne hk hc'' (hqq ▸ hq)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc''
      rw [htk]; exact h3 c _ hne hc hk (hqq ▸ hq)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      exact h3 c c'' hne hc hc'' hq

/-- Taking a ticket: `k` gets `cl_next[q]`, which no holder of `q` has. -/
theorem LockInv.take (h : LockInv s) (k : Fin n) (c' : Cpu) (q : Nat)
    (hq' : lq c' = q) (hnf : ¬ freshSv c') (hnc : ¬ inCrit c') (htk : c'.l "tk" = s.g "cl_next" q) :
    LockInv ({ s with g := s.g.set "cl_next" q (s.g "cl_next" q + 1),
                      cpu := upd s.cpu k c' } : Sys n) := by
  subst hq'
  obtain ⟨l1, l2, l3⟩ := h
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hq => ?_⟩
  · simp only [Store.set_def]
    by_cases hq : q = lq c'
    · subst hq; simp; have := l1 (lq c'); omega
    · simp [hq]; exact l1 q
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have := l1 (lq c')
      refine ⟨fun _ => ?_, fun hf => absurd hf hnf, fun hc => absurd hc hnc⟩
      simp [Store.set_def, htk]; omega
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq : lq (s.cpu c) = lq c'
      · simp [Store.set_def, hq]; rw [hq] at this; exact this.next_succ
      · simp [Store.set_def, hq]; exact this
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      have := ((l2 c'').1 hc'').2; rw [← hq] at this; rw [htk]; omega
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hq ⊢
      have := ((l2 c).1 hc).2; rw [hq] at this; rw [htk]; omega
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      exact l3 c c'' hne hc hc'' hq

/-- Serving the next ticket: `k` held `cl_owner[q]`; every other
holder's ticket is above it. -/
theorem LockInv.serve (h : LockInv s) (k : Fin n) (c' : Cpu) (q : Nat)
    (hq' : lq (s.cpu k) = q) (hc : inCrit (s.cpu k)) (hnh : ¬ holding c') :
    LockInv ({ s with g := s.g.set "cl_owner" q (s.g "cl_owner" q + 1),
                      cpu := upd s.cpu k c' } : Sys n) := by
  subst hq'
  obtain ⟨l1, l2, l3⟩ := h
  have hkh := holding_of_inCrit hc
  have hkc : (s.cpu k).l "tk" = s.g "cl_owner" (lq (s.cpu k)) := (l2 k).2.2 hc
  have hkn : (s.cpu k).l "tk" < s.g "cl_next" (lq (s.cpu k)) := ((l2 k).1 hkh).2
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc1 hc2 hq => ?_⟩
  · simp only [Store.set_def]
    by_cases hq : q = lq (s.cpu k)
    · subst hq; simp; omega
    · simp [hq]; exact l1 q
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact ⟨fun hh => absurd hh hnh, fun hf => absurd (holding_of_freshSv hf) hnh,
        fun hc => absurd (holding_of_inCrit hc) hnh⟩
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq : lq (s.cpu c) = lq (s.cpu k)
      · simp [Store.set_def, hq]; rw [hq] at this
        apply this.owner_succ
        intro hh heq
        exact l3 c k hck hh hkh hq (heq.trans hkc.symm)
      · simp [Store.set_def, hq]; exact this
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same] at hc1; exact absurd hc1 hnh
    · subst hck'; simp only [upd_same] at hc2; exact absurd hc2 hnh
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc1 hc2 hq ⊢
      exact l3 c c'' hne hc1 hc2 hq

/-! ## The roles -/

/-- The links. -/
def Nxt (g : Store) (a b : Nat) : Prop := g "cnext" a = b

theorem Nxt_functional {g : Store} {a b b' : Nat} (h1 : Nxt g a b) (h2 : Nxt g a b') : b = b' :=
  h1.symm.trans h2

/-- The hint when the pass is past nothing, as a number. -/
def NEVER : Nat := 18446744073709551615

/-- The hint is no later than `a`'s deadline, or the deadline is one
no tick count reaches. -/
def HintOK (g : Store) (q a : Nat) : Prop := g "cmin" q ≤ g "dl" a ∨ NEVER ≤ g "dl" a

/-- The pcs at which the timer thread has unlinked the callout in `rc`
and not yet cleared `crun`: under the lock from the unlinking store
(54 or 56) to the release, past the release and the unmask with `due`
still 1 (75 to 78, which a section that popped nothing shares), at
the function (79) and at the clearing exchange (80). -/
def popAt (c : Cpu) : Prop :=
  c.pc = 55 ∨ (57 ≤ c.pc ∧ c.pc ≤ 65) ∨ ((75 ≤ c.pc ∧ c.pc ≤ 78) ∧ c.l "due" = 1) ∨ c.pc = 79 ∨ c.pc = 80

/-- The timer thread has popped `x` and its function is not yet done:
the window a cancel must not return in. It reaches past the lock's
release since the function runs after it (PLAN.md, X12a (i)). -/
def popped (c : Cpu) (x : Nat) : Prop := c.l "rc" = x ∧ popAt c

/-- Acting for `x`'s owner in `callout_set`. -/
def setting (c : Cpu) (x : Nat) : Prop :=
  c.l "co" = x ∧ ((c.pc = 89 ∧ c.l "o" = 0) ∨ (90 ≤ c.pc ∧ c.pc ≤ 125))

/-- Acting for `x`'s owner in `callout_cancel`. -/
def cancelling (c : Cpu) (x : Nat) : Prop :=
  c.l "co" = x ∧ ((c.pc = 129 ∧ c.l "o" = 1) ∨ (130 ≤ c.pc ∧ c.pc ≤ 169))

def acting (c : Cpu) (x : Nat) : Prop := setting c x ∨ cancelling c x

/-- `x` is armed and off its list, for the length of a window inside a
lock section: the timer thread between its unlink and its disarm, the
cancel between its, the set between its arming store and its link. -/
def offWin (c : Cpu) (x : Nat) : Prop :=
  ((c.pc = 55 ∨ (57 ≤ c.pc ∧ c.pc ≤ 60)) ∧ c.l "rc" = x) ∨
  ((c.pc = 153 ∨ (155 ≤ c.pc ∧ c.pc ≤ 158)) ∧ c.l "co" = x) ∨
  ((118 ≤ c.pc ∧ c.pc ≤ 121) ∧ c.l "co" = x)

/-- The cancel is past its unlink with the callout disarmed, or has
found that no function is running. -/
def cancelDone (c : Cpu) : Prop :=
  c.pc = 159 ∨ c.pc = 160 ∨ c.pc = 169 ∨
  (((165 ≤ c.pc ∧ c.pc ≤ 168) ∨ c.pc = 133) ∧ c.l "again" = 0) ∨
  (c.pc = 162 ∧ c.l "rn" ≠ c.l "co")

/-- The pass's cursor is the timer thread's local `cu`: from the load
of the head or of `cscan` to the store that leaves the cursor in
`cscan`. Elsewhere the cursor is `cscan`. -/
def scanAt (c : Cpu) : Prop :=
  (29 ≤ c.pc ∧ c.pc ≤ 31) ∨ (33 ≤ c.pc ∧ c.pc ≤ 52) ∨ c.pc = 66

/-- `x` is about to be unlinked and the cursor has already moved past
it: the timer thread between its store of the cursor and its unlink,
the cancel between its. The hint says nothing of such a callout. -/
def leaving (c : Cpu) (x : Nat) : Prop :=
  ((c.pc = 53 ∨ c.pc = 54 ∨ c.pc = 56) ∧ c.l "rc" = x) ∨
  (((150 ≤ c.pc ∧ c.pc ≤ 152) ∨ c.pc = 154) ∧ c.l "co" = x)

/-- A back link of the list at the CPU's lock is not yet right:
between an unlink and the store that mends the next callout's, and
between the set's store of the old head's and its link. -/
def prevWin (c : Cpu) : Prop :=
  c.pc = 55 ∨ c.pc = 57 ∨ c.pc = 58 ∨ c.pc = 153 ∨ c.pc = 155 ∨ c.pc = 156 ∨ c.pc = 120 ∨ c.pc = 121

/-- A list cut at a cursor: the part passed and the part ahead. -/
def Cut (L : List Nat) (cu : Nat) (A B : List Nat) : Prop := L = A ++ B ∧ cu = head0 B

/-- The unlink's place: `pv` behind, `nx` ahead, the back links as an
unlink leaves them. -/
def Gap (g : Store) (L : List Nat) (pv nx : Nat) : Prop :=
  ∃ A B, L = A ++ B ∧ pv = last0 A ∧ nx = head0 B ∧ PrevCut g A B

/-! ## One CPU's facts, by pc -/

structure CpuOK (g : Store) (Q : Nat → List Nat) (c : Cpu) : Prop where
  me : ((16 ≤ c.pc ∧ c.pc ≤ 83) ∨ (93 ≤ c.pc ∧ c.pc ≤ 124)) → c.l "me" = c.id
  co : (87 ≤ c.pc ∧ c.pc ≤ 170) → 1 ≤ c.l "co" ∧ c.l "co" ≤ NCO
  co86 : c.pc = 86 → c.l "co" < NCO
  /-- `callout_set` never finds its callout armed. -/
  dead : c.pc ≠ 102 ∧ c.pc ≠ 103
  pcMax : c.pc ≤ 171
  -- the timer thread's pass
  due01 : (34 ≤ c.pc ∧ c.pc ≤ 78) → c.l "due" = 0 ∨ c.l "due" = 1
  /-- The cursor cuts the list, and the hint is no later than any
  deadline behind it. -/
  scan : scanAt c → ∃ A B, Cut (Q c.id) (c.l "cu") A B ∧ ∀ a ∈ A, HintOK g c.id a
  /-- A pass starts at the head. -/
  cuHead : c.pc = 29 → c.l "cu" = g "chead" c.id
  cuNZ : ((36 ≤ c.pc ∧ c.pc ≤ 43) ∨ c.pc = 46 ∨ c.pc = 49 ∨
          ((c.pc = 47 ∨ c.pc = 35 ∨ c.pc = 48) ∧ c.l "due" = 1)) → c.l "cu" ≠ 0
  due0 : (c.pc = 34 ∨ (36 ≤ c.pc ∧ c.pc ≤ 45)) → c.l "due" = 0
  rd : (37 ≤ c.pc ∧ c.pc ≤ 41) → c.l "rd" = g "dl" (c.l "cu")
  now : c.pc = 38 → c.l "now" = g "ticks" c.id
  isDue : (c.pc = 46 ∨ c.pc = 49 ∨ ((c.pc = 47 ∨ c.pc = 35 ∨ c.pc = 48) ∧ c.l "due" = 1)) →
            g "dl" (c.l "cu") ≤ g "ticks" c.id
  isDueR : ((50 ≤ c.pc ∧ c.pc ≤ 65) ∨ popAt c) → g "dl" (c.l "rc") ≤ g "ticks" c.id
  mn40 : (c.pc = 40 ∨ c.pc = 41) → c.l "mn" = g "cmin" c.id
  low41 : c.pc = 41 → c.l "rd" < c.l "mn"
  hintCu : (c.pc = 42 ∨ c.pc = 43) → HintOK g c.id (c.l "cu")
  rcCu : (50 ≤ c.pc ∧ c.pc ≤ 52) → c.l "rc" = c.l "cu"
  rcOn : ((50 ≤ c.pc ∧ c.pc ≤ 54) ∨ c.pc = 56) → c.l "rc" ∈ Q c.id
  pPv : ((51 ≤ c.pc ∧ c.pc ≤ 54) ∨ c.pc = 56) → c.l "pv" = g "cprev" (c.l "rc")
  pNx : ((52 ≤ c.pc ∧ c.pc ≤ 54) ∨ c.pc = 56) → c.l "nx" = g "cnext" (c.l "rc")
  pScNe : (c.pc = 53 ∨ c.pc = 54 ∨ c.pc = 56) → g "cscan" c.id ≠ c.l "rc"
  pHead : c.pc = 54 → c.l "pv" = 0
  pMid : c.pc = 56 → c.l "pv" ≠ 0
  pGap : (c.pc = 55 ∨ c.pc = 57 ∨ c.pc = 58) → Gap g (Q c.id) (c.l "pv") (c.l "nx")
  pNxNZ : c.pc = 58 → c.l "nx" ≠ 0
  /-- Inside the pop the cursor's callout was due; at the other arm
  none was. -/
  dueP : (49 ≤ c.pc ∧ c.pc ≤ 65) → c.l "due" = 1
  dueN : (66 ≤ c.pc ∧ c.pc ≤ 74) → c.l "due" = 0
  pop : popAt c → (∀ q, c.l "rc" ∉ Q q) ∧ g "ccpu" (c.l "rc") = c.id ∧
          (c.pc ≤ 60 → g "armed" (c.l "rc") = 1) ∧ (60 < c.pc → g "armed" (c.l "rc") = 0)
  /-- From the exchange on, this CPU's `crun` names the popped callout:
  what a cancel that finds it disarmed reads. -/
  run : popAt c → 61 < c.pc → g "crun" c.id = c.l "rc"
  /-- The pass is whole: the hint is no later than any listed
  deadline. -/
  sAll : ((c.pc = 67 ∧ c.l "cu" = 0) ∨ (68 ≤ c.pc ∧ c.pc ≤ 74)) → ∀ a ∈ Q c.id, HintOK g c.id a
  eMn : (c.pc = 69 ∨ c.pc = 70) → c.l "mn" = g "cmin" c.id
  /-- Where the pass decides to return, no listed callout was due at
  the tick count it read. -/
  clean : (c.pc = 71 ∨ c.pc = 72) → ∀ a ∈ Q c.id, c.l "now" < g "dl" a
  -- callout_set
  sA : c.pc = 101 → c.l "a" = g "armed" (c.l "co")
  sNow : c.pc = 105 → c.l "now" = g "ticks" c.id
  sDl : (107 ≤ c.pc ∧ c.pc ≤ 121) → g "dl" (c.l "co") = c.l "d"
  sCc : (110 ≤ c.pc ∧ c.pc ≤ 117) → g "ccpu" (c.l "co") = c.id
  sMn : (c.pc = 111 ∨ c.pc = 112) → c.l "mn" = g "cmin" c.id
  sLow : c.pc = 112 → c.l "d" < c.l "mn"
  sHint : (113 ≤ c.pc ∧ c.pc ≤ 121) → g "cmin" c.id ≤ c.l "d"
  sCu : (115 ≤ c.pc ∧ c.pc ≤ 121) → c.l "cu" = g "chead" c.id
  sLink : (116 ≤ c.pc ∧ c.pc ≤ 121) → g "cnext" (c.l "co") = c.l "cu"
  sPrev0 : (117 ≤ c.pc ∧ c.pc ≤ 121) → g "cprev" (c.l "co") = 0
  sOff : (118 ≤ c.pc ∧ c.pc ≤ 121) →
           g "armed" (c.l "co") = 1 ∧ g "ccpu" (c.l "co") = c.id ∧ ∀ q, c.l "co" ∉ Q q
  sCuNZ : c.pc = 119 → c.l "cu" ≠ 0
  sP : (c.pc = 120 ∨ c.pc = 121) → PrevOK g (c.l "co") (Q c.id)
  sOn : c.pc = 122 → c.l "co" ∈ Q c.id
  -- callout_cancel
  cCc : (132 ≤ c.pc ∧ c.pc ≤ 169) → c.l "cc" = g "ccpu" (c.l "co")
  cA : c.pc = 144 → c.l "a" = g "armed" (c.l "co")
  cArmed : (145 ≤ c.pc ∧ c.pc ≤ 158) → g "armed" (c.l "co") = 1
  /-- A cancel that finds its callout armed finds it on its list. -/
  cOn : ((145 ≤ c.pc ∧ c.pc ≤ 152) ∨ c.pc = 154) → c.l "co" ∈ Q (c.l "cc")
  cPv : ((146 ≤ c.pc ∧ c.pc ≤ 152) ∨ c.pc = 154) → c.l "pv" = g "cprev" (c.l "co")
  cNx : ((147 ≤ c.pc ∧ c.pc ≤ 152) ∨ c.pc = 154) → c.l "nx" = g "cnext" (c.l "co")
  cSc : c.pc = 148 → c.l "sc" = g "cscan" (c.l "cc")
  cScEq : c.pc = 149 → g "cscan" (c.l "cc") = c.l "co"
  cScNe : ((150 ≤ c.pc ∧ c.pc ≤ 152) ∨ c.pc = 154) → g "cscan" (c.l "cc") ≠ c.l "co"
  cPvH : c.pc = 152 → c.l "pv" = 0
  cPvM : c.pc = 154 → c.l "pv" ≠ 0
  cGap : (c.pc = 153 ∨ c.pc = 155 ∨ c.pc = 156) → Gap g (Q (c.l "cc")) (c.l "pv") (c.l "nx")
  cNxNZ : c.pc = 156 → c.l "nx" ≠ 0
  cOff : (c.pc = 153 ∨ (155 ≤ c.pc ∧ c.pc ≤ 158)) → ∀ q, c.l "co" ∉ Q q
  -- the cancel's round
  cAg : (135 ≤ c.pc ∧ c.pc ≤ 162) → c.l "again" = 0
  cAg01 : (133 ≤ c.pc ∧ c.pc ≤ 168) → c.l "again" = 0 ∨ c.l "again" = 1
  cAg1 : c.pc = 164 → c.l "again" = 1
  /-- Where the cancel found the callout disarmed it is disarmed. -/
  cA0 : (161 ≤ c.pc ∧ c.pc ≤ 164) → g "armed" (c.l "co") = 0

/-! ## The invariant -/

structure Inv (s : Sys n) (Q : Nat → List Nat) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  lock : LockInv s
  cpu : ∀ c, CpuOK s.g Q (s.cpu c)
  /-- Each CPU's list is the chain from its head, at every instant. -/
  chain : ∀ c, Chain (Nxt s.g) (s.g "chead" c) (Q c)
  nodup : ∀ c, (Q c).Nodup
  /-- A listed callout is armed and names its list's CPU. -/
  mem : ∀ c x, x ∈ Q c → s.g "armed" x = 1 ∧ s.g "ccpu" x = c
  /-- An armed callout is on the list its cpu word names, or in a
  lock holder's window. -/
  armedOn : ∀ x, s.g "armed" x = 1 → x ∈ Q (s.g "ccpu" x) ∨ ∃ k, offWin (s.cpu k) x
  armed01 : ∀ x, s.g "armed" x = 0 ∨ s.g "armed" x = 1
  /-- The back links, but in a lock holder's window. -/
  prev : ∀ q, PrevOK s.g 0 (Q q) ∨ ∃ k, prevWin (s.cpu k) ∧ lq (s.cpu k) = q
  /-- The cursor of a list no pass has in hand: `cscan` cuts the
  list, and the hint is no later than any deadline behind it but
  that of a callout about to leave. -/
  scanG : ∀ q, (∀ k, scanAt (s.cpu k) → (s.cpu k).id ≠ q) →
    ∃ A B, Cut (Q q) (s.g "cscan" q) A B ∧ ∀ a ∈ A, HintOK s.g q a ∨ ∃ k, leaving (s.cpu k) a
  minLe : ∀ q, s.g "cmin" q ≤ NEVER
  /-- The owner's claim. -/
  claim : ∀ x, s.g "cown" x = 2 ↔ ∃ k, acting (s.cpu k) x
  claimU : ∀ k k' x, acting (s.cpu k) x → acting (s.cpu k') x → k = k'
  cown : ∀ x, s.g "cown" x = 0 ∨ s.g "cown" x = 1 ∨ s.g "cown" x = 2
  /-- A callout its owner knows unarmed is unarmed, and nobody is
  running it. -/
  free : ∀ x, s.g "cown" x = 0 → s.g "armed" x = 0 ∧ ∀ k, ¬ popped (s.cpu k) x
  setFresh : ∀ k x, setting (s.cpu k) x → (s.cpu k).pc ≤ 117 →
    s.g "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x
  /-- The cancel's synchrony: past its unlink the callout is disarmed
  and no timer thread has it. -/
  cancDone : ∀ k x, cancelling (s.cpu k) x → cancelDone (s.cpu k) →
    s.g "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x

theorem lock_init : LockInv (init n) := by
  refine ⟨fun q => Nat.le_refl _, fun c => ?_, fun c c' _ hc => ?_⟩
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [holding, freshSv, inCrit, init] at h
  · simp [holding, init] at hc

theorem inv_init : Inv (init n) (fun _ => []) where
  ids := fun _ => rfl
  lock := lock_init
  cpu := fun c => by
    constructor <;> first | (intro h; simp [init, popAt, scanAt] at h) | simp [init]
  chain := fun _ => Chain.nil
  nodup := fun _ => List.nodup_nil
  mem := fun _ _ h => by simp at h
  armedOn := fun x h => by simp [init] at h
  armed01 := fun _ => Or.inl rfl
  prev := fun _ => Or.inl trivial
  scanG := fun _ _ => ⟨[], [], ⟨rfl, rfl⟩, fun _ h => by simp at h⟩
  minLe := fun _ => Nat.zero_le _
  claim := fun x => by
    constructor
    · intro h; simp [init] at h
    · rintro ⟨k, h | h⟩ <;> simp [setting, cancelling, init] at h
  claimU := fun k k' x h _ => by
    rcases h with h | h <;> simp [setting, cancelling, init] at h
  cown := fun _ => Or.inl rfl
  free := fun x _ => ⟨rfl, fun k h => by simp [popped, popAt, init] at h⟩
  setFresh := fun k x h _ => by simp [setting, init] at h
  cancDone := fun k x h _ => by simp [cancelling, init] at h

end Time.Callout
