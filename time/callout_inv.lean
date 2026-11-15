-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout
import time.callout_list

/-!
# time/callout_inv.lean

The callouts' invariant (time/callout.lean has the program): the
lock's tickets, each CPU's facts by pc, and the shared clauses.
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
def lq (c : Cpu) : Nat := if 113 ≤ c.pc ∧ c.pc ≤ 147 then c.l "cc" else c.l "me"

theorem lq_cc {c : Cpu} (h1 : 113 ≤ c.pc) (h2 : c.pc ≤ 147) : lq c = c.l "cc" := by
  unfold lq; split
  · rfl
  · omega
theorem lq_me {c : Cpu} (h : c.pc < 113 ∨ 147 < c.pc) : lq c = c.l "me" := by
  unfold lq; split
  · omega
  · rfl

/-- Holds a ticket: from the fetch-add to the release. -/
def holding (c : Cpu) : Prop :=
  (24 ≤ c.pc ∧ c.pc ≤ 48) ∨ (68 ≤ c.pc ∧ c.pc ≤ 100) ∨ (116 ≤ c.pc ∧ c.pc ≤ 145)
/-- The owner word was just read. -/
def freshSv (c : Cpu) : Prop :=
  c.pc = 25 ∨ c.pc = 28 ∨ c.pc = 69 ∨ c.pc = 72 ∨ c.pc = 117 ∨ c.pc = 120
/-- Inside the lock section. -/
def inCrit (c : Cpu) : Prop :=
  (29 ≤ c.pc ∧ c.pc ≤ 48) ∨ (73 ≤ c.pc ∧ c.pc ≤ 100) ∨ (121 ≤ c.pc ∧ c.pc ≤ 145)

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

/-- The pcs at which the timer thread has unlinked the callout in `rc`
and not yet cleared `crun`: under the lock from before the disarm
(41) to the release, past the release and the unmask with `due` still
1 (48 to 51, which the pass that found nothing due shares), at the
function (52) and at the clearing exchange (53). -/
def popAt (c : Cpu) : Prop :=
  (41 ≤ c.pc ∧ c.pc ≤ 46) ∨ ((48 ≤ c.pc ∧ c.pc ≤ 51) ∧ c.l "due" = 1) ∨ c.pc = 52 ∨ c.pc = 53

/-- The timer thread has popped `x` and its function is not yet done:
the window a cancel must not return in. It reaches past the lock's
release since the function runs after it (PLAN.md, X12a (i)). -/
def popped (c : Cpu) (x : Nat) : Prop := c.l "rc" = x ∧ popAt c

/-- Acting for `x`'s owner in `callout_set`. -/
def setting (c : Cpu) (x : Nat) : Prop :=
  c.l "co" = x ∧ ((c.pc = 62 ∧ c.l "o" = 0) ∨ (63 ≤ c.pc ∧ c.pc ≤ 103))

/-- Acting for `x`'s owner in `callout_cancel`. -/
def cancelling (c : Cpu) (x : Nat) : Prop :=
  c.l "co" = x ∧ ((c.pc = 107 ∧ c.l "o" = 1) ∨ (108 ≤ c.pc ∧ c.pc ≤ 149))

def acting (c : Cpu) (x : Nat) : Prop := setting c x ∨ cancelling c x

/-- `x` is armed and off its list, for the length of a window inside a
lock section: the timer thread between its unlink and its disarm, the
cancel between its, the set between its arming store and its link. -/
def offWin (c : Cpu) (x : Nat) : Prop :=
  (c.pc = 41 ∧ c.l "rc" = x) ∨ ((c.pc = 131 ∨ c.pc = 133) ∧ c.l "co" = x) ∨
  (((84 ≤ c.pc ∧ c.pc ≤ 97) ∨ c.pc = 99) ∧ c.l "co" = x)

/-- The cancel is past its walk with the callout disarmed. -/
def cancelDone (c : Cpu) : Prop :=
  (134 ≤ c.pc ∧ c.pc ≤ 136) ∨ c.pc = 149 ∨
  ((c.pc = 126 ∨ c.pc = 139 ∨ c.pc = 140) ∧ c.l "go" = 0) ∨
  (((145 ≤ c.pc ∧ c.pc ≤ 148) ∨ c.pc = 111) ∧ c.l "again" = 0) ∨
  (c.pc = 142 ∧ c.l "rn" ≠ c.l "co")

/-- The walk of a list `L` stands at `cu` with `pv` behind it: the
part passed and the part ahead. -/
def Walk (L : List Nat) (pv cu : Nat) (A B : List Nat) : Prop :=
  L = A ++ B ∧ pv = last0 A ∧ cu = head0 B

/-! ## One CPU's facts, by pc -/

structure CpuOK (g : Store) (Q : Nat → List Nat) (c : Cpu) : Prop where
  me : ((19 ≤ c.pc ∧ c.pc ≤ 56) ∨ (66 ≤ c.pc ∧ c.pc ≤ 102)) → c.l "me" = c.id
  co : (60 ≤ c.pc ∧ c.pc ≤ 150) → 1 ≤ c.l "co" ∧ c.l "co" ≤ NCO
  co59 : c.pc = 59 → c.l "co" < NCO
  /-- `callout_set` never finds its callout armed. -/
  dead : c.pc ≠ 75 ∧ c.pc ≠ 76
  pcMax : c.pc ≤ 151
  -- the timer thread's pass
  rcHead : (30 ≤ c.pc ∧ c.pc ≤ 40) → c.l "rc" = g "chead" c.id
  rcNZ : (c.pc = 32 ∨ c.pc = 33 ∨ c.pc = 34 ∨ c.pc = 36 ∨ c.pc = 39 ∨ c.pc = 40 ∨
          ((c.pc = 37 ∨ c.pc = 38) ∧ c.l "due" = 1)) → c.l "rc" ≠ 0
  due01 : (31 ≤ c.pc ∧ c.pc ≤ 51) → c.l "due" = 0 ∨ c.l "due" = 1
  /-- Inside the pop the head was due; at the other arm it was not. -/
  dueP : (39 ≤ c.pc ∧ c.pc ≤ 46) → c.l "due" = 1
  dueN : c.pc = 47 → c.l "due" = 0
  due0 : (c.pc = 31 ∨ c.pc = 32 ∨ c.pc = 33 ∨ c.pc = 34 ∨ c.pc = 35 ∨ c.pc = 36) → c.l "due" = 0
  rd : (c.pc = 33 ∨ c.pc = 34) → c.l "rd" = g "dl" (c.l "rc")
  now : c.pc = 34 → c.l "now" = g "ticks" c.id
  isDue : (c.pc = 36 ∨ c.pc = 39 ∨ c.pc = 40 ∨ popAt c ∨
           ((c.pc = 37 ∨ c.pc = 38) ∧ c.l "due" = 1)) → g "dl" (c.l "rc") ≤ g "ticks" c.id
  nx : c.pc = 40 → c.l "nx" = g "cnext" (c.l "rc")
  pop : popAt c → (∀ q, c.l "rc" ∉ Q q) ∧ g "ccpu" (c.l "rc") = c.id ∧
          (c.pc = 41 → g "armed" (c.l "rc") = 1) ∧ (c.pc ≠ 41 → g "armed" (c.l "rc") = 0)
  /-- From the exchange on, this CPU's `crun` names the popped callout:
  what a cancel that finds it disarmed reads. -/
  run : popAt c → c.pc ≠ 41 → c.pc ≠ 42 → g "crun" c.id = c.l "rc"
  -- callout_set
  sA : c.pc = 74 → c.l "a" = g "armed" (c.l "co")
  sNow : c.pc = 78 → c.l "now" = g "ticks" c.id
  sDl : (80 ≤ c.pc ∧ c.pc ≤ 99) → g "dl" (c.l "co") = c.l "d"
  sCc : c.pc = 83 → g "ccpu" (c.l "co") = c.id
  sOff : ((84 ≤ c.pc ∧ c.pc ≤ 97) ∨ c.pc = 99) →
           g "armed" (c.l "co") = 1 ∧ g "ccpu" (c.l "co") = c.id ∧ ∀ q, c.l "co" ∉ Q q
  sPv0 : c.pc = 85 → c.l "pv" = 0
  sGo : (87 ≤ c.pc ∧ c.pc ≤ 94) → c.l "go" = 0 ∨ c.l "go" = 1
  sWalk : ((86 ≤ c.pc ∧ c.pc ≤ 92) ∨ (94 ≤ c.pc ∧ c.pc ≤ 97) ∨ c.pc = 99) →
            ∃ A B, Walk (Q c.id) (c.l "pv") (c.l "cu") A B ∧ (∀ a ∈ A, g "dl" a ≤ c.l "d") ∧
              ((c.pc = 90 ∨ c.pc = 91 ∨ ((c.pc = 87 ∨ c.pc = 94) ∧ c.l "go" = 0) ∨ (95 ≤ c.pc ∧ B ≠ [])) →
                B ≠ [] ∧ c.l "d" < g "dl" (head0 B))
  sWalk93 : c.pc = 93 → c.l "cu" = c.l "pv" ∧
            ∃ A B, Q c.id = A ++ B ∧ A ≠ [] ∧ c.l "pv" = last0 A ∧ (∀ a ∈ A, g "dl" a ≤ c.l "d")
  sCuNZ : (c.pc = 88 ∨ c.pc = 89 ∨ c.pc = 90 ∨ c.pc = 92) → c.l "cu" ≠ 0
  sGo1 : (c.pc = 88 ∨ c.pc = 89 ∨ c.pc = 92 ∨ c.pc = 93) → c.l "go" = 1
  sCd : c.pc = 89 → c.l "cd" = g "dl" (c.l "cu")
  sLe : c.pc = 92 → g "dl" (c.l "cu") ≤ c.l "d"
  sLink : (c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 99) → g "cnext" (c.l "co") = c.l "cu"
  sPvH : c.pc = 97 → c.l "pv" = 0
  sPvM : c.pc = 99 → c.l "pv" ≠ 0
  sOn : (c.pc = 98 ∨ c.pc = 100) → c.l "co" ∈ Q c.id
  -- callout_cancel
  cCc : (110 ≤ c.pc ∧ c.pc ≤ 149) → c.l "cc" = g "ccpu" (c.l "co")
  cA : c.pc = 122 → c.l "a" = g "armed" (c.l "co")
  cArmed : ((123 ≤ c.pc ∧ c.pc ≤ 133) ∨ c.pc = 137 ∨ c.pc = 138 ∨ c.pc = 139) →
             ¬ cancelDone c → g "armed" (c.l "co") = 1
  cGo : (126 ≤ c.pc ∧ c.pc ≤ 140) → c.l "go" = 0 ∨ c.l "go" = 1
  cWalk : ((125 ≤ c.pc ∧ c.pc ≤ 130) ∨ c.pc = 132 ∨ c.pc = 137 ∨ c.pc = 139) → ¬ cancelDone c →
            ∃ A B, Walk (Q (c.l "cc")) (c.l "pv") (c.l "cu") A B ∧ c.l "co" ∉ A
  cWalk138 : c.pc = 138 → c.l "cu" = c.l "pv" ∧ c.l "cu" ≠ c.l "co" ∧
             ∃ A B, Q (c.l "cc") = A ++ B ∧ A ≠ [] ∧ c.l "pv" = last0 A ∧ c.l "co" ∉ A
  cPv0 : c.pc = 124 → c.l "pv" = 0
  cCuNZ : (c.pc = 127 ∨ c.pc = 128 ∨ c.pc = 137) → c.l "cu" ≠ 0 ∧ c.l "go" = 1
  cFound : (c.pc = 128 ∨ c.pc = 129 ∨ c.pc = 130 ∨ c.pc = 132) → c.l "cu" = c.l "co"
  cNe : c.pc = 137 → c.l "cu" ≠ c.l "co"
  cGo1 : c.pc = 138 → c.l "go" = 1
  cGo0 : c.pc = 136 → c.l "go" = 0
  cNx : (c.pc = 129 ∨ c.pc = 130 ∨ c.pc = 132) → c.l "nx" = g "cnext" (c.l "co")
  cPvH : c.pc = 130 → c.l "pv" = 0
  cPvM : c.pc = 132 → c.l "pv" ≠ 0
  cOff : (c.pc = 131 ∨ c.pc = 133) → ∀ q, c.l "co" ∉ Q q
  cEnd : c.pc = 140 → c.l "go" = 0
  -- the cancel's round
  cAg : (113 ≤ c.pc ∧ c.pc ≤ 142) → c.l "again" = 0
  cAg01 : (111 ≤ c.pc ∧ c.pc ≤ 148) → c.l "again" = 0 ∨ c.l "again" = 1
  cAg1 : c.pc = 144 → c.l "again" = 1
  /-- Where the cancel found the callout disarmed it is disarmed. -/
  cA0 : (141 ≤ c.pc ∧ c.pc ≤ 144) → g "armed" (c.l "co") = 0

/-! ## The invariant -/

structure Inv (s : Sys n) (Q : Nat → List Nat) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  lock : LockInv s
  cpu : ∀ c, CpuOK s.g Q (s.cpu c)
  /-- Each CPU's list is the chain from its head, at every instant. -/
  chain : ∀ c, Chain (Nxt s.g) (s.g "chead" c) (Q c)
  nodup : ∀ c, (Q c).Nodup
  sorted : ∀ c, SortedBy (s.g "dl") (Q c)
  /-- A listed callout is armed and names its list's CPU. -/
  mem : ∀ c x, x ∈ Q c → s.g "armed" x = 1 ∧ s.g "ccpu" x = c
  /-- An armed callout is on the list its cpu word names, or in a
  lock holder's window. -/
  armedOn : ∀ x, s.g "armed" x = 1 → x ∈ Q (s.g "ccpu" x) ∨ ∃ k, offWin (s.cpu k) x
  armed01 : ∀ x, s.g "armed" x = 0 ∨ s.g "armed" x = 1
  /-- The owner's claim. -/
  claim : ∀ x, s.g "cown" x = 2 ↔ ∃ k, acting (s.cpu k) x
  claimU : ∀ k k' x, acting (s.cpu k) x → acting (s.cpu k') x → k = k'
  cown : ∀ x, s.g "cown" x = 0 ∨ s.g "cown" x = 1 ∨ s.g "cown" x = 2
  /-- A callout its owner knows unarmed is unarmed, and nobody is
  running it. -/
  free : ∀ x, s.g "cown" x = 0 → s.g "armed" x = 0 ∧ ∀ k, ¬ popped (s.cpu k) x
  setFresh : ∀ k x, setting (s.cpu k) x → (s.cpu k).pc ≤ 83 →
    s.g "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x
  /-- The cancel's synchrony: past its walk the callout is disarmed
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
    constructor <;> first | (intro h; simp [init, popAt] at h) | simp [init]
  chain := fun _ => Chain.nil
  nodup := fun _ => List.nodup_nil
  sorted := fun _ => List.Pairwise.nil
  mem := fun _ _ h => by simp at h
  armedOn := fun x h => by simp [init] at h
  armed01 := fun _ => Or.inl rfl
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
