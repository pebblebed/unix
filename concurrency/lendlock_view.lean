-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_step
import concurrency.turnstile2_thm
import model.Sim

/-!
# concurrency/lendlock_view.lean

The queue of concurrency/lendlock.lean's listing, seen as a run of
concurrency/turnstile2.lean's program (PLAN.md, "G8b", (i)): the
relation, and what keeps it. Definitions and three lemmas about one
instruction; concurrency/lendlock_view_step.lean proves that every
reachable state of the listing is related to a reachable state of
turnstile2.lean's program, and concurrency/lendlock_lists.lean reads
that family's theorems back in this program's words.

Why a view and not the invariant again. turnstile2_inv.lean's
`ListsOK` and its step theorem are eleven thousand lines about
twenty-eight stores, and this listing has the same stores, renamed:
the block's enqueue (63 to 80), the pop (259 to 300) and the move
(189 to 212) are turnstile2.lean's 20 to 37, 49 to 91 and 98 to 121
with `tq` for `ts`, `wk` for `w`, and in the move `o` for `t` and
`l2` for `l`. What kept the invariant from being a map of pcs
(PLAN.md, "G8a", (i)) is that the walk's move is made by a CPU that
is itself linked and not yet asleep, two roles no CPU of that
program plays at once. So the view has two agents to a CPU: CPU `k`
is agent `k`, its thread, and agent `n + k`, which does nothing but
take the chain of a hop and make the move (`aI`, `mI`). Agent
`n + k` is a CPU of turnstile2.lean's program like any other, with
a thread of its own that never blocks.

The relation (`Rel`). Of memory (`MemRel`): the queue's nine words
are the same; `ts`, `state` and `current` are the same at the real
threads and CPUs, `state` up to RUNNABLE, which this listing's test
writes and that program's does not (`mask`); a chain lock's two
words are the same at that program's chain of the lock. Of a CPU and
its two agents (`CpuRel`): each agent's pc is a function of the
CPU's (`phiA`; `phiM`, which also asks whether the walk stands at a
lock that is not the walker's own), and the locals the agent will
read are the CPU's, under the renaming (`trA`, `trM`: which, and
at which pcs).

What keeps it, an instruction at a time:

* `exec_stut`: an instruction that writes no related word, assigns
  no tracked local and moves neither agent's pc (`sOK`) is no step
  of that program.
* `exec_match`: an instruction whose operands are tracked, and its
  renaming with the jump targets mapped (`rnI`), executed by the
  agent, write the same words and leave the tracked locals equal
  (`opsOK`, `keepOK`). The check that turnstile2.lean's instruction
  at the mapped pc is that renaming is a `decide` over the two
  listings, in lendlock_view_step.lean.

Everything else is a case there: the chain locks' words (another
index), `state` (the mask), and the places where that program's
agent takes several steps for one of this listing's, or one of a
different kind.

turnstile2.lean's test was widened for this: three locks, four
chains (so that a lock's chain is its own), sixteen threads (so that
MAX_CPUS = 8 CPUs have two agents each; eight threads and four CPUs
until G8k). Its theorems are of every state of that program; nothing
else of it changed.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model

variable {n : Nat}

/-! ## The agents -/

/-- The kernel's CPUs, scheduler/ccb.h's MAX_CPUS. Every theorem of
the listing read through the view is of at most this many CPUs: two
agents of turnstile2.lean's program to a CPU, and that program's
test has NTHREADS = MAX_CPUS + MAX_CPUS threads (`agents_le`). -/
def MAX_CPUS : Nat := 8

/-- At most MAX_CPUS CPUs are at most NTHREADS agents. -/
theorem agents_le (hn : n ≤ MAX_CPUS) : n + n ≤ Concurrency.Turnstile2.NTHREADS := by
  simp only [MAX_CPUS] at hn; simp only [Concurrency.Turnstile2.NTHREADS]; omega

/-- CPU `k`'s thread. -/
def aI (k : Fin n) : Fin (n + n) := ⟨k.val, by omega⟩
/-- CPU `k`'s second agent, which makes the walk's moves. -/
def mI (k : Fin n) : Fin (n + n) := ⟨n + k.val, by omega⟩

theorem aI_inj {k j : Fin n} (h : aI k = aI j) : k = j :=
  Fin.ext (by have := congrArg Fin.val h; simpa [aI] using this)

theorem mI_inj {k j : Fin n} (h : mI k = mI j) : k = j :=
  Fin.ext (by have := congrArg Fin.val h; simp only [mI] at this; omega)

theorem aI_ne_mI (k j : Fin n) : aI k ≠ mI j := fun h => by
  have := congrArg Fin.val h; simp only [aI, mI] at this; omega

theorem agent_cases (i : Fin (n + n)) : (∃ k : Fin n, i = aI k) ∨ ∃ k : Fin n, i = mI k := by
  by_cases h : i.val < n
  · exact Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨i.val - n, by omega⟩, Fin.ext (by simp only [mI]; omega)⟩

/-! ## Where the agents are -/

/-- The thread's agent: turnstile2.lean's pc for this listing's. -/
def phiA (p : Nat) : Nat :=
  if p ≤ 2 then p
  else if p = 24 then 8
  else if 25 ≤ p ∧ p ≤ 29 then p - 16
  else if 30 ≤ p ∧ p ≤ 32 then 14
  else if 33 ≤ p ∧ p ≤ 35 then p + 90
  else if p = 37 then 16
  else if p = 38 then 17
  else if 39 ≤ p ∧ p ≤ 62 then 18
  else if 63 ≤ p ∧ p ≤ 80 then p - 43
  else if 81 ≤ p ∧ p ≤ 216 then 38
  else if 217 ≤ p ∧ p ≤ 224 then p - 178
  else if p = 242 then 8
  else if 243 ≤ p ∧ p ≤ 247 then p - 234
  else if p = 248 then 14
  else if 249 ≤ p ∧ p ≤ 259 then 49
  else if 260 ≤ p ∧ p ≤ 262 then p - 210
  else if 263 ≤ p ∧ p ≤ 300 then p - 209
  else if 301 ≤ p ∧ p ≤ 335 then 92
  else if p = 336 then 93
  else if 337 ≤ p ∧ p ≤ 343 then 123
  else if p = 344 then 124
  else 3

/-- The second agent, while the walk does not stand at a lock other
than the walker's own with that lock's chain held. -/
def phiM0 (p : Nat) : Nat :=
  if p ≤ 3 then 0
  else if p = 170 then 8
  else if 171 ≤ p ∧ p ≤ 175 then p - 162
  else if (176 ≤ p ∧ p ≤ 178) ∨ (182 ≤ p ∧ p ≤ 184) then 14
  else if p = 179 ∨ p = 186 then 123
  else if p = 180 ∨ p = 187 then 124
  else if p = 181 ∨ p = 188 then 125
  else if p = 185 ∨ p = 189 then 98
  else if p = 190 then 99
  else if p = 191 then 100
  else if p = 192 then 101
  else if 193 ≤ p ∧ p ≤ 194 then 103
  else if 195 ≤ p ∧ p ≤ 212 then p - 91
  else if p = 213 then 122
  else if p = 91 ∨ p = 163 then 124
  else if p = 92 ∨ p = 164 then 125
  else 3

/-- `hopOldP`, decided. -/
def hopOldB (p : Nat) : Bool := decide (hopOldP p)

/-- The second agent: at the end of a move, its chain still held,
while the walk stands at the lock it moved on (122, and 123 at the
two releases of that chain). -/
def phiM (c : Cpu) : Nat :=
  if hopOldP c.pc ∧ c.l "x" ≠ c.l "l" then (if c.pc = 90 ∨ c.pc = 162 then 123 else 122)
  else phiM0 c.pc

/-! ## Memory -/

/-- The queue's words, the same in both. -/
def LW : List String := ["head", "tail", "tnext", "tprev", "tpri", "cnt", "lts", "sobj", "on"]

def wL (w : String) : Bool := LW.contains w

/-- RUNNABLE is RUNNING to turnstile2.lean's program, whose test
does not take a thread off its CPU. -/
def mask (x : Nat) : Nat := if x = RUNNABLE then RUNNING else x

/-- The two memories. -/
structure MemRel (n : Nat) (g g2 : Store) : Prop where
  lw : ∀ w, wL w = true → ∀ i, g2 w i = g w i
  ts : ∀ τ, τ ≤ n → g2 "ts" τ = g "ts" τ
  st : ∀ τ, τ ≤ n → g2 "state" τ = mask (g "state" τ)
  cur : ∀ i, i < n → g2 "current" i = g "current" i
  lko : ∀ l, 1 ≤ l → l ≤ NLOCKS →
    g2 "lk_owner" (Concurrency.Turnstile2.chain l) = g "lk_owner" l
  lkn : ∀ l, 1 ≤ l → l ≤ NLOCKS →
    g2 "lk_next" (Concurrency.Turnstile2.chain l) = g "lk_next" l

/-- The words the relation reads of this listing's memory. -/
def relW : List String :=
  ["head", "tail", "tnext", "tprev", "tpri", "cnt", "lts", "sobj", "on", "ts", "state", "current",
   "lk_owner", "lk_next"]

theorem wL_relW {w : String} (hw : wL w = true) : w ∈ relW := by
  simp only [wL, LW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [relW]

/-- A store this listing makes to a word the relation does not read. -/
theorem MemRel.left {g g' g2 : Store} (h : MemRel n g g2) (hg : ∀ w, w ∈ relW → g' w = g w) :
    MemRel n g' g2 where
  lw w hw i := by rw [h.lw w hw i, hg w (wL_relW hw)]
  ts τ hτ := by rw [h.ts τ hτ, hg "ts" (by simp [relW])]
  st τ hτ := by rw [h.st τ hτ, hg "state" (by simp [relW])]
  cur i hi := by rw [h.cur i hi, hg "current" (by simp [relW])]
  lko l h1 h2 := by rw [h.lko l h1 h2, hg "lk_owner" (by simp [relW])]
  lkn l h1 h2 := by rw [h.lkn l h1 h2, hg "lk_next" (by simp [relW])]

/-- The same store to one of the queue's words, or to `ts`, in both. -/
theorem MemRel.set {g g2 : Store} (h : MemRel n g g2) {w : String}
    (hw : wL w = true ∨ w = "ts") (i v : Nat) : MemRel n (g.set w i v) (g2.set w i v) := by
  have hne : w ≠ "state" ∧ w ≠ "current" ∧ w ≠ "lk_owner" ∧ w ≠ "lk_next" := by
    rcases hw with hw | hw
    · simp only [wL, LW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at hw
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp at hw
    · subst hw; decide
  obtain ⟨n1, n2, n3, n4⟩ := hne
  refine ⟨fun w' hw' i' => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun i' hi' => ?_,
    fun l h1 h2 => ?_, fun l h1 h2 => ?_⟩
  · simp only [Store.set_def]; rw [h.lw w' hw' i']
  · simp only [Store.set_def]; rw [h.ts τ hτ]
  · simp only [Store.set_def, Ne.symm n1, false_and, ↓reduceIte]; exact h.st τ hτ
  · simp only [Store.set_def, Ne.symm n2, false_and, ↓reduceIte]; exact h.cur i' hi'
  · simp only [Store.set_def, Ne.symm n3, false_and, ↓reduceIte]; exact h.lko l h1 h2
  · simp only [Store.set_def, Ne.symm n4, false_and, ↓reduceIte]; exact h.lkn l h1 h2

/-! ## Renaming -/

def rnE (ρ : String → String) : Expr → Expr
  | .var x => .var (ρ x)
  | .add a b => .add (rnE ρ a) (rnE ρ b)
  | .mul a b => .mul (rnE ρ a) (rnE ρ b)
  | .mod a b => .mod (rnE ρ a) (rnE ρ b)
  | .sub a b => .sub (rnE ρ a) (rnE ρ b)
  | .lit v => .lit v
  | .cpu => .cpu
  | .sym s v => .sym s v

def rnR (ρ : String → String) (r : Ref) : Ref := { r with idx := r.idx.map (rnE ρ) }

def rnC (ρ : String → String) : Cond → Cond
  | .tt => .tt
  | .eq a b => .eq (rnE ρ a) (rnE ρ b)
  | .ne a b => .ne (rnE ρ a) (rnE ρ b)
  | .lt a b => .lt (rnE ρ a) (rnE ρ b)
  | .and a b => .and (rnC ρ a) (rnC ρ b)
  | .or a b => .or (rnC ρ a) (rnC ρ b)

/-- An instruction with its locals renamed and its targets mapped. -/
def rnI (ρ : String → String) (φ : Nat → Nat) : Instr → Instr
  | .assign x e => .assign (ρ x) (rnE ρ e)
  | .load x r => .load (ρ x) (rnR ρ r)
  | .store r e => .store (rnR ρ r) (rnE ρ e)
  | .fetchAdd x r e => .fetchAdd (ρ x) (rnR ρ r) (rnE ρ e)
  | .cas x r a b => .cas (ρ x) (rnR ρ r) (rnE ρ a) (rnE ρ b)
  | .xchg x r e => .xchg (ρ x) (rnR ρ r) (rnE ρ e)
  | .br c t => .br (rnC ρ c) (φ t)
  | .jmp t => .jmp (φ t)
  | i => i

/-- The thread's agent: `ts` for `tq`, `w` for `wk`. -/
def ρa (x : String) : String := if x = "tq" then "ts" else if x = "wk" then "w" else x
/-- The second agent: also `t` for `o` and `l` for `l2`. -/
def ρm (x : String) : String :=
  if x = "tq" then "ts" else if x = "o" then "t" else if x = "l2" then "l" else x

/-! ## The locals an agent has of its CPU -/

/-- A local of this listing, and the pcs at which the agent has it. -/
structure Ent where
  x : String
  R : Nat → Bool

def rg (a b : Nat) (p : Nat) : Bool := decide (a ≤ p ∧ p ≤ b)

/-- Where the thread's agent has a lock in hand. -/
def lA (p : Nat) : Bool := rg 24 35 p || rg 37 224 p || rg 242 344 p

def trA : List Ent :=
  [⟨"l", lA⟩,
   ⟨"tk", fun p => rg 25 29 p || rg 243 247 p⟩,
   ⟨"sv", fun p => p == 26 || p == 29 || p == 244 || p == 247⟩,
   ⟨"self", rg 38 224⟩,
   ⟨"p", rg 63 80⟩,
   ⟨"tq", fun p => rg 64 80 p || rg 260 300 p⟩,
   ⟨"tl", rg 71 76⟩,
   ⟨"c", fun p => p == 79 || rg 281 282 p⟩,
   ⟨"q", rg 264 299⟩,
   ⟨"t", rg 265 335⟩,
   ⟨"n", rg 270 278⟩,
   ⟨"pv", rg 271 278⟩,
   ⟨"m", fun p => p == 288 || p == 296⟩,
   ⟨"wk", rg 290 298⟩,
   ⟨"more", fun p => p == 262 || rg 286 286 p || rg 301 335 p⟩]

/-- Where the second agent has a hop's lock in hand. -/
def bM (p : Nat) : Bool := rg 170 213 p

def trM : List Ent :=
  [⟨"l2", bM⟩,
   ⟨"tk", rg 171 175⟩,
   ⟨"sv", fun p => p == 172 || p == 175⟩,
   ⟨"p", fun p => p == 185 || rg 189 212 p⟩,
   ⟨"o", fun p => p == 185 || rg 189 212 p⟩,
   ⟨"tq", rg 190 212⟩,
   ⟨"q", rg 191 203⟩,
   ⟨"n", rg 195 203⟩,
   ⟨"pv", rg 196 203⟩,
   ⟨"tl", rg 206 210⟩]

def tracked (tr : List Ent) (p : Nat) (x : String) : Bool := tr.any fun e => e.x == x && e.R p

/-- The agent `a` has the tracked locals of CPU `c`, renamed. -/
def LRel (ρ : String → String) (tr : List Ent) (p : Nat) (c a : Cpu) : Prop :=
  ∀ x, tracked tr p x = true → a.l (ρ x) = c.l x

/-- A CPU and its two agents. -/
structure CpuRel (n : Nat) (c a m : Cpu) : Prop where
  aid : a.id = c.id
  mid : m.id = n + c.id
  apc : a.pc = phiA c.pc
  mpc : m.pc = phiM c
  la : LRel ρa trA c.pc c a
  lm : LRel ρm trM c.pc c m
  /-- The chain an agent names is that program's chain of the lock. -/
  ab : lA c.pc = true → a.l "b" = Concurrency.Turnstile2.chain (c.l "l")
  mb : bM c.pc = true → m.l "b" = Concurrency.Turnstile2.chain (c.l "l2")
  mx : hopOldP c.pc → c.l "x" ≠ c.l "l" → m.l "b" = Concurrency.Turnstile2.chain (c.l "x")
  /-- What the sleep's test read. -/
  st2 : (220 ≤ c.pc ∧ c.pc ≤ 223) → a.l "st2" = mask (c.l "st2")

/-- **The relation.** -/
structure Rel (s : Sys n) (s2 : Sys (n + n)) : Prop where
  mem : MemRel n s.g s2.g
  cpu : ∀ k, CpuRel n (s.cpu k) (s2.cpu (aI k)) (s2.cpu (mI k))

/-! ## The checks -/

/-- Every local the expression reads is tracked; `cpu` says whether
it may read the CPU's index (the second agent's is another). -/
def eOK (tr : List Ent) (p : Nat) (cpu : Bool) : Expr → Bool
  | .var x => tracked tr p x
  | .add a b => eOK tr p cpu a && eOK tr p cpu b
  | .mul a b => eOK tr p cpu a && eOK tr p cpu b
  | .mod a b => eOK tr p cpu a && eOK tr p cpu b
  | .sub a b => eOK tr p cpu a && eOK tr p cpu b
  | .lit _ => true
  | .cpu => cpu
  | .sym _ _ => true

def rOK (tr : List Ent) (p : Nat) (cpu : Bool) (r : Ref) : Bool :=
  match r.idx with
  | none => true
  | some i => eOK tr p cpu i

def cOK (tr : List Ent) (p : Nat) (cpu : Bool) : Cond → Bool
  | .tt => true
  | .eq a b => eOK tr p cpu a && eOK tr p cpu b
  | .ne a b => eOK tr p cpu a && eOK tr p cpu b
  | .lt a b => eOK tr p cpu a && eOK tr p cpu b
  | .and a b => cOK tr p cpu a && cOK tr p cpu b
  | .or a b => cOK tr p cpu a && cOK tr p cpu b

/-- The instruction is of a kind the agent can make its own, on a
word that is the same in both memories, its operands tracked. -/
def opsOK (tr : List Ent) (p : Nat) (cpu : Bool) : Instr → Bool
  | .assign _ e => eOK tr p cpu e
  | .load _ r => wL r.name && rOK tr p cpu r
  | .store r e => (wL r.name || r.name == "ts") && rOK tr p cpu r && eOK tr p cpu e
  | .fetchAdd _ r e => wL r.name && rOK tr p cpu r && eOK tr p cpu e
  | .cas _ r a b => wL r.name && rOK tr p cpu r && eOK tr p cpu a && eOK tr p cpu b
  | .xchg _ r e => wL r.name && rOK tr p cpu r && eOK tr p cpu e
  | .br c _ => cOK tr p cpu c
  | .jmp _ => true
  | .prim _ => true
  | _ => false

/-- The agent's pc follows: one on where this listing's goes one on. -/
def pcOK (φ : Nat → Nat) (p : Nat) : Instr → Bool
  | .jmp _ => true
  | _ => φ (p + 1) == φ p + 1

/-- What is tracked at `q` was tracked at `p` and is not assigned, on
either side; or it is the local assigned, which both then have. -/
def keepOK (ρ : String → String) (tr : List Ent) (p q : Nat) (d : Option String) : Bool :=
  tr.all fun e => !e.R q || match d with
    | some y => e.x == y || (tracked tr p e.x && ρ e.x != ρ y)
    | none => tracked tr p e.x

/-- The same of an agent that does not move: this listing's
assignment is not of a local it has. -/
def frameOK (tr : List Ent) (p q : Nat) (d : Option String) : Bool :=
  tr.all fun e => !e.R q || (tracked tr p e.x && d != some e.x)

/-- A range of pcs is not entered, and a local it reads not assigned. -/
def stayOK (R : Nat → Bool) (xs : List String) (p q : Nat) (d : Option String) : Bool :=
  !R q || (R p && xs.all fun x => d != some x)

/-- The second agent's pc is not moved by the step from `p` to `q`. -/
def stableM (p q : Nat) (d : Option String) : Bool :=
  (hopOldB p == hopOldB q) && (!hopOldB q || (d != some "x" && d != some "l")) &&
  ((p == 90 || p == 162) == (q == 90 || q == 162)) && phiM0 p == phiM0 q

/-- An instruction that is no step of either agent. -/
def sOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && relW.all (fun w => ins.keepsW w) &&
  (ins.nextPcs p).all fun q =>
    phiA q == phiA p && stableM p q ins.def? &&
    frameOK trA p q ins.def? && frameOK trM p q ins.def? &&
    stayOK lA ["l"] p q ins.def? && stayOK bM ["l2"] p q ins.def? &&
    stayOK (rg 220 223) ["st2"] p q ins.def?

/-- An instruction the thread's agent makes its own. -/
def aOK (p : Nat) (ins : Instr) : Bool :=
  opsOK trA p true ins && pcOK phiA p ins &&
  (ins.nextPcs p).all fun q =>
    keepOK ρa trA p q ins.def? && stableM p q ins.def? && frameOK trM p q ins.def? &&
    stayOK lA ["l", "b"] p q ins.def? && stayOK bM ["l2"] p q ins.def? &&
    stayOK (rg 220 223) ["st2"] p q ins.def?

/-- An instruction the second agent makes its own. -/
def mOK (p : Nat) (ins : Instr) : Bool :=
  opsOK trM p false ins && pcOK phiM0 p ins && !hopOldB p &&
  (ins.nextPcs p).all fun q =>
    !hopOldB q && keepOK ρm trM p q ins.def? && phiA q == phiA p && frameOK trA p q ins.def? &&
    stayOK lA ["l"] p q ins.def? && stayOK bM ["l2", "b"] p q ins.def? &&
    stayOK (rg 220 223) ["st2"] p q ins.def?

/-! ## The lemmas -/

theorem tracked_of_all {tr : List Ent} {q : Nat} {x : String} {P : Ent → Bool}
    (h : tr.all (fun e => !e.R q || P e) = true) (hx : tracked tr q x = true) :
    ∃ e, e.x = x ∧ P e = true := by
  simp only [tracked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨e, he, e1, e2⟩ := hx
  have := List.all_eq_true.1 h e he
  simp only [e2, Bool.not_true, Bool.false_or] at this
  exact ⟨e, e1, this⟩

/-- The tracked locals across a step the agent does not take. -/
theorem LRel.frame {ρ : String → String} {tr : List Ent} {p q : Nat} {c c' a : Cpu}
    {d : Option String} (h : LRel ρ tr p c a) (hk : frameOK tr p q d = true)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) : LRel ρ tr q c' a := by
  intro x hx
  obtain ⟨e, rfl, he⟩ := tracked_of_all hk hx
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at he
  rw [hl _ he.2]; exact h _ he.1

/-- The tracked locals across a step both take. -/
theorem LRel.keep {ρ : String → String} {tr : List Ent} {p q : Nat} {c c' a a' : Cpu}
    {d : Option String} (h : LRel ρ tr p c a) (hk : keepOK ρ tr p q d = true)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (ha : ∀ z, d.map ρ ≠ some z → a'.l z = a.l z)
    (hd : ∀ y, d = some y → a'.l (ρ y) = c'.l y) : LRel ρ tr q c' a' := by
  intro x hx
  obtain ⟨e, rfl, he⟩ := tracked_of_all hk hx
  cases d with
  | none =>
    simp only at he
    rw [hl _ (by simp), ha _ (by simp)]; exact h _ he
  | some y =>
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at he
    rcases he with he | ⟨h1, h2⟩
    · rw [he]; exact hd y rfl
    · have hne : e.x ≠ y := fun e' => h2 (by rw [e'])
      rw [hl _ (by simpa using Ne.symm hne), ha _ (by simpa using Ne.symm h2)]
      exact h _ h1

theorem eval_rn {ρ : String → String} {tr : List Ent} {p : Nat} {cpu : Bool} {c a : Cpu}
    (hL : LRel ρ tr p c a) (hid : cpu = true → a.id = c.id) {e : Expr}
    (h : eOK tr p cpu e = true) : (rnE ρ e).eval a = e.eval c := by
  induction e with
  | var x => exact hL x h
  | add x y ihx ihy =>
    simp only [eOK, Bool.and_eq_true] at h
    simp only [rnE, Expr.eval, ihx h.1, ihy h.2]
  | mul x y ihx ihy =>
    simp only [eOK, Bool.and_eq_true] at h
    simp only [rnE, Expr.eval, ihx h.1, ihy h.2]
  | mod x y ihx ihy =>
    simp only [eOK, Bool.and_eq_true] at h
    simp only [rnE, Expr.eval, ihx h.1, ihy h.2]
  | sub x y ihx ihy =>
    simp only [eOK, Bool.and_eq_true] at h
    simp only [rnE, Expr.eval, ihx h.1, ihy h.2]
  | lit v => rfl
  | cpu => exact hid h
  | sym s v => rfl

theorem ref_rn {ρ : String → String} {tr : List Ent} {p : Nat} {cpu : Bool} {c a : Cpu}
    (hL : LRel ρ tr p c a) (hid : cpu = true → a.id = c.id) {r : Ref}
    (h : rOK tr p cpu r = true) : (rnR ρ r).eval a = r.eval c ∧ (rnR ρ r).name = r.name := by
  refine ⟨?_, rfl⟩
  cases r with
  | mk nm idx =>
    cases idx with
    | none => rfl
    | some i => exact eval_rn hL hid (e := i) h

theorem cond_rn {ρ : String → String} {tr : List Ent} {p : Nat} {cpu : Bool} {c a : Cpu}
    (hL : LRel ρ tr p c a) (hid : cpu = true → a.id = c.id) {k : Cond}
    (h : cOK tr p cpu k = true) : (rnC ρ k).eval a = k.eval c := by
  induction k with
  | tt => rfl
  | eq x y =>
    simp only [cOK, Bool.and_eq_true] at h
    simp only [rnC, Cond.eval, eval_rn hL hid h.1, eval_rn hL hid h.2]
  | ne x y =>
    simp only [cOK, Bool.and_eq_true] at h
    simp only [rnC, Cond.eval, eval_rn hL hid h.1, eval_rn hL hid h.2]
  | lt x y =>
    simp only [cOK, Bool.and_eq_true] at h
    simp only [rnC, Cond.eval, eval_rn hL hid h.1, eval_rn hL hid h.2]
  | and x y ihx ihy =>
    simp only [cOK, Bool.and_eq_true] at h
    simp only [rnC, Cond.eval, ihx h.1, ihy h.2]
  | or x y ihx ihy =>
    simp only [cOK, Bool.and_eq_true] at h
    simp only [rnC, Cond.eval, ihx h.1, ihy h.2]

theorem stay_sound {R : Nat → Bool} {xs : List String} {p q : Nat} {d : Option String}
    (h : stayOK R xs p q d = true) (hq : R q = true) : R p = true ∧ ∀ x, x ∈ xs → d ≠ some x := by
  simp only [stayOK, hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  exact h

theorem hopOldB_true {p : Nat} : hopOldB p = true ↔ hopOldP p := by
  unfold hopOldB; exact decide_eq_true_iff

theorem stableM_sound {p q : Nat} {d : Option String} (h : stableM p q d = true) :
    (hopOldP q ↔ hopOldP p) ∧ (hopOldP q → d ≠ some "x" ∧ d ≠ some "l") ∧
    ((q = 90 ∨ q = 162) ↔ (p = 90 ∨ p = 162)) ∧ phiM0 q = phiM0 p := by
  simp only [stableM, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, h4.symm⟩
  · rw [← hopOldB_true, ← hopOldB_true, h1]
  · intro hq
    rcases h2 with h2 | h2
    · rw [hopOldB_true.2 hq] at h2; exact absurd h2 (by simp)
    · exact h2
  · rw [Bool.eq_iff_iff] at h3
    simpa only [Bool.or_eq_true, beq_iff_eq] using h3.symm

theorem phiM_stable {c c' : Cpu} {d : Option String} (h : stableM c.pc c'.pc d = true)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) : phiM c' = phiM c := by
  obtain ⟨h1, h2, h3, h4⟩ := stableM_sound h
  unfold phiM
  by_cases hh : hopOldP c'.pc
  · obtain ⟨hx, hl'⟩ := h2 hh
    rw [hl "x" hx, hl "l" hl']
    simp only [eq_true hh, eq_true (h1.1 hh), h3, h4, true_and]
  · simp only [eq_false hh, eq_false (fun a => hh (h1.2 a)), h4, false_and, ↓reduceIte]

theorem hopOld_stable {c c' : Cpu} {d : Option String} (h : stableM c.pc c'.pc d = true)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (hh : hopOldP c'.pc) :
    hopOldP c.pc ∧ c'.l "x" = c.l "x" ∧ c'.l "l" = c.l "l" := by
  obtain ⟨h1, h2, _, _⟩ := stableM_sound h
  obtain ⟨hx, hl'⟩ := h2 hh
  exact ⟨h1.1 hh, hl "x" hx, hl "l" hl'⟩

/-- **A step of this listing that is no step of that program.** -/
theorem exec_stut {g g2 : Store} {c a m : Cpu} {v : Nat} {ins : Instr}
    (hM : MemRel n g g2) (hC : CpuRel n c a m) (hk : sOK c.pc ins = true) :
    MemRel n (execInstr g c v ins).1 g2 ∧ CpuRel n (execInstr g c v ins).2 a m := by
  simp only [sOK, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨_, hw⟩, hq⟩ := hk
  obtain ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := hq _ (Wait.exec_pc_mem g c v ins)
  have hl := exec_frame g c v ins
  have hid := Wait.exec_id g c v ins
  refine ⟨hM.left (fun w hw' => exec_keepsW (hw w hw') g c v), ?_⟩
  generalize (execInstr g c v ins).2 = c' at *
  rw [beq_iff_eq] at q1
  exact {
    aid := hC.aid.trans hid.symm
    mid := by rw [hC.mid, hid]
    apc := by rw [hC.apc, q1]
    mpc := by rw [hC.mpc, phiM_stable q2 hl]
    la := hC.la.frame q3 hl
    lm := hC.lm.frame q4 hl
    ab := fun h => by
      obtain ⟨a1, a2⟩ := stay_sound q5 h
      rw [hC.ab a1, hl "l" (a2 "l" (by simp))]
    mb := fun h => by
      obtain ⟨a1, a2⟩ := stay_sound q6 h
      rw [hC.mb a1, hl "l2" (a2 "l2" (by simp))]
    mx := fun hh hne => by
      obtain ⟨a1, a2, a3⟩ := hopOld_stable q2 hl hh
      rw [a2, a3] at hne
      rw [hC.mx a1 hne, a2]
    st2 := fun h => by
      obtain ⟨a1, a2⟩ := stay_sound (R := rg 220 223) q7 (by simpa [rg] using h)
      rw [hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))] }

/-- What a step of this listing and the agent's leave: the memories
related, the agent with the tracked locals at the new pc, its pc the
map of the CPU's, its other locals and its index as they were. -/
structure ExecRel (n : Nat) (ρ : String → String) (φ : Nat → Nat) (tr : List Ent)
    (d : Option String) (a : Cpu) (r1 r2 : Store × Cpu) : Prop where
  mem : MemRel n r1.1 r2.1
  lrel : LRel ρ tr r1.2.pc r1.2 r2.2
  pc : r2.2.pc = φ r1.2.pc
  fr : ∀ z, d.map ρ ≠ some z → r2.2.l z = a.l z
  id : r2.2.id = a.id

/-- **A step of this listing and the agent's, the same instruction
renamed.** -/
theorem exec_match {ρ : String → String} {φ : Nat → Nat} {tr : List Ent} {cpu : Bool}
    {g g2 : Store} {c a : Cpu} {v v2 : Nat} {ins : Instr}
    (hM : MemRel n g g2) (hL : LRel ρ tr c.pc c a) (hid : cpu = true → a.id = c.id)
    (hpc : a.pc = φ c.pc) (ho : opsOK tr c.pc cpu ins = true) (hp : pcOK φ c.pc ins = true)
    (hq : ∀ q, q ∈ ins.nextPcs c.pc → keepOK ρ tr c.pc q ins.def? = true) :
    ExecRel n ρ φ tr ins.def? a (execInstr g c v ins) (execInstr g2 a v2 (rnI ρ φ ins)) := by
  have hstep : ∀ i : Instr, (∀ t, i ≠ .jmp t) → pcOK φ c.pc i = true →
      a.pc + 1 = φ (c.pc + 1) := by
    intro i hi h
    cases i with
    | jmp t => exact absurd rfl (hi t)
    | _ => simp only [pcOK, beq_iff_eq] at h; rw [hpc, h]
  cases ins with
  | assign x e =>
    simp only [opsOK] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    have ev := eval_rn hL hid ho
    simp only [execInstr, rnI, Instr.def?, Option.map_some] at hk ⊢
    refine ⟨hM, hL.keep hk (upd_frame _ _ _) (upd_frame _ _ _) (fun y hy => ?_), hn,
      fun z hz => upd_frame _ _ _ z hz, rfl⟩
    cases hy; simp only [upd_same, ev]
  | load x r =>
    simp only [opsOK, Bool.and_eq_true] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.2
    simp only [execInstr, rnI, Instr.def?, Option.map_some] at hk ⊢
    refine ⟨hM, hL.keep hk (upd_frame _ _ _) (upd_frame _ _ _) (fun y hy => ?_), hn,
      fun z hz => upd_frame _ _ _ z hz, rfl⟩
    cases hy; simp only [upd_same, er, en, hM.lw _ ho.1]
  | store r e =>
    simp only [opsOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.1.2
    have ev := eval_rn hL hid ho.2
    simp only [execInstr, rnI, Instr.def?, Option.map_none] at hk ⊢
    rw [er, en, ev]
    exact ⟨hM.set ho.1.1 _ _,
      hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy), hn, fun _ _ => rfl,
          rfl⟩
  | fetchAdd x r e =>
    simp only [opsOK, Bool.and_eq_true] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.1.2
    have ev := eval_rn hL hid ho.2
    simp only [execInstr, rnI, Instr.def?, Option.map_some] at hk ⊢
    rw [er, en, ev, hM.lw _ ho.1.1]
    refine ⟨hM.set (Or.inl ho.1.1) _ _,
      hL.keep hk (upd_frame _ _ _) (upd_frame _ _ _) (fun y hy => ?_), hn, upd_frame _ _ _, rfl⟩
    cases hy; simp only [upd_same]
  | cas x r e1 e2 =>
    simp only [opsOK, Bool.and_eq_true] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.1.1.2
    have ev1 := eval_rn hL hid ho.1.2
    have ev2 := eval_rn hL hid ho.2
    simp only [execInstr, rnI, Instr.def?, Option.map_some] at hk ⊢
    rw [er, en, ev1, ev2, hM.lw _ ho.1.1.1]
    refine ⟨?_, hL.keep hk (upd_frame _ _ _) (upd_frame _ _ _) (fun y hy => ?_), hn,
      fun z hz => upd_frame _ _ _ z hz, rfl⟩
    · split
      · exact hM.set (Or.inl ho.1.1.1) _ _
      · exact hM
    · cases hy; simp only [upd_same]
  | xchg x r e =>
    simp only [opsOK, Bool.and_eq_true] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.1.2
    have ev := eval_rn hL hid ho.2
    simp only [execInstr, rnI, Instr.def?, Option.map_some] at hk ⊢
    rw [er, en, ev, hM.lw _ ho.1.1]
    refine ⟨hM.set (Or.inl ho.1.1) _ _,
      hL.keep hk (upd_frame _ _ _) (upd_frame _ _ _) (fun y hy => ?_), hn, upd_frame _ _ _, rfl⟩
    cases hy; simp only [upd_same]
  | br cnd t =>
    simp only [opsOK] at ho
    have hn := hstep _ (by simp) hp
    have ec := cond_rn hL hid ho
    simp only [execInstr, rnI, Instr.def?, Option.map_none, ec]
    by_cases hc : cnd.eval c = true
    · have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
      simp only [hc, ↓reduceIte]
      exact ⟨hM, hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy), hn,
        fun _ _ => rfl, rfl⟩
    · have hk := hq t (by simp [Instr.nextPcs])
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hM, hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy),
        rfl, fun _ _ => rfl, rfl⟩
  | jmp t =>
    have hk := hq t (by simp [Instr.nextPcs])
    simp only [execInstr, rnI, Instr.def?, Option.map_none]
    exact ⟨hM, hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy),
      rfl, fun _ _ => rfl, rfl⟩
  | prim nm =>
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    simp only [execInstr, rnI, Instr.def?, Option.map_none]
    exact ⟨hM, hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy), hn,
      fun _ _ => rfl, rfl⟩
  | choose x b => simp [opsOK] at ho
  | label nm => simp [opsOK] at ho
  | fence => simp [opsOK] at ho
  | switch a b => simp [opsOK] at ho
  | ctxinit a b => simp [opsOK] at ho

/-! ## The words that are not the same: a chain's, `state`, `current` -/

theorem MemRel.setLko {g g2 : Store} (h : MemRel n g g2) {l : Nat} (h1 : 1 ≤ l)
    (h2 : l ≤ NLOCKS) (hc : ∀ l', 1 ≤ l' → l' ≤ NLOCKS →
      Concurrency.Turnstile2.chain l' = Concurrency.Turnstile2.chain l → l' = l) (v : Nat) :
    MemRel n (g.set "lk_owner" l v) (g2.set "lk_owner" (Concurrency.Turnstile2.chain l) v) := by
  refine ⟨fun w hw i => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun i hi => ?_, fun l' a b => ?_,
    fun l' a b => ?_⟩
  · have : w ≠ "lk_owner" := fun e => by subst e; simp [wL, LW] at hw
    simp only [Store.set_def, this, false_and, ↓reduceIte]; exact h.lw w hw i
  · simp only [Store.set_def]; exact h.ts τ hτ
  · simp only [Store.set_def]; exact h.st τ hτ
  · simp only [Store.set_def]; exact h.cur i hi
  · simp only [Store.set_def, true_and]
    by_cases e : l' = l
    · subst e; simp
    · have : Concurrency.Turnstile2.chain l' ≠ Concurrency.Turnstile2.chain l :=
        fun e' => e (hc l' a b e')
      simp only [this, e, ↓reduceIte]; exact h.lko l' a b
  · simp only [Store.set_def]; exact h.lkn l' a b

theorem MemRel.setLkn {g g2 : Store} (h : MemRel n g g2) {l : Nat} (h1 : 1 ≤ l)
    (h2 : l ≤ NLOCKS) (hc : ∀ l', 1 ≤ l' → l' ≤ NLOCKS →
      Concurrency.Turnstile2.chain l' = Concurrency.Turnstile2.chain l → l' = l) (v : Nat) :
    MemRel n (g.set "lk_next" l v) (g2.set "lk_next" (Concurrency.Turnstile2.chain l) v) := by
  refine ⟨fun w hw i => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun i hi => ?_, fun l' a b => ?_,
    fun l' a b => ?_⟩
  · have : w ≠ "lk_next" := fun e => by subst e; simp [wL, LW] at hw
    simp only [Store.set_def, this, false_and, ↓reduceIte]; exact h.lw w hw i
  · simp only [Store.set_def]; exact h.ts τ hτ
  · simp only [Store.set_def]; exact h.st τ hτ
  · simp only [Store.set_def]; exact h.cur i hi
  · simp only [Store.set_def]; exact h.lko l' a b
  · simp only [Store.set_def, true_and]
    by_cases e : l' = l
    · subst e; simp
    · have : Concurrency.Turnstile2.chain l' ≠ Concurrency.Turnstile2.chain l :=
        fun e' => e (hc l' a b e')
      simp only [this, e, ↓reduceIte]; exact h.lkn l' a b

/-- A thread's state written by both, the agent's value the mask of
this listing's. -/
theorem MemRel.setSt {g g2 : Store} (h : MemRel n g g2) (τ v v2 : Nat) (hv : v2 = mask v) :
    MemRel n (g.set "state" τ v) (g2.set "state" τ v2) := by
  refine ⟨fun w hw i => ?_, fun τ' hτ => ?_, fun τ' hτ => ?_, fun i hi => ?_, fun l' a b => ?_,
    fun l' a b => ?_⟩
  · have : w ≠ "state" := fun e => by subst e; simp [wL, LW] at hw
    simp only [Store.set_def, this, false_and, ↓reduceIte]; exact h.lw w hw i
  · simp only [Store.set_def]; exact h.ts τ' hτ
  · simp only [Store.set_def, true_and]
    by_cases e : τ' = τ
    · simp only [e, ↓reduceIte, hv]
    · simp only [e, ↓reduceIte]; exact h.st τ' hτ
  · simp only [Store.set_def]; exact h.cur i hi
  · simp only [Store.set_def]; exact h.lko l' a b
  · simp only [Store.set_def]; exact h.lkn l' a b

/-- A thread's state written by this listing alone, to a value whose
mask the agent's memory has. -/
theorem MemRel.setStL {g g2 : Store} (h : MemRel n g g2) (τ v : Nat)
    (hv : τ ≤ n → g2 "state" τ = mask v) : MemRel n (g.set "state" τ v) g2 := by
  refine ⟨fun w hw i => ?_, fun τ' hτ => ?_, fun τ' hτ => ?_, fun i hi => ?_, fun l' a b => ?_,
    fun l' a b => ?_⟩
  · have : w ≠ "state" := fun e => by subst e; simp [wL, LW] at hw
    simp only [Store.set_def, this, false_and, ↓reduceIte]; exact h.lw w hw i
  · simp only [Store.set_def]; exact h.ts τ' hτ
  · simp only [Store.set_def, true_and]
    by_cases e : τ' = τ
    · simp only [e, ↓reduceIte]; exact hv (e ▸ hτ)
    · simp only [e, ↓reduceIte]; exact h.st τ' hτ
  · simp only [Store.set_def]; exact h.cur i hi
  · simp only [Store.set_def]; exact h.lko l' a b
  · simp only [Store.set_def]; exact h.lkn l' a b

theorem MemRel.setCur {g g2 : Store} (h : MemRel n g g2) (i v : Nat) :
    MemRel n (g.set "current" i v) (g2.set "current" i v) := by
  refine ⟨fun w hw i' => ?_, fun τ' hτ => ?_, fun τ' hτ => ?_, fun i' hi => ?_, fun l' a b => ?_,
    fun l' a b => ?_⟩
  · have : w ≠ "current" := fun e => by subst e; simp [wL, LW] at hw
    simp only [Store.set_def, this, false_and, ↓reduceIte]; exact h.lw w hw i'
  · simp only [Store.set_def]; exact h.ts τ' hτ
  · simp only [Store.set_def]; exact h.st τ' hτ
  · simp only [Store.set_def, true_and]
    by_cases e : i' = i
    · simp only [e, ↓reduceIte]
    · simp only [e, ↓reduceIte]; exact h.cur i' hi
  · simp only [Store.set_def]; exact h.lko l' a b
  · simp only [Store.set_def]; exact h.lkn l' a b

/-- A store the agent makes that the relation does not read: a word
it does not name, or an index past the real threads and CPUs. -/
theorem MemRel.right {g g2 g2' : Store} (h : MemRel n g g2)
    (hw : ∀ w, w ≠ "ts" → w ≠ "state" → w ≠ "current" → w ∈ relW → g2' w = g2 w)
    (hts : ∀ τ, τ ≤ n → g2' "ts" τ = g2 "ts" τ)
    (hst : ∀ τ, τ ≤ n → g2' "state" τ = g2 "state" τ)
    (hcu : ∀ i, i < n → g2' "current" i = g2 "current" i) : MemRel n g g2' where
  lw w hw' i := by
    rw [hw w (fun e => by subst e; simp [wL, LW] at hw') (fun e => by subst e; simp [wL, LW] at hw')
      (fun e => by subst e; simp [wL, LW] at hw') (wL_relW hw')]
    exact h.lw w hw' i
  ts τ hτ := by rw [hts τ hτ]; exact h.ts τ hτ
  st τ hτ := by rw [hst τ hτ]; exact h.st τ hτ
  cur i hi := by rw [hcu i hi]; exact h.cur i hi
  lko l h1 h2 := by
    rw [hw "lk_owner" (by decide) (by decide) (by decide) (by simp [relW])]; exact h.lko l h1 h2
  lkn l h1 h2 := by
    rw [hw "lk_next" (by decide) (by decide) (by decide) (by simp [relW])]; exact h.lkn l h1 h2

/-! ## A CPU and its agents across a step argued by name -/

theorem ncont {zs : List String} {z : String} (h : zs.contains z = false) : z ∉ zs :=
  fun hm => by rw [List.contains_iff_mem.2 hm] at h; exact absurd h (by simp)

/-- What is tracked at `q` was tracked at `p`, is not assigned by
this listing's step (`d`) nor by the agent's (`zs`), or is one of the
locals in `nw`, proved equal by hand. -/
def keepL (ρ : String → String) (tr : List Ent) (p q : Nat) (d : Option String)
    (zs nw : List String) : Bool :=
  tr.all fun e => !e.R q || nw.contains e.x ||
    (tracked tr p e.x && d != some e.x && !zs.contains (ρ e.x))

theorem LRel.keepL {ρ : String → String} {tr : List Ent} {p q : Nat} {c c' a a' : Cpu}
    {d : Option String} {zs nw : List String} (h : LRel ρ tr p c a)
    (hk : keepL ρ tr p q d zs nw = true) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (ha : ∀ z, z ∉ zs → a'.l z = a.l z) (hn : ∀ x, x ∈ nw → a'.l (ρ x) = c'.l x) :
    LRel ρ tr q c' a' := by
  intro x hx
  simp only [tracked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨e, he, rfl, e2⟩ := hx
  have := List.all_eq_true.1 hk e he
  simp only [e2, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem,
    Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
  rcases this with hm | ⟨⟨h1, h2⟩, h3⟩
  · exact hn _ hm
  · rw [hl _ h2, ha _ (ncont h3)]; exact h _ h1

/-- The relation of a CPU and its agents after a step of the CPU
from `p` to `q` and steps of its thread's agent. -/
theorem CpuRel.stepA {c c' a a' m : Cpu} (hC : CpuRel n c a m) {p q : Nat} {d : Option String}
    {zs nw : List String} (hp : c.pc = p) (hq : c'.pc = q)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (ha : ∀ z, z ∉ zs → a'.l z = a.l z)
    (hid : c'.id = c.id) (haid : a'.id = a.id) (hpc : a'.pc = phiA q)
    (hk : (keepL ρa trA p q d zs nw && stableM p q d && frameOK trM p q d &&
      stayOK bM ["l2"] p q d) = true)
    (hn : ∀ x, x ∈ nw → a'.l (ρa x) = c'.l x)
    (hab : (stayOK lA ["l"] p q d && !zs.contains "b") = true ∨
      (lA q = true → a'.l "b" = Concurrency.Turnstile2.chain (c'.l "l")))
    (hs2 : (stayOK (rg 220 223) ["st2"] p q d && !zs.contains "st2") = true ∨
      (rg 220 223 q = true → a'.l "st2" = mask (c'.l "st2"))) : CpuRel n c' a' m := by
  subst hp; subst hq
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  exact {
    aid := haid.trans (hC.aid.trans hid.symm)
    mid := by rw [hC.mid, hid]
    apc := hpc
    mpc := by rw [hC.mpc, phiM_stable k2 hl]
    la := hC.la.keepL k1 hl ha hn
    lm := hC.lm.frame k3 hl
    ab := fun hh => by
      rcases hab with hab | hab
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
        obtain ⟨a1, a2⟩ := stay_sound hab.1 hh
        rw [ha "b" (ncont hab.2), hC.ab a1, hl "l" (a2 "l" (by simp))]
      · exact hab hh
    mb := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound k4 hh
      rw [hC.mb a1, hl "l2" (a2 "l2" (by simp))]
    mx := fun hh hne => by
      obtain ⟨a1, a2, a3⟩ := hopOld_stable k2 hl hh
      rw [a2, a3] at hne
      rw [hC.mx a1 hne, a2]
    st2 := fun hh => by
      have hh' : rg 220 223 c'.pc = true := by simpa [rg] using hh
      rcases hs2 with hs2 | hs2
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs2
        obtain ⟨a1, a2⟩ := stay_sound hs2.1 hh'
        rw [ha "st2" (ncont hs2.2), hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))]
      · exact hs2 hh' }

/-- The same of steps of its second agent; that agent's pc and its
chain are asked of the step. -/
theorem CpuRel.stepM {c c' a m m' : Cpu} (hC : CpuRel n c a m) {p q : Nat} {d : Option String}
    {zs nw : List String} (hp : c.pc = p) (hq : c'.pc = q)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (ha : ∀ z, z ∉ zs → m'.l z = m.l z)
    (hid : c'.id = c.id) (hmid : m'.id = m.id) (hpc : m'.pc = phiM c')
    (hk : (keepL ρm trM p q d zs nw && phiA q == phiA p && frameOK trA p q d &&
      stayOK lA ["l"] p q d && stayOK (rg 220 223) ["st2"] p q d) = true)
    (hn : ∀ x, x ∈ nw → m'.l (ρm x) = c'.l x)
    (hmb : bM q = true → m'.l "b" = Concurrency.Turnstile2.chain (c'.l "l2"))
    (hmx : hopOldP q → c'.l "x" ≠ c'.l "l" → m'.l "b" = Concurrency.Turnstile2.chain (c'.l "x")) :
    CpuRel n c' a m' := by
  subst hp; subst hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hk
  exact {
    aid := hC.aid.trans hid.symm
    mid := by rw [hmid, hC.mid, hid]
    apc := by rw [hC.apc, k2]
    mpc := hpc
    la := hC.la.frame k3 hl
    lm := hC.lm.keepL k1 hl ha hn
    ab := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound k4 hh
      rw [hC.ab a1, hl "l" (a2 "l" (by simp))]
    mb := hmb
    mx := hmx
    st2 := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound (R := rg 220 223) k5 (by simpa [rg] using hh)
      rw [hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))] }

end Concurrency.LendLock
