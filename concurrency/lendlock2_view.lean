-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_step
import concurrency.turnstile2_thm
import model.Sim

/-!
# concurrency/lendlock2_view.lean

The queue of concurrency/lendlock2.lean's listing, seen as a run of
concurrency/turnstile2.lean's program, joined with the joining-line
invariant `Claim` (`K:`, concurrency/lendlock2_sim.py) — Linear PEB-1098,
stage two, checkpoint two.

Why chain-lock words (`lk_owner`, `lk_next`) are decoupled from `turnstile2`:
Unlike v1 (`concurrency/lendlock.lean`), `lendlock2` maps locks to shared
class-indexed chains (`cls[l] + 1 ∈ 1..NCLASS`) and mutates `cls[l]` on
`retire`. No theorem read from `turnstile2` reads `lk_owner` or `lk_next`.
In `s2 : Sys (n + n)`, each `lendlock2` CPU `k` has two `turnstile2` agents:
* `aI k = k` (the thread): enters `turnstile2`'s per-lock chain `chain l = l + 1`
  ONLY on entering `block` (`46..236`, `turnstile2` `16..40`) or `wakeone`
  (`285..361`, `turnstile2` `49..92`), and releases it on exit (`236`, `288`, `361`).
* `mI k = n + k` (the mover): enters `turnstile2`'s per-lock chain `chain l2`
  ONLY on entering `changePri` (`206..229`, `turnstile2` `98..121`), and
  releases it on exit (`209`, `229`).

Whenever any `s2` agent holds `chain l`, its `lendlock2` CPU holds the live
lock's class chain `cls[l] + 1` (`Inv` for `block`/`wakeone`; `ClaimCpu.passK`
for `changePri`), so `Inv.chains.one` guarantees `s2`'s per-lock chain `chain l`
is always free at entry (`lkFree`/`lkBusy`). Consequently:
* No `s2` agent ever waits in `turnstile2` pcs `4..13`.
* `phiM` is a pure function of `c.pc` (no `hopOldP` / `x ≠ l` split).
* Every chain spin, bail, walk hop outside `changePri`, `recycle`, and
  `retire` is a pure stutter for `turnstile2`.

Definitions and single-step lemmas live here; `concurrency/lendlock2_view_step.lean`
proves the joint step theorem (`vinv_reach`), and `concurrency/lendlock2_lists.lean`
reads out `wake_finds_blocked`, `queue_lists`, and `D`/`A`/`R`/`X`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock2
open Model

variable {n : Nat}

/-! ## The agents -/

/-- The kernel's CPUs (`scheduler/ccb.h`'s `MAX_CPUS`). Two `turnstile2`
agents per CPU fit in `Turnstile2.NTHREADS = 16`. -/
def MAX_CPUS : Nat := 8

theorem agents_le (hn : n ≤ MAX_CPUS) : n + n ≤ Concurrency.Turnstile2.NTHREADS := by
  simp only [MAX_CPUS] at hn; simp only [Concurrency.Turnstile2.NTHREADS]; omega

/-- CPU `k`'s thread agent. -/
def aI (k : Fin n) : Fin (n + n) := ⟨k.val, by omega⟩
/-- CPU `k`'s mover agent (`turnstile_change_pri`). -/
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

/-! ## PC maps (both pure functions of `p`) -/

/-- The thread's agent: `turnstile2.prog` pc for `lendlock2.prog` pc `p`. -/
def phiA (p : Nat) : Nat :=
  if p ≤ 2 then p
  else if p = 46 then 16
  else if p = 47 then 17
  else if 48 ≤ p ∧ p ≤ 71 then 18
  else if 72 ≤ p ∧ p ≤ 89 then p - 52
  else if 90 ≤ p ∧ p ≤ 234 then 38
  else if 235 ≤ p ∧ p ≤ 242 then p - 196
  else if 285 ≤ p ∧ p ≤ 288 then p - 236
  else if 289 ≤ p ∧ p ≤ 326 then p - 235
  else if 327 ≤ p ∧ p ≤ 361 then 92
  else 3

/-- The mover agent: `turnstile2.prog` pc for `lendlock2.prog` pc `p`. -/
def phiM (p : Nat) : Nat :=
  if p ≤ 3 then 0
  else if 206 ≤ p ∧ p ≤ 229 then p - 108
  else 3

theorem phiA_inCrit_iff (p : Nat) :
    ((14 ≤ phiA p ∧ phiA p ≤ 40) ∨ (48 ≤ phiA p ∧ phiA p ≤ 123)) ↔
      (46 ≤ p ∧ p ≤ 236) ∨ (285 ≤ p ∧ p ≤ 361) := by
  unfold phiA
  by_cases h1 : p ≤ 2
  · simp [h1]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p = 46
    · subst h2; decide
    · simp only [h2, ↓reduceIte]
      by_cases h3 : p = 47
      · subst h3; decide
      · simp only [h3, ↓reduceIte]
        by_cases h4 : 48 ≤ p ∧ p ≤ 71
        · simp [h4]; omega
        · simp only [h4, ↓reduceIte]
          by_cases h5 : 72 ≤ p ∧ p ≤ 89
          · simp [h5]; omega
          · simp only [h5, ↓reduceIte]
            by_cases h6 : 90 ≤ p ∧ p ≤ 234
            · simp [h6]; omega
            · simp only [h6, ↓reduceIte]
              by_cases h7 : 235 ≤ p ∧ p ≤ 242
              · simp [h7]; omega
              · simp only [h7, ↓reduceIte]
                by_cases h8 : 285 ≤ p ∧ p ≤ 288
                · simp [h8]; omega
                · simp only [h8, ↓reduceIte]
                  by_cases h9 : 289 ≤ p ∧ p ≤ 326
                  · simp [h9]; omega
                  · simp only [h9, ↓reduceIte]
                    by_cases h10 : 327 ≤ p ∧ p ≤ 361
                    · simp [h10]; omega
                    · simp [h10]; omega

theorem phiM_inCrit_iff (p : Nat) :
    ((14 ≤ phiM p ∧ phiM p ≤ 40) ∨ (48 ≤ phiM p ∧ phiM p ≤ 123)) ↔
      (206 ≤ p ∧ p ≤ 229) := by
  unfold phiM
  by_cases h1 : p ≤ 3
  · simp [h1]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 206 ≤ p ∧ p ≤ 229
    · simp [h2]; omega
    · simp [h2]

theorem phiM_range (p : Nat) : phiM p ≤ 3 ∨ (98 ≤ phiM p ∧ phiM p ≤ 121) := by
  unfold phiM
  by_cases h1 : p ≤ 3
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 206 ≤ p ∧ p ≤ 229
    · simp [h2]; omega
    · simp [h2]

theorem phiA_awake_iff (p : Nat) :
    ¬ (48 ≤ p ∧ p ≤ 241) → phiA p ≤ 17 ∨ 46 ≤ phiA p := by
  intro hout
  unfold phiA
  by_cases h1 : p ≤ 2
  · simp [h1]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p = 46
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : p = 47
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : 48 ≤ p ∧ p ≤ 71
        · omega
        · simp only [h4, ↓reduceIte]
          by_cases h5 : 72 ≤ p ∧ p ≤ 89
          · omega
          · simp only [h5, ↓reduceIte]
            by_cases h6 : 90 ≤ p ∧ p ≤ 234
            · omega
            · simp only [h6, ↓reduceIte]
              by_cases h7 : 235 ≤ p ∧ p ≤ 242
              · simp [h7]; omega
              · simp only [h7, ↓reduceIte]
                by_cases h8 : 285 ≤ p ∧ p ≤ 288
                · simp [h8]; omega
                · simp only [h8, ↓reduceIte]
                  by_cases h9 : 289 ≤ p ∧ p ≤ 326
                  · simp [h9]; omega
                  · simp only [h9, ↓reduceIte]
                    by_cases h10 : 327 ≤ p ∧ p ≤ 361
                    · simp [h10]
                    · simp [h10]

/-! ## Memory relation (decoupled from chain locks) -/

/-- The queue's nine words, identical in both systems. -/
def LW : List String := ["head", "tail", "tnext", "tprev", "tpri", "cnt", "lts", "sobj", "on"]

def wL (w : String) : Bool := LW.contains w

/-- `RUNNABLE` is `RUNNING` to `turnstile2.prog`, whose test has no off-CPU step. -/
def mask (x : Nat) : Nat := if x = RUNNABLE then RUNNING else x

theorem mask_zero : mask 0 = 0 := by decide

theorem mask_eq_zero {x : Nat} : mask x = 0 ↔ x = 0 := by
  simp only [mask, RUNNABLE, RUNNING]
  by_cases h : x = 2 <;> simp [h]

/-- The two memories (`lk_owner` and `lk_next` are decoupled). -/
structure MemRel (n : Nat) (g g2 : Store) : Prop where
  lw : ∀ w, wL w = true → ∀ i, g2 w i = g w i
  ts : ∀ τ, τ ≤ n → g2 "ts" τ = g "ts" τ
  st : ∀ τ, τ ≤ n → g2 "state" τ = mask (g "state" τ)
  cur : ∀ i, i < n → g2 "current" i = g "current" i

/-- The twelve words `MemRel` reads of `lendlock2`'s memory. -/
def relW : List String :=
  ["head", "tail", "tnext", "tprev", "tpri", "cnt", "lts", "sobj", "on", "ts", "state", "current"]

theorem wL_relW {w : String} (hw : wL w = true) : w ∈ relW := by
  simp only [wL, LW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [relW]

/-- A store `lendlock2` makes to a word outside `relW`. -/
theorem MemRel.left {g g' g2 : Store} (h : MemRel n g g2) (hg : ∀ w, w ∈ relW → g' w = g w) :
    MemRel n g' g2 where
  lw w hw i := by rw [h.lw w hw i, hg w (wL_relW hw)]
  ts τ hτ := by rw [h.ts τ hτ, hg "ts" (by simp [relW])]
  st τ hτ := by rw [h.st τ hτ, hg "state" (by simp [relW])]
  cur i hi := by rw [h.cur i hi, hg "current" (by simp [relW])]

/-- The same store to a queue word or `ts` in both memories. -/
theorem MemRel.set {g g2 : Store} (h : MemRel n g g2) {w : String}
    (hw : wL w = true ∨ w = "ts") (i v : Nat) : MemRel n (g.set w i v) (g2.set w i v) := by
  have hne : w ≠ "state" ∧ w ≠ "current" := by
    rcases hw with hw | hw
    · simp only [wL, LW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at hw
      refine ⟨?_, ?_⟩ <;> intro e <;> subst e <;> simp at hw
    · subst hw; decide
  obtain ⟨n1, n2⟩ := hne
  refine ⟨fun w' hw' i' => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun i' hi' => ?_⟩
  · simp only [Store.set_def]; rw [h.lw w' hw' i']
  · simp only [Store.set_def]; rw [h.ts τ hτ]
  · simp only [Store.set_def, Ne.symm n1, false_and, ↓reduceIte]; exact h.st τ hτ
  · simp only [Store.set_def, Ne.symm n2, false_and, ↓reduceIte]; exact h.cur i' hi'

theorem MemRel.setSt {g g2 : Store} (h : MemRel n g g2) (τ v v2 : Nat) (hv : v2 = mask v) :
    MemRel n (g.set "state" τ v) (g2.set "state" τ v2) := by
  refine ⟨fun w hw i => ?_, fun τ' hτ => ?_, fun τ' hτ => ?_, fun i hi => ?_⟩
  · have : w ≠ "state" := fun e => by subst e; simp [wL, LW] at hw
    simp only [Store.set_def, this, false_and, ↓reduceIte]; exact h.lw w hw i
  · simp only [Store.set_def]; exact h.ts τ' hτ
  · simp only [Store.set_def, true_and]
    by_cases e : τ' = τ
    · simp only [e, ↓reduceIte, hv]
    · simp only [e, ↓reduceIte]; exact h.st τ' hτ
  · simp only [Store.set_def]; exact h.cur i hi

theorem MemRel.setStL {g g2 : Store} (h : MemRel n g g2) (τ v : Nat)
    (hv : τ ≤ n → g2 "state" τ = mask v) : MemRel n (g.set "state" τ v) g2 := by
  refine ⟨fun w hw i => ?_, fun τ' hτ => ?_, fun τ' hτ => ?_, fun i hi => ?_⟩
  · have : w ≠ "state" := fun e => by subst e; simp [wL, LW] at hw
    simp only [Store.set_def, this, false_and, ↓reduceIte]; exact h.lw w hw i
  · simp only [Store.set_def]; exact h.ts τ' hτ
  · simp only [Store.set_def, true_and]
    by_cases e : τ' = τ
    · simp only [e, ↓reduceIte]; exact hv (e ▸ hτ)
    · simp only [e, ↓reduceIte]; exact h.st τ' hτ
  · simp only [Store.set_def]; exact h.cur i hi

theorem MemRel.setCur {g g2 : Store} (h : MemRel n g g2) (i v : Nat) :
    MemRel n (g.set "current" i v) (g2.set "current" i v) := by
  refine ⟨fun w hw i' => ?_, fun τ' hτ => ?_, fun τ' hτ => ?_, fun i' hi => ?_⟩
  · have : w ≠ "current" := fun e => by subst e; simp [wL, LW] at hw
    simp only [Store.set_def, this, false_and, ↓reduceIte]; exact h.lw w hw i'
  · simp only [Store.set_def]; exact h.ts τ' hτ
  · simp only [Store.set_def]; exact h.st τ' hτ
  · simp only [Store.set_def, true_and]
    by_cases e : i' = i
    · simp only [e, ↓reduceIte]
    · simp only [e, ↓reduceIte]; exact h.cur i' hi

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

theorem set_other {g : Store} {w0 : String} (h0 : w0 ∉ relW) (i v : Nat) :
    ∀ w, w ∈ relW → g.set w0 i v w = g w := fun w hw => by
  have : w ≠ w0 := fun e => h0 (e ▸ hw)
  funext x; simp only [Store.set_def, this, false_and, ↓reduceIte]

theorem MemRel.rightO {g g2 : Store} (h : MemRel n g g2) {w0 : String} (h0 : w0 ∉ relW)
    (i v : Nat) : MemRel n g (g2.set w0 i v) :=
  h.right (fun w _ _ _ hw => set_other h0 i v w hw)
    (fun τ _ => by rw [set_other h0 i v "ts" (by simp [relW])])
    (fun τ _ => by rw [set_other h0 i v "state" (by simp [relW])])
    (fun i' _ => by rw [set_other h0 i v "current" (by simp [relW])])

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
/-- The mover agent: `ts` for `tq`, `t` for `o`, `l` for `l2`. -/
def ρm (x : String) : String :=
  if x = "tq" then "ts" else if x = "o" then "t" else if x = "l2" then "l" else x

/-! ## Tracked locals -/

structure Ent where
  x : String
  R : Nat → Bool

def rg (a b : Nat) (p : Nat) : Bool := decide (a ≤ p ∧ p ≤ b)

/-- Where the thread's agent has its lock in hand in `turnstile2`. -/
def lA (p : Nat) : Bool := rg 46 242 p || rg 285 361 p

def trA : List Ent :=
  [⟨"l", lA⟩,
   ⟨"self", rg 47 242⟩,
   ⟨"p", rg 72 89⟩,
   ⟨"tq", fun p => rg 73 89 p || rg 286 326 p⟩,
   ⟨"tl", rg 80 85⟩,
   ⟨"c", fun p => p == 88 || rg 307 308 p⟩,
   ⟨"q", rg 290 325⟩,
   ⟨"t", rg 291 361⟩,
   ⟨"n", rg 296 304⟩,
   ⟨"pv", rg 297 304⟩,
   ⟨"m", fun p => p == 314 || p == 322⟩,
   ⟨"wk", rg 316 324⟩,
   ⟨"more", fun p => p == 288 || p == 312 || rg 327 361 p⟩]

/-- Where the mover agent has its lock in hand (`changePri`). -/
def bM (p : Nat) : Bool := rg 206 229 p

def trM : List Ent :=
  [⟨"l2", bM⟩,
   ⟨"p", bM⟩,
   ⟨"o", bM⟩,
   ⟨"tq", rg 207 229⟩,
   ⟨"q", rg 208 218⟩,
   ⟨"n", rg 212 220⟩,
   ⟨"pv", rg 213 220⟩,
   ⟨"tl", rg 223 227⟩]

def tracked (tr : List Ent) (p : Nat) (x : String) : Bool := tr.any fun e => e.x == x && e.R p

def LRel (ρ : String → String) (tr : List Ent) (p : Nat) (c a : Cpu) : Prop :=
  ∀ x, tracked tr p x = true → a.l (ρ x) = c.l x

/-- A CPU and its two `turnstile2` agents. -/
structure CpuRel (n : Nat) (c a m : Cpu) : Prop where
  aid : a.id = c.id
  mid : m.id = n + c.id
  apc : a.pc = phiA c.pc
  mpc : m.pc = phiM c.pc
  la : LRel ρa trA c.pc c a
  lm : LRel ρm trM c.pc c m
  /-- The chain an active `turnstile2` agent holds is `Turnstile2.chain` of its lock. -/
  ab : lA c.pc = true → a.l "b" = Concurrency.Turnstile2.chain (c.l "l")
  mb : bM c.pc = true → m.l "b" = Concurrency.Turnstile2.chain (c.l "l2")
  /-- What the sleep spin read. -/
  st2 : (238 ≤ c.pc ∧ c.pc ≤ 241) → a.l "st2" = mask (c.l "st2")

/-- **The queue relation** between `lendlock2` (`s`) and `turnstile2` (`s2`),
with the decoupled chain-lock bookkeeping (`lkFree`, `lkBusy`). -/
structure Rel (s : Sys n) (s2 : Sys (n + n)) : Prop where
  mem : MemRel n s.g s2.g
  cpu : ∀ k, CpuRel n (s.cpu k) (s2.cpu (aI k)) (s2.cpu (mI k))
  lkFree : ∀ b, (∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) → (s2.cpu i).l "b" ≠ b) →
    s2.g "lk_owner" b = s2.g "lk_next" b
  lkBusy : ∀ i : Fin (n + n), Concurrency.Turnstile2.inCrit (s2.cpu i) →
    s2.g "lk_owner" ((s2.cpu i).l "b") + 1 = s2.g "lk_next" ((s2.cpu i).l "b")

/-! ## The joining-line invariant (`K:`) -/

/-- Per-CPU joining-line clauses (`K:`, `lendlock2_sim.py` `check_claim`),
plus the walk's local bounds (`xOwn`, `oLe`, `oRange`, `tWalk`). -/
structure ClaimCpu (s : Sys n) (c : Cpu) : Prop where
  /-- `K: asleep` — while `on[me] ≠ 0`, `c` is in its block path on that lock. -/
  asleep : s.g "on" (c.id + 1) ≠ 0 →
    48 ≤ c.pc ∧ c.pc ≤ 241 ∧ s.g "on" (c.id + 1) = c.l "l"
  /-- `K: same` — while `l2 ≠ 0` and `ep[o] = e0`, `o` is on `l2`, or off `on`
  and outside `28..47` (cannot re-enrol without bumping `ep[o]` at 27). -/
  same : (169 ≤ c.pc ∧ c.pc ≤ 195) → c.l "l2" ≠ 0 → s.g "ep" (c.l "o") = c.l "e0" →
    s.g "on" (c.l "o") = c.l "l2" ∨
    (s.g "on" (c.l "o") = 0 ∧ ∀ j : Fin n, j.val + 1 = c.l "o" →
      ¬ (28 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 47))
  /-- `K: scK` — while `ep[o] = e0` and `on[o] = l2`, `sc` is `l2`'s chain. -/
  scK : (177 ≤ c.pc ∧ c.pc ≤ 195) → s.g "ep" (c.l "o") = c.l "e0" →
    s.g "on" (c.l "o") = c.l "l2" → c.l "sc" = s.g "cls" (c.l "l2") + 1
  /-- Re-check bridge at pc 194 (`load ml on[o]` done, `load e1 ep[o]` next). -/
  mlK : c.pc = 194 → c.l "ml" = c.l "l2" → s.g "ep" (c.l "o") = c.l "e0" →
    s.g "on" (c.l "o") = c.l "l2" ∧ c.l "ch" = s.g "cls" (c.l "l2") + 1 ∧
    s.g "gets" (c.l "l2") % 2 = 0
  /-- Re-check bridge at pc 195 (`load e1 ep[o]` done, branch next). -/
  e1K : c.pc = 195 → c.l "ml" = c.l "l2" → c.l "e1" = c.l "e0" →
    s.g "on" (c.l "o") = c.l "l2" ∧ c.l "ch" = s.g "cls" (c.l "l2") + 1 ∧
    s.g "gets" (c.l "l2") % 2 = 0
  /-- `K: pass` / `A:` — past a pass of the re-check (`200..203` or `206..230`). -/
  passK : ((200 ≤ c.pc ∧ c.pc ≤ 203) ∨ (206 ≤ c.pc ∧ c.pc ≤ 230)) →
    s.g "on" (c.l "o") = c.l "l2" ∧ c.l "ch" = s.g "cls" (c.l "l2") + 1 ∧
    s.g "gets" (c.l "l2") % 2 = 0
  /-- `K: stand` — when standing at a hop (`hopOldP`, `ch ≠ 0`), `x` is alive on
  chain `ch` and has a thread enrolled on it. -/
  standK : hopOldP c.pc → c.l "ch" ≠ 0 →
    c.l "ch" = s.g "cls" (c.l "x") + 1 ∧ s.g "gets" (c.l "x") % 2 = 0 ∧
    ∃ j : Fin n, s.g "on" (j.val + 1) = c.l "x"
  /-- Before the first hop (`ch = 0`), the walk stands at the walker's own lock `l`. -/
  xInit : c.pc = 91 → c.l "x" = c.l "l"
  xOwn : (92 ≤ c.pc ∧ c.pc ≤ 170) → c.l "ch" = 0 → c.l "x" = c.l "l"
  /-- `o` read from `owner`/`inh` is a real thread (`1..n`) past the zero test. -/
  oLe : (94 ≤ c.pc ∧ c.pc ≤ 97) → c.l "o" ≤ n
  oRange : (104 ≤ c.pc ∧ c.pc ≤ 231) → 1 ≤ c.l "o" ∧ c.l "o" ≤ n
  /-- Inside `lend_give` in the walk, `t = o`. -/
  tWalk : ((119 ≤ c.pc ∧ c.pc ≤ 136) ∨ (148 ≤ c.pc ∧ c.pc ≤ 165)) → c.l "t" = c.l "o"

/-- System-wide joining-line invariant. -/
structure Claim (s : Sys n) : Prop where
  cpu : ∀ k : Fin n, ClaimCpu s (s.cpu k)
  ownB : ∀ y, s.g "owner" y ≤ n
  inhB : ∀ y, s.g "inh" y ≤ n

/-! ## Decidable instruction checks (`sOK`, `aOK`, `mOK`) -/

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

def pcOK (φ : Nat → Nat) (p : Nat) : Instr → Bool
  | .jmp _ => true
  | _ => φ (p + 1) == φ p + 1

def keepOK (ρ : String → String) (tr : List Ent) (p q : Nat) (d : Option String) : Bool :=
  tr.all fun e => !e.R q || match d with
    | some y => e.x == y || (tracked tr p e.x && ρ e.x != ρ y)
    | none => tracked tr p e.x

def frameOK (tr : List Ent) (p q : Nat) (d : Option String) : Bool :=
  tr.all fun e => !e.R q || (tracked tr p e.x && d != some e.x)

def stayOK (R : Nat → Bool) (xs : List String) (p q : Nat) (d : Option String) : Bool :=
  !R q || (R p && xs.all fun x => d != some x)

/-- Whether `turnstile2` pc `p` is in `inCrit`. -/
def inCritB (p : Nat) : Bool := rg 14 40 p || rg 48 123 p

theorem inCritB_iff {c : Cpu} :
    inCritB c.pc = true ↔ Concurrency.Turnstile2.inCrit c := by
  simp only [inCritB, rg, Bool.or_eq_true, decide_eq_true_eq, Concurrency.Turnstile2.inCrit]

/-- An instruction that is no step of either `turnstile2` agent. -/
def sOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && relW.all (fun w => ins.keepsW w) &&
  (ins.nextPcs p).all fun q =>
    phiA q == phiA p && phiM q == phiM p &&
    frameOK trA p q ins.def? && frameOK trM p q ins.def? &&
    stayOK lA ["l"] p q ins.def? && stayOK bM ["l2"] p q ins.def? &&
    stayOK (rg 238 241) ["st2"] p q ins.def?

/-- An instruction the thread's agent makes its own (`inCrit` unchanged, `"b"` unchanged). -/
def aOK (p : Nat) (ins : Instr) : Bool :=
  opsOK trA p true ins && pcOK phiA p ins &&
  (ins.nextPcs p).all fun q =>
    (inCritB (phiA q) == inCritB (phiA p)) &&
    keepOK ρa trA p q ins.def? && phiM q == phiM p && frameOK trM p q ins.def? &&
    stayOK lA ["l", "b"] p q ins.def? && stayOK bM ["l2"] p q ins.def? &&
    stayOK (rg 238 241) ["st2"] p q ins.def? &&
    (ins.def? != some "b")

/-- An instruction the mover agent makes its own (`inCrit` unchanged, `"b"` unchanged). -/
def mOK (p : Nat) (ins : Instr) : Bool :=
  opsOK trM p false ins && pcOK phiM p ins &&
  (ins.nextPcs p).all fun q =>
    (inCritB (phiM q) == inCritB (phiM p)) &&
    keepOK ρm trM p q ins.def? && phiA q == phiA p && frameOK trA p q ins.def? &&
    stayOK lA ["l"] p q ins.def? && stayOK bM ["l2", "b"] p q ins.def? &&
    stayOK (rg 238 241) ["st2"] p q ins.def? &&
    (ins.def? != some "b")

/-! ## Single-step lemmas -/

theorem tracked_of_all {tr : List Ent} {q : Nat} {x : String} {P : Ent → Bool}
    (h : tr.all (fun e => !e.R q || P e) = true) (hx : tracked tr q x = true) :
    ∃ e, e.x = x ∧ P e = true := by
  simp only [tracked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨e, he, e1, e2⟩ := hx
  have := List.all_eq_true.1 h e he
  simp only [e2, Bool.not_true, Bool.false_or] at this
  exact ⟨e, e1, this⟩

theorem LRel.frame {ρ : String → String} {tr : List Ent} {p q : Nat} {c c' a : Cpu}
    {d : Option String} (h : LRel ρ tr p c a) (hk : frameOK tr p q d = true)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) : LRel ρ tr q c' a := by
  intro x hx
  obtain ⟨e, rfl, he⟩ := tracked_of_all hk hx
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at he
  rw [hl _ he.2]; exact h _ he.1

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

/-- A stutter step of `lendlock2` (`sOK`). -/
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
  rw [beq_iff_eq] at q1 q2
  exact {
    aid := hC.aid.trans hid.symm
    mid := by rw [hC.mid, hid]
    apc := by rw [hC.apc, q1]
    mpc := by rw [hC.mpc, q2]
    la := hC.la.frame q3 hl
    lm := hC.lm.frame q4 hl
    ab := fun h => by
      obtain ⟨a1, a2⟩ := stay_sound q5 h
      rw [hC.ab a1, hl "l" (a2 "l" (by simp))]
    mb := fun h => by
      obtain ⟨a1, a2⟩ := stay_sound q6 h
      rw [hC.mb a1, hl "l2" (a2 "l2" (by simp))]
    st2 := fun h => by
      obtain ⟨a1, a2⟩ := stay_sound (R := rg 238 241) q7 (by simpa [rg] using h)
      rw [hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))] }

/-- Result of matching one instruction between `lendlock2` and `turnstile2`. -/
structure ExecRel (n : Nat) (ρ : String → String) (φ : Nat → Nat) (tr : List Ent)
    (d : Option String) (g2 : Store) (a : Cpu) (r1 r2 : Store × Cpu) : Prop where
  mem : MemRel n r1.1 r2.1
  lko : r2.1 "lk_owner" = g2 "lk_owner"
  lkn : r2.1 "lk_next" = g2 "lk_next"
  lrel : LRel ρ tr r1.2.pc r1.2 r2.2
  pc : r2.2.pc = φ r1.2.pc
  fr : ∀ z, d.map ρ ≠ some z → r2.2.l z = a.l z
  id : r2.2.id = a.id

theorem wL_ne_lk {w : String} (hw : wL w = true ∨ w = "ts") : w ≠ "lk_owner" ∧ w ≠ "lk_next" := by
  rcases hw with hw | rfl
  · simp only [wL, LW, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hw
    refine ⟨?_, ?_⟩ <;> intro e <;> subst e <;> simp at hw
  · decide

theorem set_ne_lk {g : Store} {w : String} (hw : wL w = true ∨ w = "ts") (i v : Nat) :
    (g.set w i v) "lk_owner" = g "lk_owner" ∧ (g.set w i v) "lk_next" = g "lk_next" := by
  obtain ⟨h1, h2⟩ := wL_ne_lk hw
  constructor <;> (funext x; simp [Store.set_def, Ne.symm h1, Ne.symm h2])

/-- A matched step of `lendlock2` and a `turnstile2` agent. -/
theorem exec_match {ρ : String → String} {φ : Nat → Nat} {tr : List Ent} {cpu : Bool}
    {g g2 : Store} {c a : Cpu} {v v2 : Nat} {ins : Instr}
    (hM : MemRel n g g2) (hL : LRel ρ tr c.pc c a) (hid : cpu = true → a.id = c.id)
    (hpc : a.pc = φ c.pc) (ho : opsOK tr c.pc cpu ins = true) (hp : pcOK φ c.pc ins = true)
    (hq : ∀ q, q ∈ ins.nextPcs c.pc → keepOK ρ tr c.pc q ins.def? = true) :
    ExecRel n ρ φ tr ins.def? g2 a (execInstr g c v ins) (execInstr g2 a v2 (rnI ρ φ ins)) := by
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
    refine ⟨hM, rfl, rfl, hL.keep hk (upd_frame _ _ _) (upd_frame _ _ _) (fun y hy => ?_), hn,
      fun z hz => upd_frame _ _ _ z hz, rfl⟩
    cases hy; simp only [upd_same, ev]
  | load x r =>
    simp only [opsOK, Bool.and_eq_true] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.2
    simp only [execInstr, rnI, Instr.def?, Option.map_some] at hk ⊢
    refine ⟨hM, rfl, rfl, hL.keep hk (upd_frame _ _ _) (upd_frame _ _ _) (fun y hy => ?_), hn,
      fun z hz => upd_frame _ _ _ z hz, rfl⟩
    cases hy; simp only [upd_same, er, en, hM.lw _ ho.1]
  | store r e =>
    simp only [opsOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.1.2
    have ev := eval_rn hL hid ho.2
    have hlk := set_ne_lk (g := g2) ho.1.1 (r.eval c) (e.eval c)
    simp only [execInstr, rnI, Instr.def?, Option.map_none] at hk ⊢
    rw [er, en, ev]
    exact ⟨hM.set ho.1.1 _ _, hlk.1, hlk.2,
      hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy), hn, fun _ _ => rfl, rfl⟩
  | fetchAdd x r e =>
    simp only [opsOK, Bool.and_eq_true] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.1.2
    have ev := eval_rn hL hid ho.2
    have hlk := set_ne_lk (g := g2) (Or.inl ho.1.1) (r.eval c) (g r.name (r.eval c) + e.eval c)
    simp only [execInstr, rnI, Instr.def?, Option.map_some] at hk ⊢
    rw [er, en, ev, hM.lw _ ho.1.1]
    refine ⟨hM.set (Or.inl ho.1.1) _ _, hlk.1, hlk.2,
      hL.keep hk (upd_frame _ _ _) (upd_frame _ _ _) (fun y hy => ?_), hn, upd_frame _ _ _, rfl⟩
    cases hy; simp only [upd_same]
  | cas x r e1 e2 =>
    simp only [opsOK, Bool.and_eq_true] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.1.1.2
    have ev1 := eval_rn hL hid ho.1.2
    have ev2 := eval_rn hL hid ho.2
    have hlk := set_ne_lk (g := g2) (Or.inl ho.1.1.1) (r.eval c) (e2.eval c)
    simp only [execInstr, rnI, Instr.def?, Option.map_some] at hk ⊢
    rw [er, en, ev1, ev2, hM.lw _ ho.1.1.1]
    refine ⟨?_, ?_, ?_, hL.keep hk (upd_frame _ _ _) (upd_frame _ _ _) (fun y hy => ?_), hn,
      fun z hz => upd_frame _ _ _ z hz, rfl⟩
    · split
      · exact hM.set (Or.inl ho.1.1.1) _ _
      · exact hM
    · split
      · exact hlk.1
      · rfl
    · split
      · exact hlk.2
      · rfl
    · cases hy; simp only [upd_same]
  | xchg x r e =>
    simp only [opsOK, Bool.and_eq_true] at ho
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    obtain ⟨er, en⟩ := ref_rn hL hid ho.1.2
    have ev := eval_rn hL hid ho.2
    have hlk := set_ne_lk (g := g2) (Or.inl ho.1.1) (r.eval c) (e.eval c)
    simp only [execInstr, rnI, Instr.def?, Option.map_some] at hk ⊢
    rw [er, en, ev, hM.lw _ ho.1.1]
    refine ⟨hM.set (Or.inl ho.1.1) _ _, hlk.1, hlk.2,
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
      exact ⟨hM, rfl, rfl, hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy),
        hn, fun _ _ => rfl, rfl⟩
    · have hk := hq t (by simp [Instr.nextPcs])
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hM, rfl, rfl, hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy),
        rfl, fun _ _ => rfl, rfl⟩
  | jmp t =>
    have hk := hq t (by simp [Instr.nextPcs])
    simp only [execInstr, rnI, Instr.def?, Option.map_none]
    exact ⟨hM, rfl, rfl, hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy),
      rfl, fun _ _ => rfl, rfl⟩
  | prim nm =>
    have hn := hstep _ (by simp) hp
    have hk := hq (c.pc + 1) (by simp [Instr.nextPcs])
    simp only [execInstr, rnI, Instr.def?, Option.map_none]
    exact ⟨hM, rfl, rfl, hL.keep hk (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => by cases hy),
      hn, fun _ _ => rfl, rfl⟩
  | choose _ _ => simp [opsOK] at ho
  | label _ => simp [opsOK] at ho
  | fence => simp [opsOK] at ho
  | switch _ _ => simp [opsOK] at ho
  | ctxinit _ _ => simp [opsOK] at ho

/-! ## Helpers for hand-proved steps (`stepA`, `stepM`) -/

theorem ncont {zs : List String} {z : String} (h : zs.contains z = false) : z ∉ zs :=
  fun hm => by rw [List.contains_iff_mem.2 hm] at h; exact absurd h (by simp)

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

theorem CpuRel.stepA {c c' a a' m : Cpu} (hC : CpuRel n c a m) {p q : Nat} {d : Option String}
    {zs nw : List String} (hp : c.pc = p) (hq : c'.pc = q)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (ha : ∀ z, z ∉ zs → a'.l z = a.l z)
    (hid : c'.id = c.id) (haid : a'.id = a.id) (hpc : a'.pc = phiA q)
    (hk : (keepL ρa trA p q d zs nw && phiM q == phiM p && frameOK trM p q d &&
      stayOK bM ["l2"] p q d) = true)
    (hn : ∀ x, x ∈ nw → a'.l (ρa x) = c'.l x)
    (hab : (stayOK lA ["l"] p q d && !zs.contains "b") = true ∨
      (lA q = true → a'.l "b" = Concurrency.Turnstile2.chain (c'.l "l")))
    (hs2 : (stayOK (rg 238 241) ["st2"] p q d && !zs.contains "st2") = true ∨
      (rg 238 241 q = true → a'.l "st2" = mask (c'.l "st2"))) : CpuRel n c' a' m := by
  subst hp; subst hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  exact {
    aid := haid.trans (hC.aid.trans hid.symm)
    mid := by rw [hC.mid, hid]
    apc := hpc
    mpc := by rw [hC.mpc, k2]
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
    st2 := fun hh => by
      have hh' : rg 238 241 c'.pc = true := by simpa [rg] using hh
      rcases hs2 with hs2 | hs2
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs2
        obtain ⟨a1, a2⟩ := stay_sound hs2.1 hh'
        rw [ha "st2" (ncont hs2.2), hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))]
      · exact hs2 hh' }

theorem CpuRel.stepM {c c' a m m' : Cpu} (hC : CpuRel n c a m) {p q : Nat} {d : Option String}
    {zs nw : List String} (hp : c.pc = p) (hq : c'.pc = q)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (ha : ∀ z, z ∉ zs → m'.l z = m.l z)
    (hid : c'.id = c.id) (hmid : m'.id = m.id) (hpc : m'.pc = phiM q)
    (hk : (keepL ρm trM p q d zs nw && phiA q == phiA p && frameOK trA p q d &&
      stayOK lA ["l"] p q d && stayOK (rg 238 241) ["st2"] p q d) = true)
    (hn : ∀ x, x ∈ nw → m'.l (ρm x) = c'.l x)
    (hmb : bM q = true → m'.l "b" = Concurrency.Turnstile2.chain (c'.l "l2")) :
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
    st2 := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound (R := rg 238 241) k5 (by simpa [rg] using hh)
      rw [hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))] }

end Concurrency.LendLock2
