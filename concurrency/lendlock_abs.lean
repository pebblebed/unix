-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_quiet
import concurrency.adaptive
import model.Sim

/-!
# concurrency/lendlock_abs.lean

The lending lock's listing against adaptive.lean's abstract
turnstile: the abstract program, the map of pcs and the relation
(PLAN.md, "G8n"). Definitions, the two listings' table and the
lemmas about one instruction; concurrency/lendlock_abs_step.lean has
the cases by name and the theorem.

The abstract program (`aprog`). concurrency/lendlock.lean's test,
word for word, over the lock with adaptive.lean's two abstract
bodies in its calls: `acquireWith Adaptive.tsBlock` and `releaseWith
Adaptive.tsWake`. So the lock's own instructions are the listing's
(the chain a lock's own index, as there), and what differs is inside
`turnstile_block(l, b)` and `more = turnstile_wakeone(l)`: eleven
instructions for the block's 188, fourteen for the wake's 88. It is
not adaptive.lean's `prog`: that program's test holds one lock at a
time and hashes the chain, and the listing's nests locks, which the
walk needs. What is simulated is the two bodies, in the listing's
own test.

The relation (`Rel c a`), of a state `c` of the listing and a state
`a` of the abstract program:

* `eq`: model/Refine.lean's equation of projections under the map
  `rm`. The words `owner`, `waiters`, `state`, `current` and `below`
  are the same, a CPU's abstract pc is `phi` of its pc, and the
  locals `l`, `top`, `nb`, `op`, `me`, `self`, `old`, `st`, `st2`
  and `w` are the same.
* `on`: the abstract membership word is the listing's: `onts[t]` is
  `on[t]`, of every thread.
* `nw`: the abstract count of a lock is the number of threads whose
  `onts` names it.
* `tk`: an abstract chain lock is held exactly while a CPU of the
  listing is in its own lock's section of that chain (the acquire's
  30 to 33, the block's 37 to 218, the release's 248 to 343), and
  no abstract CPU ever waits for one: an abstract CPU draws its
  ticket at the listing's step that sees its own served.
* per CPU (`XCpu`): the abstract chain local, the popped thread, and
  what the abstract `more` (chosen first, adaptive.lean's pc 62)
  will have answered against the listing's (`inh` read last, 336).

What the relation does not say: anything of the chain locks' two
words in the listing (a walker's tickets for a hop's chain have no
abstract step), of the queue's lists, the record or the levels (the
abstract turnstile has no order and lends nothing), or of time (a
simulation carries no bound: a step of the listing may be no
abstract step).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock.Abs
open Model Concurrency.LendLock

/-! ## The abstract program -/

/-- concurrency/lendlock.lean's `test`, the lock's two functions
parameters. -/
def testWith (acq rel : Stmt) : Stmt :=
  .seq initCpu
    (.«while» .tt (seqs [
      .choose "op" (.lit 3),
      .ite (.eq (.var "op") (.lit 0))
        (seqs [.choose "l" (.lit NLOCKS),
               .assign "l" (.add (.var "l") (.lit 1)),
               .ite (.lt (.var "top") (.var "l"))
                 (seqs [acq,
                        .xchg "_" (belowOf (.var "l")) (.var "top"),
                        .assign "top" (.var "l")])
                 .skip])
        (.ite (.eq (.var "op") (.lit 1))
          (.ite (.eq (.var "top") (.lit 0)) .skip
            (seqs [.assign "l" (.var "top"),
                   .load "nb" (belowOf (.var "l")),
                   rel,
                   .assign "top" (.var "nb")]))
          (seqs [.load "self" (curOf .cpu),
                 .xchg "_" (stateOf (.var "self")) (.lit RUNNABLE),
                 .xchg "_" (stateOf (.var "self")) (.lit RUNNING)]))]))

/-- The listing is that test over the real bodies. -/
theorem test_real : testWith acquire release = test := rfl

/-- The listing's test over the lock with adaptive.lean's abstract
turnstile in its two calls. -/
def atest : Stmt :=
  testWith (acquireWith Concurrency.Adaptive.tsBlock) (releaseWith Concurrency.Adaptive.tsWake)

def aprog : List Instr := compile atest 0

set_option maxRecDepth 40000 in
theorem aprog_eq : aprog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .choose "p" (.lit 4),   -- 3
      .xchg "_" (Ref.at "base" (.add .cpu (.lit 1))) (.var "p"),   -- 4
      .br .tt 96,   -- 5
      .choose "op" (.lit 3),   -- 6
      .br (.eq (.var "op") (.lit 0)) 53,   -- 7
      .choose "l" (.lit 3),   -- 8
      .assign "l" (.add (.var "l") (.lit 1)),   -- 9
      .br (.lt (.var "top") (.var "l")) 52,   -- 10
      .assign "me" .cpu,   -- 11
      .load "self" (Ref.at "current" (.var "me")),   -- 12
      .br .tt 49,   -- 13
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 14
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 18,   -- 15
      .jmp 49,   -- 16
      .jmp 18,   -- 17
      .load "st" (Ref.at "state" (.var "old")),   -- 18
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 22,   -- 19
      .prim "pause",   -- 20
      .jmp 48,   -- 21
      .assign "b" (.var "l"),   -- 22
      .prim "preempt_disable",   -- 23
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 24
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 25
      .br (.ne (.var "sv") (.var "tk")) 30,   -- 26
      .prim "pause",   -- 27
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 28
      .jmp 26,   -- 29
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 30
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 31
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 37,   -- 32
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 33
      .prim "preempt_enable",   -- 34
      .jmp 49,   -- 35
      .jmp 48,   -- 36
      .xchg "_" (Ref.at "onts" (.var "self")) (.var "l"),   -- 37
      .fetchAdd "_" (Ref.at "nwait" (.var "l")) (.lit 1),   -- 38
      .xchg "_" (Ref.at "blk" (.var "me")) (.var "b"),   -- 39
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 40
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 41
      .load "st2" (Ref.at "state" (.var "self")),   -- 42
      .br (.eq (.var "st2") (.lit 0)) 47,   -- 43
      .prim "pause",   -- 44
      .load "st2" (Ref.at "state" (.var "self")),   -- 45
      .jmp 43,   -- 46
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 47
      .jmp 13,   -- 48
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 49
      .assign "top" (.var "l"),   -- 50
      .jmp 52,   -- 51
      .jmp 95,   -- 52
      .br (.eq (.var "op") (.lit 1)) 92,   -- 53
      .br (.eq (.var "top") (.lit 0)) 56,   -- 54
      .jmp 91,   -- 55
      .assign "l" (.var "top"),   -- 56
      .load "nb" (Ref.at "below" (.var "l")),   -- 57
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 58
      .load "w" (Ref.at "waiters" (.var "l")),   -- 59
      .br (.eq (.var "w") (.lit 0)) 63,   -- 60
      .jmp 90,   -- 61
      .jmp 63,   -- 62
      .assign "b" (.var "l"),   -- 63
      .prim "preempt_disable",   -- 64
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 65
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 66
      .br (.ne (.var "sv") (.var "tk")) 71,   -- 67
      .prim "pause",   -- 68
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 69
      .jmp 67,   -- 70
      .choose "more" (.lit 2),   -- 71
      .load "cnt" (Ref.at "nwait" (.var "l")),   -- 72
      .br (.eq (.var "cnt") (.lit 0)) 75,   -- 73
      .jmp 85,   -- 74
      .choose "t" (.lit 9),   -- 75
      .load "m" (Ref.at "onts" (.var "t")),   -- 76
      .br (.ne (.var "m") (.var "l")) 81,   -- 77
      .choose "t" (.lit 9),   -- 78
      .load "m" (Ref.at "onts" (.var "t")),   -- 79
      .jmp 77,   -- 80
      .xchg "_" (Ref.at "nwait" (.var "l")) (.sub (.var "cnt") (.lit 1)),   -- 81
      .xchg "_" (Ref.at "onts" (.var "t")) (.lit 0),   -- 82
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 83
      .assign "more" (.add (.var "more") (.sub (.var "cnt") (.lit 1))),   -- 84
      .br (.eq (.var "more") (.lit 0)) 88,   -- 85
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 86
      .jmp 88,   -- 87
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 88
      .prim "preempt_enable",   -- 89
      .assign "top" (.var "nb"),   -- 90
      .jmp 95,   -- 91
      .load "self" (Ref.at "current" .cpu),   -- 92
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 2),   -- 93
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 94
      .jmp 5   -- 95
    ] := by
  decide

/-- The abstract lock's bound on threads is the lending theorems'
bound on CPUs: both are the kernel's MAX_CPUS (scheduler/ccb.h). -/
theorem nthreads_max : Concurrency.Adaptive.NTHREADS = MAX_CPUS := rfl

/-- The abstract listing, for `decide`. -/
def aprogL : { L : List Instr // aprog = L } := ⟨_, aprog_eq⟩

/-! ## The map -/

/-- The abstract pc of the listing's. The block's body (39 to 216)
stands at the abstract block's third instruction, its count already
made; the wake's (248 to 279) at the abstract wake's first, and from
the exchange that clears the popped thread's `on` word (279) at its
compare-and-swap. A wait for the lock's own chain stands before the
abstract ticket is drawn. -/
def phi (p : Nat) : Nat :=
  if p ≤ 23 then p
  else if p ≤ 29 then 24
  else if p ≤ 36 then p
  else if p ≤ 38 then 37
  else if p ≤ 216 then 39
  else if p ≤ 241 then p - 177
  else if p ≤ 247 then 65
  else if p ≤ 260 then 71
  else if p ≤ 262 then 74
  else if p ≤ 279 then 71
  else if p ≤ 335 then 83
  else if p ≤ 340 then 85
  else if p ≤ 350 then p - 255
  else 96

def keptW : List String := ["owner", "waiters", "state", "current", "below"]
def keptL : List String := ["l", "top", "nb", "op", "me", "self", "old", "st", "st2", "w"]

/-- What the two programs have in common. -/
def rm : RMap where
  φ := phi
  keepW := fun w => keptW.contains w
  keepL := fun x => keptL.contains x

/-! ## The relation -/

/-- In its own lock's section of the lock's chain. -/
abbrev ownP (p : Nat) : Prop := outerP p ∨ relP p

def ownB (p : Nat) : Bool := decide (ownP p)

theorem ownB_true {p : Nat} : ownB p = true ↔ ownP p := by
  unfold ownB; exact decide_eq_true_iff

/-- Where the abstract chain local is the lock. -/
abbrev bP (p : Nat) : Prop := (23 ≤ p ∧ p ≤ 218) ∨ (241 ≤ p ∧ p ≤ 343)
def bB (p : Nat) : Bool := rg 23 218 p || rg 241 343 p

/-- Where the abstract `t` is the listing's. -/
abbrev tP (p : Nat) : Prop := (280 ≤ p ∧ p ≤ 289) ∨ (299 ≤ p ∧ p ≤ 335)

/-- Where a clause reads the lock's `inh` word. -/
abbrev inhP (p : Nat) : Prop := (261 ≤ p ∧ p ≤ 262) ∨ (280 ≤ p ∧ p ≤ 286) ∨ p = 335 ∨ p = 336

/-- The per-CPU clauses: `c` the listing's CPU, `a` the abstract
one, `gc` and `ga` the two memories. -/
structure XCpu (gc ga : Store) (c a : Cpu) : Prop where
  /-- The CPU's thread, once it has taken a lock or begun to. -/
  selfC : (c.l "top" ≠ 0 ∨ (226 ≤ c.pc ∧ c.pc ≤ 227)) → c.l "self" = c.id + 1
  /-- The abstract chain is the lock's. -/
  xb : bP c.pc → a.l "b" = c.l "l"
  /-- No turnstile was found: the abstract wake has read a count of
  zero, and chose what the record will say. -/
  m261 : (261 ≤ c.pc ∧ c.pc ≤ 262) → (a.l "more" = 0 ↔ gc "inh" (c.l "l") = 0)
  c262 : c.pc = 262 → c.l "more" = 0
  /-- The pop is made on both sides: the count the abstract wake
  read is one more than the count now. -/
  m280 : (280 ≤ c.pc ∧ c.pc ≤ 282) →
    (a.l "more" = 0 ↔ gc "inh" (c.l "l") = 0) ∧ ga "nwait" (c.l "l") + 1 = a.l "cnt"
  /-- The last sleeper was popped. -/
  m283 : (283 ≤ c.pc ∧ c.pc ≤ 286) →
    (a.l "more" = 0 ↔ gc "inh" (c.l "l") = 0) ∧ a.l "cnt" = 1
  c286 : c.pc = 286 → c.l "more" = 0
  /-- Sleepers remain. -/
  m287 : (287 ≤ c.pc ∧ c.pc ≤ 334) → 2 ≤ a.l "cnt"
  /-- At the wake's compare-and-swap: the abstract answer, which the
  next abstract instruction computes, against the listing's. -/
  m335 : c.pc = 335 →
    (a.l "more" + (a.l "cnt" - 1) = 0 ↔ (c.l "more" = 0 ∧ gc "inh" (c.l "l") = 0))
  m336 : c.pc = 336 → (a.l "more" = 0 ↔ (c.l "more" = 0 ∧ gc "inh" (c.l "l") = 0))
  m337 : c.pc = 337 → (a.l "more" = 0 ↔ (c.l "more" = 0 ∧ c.l "i" = 0))
  m338 : (338 ≤ c.pc ∧ c.pc ≤ 339) → a.l "more" ≠ 0
  c339 : c.pc = 339 → c.l "more" ≠ 0
  m340 : c.pc = 340 → (a.l "more" = 0 ↔ c.l "more" = 0)
  /-- The thread popped, on both sides. -/
  xt : tP c.pc → a.l "t" = c.l "t"
  xw : (290 ≤ c.pc ∧ c.pc ≤ 298) → a.l "t" = c.l "wk"

/-- **The relation.** -/
structure Rel {n : Nat} (c a : Sys n) : Prop where
  eq : rm.absS c = rm.projS a
  on : ∀ τ, a.g "onts" τ = c.g "on" τ
  nw : ∀ l, 1 ≤ l → a.g "nwait" l = Concurrency.Adaptive.countEnr a.g l Concurrency.Adaptive.NTHREADS
  tkH : ∀ b, (∃ j, ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = b) → a.g "lk_next" b = a.g "lk_owner" b + 1
  tkF : ∀ b, (∀ j, ¬ (ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = b)) → a.g "lk_next" b = a.g "lk_owner" b
  cpu : ∀ k, XCpu c.g a.g (c.cpu k) (a.cpu k)

/-! ## One CPU's clauses across a step -/

/-- Where the abstract `t` is the listing's. -/
def tR (p : Nat) : Bool := rg 280 289 p || rg 299 335 p

/-- `selfC` across an instruction: `self` is assigned only where the
first invariant says what it then is, `top` only where the thread is
known, and the two pcs before the push are entered from the acquire. -/
def selfStay (p q : Nat) (d : Option String) : Bool :=
  (d != some "self" || rg 13 225 q || q == 348) &&
  (d != some "top" || rg 226 227 p || p == 345) &&
  (!rg 226 227 q || rg 226 227 p || rg 13 225 p)

/-- The instruction brings its CPU into no clause's range and
assigns no local a clause in force reads. -/
def xStay (p q : Nat) (d : Option String) : Bool :=
  stayOK bB ["l"] p q d && stayOK (rg 261 262) ["l"] p q d &&
  stayOK (fun p => p == 262) ["more"] p q d && stayOK (rg 280 282) ["l"] p q d &&
  stayOK (rg 283 286) ["l"] p q d && stayOK (fun p => p == 286) ["more"] p q d &&
  stayOK (rg 287 334) [] p q d && stayOK (fun p => p == 335) ["more", "l"] p q d &&
  stayOK (fun p => p == 336) ["more", "l"] p q d &&
  stayOK (fun p => p == 337) ["more", "i"] p q d && stayOK (rg 338 339) [] p q d &&
  stayOK (fun p => p == 339) ["more"] p q d && stayOK (fun p => p == 340) ["more"] p q d &&
  stayOK tR ["t"] p q d && stayOK (rg 290 298) ["wk"] p q d && selfStay p q d

/-- The abstract locals the clauses read. -/
def aLoc : List String := ["b", "more", "cnt", "t"]

/-- A CPU's clauses across its own step that passes the check, the
abstract CPU keeping the four locals. -/
theorem XCpu.keep {gc ga : Store} {c c' a a' : Cpu} {d : Option String} (h : XCpu gc ga c a)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (ha : ∀ y, y ∈ aLoc → a'.l y = a.l y)
    (hsid : (13 ≤ c.pc ∧ c.pc ≤ 225) → c.l "self" = c.id + 1)
    (hpost : ((13 ≤ c'.pc ∧ c'.pc ≤ 225) ∨ c'.pc = 348) → c'.l "self" = c'.id + 1)
    (htop : c.pc = 345 → c.l "top" ≠ 0)
    (hk : xStay c.pc c'.pc d = true) : XCpu gc ga c' a' := by
  have ab : a'.l "b" = a.l "b" := ha _ (by simp [aLoc])
  have am : a'.l "more" = a.l "more" := ha _ (by simp [aLoc])
  have ac : a'.l "cnt" = a.l "cnt" := ha _ (by simp [aLoc])
  have at' : a'.l "t" = a.l "t" := ha _ (by simp [aLoc])
  simp only [xStay, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩,
    k15⟩, k16⟩ := hk
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_,
    fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · -- selfC
    simp only [selfStay, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, rg,
      decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at k16
    obtain ⟨⟨s1, s2⟩, s3⟩ := k16
    by_cases e1 : d = some "self"
    · rcases s1 with (s1 | s1) | s1
      · exact absurd e1 s1
      · exact hpost (Or.inl s1)
      · exact hpost (Or.inr s1)
    · rw [hl _ e1, hid]
      by_cases e2 : d = some "top"
      · rcases s2 with (s2 | s2) | s2
        · exact absurd e2 s2
        · exact h.selfC (Or.inr s2)
        · exact h.selfC (Or.inl (htop s2))
      · rw [hl _ e2] at hq
        rcases hq with hq | hq
        · exact h.selfC (Or.inl hq)
        · rcases s3 with (s3 | s3) | s3
          · have : decide (226 ≤ c'.pc ∧ c'.pc ≤ 227) = true := decide_eq_true hq
            rw [this] at s3; exact absurd s3 (by simp)
          · exact h.selfC (Or.inr s3)
          · exact hsid s3
  · obtain ⟨a1, a2⟩ := stay_sound (R := bB) k1 (by simpa [bB, rg] using hq)
    rw [ab, hl _ (a2 "l" (by simp))]; exact h.xb (by simpa [bB, rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 261 262) k2 (by simpa [rg] using hq)
    rw [am, hl _ (a2 "l" (by simp))]; exact h.m261 (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 262) k3 (by simpa using hq)
    rw [hl _ (a2 "more" (by simp))]; exact h.c262 (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 280 282) k4 (by simpa [rg] using hq)
    rw [am, ac, hl _ (a2 "l" (by simp))]; exact h.m280 (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 283 286) k5 (by simpa [rg] using hq)
    rw [am, ac, hl _ (a2 "l" (by simp))]; exact h.m283 (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 286) k6 (by simpa using hq)
    rw [hl _ (a2 "more" (by simp))]; exact h.c286 (by simpa using a1)
  · obtain ⟨a1, -⟩ := stay_sound (R := rg 287 334) k7 (by simpa [rg] using hq)
    rw [ac]; exact h.m287 (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 335) k8 (by simpa using hq)
    rw [am, ac, hl _ (a2 "more" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.m335 (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 336) k9 (by simpa using hq)
    rw [am, hl _ (a2 "more" (by simp)), hl _ (a2 "l" (by simp))]
    exact h.m336 (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 337) k10 (by simpa using hq)
    rw [am, hl _ (a2 "more" (by simp)), hl _ (a2 "i" (by simp))]
    exact h.m337 (by simpa using a1)
  · obtain ⟨a1, -⟩ := stay_sound (R := rg 338 339) k11 (by simpa [rg] using hq)
    rw [am]; exact h.m338 (by simpa [rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 339) k12 (by simpa using hq)
    rw [hl _ (a2 "more" (by simp))]; exact h.c339 (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := fun p => p == 340) k13 (by simpa using hq)
    rw [am, hl _ (a2 "more" (by simp))]; exact h.m340 (by simpa using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := tR) k14 (by simpa [tR, rg] using hq)
    rw [at', hl _ (a2 "t" (by simp))]; exact h.xt (by simpa [tR, rg] using a1)
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 290 298) k15 (by simpa [rg] using hq)
    rw [at', hl _ (a2 "wk" (by simp))]; exact h.xw (by simpa [rg] using a1)

/-- A CPU's clauses across another's write: its own lock's `inh`
word where a clause in force reads it, and its lock's abstract count
from the pop to the test of the count. -/
theorem XCpu.frame {gc gc' ga ga' : Store} {c a : Cpu} (h : XCpu gc ga c a)
    (hI : inhP c.pc → gc' "inh" (c.l "l") = gc "inh" (c.l "l"))
    (hN : (280 ≤ c.pc ∧ c.pc ≤ 282) → ga' "nwait" (c.l "l") = ga "nwait" (c.l "l")) :
    XCpu gc' ga' c a where
  selfC := h.selfC
  xb := h.xb
  m261 := fun hp => by rw [hI (by unfold inhP; omega)]; exact h.m261 hp
  c262 := h.c262
  m280 := fun hp => by rw [hI (by unfold inhP; omega), hN hp]; exact h.m280 hp
  m283 := fun hp => by rw [hI (by unfold inhP; omega)]; exact h.m283 hp
  c286 := h.c286
  m287 := h.m287
  m335 := fun hp => by rw [hI (by unfold inhP; omega)]; exact h.m335 hp
  m336 := fun hp => by rw [hI (by unfold inhP; omega)]; exact h.m336 hp
  m337 := h.m337
  m338 := h.m338
  c339 := h.c339
  m340 := h.m340
  xt := h.xt
  xw := h.xw

theorem XCpu.congr {gc gc' ga ga' : Store} {c a : Cpu} (h : XCpu gc ga c a)
    (h1 : gc' "inh" = gc "inh") (h2 : ga' "nwait" = ga "nwait") : XCpu gc' ga' c a :=
  h.frame (fun _ => by rw [h1]) (fun _ => by rw [h2])

/-! ## Who holds its own lock's chain, across a step -/

/-- The instruction neither enters nor leaves its lock's own
section, and inside it does not assign the lock. -/
def ownStay (p q : Nat) (d : Option String) : Bool :=
  (ownB q == ownB p) && (!ownB p || d != some "l")

theorem own_exec {g : Store} {c : Cpu} {v : Nat} {ins : Instr}
    (h : ∀ q, q ∈ ins.nextPcs c.pc → ownStay c.pc q ins.def? = true) (b : Nat) :
    (ownP (execInstr g c v ins).2.pc ∧ (execInstr g c v ins).2.l "l" = b) ↔
      (ownP c.pc ∧ c.l "l" = b) := by
  have h1 := h _ (Wait.exec_pc_mem g c v ins)
  simp only [ownStay, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at h1
  obtain ⟨e1, e2⟩ := h1
  by_cases ho : ownB c.pc = true
  · have ho' : ownB (execInstr g c v ins).2.pc = true := by rw [e1]; exact ho
    have hl : (execInstr g c v ins).2.l "l" = c.l "l" := by
      rcases e2 with e2 | e2
      · rw [e2] at ho; exact absurd ho (by simp)
      · exact exec_frame g c v ins "l" e2
    rw [hl]
    exact ⟨fun ⟨_, x⟩ => ⟨ownB_true.1 ho, x⟩, fun ⟨_, x⟩ => ⟨ownB_true.1 ho', x⟩⟩
  · have ho' : ¬ ownB (execInstr g c v ins).2.pc = true := by rw [e1]; exact ho
    exact ⟨fun ⟨x, _⟩ => absurd (ownB_true.2 x) ho', fun ⟨x, _⟩ => absurd (ownB_true.2 x) ho⟩

variable {n : Nat}

/-- The same of the system: who is in its own section of chain `b`
is as it was. -/
theorem own_step {c : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (hi : prog[(c.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (h : ∀ q, q ∈ ins.nextPcs (c.cpu k).pc → ownStay (c.cpu k).pc q ins.def? = true)
    (j : Fin n) (b : Nat) :
    (ownP ((step prog c k v).cpu j).pc ∧ ((step prog c k v).cpu j).l "l" = b) ↔
      (ownP (c.cpu j).pc ∧ (c.cpu j).l "l" = b) := by
  rw [step_plain hi hpl]
  by_cases e : j = k
  · subst e; simp only [upd_same]; exact own_exec h b
  · simp only [upd_ne _ _ _ _ e]

/-! ## Steps that are no abstract step, or one of the same kind -/

/-- A step of the listing that is no abstract step, from its parts:
the instruction writes nothing the two programs share nor the `on`
word, and its CPU stays in or out of its lock's section. -/
theorem rel_stut {c a : Sys n} {k : Fin n} {v : Nat} {ins : Instr} (hR : Rel c a)
    (hi : prog[(c.cpu k).pc]? = some ins) (hs : stutterOK rm (c.cpu k).pc ins = true)
    (hon : ins.keepsW "on" = true)
    (hown : ∀ q, q ∈ ins.nextPcs (c.cpu k).pc → ownStay (c.cpu k).pc q ins.def? = true)
    (ho : ∀ j, j ≠ k → XCpu (step prog c k v).g a.g (c.cpu j) (a.cpu j))
    (hk : XCpu (step prog c k v).g a.g ((step prog c k v).cpu k) (a.cpu k)) :
    Rel (step prog c k v) a := by
  have hpl : ins.plain = true := by
    simp only [stutterOK, Bool.and_eq_true] at hs; exact effectFree_plain hs.1
  refine ⟨stutter_rel rm hR.eq hi hs, fun τ => ?_, hR.nw, fun b ⟨j, hj⟩ => ?_, fun b hj => ?_,
    fun j => ?_⟩
  · rw [hR.on τ, step_plain hi hpl]
    exact (congrFun (exec_keepsW hon c.g (c.cpu k) v) τ).symm
  · exact hR.tkH b ⟨j, (own_step hi hpl hown j b).1 hj⟩
  · exact hR.tkF b (fun j hj' => hj j ((own_step hi hpl hown j b).2 hj'))
  · by_cases e : j = k
    · subst e; exact hk
    · rw [step_cpu_other prog c k j v e]; exact ho j e

/-- The abstract instruction writes none of the abstract program's
own words and assigns none of the four locals. -/
def aQuiet (insA : Instr) : Bool :=
  insA.plain && insA.keepsW "onts" && insA.keepsW "nwait" && insA.keepsW "lk_owner" &&
  insA.keepsW "lk_next" && aLoc.all fun y => insA.def? != some y

/-- A step of the listing answered by one abstract step that is
quiet, from its parts. -/
theorem rel_one {c a : Sys n} {k : Fin n} {v v' : Nat} {ins insA : Instr} (hR : Rel c a)
    (hi : prog[(c.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (hA : aprog[(a.cpu k).pc]? = some insA) (hq : aQuiet insA = true)
    (he : rm.absS (step prog c k v) = rm.projS (step aprog a k v'))
    (hon : ins.keepsW "on" = true)
    (hown : ∀ q, q ∈ ins.nextPcs (c.cpu k).pc → ownStay (c.cpu k).pc q ins.def? = true)
    (ho : ∀ j, j ≠ k → XCpu (step prog c k v).g a.g (c.cpu j) (a.cpu j))
    (hk : ∀ a' : Cpu, (∀ y, y ∈ aLoc → a'.l y = (a.cpu k).l y) →
      XCpu (step prog c k v).g a.g ((step prog c k v).cpu k) a') :
    Rel (step prog c k v) (step aprog a k v') := by
  simp only [aQuiet, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hq
  obtain ⟨⟨⟨⟨⟨qp, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩ := hq
  have eA := step_plain (v := v') hA qp
  have g1 : (step aprog a k v').g "onts" = a.g "onts" := by
    rw [eA]; exact exec_keepsW q1 a.g (a.cpu k) v'
  have g2 : (step aprog a k v').g "nwait" = a.g "nwait" := by
    rw [eA]; exact exec_keepsW q2 a.g (a.cpu k) v'
  have g3 : (step aprog a k v').g "lk_owner" = a.g "lk_owner" := by
    rw [eA]; exact exec_keepsW q3 a.g (a.cpu k) v'
  have g4 : (step aprog a k v').g "lk_next" = a.g "lk_next" := by
    rw [eA]; exact exec_keepsW q4 a.g (a.cpu k) v'
  have hloc : ∀ y, y ∈ aLoc → ((step aprog a k v').cpu k).l y = (a.cpu k).l y := by
    intro y hy
    rw [eA]; simp only [upd_same]
    exact exec_frame a.g (a.cpu k) v' insA y (q5 y hy)
  refine ⟨he, fun τ => ?_, fun l hl => ?_, fun b ⟨j, hj⟩ => ?_, fun b hj => ?_, fun j => ?_⟩
  · rw [g1, hR.on τ, step_plain hi hpl]
    exact (congrFun (exec_keepsW hon c.g (c.cpu k) v) τ).symm
  · rw [g2, hR.nw l hl]
    exact (Concurrency.Adaptive.countEnr_congr (fun τ => by rw [g1]) _).symm
  · rw [g3, g4]; exact hR.tkH b ⟨j, (own_step hi hpl hown j b).1 hj⟩
  · rw [g3, g4]; exact hR.tkF b (fun j hj' => hj j ((own_step hi hpl hown j b).2 hj'))
  · by_cases e : j = k
    · subst e; exact (hk _ hloc).congr rfl g2
    · rw [step_cpu_other prog c k j v e, step_cpu_other aprog a k j v' e]
      exact (ho j e).congr rfl g2

end Concurrency.LendLock.Abs
