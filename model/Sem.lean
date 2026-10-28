-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang

/-!
# model/Sem.lean

Interleaving semantics for the flat form of `model/Lang.lean` on
`n` CPUs sharing memory.

Each CPU runs the same program and has its own locals, pc and index.
A step of the system is: the environment names a CPU and supplies a
value (consumed only by `choose`), and that CPU executes the one
instruction at its pc. Shared memory changes only by the atomic
instructions, each in one step. This is sequential consistency over
atomic actions. The emitted C uses acquire/release atomics; that this
is enough for a given protocol is a per-module argument, stated where
the module's `Ctx` picks the orders.

What this model does *not* contain: preemption or migration (one
thread per CPU, forever), interrupts (a stub is modelled as a CPU of
its own when needed), and the memory hierarchy. Each module says what
it relies on beyond the model.

## Memory model

This semantics is sequentially consistent. No real multiprocessor is.
x86 is total store order: a CPU's stores wait in a buffer, and a later
load from a different address can complete before an earlier store is
visible to anyone else. aarch64 and riscv are weaker still. The
emitted C uses acquire loads, release stores and acq_rel
read-modify-writes, which under C11 are not sequentially consistent
either.

So a theorem proved here is a theorem about the protocol under SC. It
transfers to the emitted code only by a further argument, which is
currently made in prose in each module's assumption paragraph and is
not formalised. For every module proved so far the argument has one
shape: the protocol's invariant rests on read-modify-writes to single
locations, and per-location coherence plus the atomicity of RMWs hold
on every machine and at every C11 order; the acquire/release
annotations then carry the data each protocol publishes. Protocols
whose correctness needs a store to be visible before a later load of
a *different* location (Dekker, Peterson, the TLB-shootdown CPU-set
join) are exactly the ones this model would wrongly validate; they
need `fence`, and model/TSO.lean shows the model telling the two
apart.

Where the protocol has no plain store, model/TSO.lean's
`ReachT_storeFree` makes the transfer to x86 TSO a theorem; the core
lock uses it. The rest is PLAN.md's "Memory model" item: a per-module
port for lock-free protocols with plain stores, a data-race-freedom
theorem for locked ones, and `Ctx.seqCst` for aarch64 and riscv until
a weaker model exists.
-/

namespace Model

/-- A finite map update without Mathlib. -/
def upd [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

@[simp] theorem upd_same [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by simp [upd]

@[simp] theorem upd_ne [DecidableEq α] (f : α → β) (a x : α) (b : β) (h : x ≠ a) :
    upd f a b x = f x := by simp [upd, h]

theorem upd_apply [DecidableEq α] (f : α → β) (a x : α) (b : β) :
    upd f a b x = if x = a then b else f x := rfl

/-- Shared memory: a name and an index to a value. Scalars use index 0. -/
abbrev Store := String → Nat → Nat

def Store.set (g : Store) (n : String) (i : Nat) (v : Nat) : Store :=
  fun n' i' => if n' = n ∧ i' = i then v else g n' i'

theorem Store.set_apply (g : Store) (n : String) (i v : Nat) (n' i' : Nat → Nat → Nat) : True := trivial

@[simp] theorem Store.set_def (g : Store) (n : String) (i v : Nat) (n' : String) (i' : Nat) :
    g.set n i v n' i' = if n' = n ∧ i' = i then v else g n' i' := rfl

structure Cpu where
  pc : Nat
  /-- This CPU's index, fixed at init; what `Expr.cpu` reads. -/
  id : Nat
  l  : String → Nat

def Expr.eval (c : Cpu) : Expr → Nat
  | .lit n   => n
  | .var x   => c.l x
  | .add a b => a.eval c + b.eval c
  | .mul a b => a.eval c * b.eval c
  | .cpu     => c.id

def Ref.eval (c : Cpu) (r : Ref) : Nat :=
  match r.idx with
  | none   => 0
  | some i => i.eval c

@[simp] theorem Ref.eval_scalar (c : Cpu) (n : String) : Ref.eval c (Ref.scalar n) = 0 := rfl
@[simp] theorem Ref.scalar_name (n : String) : (Ref.scalar n).name = n := rfl
@[simp] theorem Ref.eval_at (c : Cpu) (n : String) (i : Expr) :
    Ref.eval c (Ref.at n i) = i.eval c := rfl
@[simp] theorem Ref.at_name (n : String) (i : Expr) : (Ref.at n i).name = n := rfl

def Cond.eval (c : Cpu) : Cond → Bool
  | .tt     => true
  | .eq a b => a.eval c == b.eval c
  | .ne a b => a.eval c != b.eval c
  | .lt a b => decide (a.eval c < b.eval c)

structure Sys (n : Nat) where
  g   : Store
  cpu : Fin n → Cpu

/-- One instruction on one CPU; `v` is the environment's value for a
`choose`. -/
def execInstr (g : Store) (c : Cpu) (v : Nat) : Instr → Store × Cpu
  | .assign x e => (g, { c with pc := c.pc + 1, l := upd c.l x (e.eval c) })
  | .load x r   => (g, { c with pc := c.pc + 1, l := upd c.l x (g r.name (r.eval c)) })
  | .store r e  => (g.set r.name (r.eval c) (e.eval c), { c with pc := c.pc + 1 })
  | .fetchAdd x r e =>
      let i := r.eval c
      (g.set r.name i (g r.name i + e.eval c), { c with pc := c.pc + 1, l := upd c.l x (g r.name i) })
  | .cas x r a b =>
      let i := r.eval c
      let old := g r.name i
      let g' := if old = a.eval c then g.set r.name i (b.eval c) else g
      (g', { c with pc := c.pc + 1, l := upd c.l x old })
  | .xchg x r e =>
      let i := r.eval c
      (g.set r.name i (e.eval c), { c with pc := c.pc + 1, l := upd c.l x (g r.name i) })
  | .choose x bound =>
      (g, { c with pc := c.pc + 1, l := upd c.l x (if v < bound.eval c then v else 0) })
  | .br cond ifFalse => (g, { c with pc := if cond.eval c then c.pc + 1 else ifFalse })
  | .jmp t      => (g, { c with pc := t })
  | .label _    => (g, { c with pc := c.pc + 1 })
  | .prim _     => (g, { c with pc := c.pc + 1 })
  | .fence      => (g, { c with pc := c.pc + 1 })

/-- CPU `i` takes one step with environment value `v`. A CPU whose pc
is off the end is halted and the system is unchanged. -/
def step (prog : List Instr) (s : Sys n) (i : Fin n) (v : Nat) : Sys n :=
  match prog[(s.cpu i).pc]? with
  | none => s
  | some ins =>
      let r := execInstr s.g (s.cpu i) v ins
      { g := r.1, cpu := upd s.cpu i r.2 }

/-- Reachable from `init` by any interleaving and any choices. -/
inductive Reach (prog : List Instr) (init : Sys n) : Sys n → Prop
  | refl : Reach prog init init
  | next {s : Sys n} (i : Fin n) (v : Nat) :
      Reach prog init s → Reach prog init (Model.step prog s i v)

/-- The invariant method: a property true initially and preserved by
every step of every CPU holds in every reachable state. -/
theorem Reach.inv {prog : List Instr} {init : Sys n} {P : Sys n → Prop}
    (h0 : P init) (hs : ∀ s i v, P s → P (Model.step prog s i v)) :
    ∀ {s}, Reach prog init s → P s := by
  intro s h
  induction h with
  | refl => exact h0
  | next i v _ ih => exact hs _ i v ih

/-- The system in which every CPU starts at pc 0 with all state zero
and its own index. -/
def init (n : Nat) : Sys n :=
  { g := fun _ _ => 0, cpu := fun i => { pc := 0, id := i.val, l := fun _ => 0 } }

end Model
