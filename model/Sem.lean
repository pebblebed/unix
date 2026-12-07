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
atomic actions. The emitted C uses acquire/release atomics, or plain
assignments for a word a module says is touched under one lock alone
(model/Print.lean, `Ctx.plain`); that this is enough for a given
protocol is a per-module argument, stated where the module's `Ctx`
picks the orders.

Threads. A CPU runs one continuation at a time; others are saved
contexts in `Sys.ctx`, a table by thread id of a pc and locals.
`switch save load` stores the CPU's continuation as thread `save`'s
and resumes thread `load`'s; `ctxinit t pc` prepares thread `t` to
begin at `pc` with the current locals as its arguments. Locals are a
thread's registers and stack and travel with it; per-CPU state is
whatever the program keeps in memory indexed by `Expr.cpu`. This is
what proof 3c (the scheduler loop) is written against; the switch
instruction's C is `ctx_switch`, whose asm stays an axiom.

What this model does *not* contain: preemption (a CPU runs its
continuation until the program switches; a preemption point is a
`choose`-guarded switch), interrupts (a stub is modelled as a CPU of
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

variable {α : Sort _} {β : Sort _}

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
  | .sym _ v => v
  | .mod a b => a.eval c % b.eval c
  | .sub a b => a.eval c - b.eval c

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
  | .and a b => a.eval c && b.eval c
  | .or a b => a.eval c || b.eval c

/-- A thread's saved continuation: where it resumes and with what
locals. The locals are its registers and stack; the model keeps them
whole rather than as memory. -/
structure Ctxt where
  pc : Nat
  l  : String → Nat

structure Sys (n : Nat) where
  g   : Store
  cpu : Fin n → Cpu
  /-- Saved contexts by thread id. A thread not currently on a CPU
  lives here; `switch` moves continuations between a CPU and this
  table. Initially every slot is pc 0 with zero locals; a module's
  invariant says which slots are prepared. -/
  ctx : Nat → Ctxt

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
  -- switch and ctxinit are handled by `step`, which has the context
  -- table; here they are no-ops so execInstr stays total.
  | .switch _ _ => (g, { c with pc := c.pc + 1 })
  | .ctxinit _ _ => (g, { c with pc := c.pc + 1 })

variable {n : Nat}

/-- CPU `i` takes one step with environment value `v`. A CPU whose pc
is off the end is halted and the system is unchanged. -/
def step (prog : List Instr) (s : Sys n) (i : Fin n) (v : Nat) : Sys n :=
  match prog[(s.cpu i).pc]? with
  | none => s
  | some (.switch save load) =>
      let c := s.cpu i
      let a := save.eval c
      let b := load.eval c
      let saved : Ctxt := { pc := c.pc + 1, l := c.l }
      let ctx' := upd s.ctx a saved
      { s with ctx := ctx', cpu := upd s.cpu i { c with pc := (ctx' b).pc, l := (ctx' b).l } }
  | some (.ctxinit t pc0) =>
      let c := s.cpu i
      { s with ctx := upd s.ctx (t.eval c) { pc := pc0, l := c.l },
               cpu := upd s.cpu i { c with pc := c.pc + 1 } }
  | some ins =>
      let r := execInstr s.g (s.cpu i) v ins
      { s with g := r.1, cpu := upd s.cpu i r.2 }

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
  { g := fun _ _ => 0, cpu := fun i => { pc := 0, id := i.val, l := fun _ => 0 },
    ctx := fun _ => { pc := 0, l := fun _ => 0 } }

/-! ### Contexts, checked

CPU 0 prepares thread 1 to start at position 3, switches to it saving
itself as thread 0, and lands at 3; its own continuation, position 2,
is in slot 0. -/
namespace CtxCheck
def prog : List Instr :=
  [ .ctxinit (.lit 1) 3,              -- 0
    .switch (.lit 0) (.lit 1),        -- 1
    .label "after-switch",            -- 2: thread 0 resumes here
    .label "thread-1-starts",         -- 3
    .switch (.lit 1) (.lit 0) ]       -- 4: back to thread 0
def s2 : Sys 1 := step prog (step prog (init 1) 0 0) 0 0
def s3 : Sys 1 := step prog (step prog s2 0 0) 0 0
example : (s2.cpu 0).pc = 3 ∧ (s2.ctx 0).pc = 2 := by decide
example : (s3.cpu 0).pc = 2 ∧ (s3.ctx 1).pc = 5 := by decide
end CtxCheck

/-! ### Early return, checked

A `ret` inside a `block` jumps to the block's end, past the rest of
the block, including out of a loop; a `ret` in the callee's block does
not leave the caller's. -/
namespace RetCheck
def callee : Stmt := .block (.seq (.assign "y" (.lit 1)) (.seq .ret (.assign "y" (.lit 2))))
def body : Stmt :=
  .block (.seq (.«while» .tt (.seq (.assign "x" (.lit 1)) .ret))
         (.assign "x" (.lit 2)))
def prog : List Instr := compile (.seq (.call "callee()" callee) body) 0
example : prog = [ .assign "y" (.lit 1), .jmp 3, .assign "y" (.lit 2),      -- callee: 0..2
                   .br .tt 7, .assign "x" (.lit 1), .jmp 8, .jmp 3,          -- loop: 3..6
                   .assign "x" (.lit 2) ] := by decide                       -- 7
def s3 : Sys 1 := step prog (step prog (step prog (init 1) 0 0) 0 0) 0 0
example : (s3.cpu 0).pc = 4 ∧ (s3.cpu 0).l "y" = 1 := by decide
def s6 : Sys 1 := step prog (step prog (step prog s3 0 0) 0 0) 0 0
example : (s6.cpu 0).pc = 8 ∧ (s6.cpu 0).l "x" = 1 := by decide
end RetCheck

end Model
