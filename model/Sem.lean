import model.Lang

/-!
# model/Sem.lean

Interleaving semantics for the flat form of `model/Lang.lean` on
`n` CPUs sharing memory.

Each CPU runs the same program and has its own locals and pc. A step
of the system is: an oracle names a CPU, that CPU executes the one
instruction at its pc. Shared memory changes only by the atomic
instructions, each in one step. This is sequential consistency over
atomic actions. The emitted C uses acquire/release atomics; that this
is enough for a given protocol is a per-module argument, stated where
the module's `Ctx` picks the orders.

What this model does *not* contain: preemption or migration (one
thread per CPU, forever), interrupts (a stub is modelled as a CPU of
its own when needed), and the memory hierarchy. Each module says what
it relies on beyond the model.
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

abbrev Store := String → Nat

def Expr.eval (l : Store) : Expr → Nat
  | .lit n   => n
  | .var x   => l x
  | .add a b => a.eval l + b.eval l

def Cond.eval (l : Store) : Cond → Bool
  | .tt     => true
  | .eq a b => a.eval l == b.eval l
  | .ne a b => a.eval l != b.eval l
  | .lt a b => decide (a.eval l < b.eval l)

structure Cpu where
  pc : Nat
  l  : Store

structure Sys (n : Nat) where
  g   : Store
  cpu : Fin n → Cpu

/-- One instruction on one CPU. -/
def execInstr (g : Store) (c : Cpu) : Instr → Store × Cpu
  | .assign x e     => (g, { pc := c.pc + 1, l := upd c.l x (e.eval c.l) })
  | .load x gv      => (g, { pc := c.pc + 1, l := upd c.l x (g gv) })
  | .store gv e     => (upd g gv (e.eval c.l), { c with pc := c.pc + 1 })
  | .fetchAdd x gv e =>
      (upd g gv (g gv + e.eval c.l), { pc := c.pc + 1, l := upd c.l x (g gv) })
  | .cas x gv a b   =>
      let old := g gv
      let g' := if old = a.eval c.l then upd g gv (b.eval c.l) else g
      (g', { pc := c.pc + 1, l := upd c.l x old })
  | .br cond ifFalse => (g, { c with pc := if cond.eval c.l then c.pc + 1 else ifFalse })
  | .jmp t          => (g, { c with pc := t })
  | .label _        => (g, { c with pc := c.pc + 1 })
  | .prim _         => (g, { c with pc := c.pc + 1 })

/-- CPU `i` takes one step. A CPU whose pc is off the end is halted
and the system is unchanged. -/
def step (prog : List Instr) (s : Sys n) (i : Fin n) : Sys n :=
  match prog[(s.cpu i).pc]? with
  | none => s
  | some ins =>
      let r := execInstr s.g (s.cpu i) ins
      { g := r.1, cpu := upd s.cpu i r.2 }

/-- Reachable from `init` by any interleaving. -/
inductive Reach (prog : List Instr) (init : Sys n) : Sys n → Prop
  | refl : Reach prog init init
  | next {s : Sys n} (i : Fin n) : Reach prog init s → Reach prog init (Model.step prog s i)

/-- The invariant method: a property true initially and preserved by
every step of every CPU holds in every reachable state. -/
theorem Reach.inv {prog : List Instr} {init : Sys n} {P : Sys n → Prop}
    (h0 : P init) (hs : ∀ s i, P s → P (Model.step prog s i)) :
    ∀ {s}, Reach prog init s → P s := by
  intro s h
  induction h with
  | refl => exact h0
  | next i _ ih => exact hs _ i ih

/-- The system in which every CPU starts at pc 0 with all state zero. -/
def init (n : Nat) : Sys n := { g := fun _ => 0, cpu := fun _ => { pc := 0, l := fun _ => 0 } }

end Model
