-- Copyright 2026 Pebblebed Management Company, LLC.
/-!
# arch/x86_64/hal/intr.lean

Interrupt enable and disable on x86_64: modelled, proved, and emitted.

This one file holds

1. a model of the hardware state the module touches (the IF flag),
2. a tiny imperative language, the C subset the module is written in,
3. the module itself, as terms of that language,
4. theorems about the module, against the model,
5. a printer that emits `intr.c` from the same terms the theorems are
   about.

The C in `intr.c` is this file's output. The correspondence between
the proofs and the C is not checked after the fact. It holds because
the proofs and the printer consume one object.

Trust boundary: the primitive statements `cli`, `sti` and `readIF` are
given meanings here by fiat. Their C spellings are in `intr_prims.h`,
and the hardware facts that justify them are listed in
`arch/x86_64/INVARIANTS.md`.
-/

set_option warningAsError true

namespace Hal.X86_64.Intr

/-! ## Machine state -/

/-- The part of the machine this module can observe or change.

* `IF` is the interrupt-enable flag.
* `pending` is whether an interrupt has arrived and not yet been
  delivered. Hardware latches interrupts that arrive while masked;
  they are delivered at the first opportunity after unmasking.
* `shadow` is the STI shadow: `sti` sets `IF` but delivery is
  suppressed until after the next instruction. This is what makes
  `sti; hlt` safe.
* `halted` is set by `hlt` with interrupts masked: nothing can wake
  the CPU again.
* `locals` are the bool-valued locals of the running C function.
* `intrs` counts interrupts delivered, so theorems can quantify over
  any interleaving of interrupts with the code.
* `waits` counts the times `hlt` actually slept waiting for an
  interrupt, as opposed to being woken by one already pending.
* `step` counts statements executed, so theorems can bound them. -/
structure Machine where
  IF      : Bool
  pending : Bool
  shadow  : Bool
  halted  : Bool
  locals  : String → Bool
  intrs   : Nat
  waits   : Nat
  step    : Nat

/-! ## The language

Just enough C to write this module: bool locals, a conditional, return,
and the three primitives. Every constructor prints as one C construct;
see `Stmt.toC` below. -/

inductive Expr where
  | var (x : String)
  | lit (b : Bool)

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | cli
  | sti
  /-- `hlt();` wait for an interrupt, or forever if masked. -/
  | hlt
  /-- `bool dst = read_IF();` -/
  | readIF (dst : String)
  /-- `if (c) { t } else { e }`; the else is omitted when `e` is `skip`. -/
  | ite (c : Expr) (t e : Stmt)
  | ret (e : Expr)

/-- A C function. All parameters are `bool`; the result is `bool` or
`void`. -/
structure Fn where
  name        : String
  params      : List String
  returnsBool : Bool
  body        : Stmt

/-! ## Semantics -/

def Expr.eval (m : Machine) : Expr → Bool
  | .var x => m.locals x
  | .lit b => b

/-- An interrupt oracle: whether an interrupt *arrives* before step
`n`. Arrival is the environment's choice; delivery is not. An arrived
interrupt is delivered at the first step boundary at which IF is set
and the STI shadow is not in effect. Theorems quantify over all
oracles, so they hold for every interleaving.

A handler runs with IF clear and returns by `iret`, which restores the
RFLAGS image it was given. So from this module's point of view a
delivered interrupt changes nothing but the count. That `iret`
restores IF, and that handlers leave the interrupted function's locals
alone, are Relies on the entry and exit code, stated in
`arch/x86_64/INVARIANTS.md`; they are not proved here. -/
abbrev Oracle := Nat → Bool

/-- Advance one step: an interrupt may arrive, then is delivered if it
can be. The shadow lasts exactly one step. -/
def tick (o : Oracle) (m : Machine) : Machine :=
  let pending := m.pending || o m.step
  let deliver := m.IF && pending && !m.shadow
  { m with step    := m.step + 1
           shadow  := false
           pending := if deliver then false else pending
           intrs   := if deliver then m.intrs + 1 else m.intrs }

/-- Result of running a statement: the machine, and `some v` if it
returned `v`. -/
abbrev Outcome := Machine × Option Bool

def exec (o : Oracle) : Stmt → Machine → Outcome
  | .skip, m => (m, none)
  | .seq a b, m =>
      match exec o a m with
      | (m', none) => exec o b m'
      | r          => r
  | .cli, m =>
      let m := tick o m
      ({ m with IF := false, shadow := false }, none)
  | .sti, m =>
      let m := tick o m
      ({ m with IF := true, shadow := true }, none)
  | .hlt, m =>
      let m := tick o m
      if !m.IF then
        ({ m with halted := true }, none)
      else if m.pending then
        -- an interrupt latched during the shadow wakes the halt at once
        ({ m with pending := false, intrs := m.intrs + 1 }, none)
      else
        -- sleep until the environment's next interrupt arrives
        ({ m with intrs := m.intrs + 1, waits := m.waits + 1 }, none)
  | .readIF x, m =>
      let m := tick o m
      ({ m with locals := fun y => if y = x then m.IF else m.locals y }, none)
  | .ite c t e, m =>
      let m := tick o m
      if c.eval m then exec o t m else exec o e m
  | .ret e, m =>
      let m := tick o m
      (m, some (e.eval m))

/-- Bind parameters to arguments by position; anything else reads as
`false` (an uninitialised local, which the language never reads before
writing, but the model must say something). -/
def bind : List String → List Bool → String → Bool
  | p :: ps, a :: as, x => if x = p then a else bind ps as x
  | _, _, _ => false

/-- Call `f` with `args`: a fresh frame, then the body. -/
def call (o : Oracle) (f : Fn) (args : List Bool) (m : Machine) : Outcome :=
  exec o f.body { m with locals := bind f.params args }

/-! ## The module -/

/-- `bool intr_disable(void)`: clear IF, return whether it was set. -/
def intr_disable : Fn where
  name        := "intr_disable"
  params      := []
  returnsBool := true
  body        := .seq (.readIF "was") (.seq .cli (.ret (.var "was")))

/-- `void intr_set(bool prev)`: make IF exactly `prev`. This is the
restore half of a critical section: `prev = intr_disable(); ...;
intr_set(prev);`. It is exact rather than monotone, so its
postcondition is an equation, `IF = prev`, whatever happened in
between. This matches what `popf` does for Linux's
`local_irq_restore`. -/
def intr_set : Fn where
  name        := "intr_set"
  params      := ["prev"]
  returnsBool := false
  body        := .ite (.var "prev") .sti .cli

/-- `bool intr_enabled(void)`. -/
def intr_enabled : Fn where
  name        := "intr_enabled"
  params      := []
  returnsBool := true
  body        := .seq (.readIF "f") (.ret (.var "f"))

/-- `void intr_wait(void)`: unmask and halt until an interrupt is
delivered; return with interrupts unmasked. The idle loop's wait. Its
correctness is the STI shadow: see `wait_no_window` below. -/
def intr_wait : Fn where
  name        := "intr_wait"
  params      := []
  returnsBool := false
  body        := .seq .sti .hlt

def module : List Fn := [intr_disable, intr_set, intr_enabled, intr_wait]

/-! ## Theorems

Each is stated for every starting machine `m` and every oracle `o`, so
it holds whatever interrupts arrive, whenever they arrive. -/

section
variable {o : Oracle} {m : Machine}

@[simp] theorem tick_IF     : (tick o m).IF     = m.IF       := by simp [tick]
@[simp] theorem tick_locals : (tick o m).locals = m.locals   := by simp [tick]
@[simp] theorem tick_halted : (tick o m).halted = m.halted   := by simp [tick]
@[simp] theorem tick_waits  : (tick o m).waits  = m.waits    := by simp [tick]
@[simp] theorem tick_step   : (tick o m).step   = m.step + 1 := by simp [tick]
@[simp] theorem tick_shadow : (tick o m).shadow = false      := by simp [tick]

/-- While masked, nothing is delivered: pending only accumulates. -/
@[simp] theorem tick_pending_masked (h : m.IF = false) :
    (tick o m).pending = (m.pending || o m.step) := by simp [tick, h]
@[simp] theorem tick_intrs_masked (h : m.IF = false) :
    (tick o m).intrs = m.intrs := by simp [tick, h]

end

/-- After `intr_disable`, interrupts are off. -/
theorem disable_clears (o : Oracle) (m : Machine) :
    (call o intr_disable [] m).1.IF = false := by
  simp [call, exec, intr_disable]

/-- `intr_disable` returns the flag as it was on entry, even if an
interrupt lands between the read and the `cli`. -/
theorem disable_returns_prev (o : Oracle) (m : Machine) :
    (call o intr_disable [] m).2 = some m.IF := by
  simp [call, exec, intr_disable, Expr.eval]

/-- `intr_set` makes the flag exactly its argument. -/
theorem set_exact (o : Oracle) (m : Machine) (p : Bool) :
    (call o intr_set [p] m).1.IF = p := by
  cases p <;> simp [call, exec, intr_set, Expr.eval, bind]

/-- Disable then set round-trips the flag. -/
theorem roundtrip (o : Oracle) (m m₁ : Machine) (prev : Bool)
    (h : call o intr_disable [] m = (m₁, some prev)) :
    (call o intr_set [prev] m₁).1.IF = m.IF := by
  have := disable_returns_prev o m
  rw [h] at this
  simp_all [set_exact]

/-- Called with interrupts already off, as in a hardware interrupt
handler, `intr_disable` reports off and the matching `intr_set` keeps
them off. -/
theorem disable_when_off (o : Oracle) (m : Machine) (h : m.IF = false) :
    (call o intr_disable [] m).2 = some false
      ∧ (call o intr_set [false] (call o intr_disable [] m).1).1.IF = false := by
  exact ⟨by rw [disable_returns_prev, h], set_exact o _ false⟩

/-! ### Idle is honest: `sti; hlt` has no window

The idle loop masks, checks for work, and if there is none waits with
`intr_wait`. A wakeup interrupt that arrives during the check is
latched (masked), and must wake the `hlt`, not be delivered before it
and leave the CPU asleep. The STI shadow guarantees this; the two
theorems after the first show that the model knows the difference. -/

/-- Starting masked with an interrupt pending, `intr_wait` is woken by
that interrupt immediately: it does not sleep, it delivers exactly
one interrupt, and it returns unmasked. -/
theorem wait_no_window (o : Oracle) (m : Machine)
    (hIF : m.IF = false) (hp : m.pending = true) :
    let r := (call o intr_wait [] m).1
    r.waits = m.waits ∧ r.intrs = m.intrs + 1 ∧ r.pending = false ∧ r.IF = true := by
  simp [call, exec, intr_wait, tick, hIF, hp]

/-- The same situation with an unmasking that took effect at once (no
shadow): the pending interrupt is delivered before the `hlt`, and the
`hlt` then sleeps waiting for another. That is the lost wakeup. -/
theorem window_without_shadow (o : Oracle) (m : Machine) (hp : m.pending = true) :
    (exec o .hlt { m with IF := true, shadow := false }).1.waits = m.waits + 1 := by
  simp [exec, tick, hp]

/-- `intr_wait` always returns with interrupts unmasked, whatever woke it. -/
theorem wait_returns_unmasked (o : Oracle) (m : Machine) :
    (call o intr_wait [] m).1.IF = true := by
  simp [call, exec, intr_wait] <;> split <;> simp

/-- `intr_wait` never halts the CPU for good. -/
theorem wait_never_halts (o : Oracle) (m : Machine) :
    (call o intr_wait [] m).1.halted = m.halted := by
  simp [call, exec, intr_wait] <;> split <;> simp

/-- `cli; hlt` halts for good. This is what panic and the end of
start_kernel rely on. -/
theorem cli_hlt_halts (o : Oracle) (m : Machine) :
    (exec o (.seq .cli .hlt) m).1.halted = true := by
  simp [exec, tick]

theorem wait_steps (o : Oracle) (m : Machine) :
    (call o intr_wait [] m).1.step = m.step + 2 := by
  simp [call, exec, intr_wait] <;> split <;> simp

/-! ### Nesting, to any depth

A well-bracketed program built from this module: ordinary work that
does not touch IF, and critical sections
`{ prev = intr_disable(); inner; intr_set(prev); }` nested however
deep. `work` stands for any C between the calls; the only thing known
about it is that it leaves IF alone, which is what it means for code to
be outside this module. -/
inductive Sec where
  | done
  | work (g : Machine → Machine) (hg : ∀ m, (g m).IF = m.IF) (rest : Sec)
  | section (inner rest : Sec)

/-- Run a bracketed program, calling the module's functions. -/
def Sec.run (o : Oracle) : Sec → Machine → Machine
  | .done, m => m
  | .work g _ rest, m => rest.run o (g m)
  | .section inner rest, m =>
      let r  := call o intr_disable [] m
      let m₂ := inner.run o r.1
      let m₃ := (call o intr_set [r.2.getD false] m₂).1
      rest.run o m₃

/-- The value of IF at the start of each piece of ordinary work. -/
def Sec.trace (o : Oracle) : Sec → Machine → List Bool
  | .done, _ => []
  | .work g _ rest, m => m.IF :: rest.trace o (g m)
  | .section inner rest, m =>
      let r  := call o intr_disable [] m
      let m₂ := inner.run o r.1
      let m₃ := (call o intr_set [r.2.getD false] m₂).1
      inner.trace o r.1 ++ rest.trace o m₃

/-- Balanced sections restore the flag, at any depth. -/
theorem Sec.run_IF (o : Oracle) (s : Sec) (m : Machine) :
    (s.run o m).IF = m.IF := by
  induction s generalizing m with
  | done => rfl
  | work g hg rest ih => simp [Sec.run, ih, hg]
  | «section» inner rest _ ih_rest =>
      simp [Sec.run, ih_rest, set_exact, disable_returns_prev]

/-- Starting with interrupts off, every piece of work in a bracketed
program runs with interrupts off. -/
theorem Sec.trace_off (o : Oracle) (s : Sec) (m : Machine) (h : m.IF = false) :
    ∀ b ∈ s.trace o m, b = false := by
  induction s generalizing m with
  | done => simp [Sec.trace]
  | work g hg rest ih =>
      simp only [Sec.trace, List.mem_cons]
      intro b hb
      rcases hb with rfl | hb
      · exact h
      · exact ih _ (by rw [hg]; exact h) b hb
  | «section» inner rest ih_in ih_rest =>
      simp only [Sec.trace, List.mem_append]
      intro b hb
      rcases hb with hb | hb
      · exact ih_in _ (disable_clears o m) b hb
      · exact ih_rest _ (by simp [set_exact, disable_returns_prev, h]) b hb

/-- The theorem that justifies nesting: inside a critical section,
however deeply further sections nest within it, every piece of
ordinary work runs with interrupts off. No assumption on the flag at
entry to the outer section. -/
theorem Sec.inside_off (o : Oracle) (inner : Sec) (m : Machine) :
    ∀ b ∈ inner.trace o (call o intr_disable [] m).1, b = false :=
  inner.trace_off o _ (disable_clears o m)

/-- `intr_enabled` reports the flag. -/
theorem enabled_reports (o : Oracle) (m : Machine) :
    (call o intr_enabled [] m).2 = some m.IF := by
  simp [call, exec, intr_enabled, Expr.eval]

/-- Each function executes a fixed, small number of statements. This is
the "kernel entries terminate" guarantee at its most trivial, and the
seed of an `INTR_OFF_MAX` accounting. -/
theorem disable_steps (o : Oracle) (m : Machine) :
    (call o intr_disable [] m).1.step = m.step + 3 := by
  simp [call, exec, intr_disable]

theorem set_steps (o : Oracle) (m : Machine) (p : Bool) :
    (call o intr_set [p] m).1.step = m.step + 2 := by
  cases p <;> simp [call, exec, intr_set, Expr.eval, bind]

/-! ### No escape hatches

A `sorry` anywhere beneath these theorems would appear as `sorryAx`
here and fail the build. `propext` and `Quot.sound` are Lean's
standard axioms. -/

/-- info: 'Hal.X86_64.Intr.Sec.run_IF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Sec.run_IF

/-- info: 'Hal.X86_64.Intr.Sec.inside_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Sec.inside_off

/-- info: 'Hal.X86_64.Intr.wait_no_window' depends on axioms: [propext] -/
#guard_msgs in #print axioms wait_no_window

/-! ## Emitting C

The printer is total and structural: one constructor, one construct. -/

def Expr.toC : Expr → String
  | .var x      => x
  | .lit true   => "true"
  | .lit false  => "false"

def Stmt.toC (ind : String) : Stmt → List String
  | .skip       => []
  | .seq a b    => a.toC ind ++ b.toC ind
  | .cli        => [ind ++ "cli();"]
  | .sti        => [ind ++ "sti();"]
  | .hlt        => [ind ++ "hlt();"]
  | .readIF x   => [ind ++ s!"bool {x} = read_IF();"]
  | .ite c t .skip =>
      [ind ++ s!"if ({c.toC}) \{"] ++ t.toC (ind ++ "    ") ++ [ind ++ "}"]
  | .ite c t e =>
      [ind ++ s!"if ({c.toC}) \{"] ++ t.toC (ind ++ "    ")
        ++ [ind ++ "} else {"] ++ e.toC (ind ++ "    ") ++ [ind ++ "}"]
  | .ret e      => [ind ++ s!"return {e.toC};"]

def Fn.signature (f : Fn) : String :=
  let ret := if f.returnsBool then "bool" else "void"
  let ps  := if f.params.isEmpty then "void"
             else ", ".intercalate (f.params.map (s!"bool {·}"))
  s!"{ret} {f.name}({ps})"

def Fn.toC (f : Fn) : String :=
  "\n".intercalate ([f.signature, "{"] ++ f.body.toC "    " ++ ["}"])

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/intr.lean by `lake build intr_gen`.
 * Do not edit. The Lean file holds the model, the proofs, and the
 * printer that produced this text.
 */
#include \"arch/x86_64/hal/intr_prims.h\"
#include \"arch/x86_64/hal/intr.h\"
"

def emit (fs : List Fn) : String :=
  header ++ "\n"
    ++ "\n".intercalate (fs.map (s!"{·.signature};")) ++ "\n\n"
    ++ "\n\n".intercalate (fs.map Fn.toC) ++ "\n"

end Hal.X86_64.Intr

def main : IO Unit := IO.print (Hal.X86_64.Intr.emit Hal.X86_64.Intr.module)
