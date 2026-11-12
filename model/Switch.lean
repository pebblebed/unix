-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.DRF
import model.Lag

/-!
# model/Switch.lean

The bridge from SC to x86-TSO (PLAN.md, "Memory model") for a program
that switches contexts with stores pending: the scheduler loop, which
records `prev`, `prevst` and `next` in its CPU's control block and
then calls `ctx_switch`. model/Lag.lean excludes a `switch` inside a
window. This module carries its theorem past one.

## What a switch does to the store buffer

Nothing, and the save is in it.

The buffer is the processor's, not the thread's. `ctx_switch`
(arch/x86_64/hal/ctx.S) is six pushes, a store of the stack pointer,
a load of another, six pops and a return: no locked instruction, no
MFENCE, nothing serializing. So the stores the outgoing thread made
before the switch are still pending after it, and the incoming thread,
running on that processor, reads them from the buffer like any later
instruction of one program (the loop's `sched_finish` loads the `prev`
its predecessor stored). And the save itself is plain stores: the
pushes onto the outgoing stack and the stack pointer in the thread
record sit in the same buffer, behind the stores made before them, and
no other processor sees them until they leave it.

model/TSO.lean's `stepT` has the first half (a switch leaves the
buffer alone) and not the second: there a switch writes the context
table at once, for everyone. Here the model is `stepF`: a buffer entry
is a store or a context save (`Ent`); `switch a b` appends the save
of `a` and resumes `b` as this CPU sees it, its own pending save of
`b` if it has one, else the table; `ctxinit` (ctx_stack_init's stores
to a fresh stack) appends a save too; a flush moves the oldest entry,
of either kind, to memory or to the table; a read-modify-write or a
fence drains both kinds in order. A thread's locals are its registers
and its stack; the stack's words were stored before the save, so they
are ahead of it in the buffer, and the save's entry stands for the
whole. For a program with no `switch` and no `ctxinit` this is
model/TSO.lean's machine, step for step and flush for flush
(`stepF_ofT`, `flushF_ofT`, `reachT_reachF`).

No fact about the hardware is used beyond the one the tree already
relies on (arch/x86_64/INVARIANTS.md, "Memory model": stores wait in a
per-CPU buffer, in order; a load sees its own CPU's buffer; locked
instructions and MFENCE drain it).

## The theorems

`Windows` is model/Lag.lean's with the context operations let in: `W`
holds every pc that makes an entry (a store, a `switch`, a `ctxinit`)
and is closed under the successors of its non-draining instructions,
and where a windowed `switch` resumes is a pc of `W` (`Stable.resume`,
a fact of the SC states: every context a switch loads resumes at the
loop's entry). `Stable` is model/Lag.lean's for the words a CPU may
plainly load inside a window, and the same four clauses for contexts
(`CStab`): the context a windowed `switch` loads is one no other CPU
saves or prepares meanwhile.

For every state `F` the machine reaches:

1. `switch_tso`: there is an SC-reachable state with `F`'s memory and
   `F`'s context table, in which a CPU with nothing pending is as in
   `F` and a CPU with entries pending is at the instruction of the
   oldest, from where its own steps, switches among them, perform
   exactly the pending entries and bring it to its state in `F`.
2. `switch_view`: `F.view`, with every buffer drained, saves
   included, is SC-reachable. So every SC theorem about pcs, locals,
   memory and contexts holds of the view, as model/Lag.lean's
   `lag_view` gives for a program without a switch.
3. `no_stale_load`: no CPU is at a `switch` that resumes a thread
   whose save is pending in another CPU's buffer. This is what makes
   the table a sound account of the stacks: on the machine a context
   resumed elsewhere is read from memory, and the save has left its
   CPU's buffer by then. Its hypothesis (`Excl`) is of the SC states:
   no CPU is about to resume a thread that another is about to save or
   prepare, the scheduler's ownership theorem.
4. `pending_save`: while a save is pending, the lagging SC state has
   its CPU at or before the instruction that made it, with nothing but
   non-draining instructions of a window between. So what the SC
   invariant says of memory there (the thread saved is RUNNING) is
   true of the machine's memory while the save is in the buffer: a
   store that publishes the thread (BLOCKED) is behind its save.

The simulation is of steps, not only of states (`LagInv.exec`,
`LagInv.flush`): the lagging state after a step or a flush of CPU `i`
is reached from the one before by SC steps of `i` alone (`StepsBy`),
none for a store or a local instruction with entries pending, one or
more at a flush or a drain. A count of SC steps, or a state carried
beside the program along its SC run, can be followed through it.

## Why it holds

As in model/Lag.lean the SC state lags: a CPU with entries pending has
not, there, executed the first of them. A switch with stores pending
extends the run, and the run continues in the resumed context: the SC
CPU is still the outgoing thread, before its first pending store, and
the SC table does not yet have the save. The flush of a save is the SC
`switch`. Another CPU that resumed the outgoing thread meanwhile would
read the table without the save, on the machine and in the SC state
alike; the simulation does not forbid it, the SC invariant does, which
is `no_stale_load`.

## What it does not cover

* A plain load, inside a window, of a word another CPU writes: as in
  model/Lag.lean. The wake list's link (model/Wait.lean) is such a
  load when its program has it in a window; the loop's does not (the
  drain's enqueue releases a lock, which drains, before the next link
  is read).
* An interrupt between two instructions of a window: a stub is a CPU
  of its own in this model (model/Sem.lean).
* One thread per CPU at a time, and the C compiler, as in
  model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model
namespace Switch

variable {n : Nat}

/-! ## The machine -/

/-- A buffer entry: a store, or a context save. -/
inductive Ent where
  | st (w : String) (i v : Nat)
  | sv (t : Nat) (cx : Ctxt)

/-- A store buffer, oldest first. -/
abbrev BufF := List Ent

/-- Memory and the context table. -/
abbrev Mem := Store × (Nat → Ctxt)

/-- An entry leaves the buffer. -/
def Ent.app (m : Mem) : Ent → Mem
  | .st w i v => (m.1.set w i v, m.2)
  | .sv t cx => (m.1, upd m.2 t cx)

/-- Memory and contexts with a buffer drained, oldest first: what the
buffer's own CPU sees. -/
def drain (m : Mem) (b : BufF) : Mem := b.foldl Ent.app m

@[simp] theorem drain_nil (m : Mem) : drain m [] = m := rfl
theorem drain_cons (m : Mem) (e : Ent) (b : BufF) : drain m (e :: b) = drain (e.app m) b := rfl
theorem drain_append (m : Mem) (a b : BufF) : drain m (a ++ b) = drain (drain m a) b := by
  simp [drain, List.foldl_append]

structure SysF (n : Nat) where
  g   : Store
  cpu : Fin n → Cpu
  buf : Fin n → BufF
  ctx : Nat → Ctxt

/-- Where a switch lands: thread `sa`'s continuation saved in `x`, the
CPU resumes thread `ld`'s. -/
def swTo (x : Nat → Ctxt) (c : Cpu) (sa ld : Expr) : Cpu :=
  { c with pc := (upd x (sa.eval c) ⟨c.pc + 1, c.l⟩ (ld.eval c)).pc,
           l := (upd x (sa.eval c) ⟨c.pc + 1, c.l⟩ (ld.eval c)).l }

/-- CPU `i` executes its next instruction. A store, a switch's save
and a prepared context go to the buffer; a load and a switch's resume
see the buffer over memory and the table; a read-modify-write or a
fence drains the buffer and acts on memory. -/
def stepF (prog : List Instr) (s : SysF n) (i : Fin n) (v : Nat) : SysF n :=
  match prog[(s.cpu i).pc]? with
  | none => s
  | some (.switch sa ld) =>
      { s with buf := upd s.buf i (s.buf i ++ [Ent.sv (sa.eval (s.cpu i)) ⟨(s.cpu i).pc + 1, (s.cpu i).l⟩]),
               cpu := upd s.cpu i (swTo (drain (s.g, s.ctx) (s.buf i)).2 (s.cpu i) sa ld) }
  | some (.ctxinit t pc0) =>
      { s with buf := upd s.buf i (s.buf i ++ [Ent.sv (t.eval (s.cpu i)) ⟨pc0, (s.cpu i).l⟩]),
               cpu := upd s.cpu i { s.cpu i with pc := (s.cpu i).pc + 1 } }
  | some (.store r e) =>
      { s with buf := upd s.buf i (s.buf i ++ [Ent.st r.name (r.eval (s.cpu i)) (e.eval (s.cpu i))]),
               cpu := upd s.cpu i { s.cpu i with pc := (s.cpu i).pc + 1 } }
  | some ins =>
      if ins.drains then
        { g := (execInstr (drain (s.g, s.ctx) (s.buf i)).1 (s.cpu i) v ins).1,
          ctx := (drain (s.g, s.ctx) (s.buf i)).2,
          buf := upd s.buf i [],
          cpu := upd s.cpu i (execInstr (drain (s.g, s.ctx) (s.buf i)).1 (s.cpu i) v ins).2 }
      else
        { s with cpu := upd s.cpu i (execInstr (drain (s.g, s.ctx) (s.buf i)).1 (s.cpu i) v ins).2 }

/-- The oldest entry of CPU `i`'s buffer becomes visible. -/
def flushF (s : SysF n) (i : Fin n) : SysF n :=
  match s.buf i with
  | []        => s
  | e :: rest => { s with g := (e.app (s.g, s.ctx)).1, ctx := (e.app (s.g, s.ctx)).2,
                          buf := upd s.buf i rest }

inductive ReachF (prog : List Instr) (init : SysF n) : SysF n → Prop
  | refl : ReachF prog init init
  | exec {s : SysF n} (i : Fin n) (v : Nat) : ReachF prog init s → ReachF prog init (stepF prog s i v)
  | flush {s : SysF n} (i : Fin n) : ReachF prog init s → ReachF prog init (flushF s i)

def initF (n : Nat) : SysF n :=
  { g := fun _ _ => 0, cpu := fun i => { pc := 0, id := i.val, l := fun _ => 0 },
    buf := fun _ => [], ctx := fun _ => { pc := 0, l := fun _ => 0 } }

/-- Every buffer drained, in CPU order. -/
def drainAllF (m : Mem) (buf : Fin n → BufF) : Mem :=
  (List.finRange n).foldl (fun m j => drain m (buf j)) m

/-- The SC state a machine state stands for: every buffer drained,
saves included. -/
def SysF.view (s : SysF n) : Sys n :=
  { g := (drainAllF (s.g, s.ctx) s.buf).1, cpu := s.cpu, ctx := (drainAllF (s.g, s.ctx) s.buf).2 }

/-! ## Instructions -/

/-- The instructions that put an entry in the buffer. -/
def enters : Instr → Bool
  | .store .. | .switch .. | .ctxinit .. => true
  | _ => false

/-- The thread whose context an instruction writes: a switch's save, a
prepared context. -/
def saves? : Instr → Option Expr
  | .switch sa _ => some sa
  | .ctxinit t _ => some t
  | _ => none

theorem exec_pc_mem (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ ins.nextPcs c.pc := by
  cases ins with
  | br cnd t => simp only [execInstr, Instr.nextPcs]; by_cases h : cnd.eval c = true <;> simp [h]
  | _ => simp [execInstr, Instr.nextPcs]

/-- The SC step of a switch. -/
theorem step_switch {prog : List Instr} (s : Sys n) (k : Fin n) (v : Nat) {sa ld : Expr}
    (hins : prog[(s.cpu k).pc]? = some (Instr.switch sa ld)) :
    step prog s k v =
      { s with ctx := upd s.ctx (sa.eval (s.cpu k)) ⟨(s.cpu k).pc + 1, (s.cpu k).l⟩,
               cpu := upd s.cpu k (swTo s.ctx (s.cpu k) sa ld) } := by
  unfold step
  rw [hins]
  rfl

/-- The SC step of a prepared context. -/
theorem step_ctxinit {prog : List Instr} (s : Sys n) (k : Fin n) (v : Nat) {t : Expr} {p : Nat}
    (hins : prog[(s.cpu k).pc]? = some (Instr.ctxinit t p)) :
    step prog s k v =
      { s with ctx := upd s.ctx (t.eval (s.cpu k)) ⟨p, (s.cpu k).l⟩,
               cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 } } := by
  unfold step
  rw [hins]

/-- A step changes the table only at the thread its instruction saves. -/
theorem step_ctx_frame {prog : List Instr} (s : Sys n) (k : Fin n) (v : Nat) {t : Nat}
    (ht : ∀ ins e, prog[(s.cpu k).pc]? = some ins → saves? ins = some e → t ≠ e.eval (s.cpu k)) :
    (step prog s k v).ctx t = s.ctx t := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · have : step prog s k v = s := by unfold step; rw [hins]
    rw [this]
  · cases ins with
    | switch sa ld =>
      rw [step_switch s k v hins]
      exact upd_ne _ _ _ _ (ht _ sa hins rfl)
    | ctxinit e p =>
      rw [step_ctxinit s k v hins]
      exact upd_ne _ _ _ _ (ht _ e hins rfl)
    | _ =>
      rw [step_exec prog s k v hins (fun a b h => nomatch h) (fun t p h => nomatch h)]

/-- A step of one CPU leaves the others' CPU states alone. -/
theorem step_cpu_other {prog : List Instr} (s : Sys n) (k j : Fin n) (v : Nat) (hj : j ≠ k) :
    (step prog s k v).cpu j = s.cpu j := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · have : step prog s k v = s := by unfold step; rw [hins]
    rw [this]
  · cases ins with
    | switch sa ld => rw [step_switch s k v hins]; exact upd_ne _ _ _ _ hj
    | ctxinit e p => rw [step_ctxinit s k v hins]; exact upd_ne _ _ _ _ hj
    | _ =>
      rw [step_exec prog s k v hins (fun a b h => nomatch h) (fun t p h => nomatch h)]
      exact upd_ne _ _ _ _ hj

/-- `s'` is reached from `s` by SC steps of CPU `i` alone. -/
inductive StepsBy (prog : List Instr) (i : Fin n) : Sys n → Sys n → Prop
  | refl (s : Sys n) : StepsBy prog i s s
  | cons {s s' : Sys n} (v : Nat) : StepsBy prog i (step prog s i v) s' → StepsBy prog i s s'

theorem StepsBy.snoc {prog : List Instr} {i : Fin n} {s s' : Sys n} (h : StepsBy prog i s s')
    (v : Nat) : StepsBy prog i s (step prog s' i v) := by
  induction h with
  | refl s => exact StepsBy.cons v (StepsBy.refl _)
  | cons v' _ ih => exact StepsBy.cons v' ih

theorem StepsBy.reach {prog : List Instr} {i : Fin n} {s0 s s' : Sys n} (h : StepsBy prog i s s')
    (hr : Reach prog s0 s) : Reach prog s0 s' := by
  induction h with
  | refl s => exact hr
  | cons v _ ih => exact ih (Reach.next i v hr)

/-- At least one SC step of CPU `i`, then more of its steps. -/
def Moves (prog : List Instr) (i : Fin n) (s s' : Sys n) : Prop :=
  ∃ v, StepsBy prog i (step prog s i v) s'

theorem Moves.steps {prog : List Instr} {i : Fin n} {s s' : Sys n} (h : Moves prog i s s') :
    StepsBy prog i s s' := by
  obtain ⟨v, h⟩ := h; exact StepsBy.cons v h

theorem StepsBy.snoc_moves {prog : List Instr} {i : Fin n} {s s' : Sys n} (h : StepsBy prog i s s')
    (v : Nat) : Moves prog i s (step prog s' i v) := by
  induction h with
  | refl s => exact ⟨v, StepsBy.refl _⟩
  | cons v' h _ => exact ⟨v', h.snoc v⟩

/-! ## The hypotheses -/

/-- The windows: every pc that makes an entry is in `W`, and `W` is
closed under the successors of its non-draining instructions, a
`switch` aside, whose successor is the resumed context's. -/
structure Windows (prog : List Instr) (W : Nat → Prop) : Prop where
  enter : ∀ (pc : Nat) ins, prog[pc]? = some ins → enters ins = true → W pc
  closed : ∀ (pc : Nat) ins, prog[pc]? = some ins → W pc → ins.drains = false →
    (∀ a b, ins ≠ Instr.switch a b) → ∀ pc' ∈ ins.nextPcs pc, W pc'

/-- What a CPU may read inside a window: the words `Stab` it may
plainly load and the contexts `CStab` it may resume, neither written
by another CPU meanwhile. -/
structure Stable {n : Nat} (prog : List Instr) (W : Nat → Prop)
    (Stab : Sys n → Fin n → String → Nat → Prop) (CStab : Sys n → Fin n → Nat → Prop) : Prop where
  /-- A switch resumes at a pc of `W`. -/
  resume : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) (v : Nat) sa ld,
    prog[(s.cpu k).pc]? = some (Instr.switch sa ld) → W ((step prog s k v).cpu k).pc
  load : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) x r,
    prog[(s.cpu k).pc]? = some (Instr.load x r) → W (s.cpu k).pc →
    Stab s k r.name (r.eval (s.cpu k))
  own : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) (v : Nat) ins,
    prog[(s.cpu k).pc]? = some ins → W (s.cpu k).pc → ins.drains = false →
    ∀ w x, Stab (step prog s k v) k w x → Stab s k w x
  other : ∀ s : Sys n, Reach prog (init n) s → ∀ (k j : Fin n) (v : Nat), j ≠ k →
    ∀ w x, Stab s j w x → Stab (step prog s k v) j w x
  apart : ∀ s : Sys n, Reach prog (init n) s → ∀ i j : Fin n, i ≠ j → ∀ ins r,
    prog[(s.cpu i).pc]? = some ins → ins.wref? = some r →
    ¬ Stab s j r.name (r.eval (s.cpu i))
  /-- The context a switch resumes is one of `CStab`. -/
  cload : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) sa ld,
    prog[(s.cpu k).pc]? = some (Instr.switch sa ld) → CStab s k (ld.eval (s.cpu k))
  cown : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) (v : Nat) ins,
    prog[(s.cpu k).pc]? = some ins → W (s.cpu k).pc → ins.drains = false →
    ∀ t, CStab (step prog s k v) k t → CStab s k t
  cother : ∀ s : Sys n, Reach prog (init n) s → ∀ (k j : Fin n) (v : Nat), j ≠ k →
    ∀ t, CStab s j t → CStab (step prog s k v) j t
  capart : ∀ s : Sys n, Reach prog (init n) s → ∀ i j : Fin n, i ≠ j → ∀ ins e,
    prog[(s.cpu i).pc]? = some ins → saves? ins = some e → ¬ CStab s j (e.eval (s.cpu i))

/-! ## Runs

`Run prog W g x c b c'`: from the CPU state `c` on memory `g` and
contexts `x`, the CPU's own instructions, all at pcs of `W` and none
draining, make exactly the entries `b`, in order, and end at `c'`.
After a switch the run goes on in the resumed context. -/

inductive Run (prog : List Instr) (W : Nat → Prop) :
    Store → (Nat → Ctxt) → Cpu → BufF → Cpu → Prop
  | done (g : Store) (x : Nat → Ctxt) (c : Cpu) : Run prog W g x c [] c
  | loc {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF} (v : Nat) (ins : Instr) :
      W c.pc → prog[c.pc]? = some ins → ins.isLocal = true →
      Run prog W g x (execInstr g c v ins).2 b c' → Run prog W g x c b c'
  | st {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF} (r : Ref) (e : Expr) :
      W c.pc → prog[c.pc]? = some (Instr.store r e) →
      Run prog W (g.set r.name (r.eval c) (e.eval c)) x { c with pc := c.pc + 1 } b c' →
      Run prog W g x c (Ent.st r.name (r.eval c) (e.eval c) :: b) c'
  | sw {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF} (sa ld : Expr) :
      W c.pc → prog[c.pc]? = some (Instr.switch sa ld) →
      Run prog W g (upd x (sa.eval c) ⟨c.pc + 1, c.l⟩) (swTo x c sa ld) b c' →
      Run prog W g x c (Ent.sv (sa.eval c) ⟨c.pc + 1, c.l⟩ :: b) c'
  | ci {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF} (t : Expr) (p : Nat) :
      W c.pc → prog[c.pc]? = some (Instr.ctxinit t p) →
      Run prog W g (upd x (t.eval c) ⟨p, c.l⟩) { c with pc := c.pc + 1 } b c' →
      Run prog W g x c (Ent.sv (t.eval c) ⟨p, c.l⟩ :: b) c'

section run
variable {prog : List Instr} {W : Nat → Prop}

/-- A run extended by one local instruction at its end. Its load reads
memory with the run's stores applied. -/
theorem Run.snoc_loc {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF}
    (h : Run prog W g x c b c') (v : Nat) (ins : Instr)
    (hW : W c'.pc) (hins : prog[c'.pc]? = some ins) (hl : ins.isLocal = true) :
    Run prog W g x c b (execInstr (drain (g, x) b).1 c' v ins).2 := by
  induction h with
  | done g x c => exact Run.loc v ins hW hins hl (Run.done _ _ _)
  | loc v' ins' hW' hins' hl' _ ih => exact Run.loc v' ins' hW' hins' hl' (ih hW hins)
  | st r e hW' hins' _ ih => exact Run.st r e hW' hins' (ih hW hins)
  | sw sa ld hW' hins' _ ih => exact Run.sw sa ld hW' hins' (ih hW hins)
  | ci t p hW' hins' _ ih => exact Run.ci t p hW' hins' (ih hW hins)

/-- A run extended by one store at its end. -/
theorem Run.snoc_st {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF}
    (h : Run prog W g x c b c') (r : Ref) (e : Expr)
    (hW : W c'.pc) (hins : prog[c'.pc]? = some (Instr.store r e)) :
    Run prog W g x c (b ++ [Ent.st r.name (r.eval c') (e.eval c')]) { c' with pc := c'.pc + 1 } := by
  induction h with
  | done g x c => exact Run.st r e hW hins (Run.done _ _ _)
  | loc v' ins' hW' hins' hl' _ ih => exact Run.loc v' ins' hW' hins' hl' (ih hW hins)
  | st r' e' hW' hins' _ ih => exact Run.st r' e' hW' hins' (ih hW hins)
  | sw sa ld hW' hins' _ ih => exact Run.sw sa ld hW' hins' (ih hW hins)
  | ci t p hW' hins' _ ih => exact Run.ci t p hW' hins' (ih hW hins)

/-- A run extended by one switch at its end: it resumes what the run's
own saves and the table say. -/
theorem Run.snoc_sw {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF}
    (h : Run prog W g x c b c') (sa ld : Expr)
    (hW : W c'.pc) (hins : prog[c'.pc]? = some (Instr.switch sa ld)) :
    Run prog W g x c (b ++ [Ent.sv (sa.eval c') ⟨c'.pc + 1, c'.l⟩])
      (swTo (drain (g, x) b).2 c' sa ld) := by
  induction h with
  | done g x c => exact Run.sw sa ld hW hins (Run.done _ _ _)
  | loc v' ins' hW' hins' hl' _ ih => exact Run.loc v' ins' hW' hins' hl' (ih hW hins)
  | st r' e' hW' hins' _ ih => exact Run.st r' e' hW' hins' (ih hW hins)
  | sw sa' ld' hW' hins' _ ih => exact Run.sw sa' ld' hW' hins' (ih hW hins)
  | ci t p hW' hins' _ ih => exact Run.ci t p hW' hins' (ih hW hins)

/-- A run extended by one prepared context at its end. -/
theorem Run.snoc_ci {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF}
    (h : Run prog W g x c b c') (t : Expr) (p : Nat)
    (hW : W c'.pc) (hins : prog[c'.pc]? = some (Instr.ctxinit t p)) :
    Run prog W g x c (b ++ [Ent.sv (t.eval c') ⟨p, c'.l⟩]) { c' with pc := c'.pc + 1 } := by
  induction h with
  | done g x c => exact Run.ci t p hW hins (Run.done _ _ _)
  | loc v' ins' hW' hins' hl' _ ih => exact Run.loc v' ins' hW' hins' hl' (ih hW hins)
  | st r' e' hW' hins' _ ih => exact Run.st r' e' hW' hins' (ih hW hins)
  | sw sa' ld' hW' hins' _ ih => exact Run.sw sa' ld' hW' hins' (ih hW hins)
  | ci t' p' hW' hins' _ ih => exact Run.ci t' p' hW' hins' (ih hW hins)

/-- The save of an entry of a run is made by an instruction the run
reaches: a prefix of the run ends at a switch or a prepared context
that names the thread. -/
theorem Run.split {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF}
    (h : Run prog W g x c b c') {t : Nat} {cx : Ctxt} (hm : Ent.sv t cx ∈ b) :
    ∃ b1 cm ins e, Run prog W g x c b1 cm ∧ prog[cm.pc]? = some ins ∧ saves? ins = some e ∧
      e.eval cm = t := by
  induction h with
  | done g x c => simp at hm
  | loc v' ins' hW' hins' hl' _ ih =>
    obtain ⟨b1, cm, ins, e, hr, hi, hs, he⟩ := ih hm
    exact ⟨b1, cm, ins, e, Run.loc v' ins' hW' hins' hl' hr, hi, hs, he⟩
  | st r' e' hW' hins' _ ih =>
    rcases List.mem_cons.1 hm with h0 | h0
    · cases h0
    · obtain ⟨b1, cm, ins, e, hr, hi, hs, he⟩ := ih h0
      exact ⟨_, cm, ins, e, Run.st r' e' hW' hins' hr, hi, hs, he⟩
  | @sw g x c c' b sa ld hW' hins' _ ih =>
    rcases List.mem_cons.1 hm with h0 | h0
    · cases h0
      exact ⟨[], c, _, sa, Run.done _ _ _, hins', rfl, rfl⟩
    · obtain ⟨b1, cm, ins, e, hr, hi, hs, he⟩ := ih h0
      exact ⟨_, cm, ins, e, Run.sw sa ld hW' hins' hr, hi, hs, he⟩
  | @ci g x c c' b t' p' hW' hins' _ ih =>
    rcases List.mem_cons.1 hm with h0 | h0
    · cases h0
      exact ⟨[], c, _, t', Run.done _ _ _, hins', rfl, rfl⟩
    · obtain ⟨b1, cm, ins, e, hr, hi, hs, he⟩ := ih h0
      exact ⟨_, cm, ins, e, Run.ci t' p' hW' hins' hr, hi, hs, he⟩

end run

/-! ## A run against the system -/

section sys
variable {prog : List Instr} {W : Nat → Prop}
  {Stab : Sys n → Fin n → String → Nat → Prop} {CStab : Sys n → Fin n → Nat → Prop}

/-- A run survives a change of memory outside its CPU's stable words
and of the table outside its stable contexts. -/
theorem Run.frame (hS : Stable prog W Stab CStab) {g : Store} {x : Nat → Ctxt} {c c' : Cpu}
    {b : BufF} (h : Run prog W g x c b c') :
    ∀ (s : Sys n) (k : Fin n), Reach prog (init n) s → s.cpu k = c → s.g = g → s.ctx = x →
      ∀ (g' : Store) (x' : Nat → Ctxt), (∀ w i, Stab s k w i → g w i = g' w i) →
        (∀ t, CStab s k t → x t = x' t) → Run prog W g' x' c b c' := by
  induction h with
  | done g x c => intro s k _ _ _ _ g' x' _ _; exact Run.done _ _ _
  | @loc g x c c' b v ins hW hins hl _ ih =>
    intro s k hr hc hg hx g' x' hag hax
    subst hc; subst hg; subst hx
    have hstep := step_local (prog := prog) s k v hins hl
    have hr' : Reach prog (init n) (step prog s k v) := Reach.next k v hr
    have hcong : (execInstr s.g (s.cpu k) v ins).2 = (execInstr g' (s.cpu k) v ins).2 :=
      execInstr_local_congr hl _ _ _ _ (fun y r hy => by
        subst hy
        exact hag _ _ (hS.load s hr k y r hins hW))
    refine Run.loc v ins hW hins hl ?_
    rw [← hcong]
    refine ih (step prog s k v) k hr' (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep]) g' x'
      (fun w i hst => ?_) (fun t hst => ?_)
    · exact hag w i (hS.own s hr k v ins hins hW (Instr.isLocal_drains hl) w i hst)
    · exact hax t (hS.cown s hr k v ins hins hW (Instr.isLocal_drains hl) t hst)
  | @st g x c c' b r e hW hins _ ih =>
    intro s k hr hc hg hx g' x' hag hax
    subst hc; subst hg; subst hx
    have hstep := step_store (prog := prog) s k 0 hins
    have hr' : Reach prog (init n) (step prog s k 0) := Reach.next k 0 hr
    refine Run.st r e hW hins ?_
    refine ih (step prog s k 0) k hr' (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep]) _ x'
      (fun w i hst => ?_) (fun t hst => ?_)
    · have := hag w i (hS.own s hr k 0 _ hins hW rfl w i hst)
      simp only [Store.set_def, this]
    · exact hax t (hS.cown s hr k 0 _ hins hW rfl t hst)
  | @sw g x c c' b sa ld hW hins _ ih =>
    intro s k hr hc hg hx g' x' hag hax
    subst hc; subst hg; subst hx
    have hstep := step_switch (prog := prog) s k 0 hins
    have hr' : Reach prog (init n) (step prog s k 0) := Reach.next k 0 hr
    have hld : s.ctx (ld.eval (s.cpu k)) = x' (ld.eval (s.cpu k)) := hax _ (hS.cload s hr k sa ld hins)
    have hto : swTo s.ctx (s.cpu k) sa ld = swTo x' (s.cpu k) sa ld := by
      unfold swTo
      simp only [upd_apply, hld]
    refine Run.sw sa ld hW hins ?_
    rw [← hto]
    refine ih (step prog s k 0) k hr' (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep]) g' _
      (fun w i hst => ?_) (fun t hst => ?_)
    · exact hag w i (hS.own s hr k 0 _ hins hW rfl w i hst)
    · have := hax t (hS.cown s hr k 0 _ hins hW rfl t hst)
      simp only [upd_apply, this]
  | @ci g x c c' b t p hW hins _ ih =>
    intro s k hr hc hg hx g' x' hag hax
    subst hc; subst hg; subst hx
    have hstep := step_ctxinit (prog := prog) s k 0 hins
    have hr' : Reach prog (init n) (step prog s k 0) := Reach.next k 0 hr
    refine Run.ci t p hW hins ?_
    refine ih (step prog s k 0) k hr' (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep]) g' _
      (fun w i hst => ?_) (fun t' hst => ?_)
    · exact hag w i (hS.own s hr k 0 _ hins hW rfl w i hst)
    · have := hax t' (hS.cown s hr k 0 _ hins hW rfl t' hst)
      simp only [upd_apply, this]

/-- A step of another CPU keeps a run: what it writes is no stable word
and no stable context of the run's CPU. -/
theorem Run.other (hS : Stable prog W Stab CStab) {s : Sys n} (hr : Reach prog (init n) s)
    {i j : Fin n} (hij : i ≠ j) (v : Nat) {b : BufF} {c' : Cpu}
    (h : Run prog W s.g s.ctx (s.cpu j) b c') :
    Run prog W (step prog s i v).g (step prog s i v).ctx (s.cpu j) b c' := by
  refine h.frame hS s j hr rfl rfl rfl _ _ (fun w x hst => ?_) (fun t hst => ?_)
  · rcases hins : prog[(s.cpu i).pc]? with _ | ins
    · have : step prog s i v = s := by unfold step; rw [hins]
      rw [this]
    · refine (step_g_frame prog s i v hins (fun r hrf hwx => ?_)).symm
      have := hS.apart s hr i j hij ins r hins hrf
      rw [← hwx.1, ← hwx.2] at this
      exact this hst
  · refine (step_ctx_frame s i v (fun ins e hins hsv hte => ?_)).symm
    have := hS.capart s hr i j hij ins e hins hsv
    rw [← hte] at this
    exact this hst

/-- Replaying a run: CPU `i`'s own SC steps make its entries and bring
it to the run's end; the other CPUs are where they were, and their
runs survive. -/
theorem Run.replay (hS : Stable prog W Stab CStab) {g : Store} {x : Nat → Ctxt} {c c' : Cpu}
    {b : BufF} (h : Run prog W g x c b c') :
    ∀ (s : Sys n) (i : Fin n), Reach prog (init n) s → s.cpu i = c → s.g = g → s.ctx = x →
      ∃ s' : Sys n, Reach prog (init n) s' ∧ s'.g = (drain (g, x) b).1 ∧
        s'.ctx = (drain (g, x) b).2 ∧ s'.cpu i = c' ∧
        (∀ j, j ≠ i → s'.cpu j = s.cpu j) ∧
        (∀ j, j ≠ i → ∀ bj cj, Run prog W s.g s.ctx (s.cpu j) bj cj →
          Run prog W s'.g s'.ctx (s.cpu j) bj cj) ∧ StepsBy prog i s s' := by
  induction h with
  | done g x c =>
    intro s i hr hc hg hx
    exact ⟨s, hr, hg, hx, hc, fun _ _ => rfl, fun _ _ _ _ h => h, StepsBy.refl s⟩
  | @loc g x c c' b v ins hW hins hl _ ih =>
    intro s i hr hc hg hx
    subst hc; subst hg; subst hx
    have hstep := step_local (prog := prog) s i v hins hl
    obtain ⟨s', hr', hg', hx', hc', ho, hrun, hsb⟩ :=
      ih (step prog s i v) i (Reach.next i v hr) (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep])
    refine ⟨s', hr', hg', hx', hc', fun j hj => ?_, fun j hj bj cj hj' => ?_, StepsBy.cons v hsb⟩
    · rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
    · have h1 := hrun j hj bj cj
      rw [hstep] at h1
      simp only [upd_ne _ _ _ _ hj] at h1
      exact h1 hj'
  | @st g x c c' b r e hW hins _ ih =>
    intro s i hr hc hg hx
    subst hc; subst hg; subst hx
    have hstep := step_store (prog := prog) s i 0 hins
    obtain ⟨s', hr', hg', hx', hc', ho, hrun, hsb⟩ :=
      ih (step prog s i 0) i (Reach.next i 0 hr) (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep])
    refine ⟨s', hr', hg', hx', hc', fun j hj => ?_, fun j hj bj cj hj' => ?_, StepsBy.cons 0 hsb⟩
    · rw [ho j hj]; exact step_cpu_other s i j 0 hj
    · have h0 := Run.other hS hr (Ne.symm hj) 0 hj'
      have h1 := hrun j hj bj cj
      rw [step_cpu_other s i j 0 hj] at h1
      exact h1 h0
  | @sw g x c c' b sa ld hW hins _ ih =>
    intro s i hr hc hg hx
    subst hc; subst hg; subst hx
    have hstep := step_switch (prog := prog) s i 0 hins
    obtain ⟨s', hr', hg', hx', hc', ho, hrun, hsb⟩ :=
      ih (step prog s i 0) i (Reach.next i 0 hr) (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep])
    refine ⟨s', hr', hg', hx', hc', fun j hj => ?_, fun j hj bj cj hj' => ?_, StepsBy.cons 0 hsb⟩
    · rw [ho j hj]; exact step_cpu_other s i j 0 hj
    · have h0 := Run.other hS hr (Ne.symm hj) 0 hj'
      have h1 := hrun j hj bj cj
      rw [step_cpu_other s i j 0 hj] at h1
      exact h1 h0
  | @ci g x c c' b t p hW hins _ ih =>
    intro s i hr hc hg hx
    subst hc; subst hg; subst hx
    have hstep := step_ctxinit (prog := prog) s i 0 hins
    obtain ⟨s', hr', hg', hx', hc', ho, hrun, hsb⟩ :=
      ih (step prog s i 0) i (Reach.next i 0 hr) (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep])
    refine ⟨s', hr', hg', hx', hc', fun j hj => ?_, fun j hj bj cj hj' => ?_, StepsBy.cons 0 hsb⟩
    · rw [ho j hj]; exact step_cpu_other s i j 0 hj
    · have h0 := Run.other hS hr (Ne.symm hj) 0 hj'
      have h1 := hrun j hj bj cj
      rw [step_cpu_other s i j 0 hj] at h1
      exact h1 h0

/-- Replaying a run with a property carried back along it: what holds
of the CPU at the run's end, and is kept by going back over a
non-draining instruction of a window, held at its start. For a client
that asks where a pending entry was made from. -/
theorem Run.replay_back {Q : Sys n → Fin n → Prop}
    (hQ : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) (v : Nat) ins,
      prog[(s.cpu k).pc]? = some ins → W (s.cpu k).pc → ins.drains = false →
      Q (step prog s k v) k → Q s k)
    {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF} (h : Run prog W g x c b c') :
    ∀ (s : Sys n) (i : Fin n), Reach prog (init n) s → s.cpu i = c → s.g = g → s.ctx = x →
      ∃ s' : Sys n, Reach prog (init n) s' ∧ s'.cpu i = c' ∧ (Q s' i → Q s i) := by
  induction h with
  | done g x c =>
    intro s i hr hc _ _
    exact ⟨s, hr, hc, id⟩
  | @loc g x c c' b v ins hW hins hl _ ih =>
    intro s i hr hc hg hx
    subst hc; subst hg; subst hx
    have hstep := step_local (prog := prog) s i v hins hl
    obtain ⟨s', hr', hc', hq⟩ :=
      ih (step prog s i v) i (Reach.next i v hr) (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep])
    exact ⟨s', hr', hc', fun h => hQ s hr i v ins hins hW (Instr.isLocal_drains hl) (hq h)⟩
  | @st g x c c' b r e hW hins _ ih =>
    intro s i hr hc hg hx
    subst hc; subst hg; subst hx
    have hstep := step_store (prog := prog) s i 0 hins
    obtain ⟨s', hr', hc', hq⟩ :=
      ih (step prog s i 0) i (Reach.next i 0 hr) (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep])
    exact ⟨s', hr', hc', fun h => hQ s hr i 0 _ hins hW rfl (hq h)⟩
  | @sw g x c c' b sa ld hW hins _ ih =>
    intro s i hr hc hg hx
    subst hc; subst hg; subst hx
    have hstep := step_switch (prog := prog) s i 0 hins
    obtain ⟨s', hr', hc', hq⟩ :=
      ih (step prog s i 0) i (Reach.next i 0 hr) (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep])
    exact ⟨s', hr', hc', fun h => hQ s hr i 0 _ hins hW rfl (hq h)⟩
  | @ci g x c c' b t p hW hins _ ih =>
    intro s i hr hc hg hx
    subst hc; subst hg; subst hx
    have hstep := step_ctxinit (prog := prog) s i 0 hins
    obtain ⟨s', hr', hc', hq⟩ :=
      ih (step prog s i 0) i (Reach.next i 0 hr) (by rw [hstep]; simp) (by rw [hstep]) (by rw [hstep])
    exact ⟨s', hr', hc', fun h => hQ s hr i 0 _ hins hW rfl (hq h)⟩

/-! ## The lagging state -/

/-- CPU `j` of the SC state against CPU `j` of the machine: with
nothing pending they are the same; with entries pending the SC CPU is
at the oldest one's instruction, a run from there makes the pending
entries and ends at the machine's CPU, which is in a window. -/
def Lagged (prog : List Instr) (W : Nat → Prop) (g : Store) (x : Nat → Ctxt) (c : Cpu) (b : BufF)
    (c' : Cpu) : Prop :=
  (b = [] ∧ c = c') ∨
  (b ≠ [] ∧ Run prog W g x c b c' ∧ (∃ ins, prog[c.pc]? = some ins ∧ enters ins = true) ∧ W c'.pc)

/-- Either way there is a run. -/
theorem Lagged.run {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF}
    (h : Lagged prog W g x c b c') : Run prog W g x c b c' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨-, h, -, -⟩
  · exact Run.done _ _ _
  · exact h

theorem Lagged.mono {g g' : Store} {x x' : Nat → Ctxt} {c c' : Cpu} {b : BufF}
    (h : Lagged prog W g x c b c')
    (hrun : Run prog W g x c b c' → Run prog W g' x' c b c') : Lagged prog W g' x' c b c' := by
  rcases h with h | ⟨hb, hr, hst, hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨hb, hrun hr, hst, hw⟩

/-- After the oldest entry has been made, the SC CPU advances over the
local instructions to the next pending entry, or to the end. -/
theorem Run.advance {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : BufF}
    (h : Run prog W g x c b c') (hWe : W c'.pc) :
    ∀ (s : Sys n) (i : Fin n), Reach prog (init n) s → s.cpu i = c → s.g = g → s.ctx = x →
      ∃ s' : Sys n, Reach prog (init n) s' ∧ s'.g = g ∧ s'.ctx = x ∧
        (∀ j, j ≠ i → s'.cpu j = s.cpu j) ∧ Lagged prog W g x (s'.cpu i) b c' ∧
        StepsBy prog i s s' := by
  induction h with
  | done g x c =>
    intro s i hr hc hg hx
    exact ⟨s, hr, hg, hx, fun _ _ => rfl, Or.inl ⟨rfl, hc⟩, StepsBy.refl s⟩
  | @loc g x c c' b v ins hW hins hl _ ih =>
    intro s i hr hc hg hx
    subst hc; subst hg; subst hx
    have hstep := step_local (prog := prog) s i v hins hl
    obtain ⟨s', hr', hg', hx', ho, hlag, hsb⟩ :=
      ih hWe (step prog s i v) i (Reach.next i v hr) (by rw [hstep]; simp) (by rw [hstep])
        (by rw [hstep])
    refine ⟨s', hr', hg', hx', fun j hj => ?_, hlag, StepsBy.cons v hsb⟩
    rw [ho j hj, hstep]; simp [upd_ne _ _ _ _ hj]
  | @st g x c c' b r e hW hins hrun _ =>
    intro s i hr hc hg hx
    refine ⟨s, hr, hg, hx, fun _ _ => rfl,
      Or.inr ⟨by simp, ?_, ⟨_, by rw [hc]; exact hins, rfl⟩, hWe⟩, StepsBy.refl s⟩
    rw [hc]
    exact Run.st r e hW hins hrun
  | @sw g x c c' b sa ld hW hins hrun _ =>
    intro s i hr hc hg hx
    refine ⟨s, hr, hg, hx, fun _ _ => rfl,
      Or.inr ⟨by simp, ?_, ⟨_, by rw [hc]; exact hins, rfl⟩, hWe⟩, StepsBy.refl s⟩
    rw [hc]
    exact Run.sw sa ld hW hins hrun
  | @ci g x c c' b t p hW hins hrun _ =>
    intro s i hr hc hg hx
    refine ⟨s, hr, hg, hx, fun _ _ => rfl,
      Or.inr ⟨by simp, ?_, ⟨_, by rw [hc]; exact hins, rfl⟩, hWe⟩, StepsBy.refl s⟩
    rw [hc]
    exact Run.ci t p hW hins hrun

/-- The oldest entry of a run is one SC step of its CPU. -/
theorem Run.uncons {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {e : Ent} {rest : BufF}
    (h : Run prog W g x c (e :: rest) c') (hen : ∃ ins, prog[c.pc]? = some ins ∧ enters ins = true)
    (s : Sys n) (i : Fin n) (hc : s.cpu i = c) (hg : s.g = g) (hx : s.ctx = x) :
    (step prog s i 0).g = (e.app (g, x)).1 ∧ (step prog s i 0).ctx = (e.app (g, x)).2 ∧
    Run prog W (e.app (g, x)).1 (e.app (g, x)).2 ((step prog s i 0).cpu i) rest c' := by
  obtain ⟨ins0, hins0, hen0⟩ := hen
  subst hc; subst hg; subst hx
  cases h with
  | loc v ins hW hins hl _ =>
    rw [hins0] at hins; cases hins
    cases ins0 <;> simp [enters, Instr.isLocal] at hen0 hl
  | st r e' hW hins hr =>
    rw [step_store s i 0 hins]
    exact ⟨rfl, rfl, by simpa [Ent.app] using hr⟩
  | sw sa ld hW hins hr =>
    rw [step_switch s i 0 hins]
    exact ⟨rfl, rfl, by simpa [Ent.app] using hr⟩
  | ci t p hW hins hr =>
    rw [step_ctxinit s i 0 hins]
    exact ⟨rfl, rfl, by simpa [Ent.app] using hr⟩

/-- The simulation's invariant: `s` is the lagging SC state of `F`. -/
structure LagInv (prog : List Instr) (W : Nat → Prop) (F : SysF n) (s : Sys n) : Prop where
  reach : Reach prog (init n) s
  g : s.g = F.g
  ctx : s.ctx = F.ctx
  cpu : ∀ j, Lagged prog W F.g F.ctx (s.cpu j) (F.buf j) (F.cpu j)

/-- A flush is the SC step of the oldest entry, and the advance after
it. -/
theorem LagInv.flush_moves (hS : Stable prog W Stab CStab) {F : SysF n} {s : Sys n}
    (h : LagInv prog W F s) (i : Fin n) :
    ∃ s', LagInv prog W (flushF F i) s' ∧ StepsBy prog i s s' ∧
      (F.buf i ≠ [] → Moves prog i s s') := by
  rcases hb : F.buf i with _ | ⟨e, rest⟩
  · have : flushF F i = F := by simp [flushF, hb]
    exact ⟨s, by rw [this]; exact h, StepsBy.refl s, fun hne => absurd rfl hne⟩
  · have hF : flushF F i = { F with g := (e.app (F.g, F.ctx)).1, ctx := (e.app (F.g, F.ctx)).2,
                                     buf := upd F.buf i rest } := by
      simp [flushF, hb]
    rcases h.cpu i with ⟨hnil, -⟩ | ⟨-, hrun, hen, hWe⟩
    · rw [hb] at hnil; cases hnil
    · rw [hb] at hrun
      obtain ⟨hg1, hx1, hrest⟩ := hrun.uncons hen s i rfl h.g h.ctx
      have hr1 : Reach prog (init n) (step prog s i 0) := Reach.next i 0 h.reach
      obtain ⟨s', hr', hg', hx', ho, hlag, hsb⟩ :=
        hrest.advance hWe (step prog s i 0) i hr1 rfl hg1 hx1
      refine ⟨s', ⟨hr', ?_, ?_, fun j => ?_⟩, StepsBy.cons 0 hsb, fun _ => ⟨0, hsb⟩⟩
      · rw [hF, hg']
      · rw [hF, hx']
      · rw [hF]
        by_cases hj : j = i
        · subst hj
          simp only [upd_same]
          exact hlag
        · simp only [upd_ne _ _ _ _ hj]
          have hcj : s'.cpu j = s.cpu j := by rw [ho j hj]; exact step_cpu_other s i j 0 hj
          rw [hcj]
          refine (h.cpu j).mono (fun hrj => ?_)
          have := Run.other hS h.reach (Ne.symm hj) 0 (by rw [h.g, h.ctx]; exact hrj)
          rw [hg1, hx1] at this
          exact this

/-- A flush is the SC step of the oldest entry, and the advance after
it. -/
theorem LagInv.flush (hS : Stable prog W Stab CStab) {F : SysF n} {s : Sys n}
    (h : LagInv prog W F s) (i : Fin n) :
    ∃ s', LagInv prog W (flushF F i) s' ∧ StepsBy prog i s s' := by
  obtain ⟨s', h1, h2, -⟩ := h.flush_moves hS i
  exact ⟨s', h1, h2⟩

theorem stepF_none {F : SysF n} {i : Fin n} (v : Nat) (hins : prog[(F.cpu i).pc]? = none) :
    stepF prog F i v = F := by
  unfold stepF; rw [hins]

theorem stepF_local {F : SysF n} {i : Fin n} (v : Nat) {ins : Instr}
    (hins : prog[(F.cpu i).pc]? = some ins) (hl : ins.isLocal = true) :
    stepF prog F i v =
      { F with cpu := upd F.cpu i (execInstr (drain (F.g, F.ctx) (F.buf i)).1 (F.cpu i) v ins).2 } := by
  unfold stepF; rw [hins]
  cases ins <;> simp [Instr.isLocal] at hl <;> rfl

theorem stepF_drain {F : SysF n} {i : Fin n} (v : Nat) {ins : Instr}
    (hins : prog[(F.cpu i).pc]? = some ins) (hd : ins.drains = true) :
    stepF prog F i v =
      { g := (execInstr (drain (F.g, F.ctx) (F.buf i)).1 (F.cpu i) v ins).1,
        ctx := (drain (F.g, F.ctx) (F.buf i)).2,
        buf := upd F.buf i [],
        cpu := upd F.cpu i (execInstr (drain (F.g, F.ctx) (F.buf i)).1 (F.cpu i) v ins).2 } := by
  unfold stepF; rw [hins]
  cases ins <;> simp [Instr.drains] at hd <;> rfl

/-- A step of the machine is matched: nothing, the same step, an
extension of the stepping CPU's run, or its replay and then the
step. -/
theorem LagInv.exec_moves (hw : Windows prog W) (hS : Stable prog W Stab CStab) {F : SysF n}
    {s : Sys n} (h : LagInv prog W F s) (i : Fin n) (v : Nat) :
    ∃ s', LagInv prog W (stepF prog F i v) s' ∧ StepsBy prog i s s' ∧
      (Moves prog i s s' ∨ ((stepF prog F i v).buf i ≠ [] ∧ s' = s) ∨
        (step prog s i v = s ∧ s' = s)) := by
  rcases hins : prog[(F.cpu i).pc]? with _ | ins
  · refine ⟨s, by rw [stepF_none v hins]; exact h, StepsBy.refl s, ?_⟩
    rcases h.cpu i with ⟨-, hc⟩ | ⟨hne, -, -, -⟩
    · refine Or.inr (Or.inr ⟨?_, rfl⟩)
      have : prog[(s.cpu i).pc]? = none := by rw [hc]; exact hins
      unfold step; rw [this]
    · exact Or.inr (Or.inl ⟨by rw [stepF_none v hins]; exact hne, rfl⟩)
  · have hrun := (h.cpu i).run
    -- where the SC CPU stands, an entry is made, once the machine's CPU makes one
    have hen : enters ins = true → ∃ ins0, prog[(s.cpu i).pc]? = some ins0 ∧ enters ins0 = true := by
      intro he
      rcases h.cpu i with ⟨-, hc⟩ | ⟨-, -, hen, -⟩
      · exact ⟨ins, by rw [hc]; exact hins, he⟩
      · exact hen
    -- the machine's CPU is in a window once it has, or makes, an entry
    have hWc : F.buf i ≠ [] ∨ enters ins = true → W (F.cpu i).pc := by
      rintro (hne | he)
      · rcases h.cpu i with ⟨hnil, -⟩ | ⟨-, -, -, hWe⟩
        · exact absurd hnil hne
        · exact hWe
      · exact hw.enter _ _ hins he
    rcases ins.kinds with ⟨sa, ld, rfl⟩ | ⟨t, p, rfl⟩ | ⟨r, e, rfl⟩ | hl | hd
    · -- a switch: the SC state stays, the run grows and goes on in the resumed context
      have hF : stepF prog F i v =
          { F with buf := upd F.buf i (F.buf i ++ [Ent.sv (sa.eval (F.cpu i)) ⟨(F.cpu i).pc + 1, (F.cpu i).l⟩]),
                   cpu := upd F.cpu i (swTo (drain (F.g, F.ctx) (F.buf i)).2 (F.cpu i) sa ld) } := by
        unfold stepF; rw [hins]
      have hWi := hWc (Or.inr rfl)
      -- the resumed pc is a window's: replay the run and take the SC switch
      obtain ⟨s1, hr1, -, hx1, hc1, -, -, -⟩ := hrun.replay hS s i h.reach rfl h.g h.ctx
      have hins1 : prog[(s1.cpu i).pc]? = some (Instr.switch sa ld) := by rw [hc1]; exact hins
      have hres := hS.resume s1 hr1 i v sa ld hins1
      rw [step_switch s1 i v hins1] at hres
      simp only [upd_same] at hres
      rw [hc1, hx1] at hres
      refine ⟨s, ⟨h.reach, by rw [hF]; exact h.g, by rw [hF]; exact h.ctx, fun j => ?_⟩, StepsBy.refl s,
        Or.inr (Or.inl ⟨by rw [hF]; simp, rfl⟩)⟩
      rw [hF]
      by_cases hj : j = i
      · subst hj
        simp only [upd_same]
        exact Or.inr ⟨by simp, hrun.snoc_sw sa ld hWi hins, hen rfl, hres⟩
      · simp only [upd_ne _ _ _ _ hj]
        exact h.cpu j
    · -- a prepared context: the run grows
      have hF : stepF prog F i v =
          { F with buf := upd F.buf i (F.buf i ++ [Ent.sv (t.eval (F.cpu i)) ⟨p, (F.cpu i).l⟩]),
                   cpu := upd F.cpu i { F.cpu i with pc := (F.cpu i).pc + 1 } } := by
        unfold stepF; rw [hins]
      have hWi := hWc (Or.inr rfl)
      have hWn : W ((F.cpu i).pc + 1) :=
        hw.closed _ _ hins hWi rfl (fun a b hh => nomatch hh) _ (by simp [Instr.nextPcs])
      refine ⟨s, ⟨h.reach, by rw [hF]; exact h.g, by rw [hF]; exact h.ctx, fun j => ?_⟩, StepsBy.refl s,
        Or.inr (Or.inl ⟨by rw [hF]; simp, rfl⟩)⟩
      rw [hF]
      by_cases hj : j = i
      · subst hj
        simp only [upd_same]
        exact Or.inr ⟨by simp, hrun.snoc_ci t p hWi hins, hen rfl, hWn⟩
      · simp only [upd_ne _ _ _ _ hj]
        exact h.cpu j
    · -- a store: the run grows
      have hF : stepF prog F i v =
          { F with buf := upd F.buf i (F.buf i ++ [Ent.st r.name (r.eval (F.cpu i)) (e.eval (F.cpu i))]),
                   cpu := upd F.cpu i { F.cpu i with pc := (F.cpu i).pc + 1 } } := by
        unfold stepF; rw [hins]
      have hWi := hWc (Or.inr rfl)
      have hWn : W ((F.cpu i).pc + 1) :=
        hw.closed _ _ hins hWi rfl (fun a b hh => nomatch hh) _ (by simp [Instr.nextPcs])
      refine ⟨s, ⟨h.reach, by rw [hF]; exact h.g, by rw [hF]; exact h.ctx, fun j => ?_⟩, StepsBy.refl s,
        Or.inr (Or.inl ⟨by rw [hF]; simp, rfl⟩)⟩
      rw [hF]
      by_cases hj : j = i
      · subst hj
        simp only [upd_same]
        exact Or.inr ⟨by simp, hrun.snoc_st r e hWi hins, hen rfl, hWn⟩
      · simp only [upd_ne _ _ _ _ hj]
        exact h.cpu j
    · -- a local instruction
      have hF := stepF_local (prog := prog) (F := F) (i := i) v hins hl
      rcases h.cpu i with ⟨hnil, hc⟩ | ⟨hne, hrun', hen', hWe⟩
      · -- nothing pending: the same SC step
        have hins' : prog[(s.cpu i).pc]? = some ins := by rw [hc]; exact hins
        have hstep := step_local (prog := prog) s i v hins' hl
        refine ⟨step prog s i v, ⟨Reach.next i v h.reach, ?_, ?_, fun j => ?_⟩,
          StepsBy.cons v (StepsBy.refl _), Or.inl ⟨v, StepsBy.refl _⟩⟩
        · rw [hF, hstep]; exact h.g
        · rw [hF, hstep]; exact h.ctx
        · rw [hF, hstep]
          by_cases hj : j = i
          · subst hj
            simp only [upd_same, hnil, drain_nil, hc, h.g]
            exact Or.inl ⟨rfl, rfl⟩
          · simp only [upd_ne _ _ _ _ hj]
            exact h.cpu j
      · -- entries pending: the run grows
        have hWn : W (execInstr (drain (F.g, F.ctx) (F.buf i)).1 (F.cpu i) v ins).2.pc :=
          hw.closed _ _ hins hWe (Instr.isLocal_drains hl) (Instr.isLocal_noCtx hl).1 _
            (exec_pc_mem _ _ _ _)
        refine ⟨s, ⟨h.reach, by rw [hF]; exact h.g, by rw [hF]; exact h.ctx, fun j => ?_⟩, StepsBy.refl s,
          Or.inr (Or.inl ⟨by rw [hF]; exact hne, rfl⟩)⟩
        rw [hF]
        by_cases hj : j = i
        · subst hj
          simp only [upd_same]
          exact Or.inr ⟨hne, hrun'.snoc_loc v ins hWe hins hl, hen', hWn⟩
        · simp only [upd_ne _ _ _ _ hj]
          exact h.cpu j
    · -- a draining instruction: replay, then the step
      have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
        cases ins <;> simp [Instr.drains] at hd <;>
          exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      have hF := stepF_drain (prog := prog) (F := F) (i := i) v hins hd
      obtain ⟨s1, hr1, hg1, hx1, hc1, ho1, hrun1, hsb1⟩ := hrun.replay hS s i h.reach rfl h.g h.ctx
      have hins1 : prog[(s1.cpu i).pc]? = some ins := by rw [hc1]; exact hins
      have hstep := step_exec prog s1 i v hins1 hnc.1 hnc.2
      refine ⟨step prog s1 i v, ⟨Reach.next i v hr1, ?_, ?_, fun j => ?_⟩, hsb1.snoc v,
        Or.inl (hsb1.snoc_moves v)⟩
      · rw [hF, hstep, hg1, hc1]
      · rw [hF, hstep, hx1]
      · rw [hF]
        by_cases hj : j = i
        · subst hj
          simp only [upd_same]
          refine Or.inl ⟨rfl, ?_⟩
          rw [hstep]; simp only [upd_same]; rw [hg1, hc1]
        · simp only [upd_ne _ _ _ _ hj]
          have hcj : (step prog s1 i v).cpu j = s.cpu j := by
            rw [step_cpu_other s1 i j v hj]; exact ho1 j hj
          rw [hcj]
          refine (h.cpu j).mono (fun hrj => ?_)
          have h1 := hrun1 j hj _ _ (by rw [h.g, h.ctx]; exact hrj)
          have h2 := Run.other hS hr1 (Ne.symm hj) v (by rw [ho1 j hj]; exact h1)
          rw [ho1 j hj] at h2
          have hgF : (step prog s1 i v).g =
              (execInstr (drain (F.g, F.ctx) (F.buf i)).1 (F.cpu i) v ins).1 := by
            rw [hstep, hg1, hc1]
          have hxF : (step prog s1 i v).ctx = (drain (F.g, F.ctx) (F.buf i)).2 := by
            rw [hstep, hx1]
          rw [hgF, hxF] at h2
          exact h2

/-- An instruction moves the lagging state by SC steps of its CPU. -/
theorem LagInv.exec (hw : Windows prog W) (hS : Stable prog W Stab CStab) {F : SysF n} {s : Sys n}
    (h : LagInv prog W F s) (i : Fin n) (v : Nat) :
    ∃ s', LagInv prog W (stepF prog F i v) s' ∧ StepsBy prog i s s' := by
  obtain ⟨s', h1, h2, -⟩ := h.exec_moves hw hS i v
  exact ⟨s', h1, h2⟩

end sys

/-! ## The theorems -/

section thm
variable {prog : List Instr} {W : Nat → Prop}
  {Stab : Sys n → Fin n → String → Nat → Prop} {CStab : Sys n → Fin n → Nat → Prop}

/-- Every state the machine reaches has a lagging SC state: SC-reachable,
with the same memory and contexts, each CPU as in `F` or, with entries
pending, at its oldest pending entry with a run to its state in `F`. -/
theorem switch_tso (hw : Windows prog W) (hS : Stable prog W Stab CStab) {F : SysF n}
    (h : ReachF prog (initF n) F) : ∃ s : Sys n, LagInv prog W F s := by
  induction h with
  | refl => exact ⟨init n, ⟨Reach.refl, rfl, rfl, fun _ => Or.inl ⟨rfl, rfl⟩⟩⟩
  | exec i v _ ih => obtain ⟨s, hs⟩ := ih; obtain ⟨s', hs', -⟩ := hs.exec hw hS i v; exact ⟨s', hs'⟩
  | flush i _ ih => obtain ⟨s, hs⟩ := ih; obtain ⟨s', hs', -⟩ := hs.flush hS i; exact ⟨s', hs'⟩

/-- Outside the windows a CPU's buffer is empty. -/
theorem switch_tso_empty (hw : Windows prog W) (hS : Stable prog W Stab CStab) {F : SysF n}
    (h : ReachF prog (initF n) F) (j : Fin n) (hj : ¬ W (F.cpu j).pc) : F.buf j = [] := by
  obtain ⟨s, hs⟩ := switch_tso hw hS h
  rcases hs.cpu j with ⟨hnil, -⟩ | ⟨-, -, -, hWe⟩
  · exact hnil
  · exact absurd hWe hj

/-- Memory and the table are those of an SC-reachable state, with the
buffers as they are. -/
theorem switch_tso_mem (hw : Windows prog W) (hS : Stable prog W Stab CStab) {F : SysF n}
    (h : ReachF prog (initF n) F) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = F.g ∧ s.ctx = F.ctx ∧
      ∀ j, F.buf j = [] → s.cpu j = F.cpu j := by
  obtain ⟨s, hs⟩ := switch_tso hw hS h
  refine ⟨s, hs.reach, hs.g, hs.ctx, fun j hb => ?_⟩
  rcases hs.cpu j with ⟨-, hc⟩ | ⟨hne, -⟩
  · exact hc
  · exact absurd hb hne

/-- Catching up the CPUs of a list, one after another: each replays its
run, and the runs of those still to come survive. -/
theorem catch_up (hS : Stable prog W Stab CStab) (F : SysF n) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (s : Sys n), Reach prog (init n) s →
      (∀ j ∈ l, Run prog W s.g s.ctx (s.cpu j) (F.buf j) (F.cpu j)) →
      (∀ j, j ∉ l → s.cpu j = F.cpu j) →
      ∃ s' : Sys n, Reach prog (init n) s' ∧
        (s'.g, s'.ctx) = l.foldl (fun m j => drain m (F.buf j)) (s.g, s.ctx) ∧
        ∀ j, s'.cpu j = F.cpu j := by
  intro l
  induction l with
  | nil =>
    intro _ s hr _ hc
    exact ⟨s, hr, rfl, fun j => hc j (by simp)⟩
  | cons a t ih =>
    intro hnd s hr hrun hc
    rw [List.nodup_cons] at hnd
    obtain ⟨s1, hr1, hg1, hx1, hc1, ho1, hrun1, -⟩ :=
      (hrun a (List.mem_cons_self ..)).replay hS s a hr rfl rfl rfl
    obtain ⟨s', hr', hm', hc'⟩ := ih hnd.2 s1 hr1
      (fun j hj => by
        have hja : j ≠ a := fun e => hnd.1 (e ▸ hj)
        rw [ho1 j hja]
        exact hrun1 j hja _ _ (hrun j (List.mem_cons_of_mem _ hj)))
      (fun j hj => by
        by_cases hja : j = a
        · rw [hja]; exact hc1
        · rw [ho1 j hja]
          exact hc j (fun hm => by
            rcases List.mem_cons.1 hm with e | e
            · exact hja e
            · exact hj e))
    refine ⟨s', hr', ?_, hc'⟩
    rw [hm', hg1, hx1]
    rfl

/-- The drained view of a state the machine reaches is SC-reachable. -/
theorem switch_view (hw : Windows prog W) (hS : Stable prog W Stab CStab) {F : SysF n}
    (h : ReachF prog (initF n) F) : Reach prog (init n) F.view := by
  obtain ⟨s, hs⟩ := switch_tso hw hS h
  obtain ⟨s', hr', hm', hc'⟩ := catch_up hS F (List.finRange n) (List.nodup_finRange n) s
    hs.reach (fun j _ => by rw [hs.g, hs.ctx]; exact (hs.cpu j).run)
    (fun j hj => absurd (List.mem_finRange j) hj)
  have : s' = F.view := by
    cases s' with
    | mk g cpu ctx =>
      simp only [SysF.view, Sys.mk.injEq]
      rw [hs.g, hs.ctx] at hm'
      have h1 := congrArg Prod.fst hm'
      have h2 := congrArg Prod.snd hm'
      exact ⟨h1, funext hc', h2⟩
  rw [← this]; exact hr'

/-- An SC invariant holds of the drained view. -/
theorem switch_view_transfer (hw : Windows prog W) (hS : Stable prog W Stab CStab)
    {P : Sys n → Prop} (hP : ∀ s, Reach prog (init n) s → P s) {F : SysF n}
    (h : ReachF prog (initF n) F) : P F.view := hP _ (switch_view hw hS h)

/-- No CPU is about to resume a thread that another is about to save or
prepare: a statement of the SC states, the scheduler's ownership. -/
def Excl (prog : List Instr) (n : Nat) : Prop :=
  ∀ s : Sys n, Reach prog (init n) s → ∀ i j : Fin n, i ≠ j → ∀ sa ld,
    prog[(s.cpu j).pc]? = some (Instr.switch sa ld) → ∀ ins e,
    prog[(s.cpu i).pc]? = some ins → saves? ins = some e →
    e.eval (s.cpu i) ≠ ld.eval (s.cpu j)

/-- No CPU is at a switch that resumes a thread whose save is still in
another CPU's buffer: a context is resumed elsewhere only once its save
has reached memory. -/
theorem no_stale_load (hw : Windows prog W) (hS : Stable prog W Stab CStab) (hx : Excl prog n)
    {F : SysF n} (h : ReachF prog (initF n) F) (i j : Fin n) (hij : i ≠ j) {sa ld : Expr}
    (hins : prog[(F.cpu j).pc]? = some (Instr.switch sa ld)) (cx : Ctxt) :
    Ent.sv (ld.eval (F.cpu j)) cx ∉ F.buf i := by
  intro hm
  obtain ⟨s, hs⟩ := switch_tso hw hS h
  -- CPU j catches up to its switch
  obtain ⟨s1, hr1, -, -, hc1, ho1, hrun1, -⟩ :=
    (hs.cpu j).run.replay hS s j hs.reach rfl hs.g hs.ctx
  -- CPU i runs to the instruction that made the save
  obtain ⟨b1, cm, ins, e, hpre, hi, hsv, he⟩ := (hs.cpu i).run.split hm
  have hpre1 := hrun1 i hij _ _ (by rw [hs.g, hs.ctx]; exact hpre)
  rw [← ho1 i hij] at hpre1
  obtain ⟨s2, hr2, -, -, hc2, ho2, -, -⟩ := hpre1.replay hS s1 i hr1 rfl rfl rfl
  have hcj : s2.cpu j = F.cpu j := by rw [ho2 j (Ne.symm hij), hc1]
  refine hx s2 hr2 i j hij sa ld (by rw [hcj]; exact hins) ins e (by rw [hc2]; exact hi) hsv ?_
  rw [hc2, hcj]; exact he

/-- A pending save was made from where the lagging SC state stands: if
`Q` holds of a CPU at any instruction that saves thread `t`, and going
back over a non-draining instruction of a window keeps it, then it
holds, in the lagging state, of every CPU with a save of `t` pending.
The lagging state's memory is the machine's, so `Q` may say what
memory holds while the save is pending. -/
theorem pending_save (hw : Windows prog W) (hS : Stable prog W Stab CStab)
    {Q : Sys n → Fin n → Prop}
    (hQ : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) (v : Nat) ins,
      prog[(s.cpu k).pc]? = some ins → W (s.cpu k).pc → ins.drains = false →
      Q (step prog s k v) k → Q s k)
    {F : SysF n} (h : ReachF prog (initF n) F) (i : Fin n) {t : Nat} {cx : Ctxt}
    (hm : Ent.sv t cx ∈ F.buf i)
    (hat : ∀ s : Sys n, Reach prog (init n) s → ∀ ins e, prog[(s.cpu i).pc]? = some ins →
      saves? ins = some e → e.eval (s.cpu i) = t → Q s i) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = F.g ∧ s.ctx = F.ctx ∧ Q s i := by
  obtain ⟨s, hs⟩ := switch_tso hw hS h
  obtain ⟨b1, cm, ins, e, hpre, hi, hsv, he⟩ := (hs.cpu i).run.split hm
  obtain ⟨s2, hr2, hc2, hq⟩ := hpre.replay_back hQ s i hs.reach rfl hs.g hs.ctx
  exact ⟨s, hs.reach, hs.g, hs.ctx,
    hq (hat s2 hr2 ins e (by rw [hc2]; exact hi) hsv (by rw [hc2]; exact he))⟩

end thm

/-! ## Checking the windows -/

/-- The windows, as a computation over the program's instructions. -/
def windowsCheck (prog : List Instr) (W : Nat → Bool) : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins =>
      (!enters ins || W pc) &&
      (!W pc || ins.drains || (match ins with | .switch .. => true | _ => false) ||
        (ins.nextPcs pc).all W)

theorem Windows.of_check {prog : List Instr} {W : Nat → Bool}
    (h : windowsCheck prog W = true) : Windows prog (fun pc => W pc = true) := by
  have key : ∀ (pc : Nat) ins, prog[pc]? = some ins →
      ((!enters ins || W pc) &&
      (!W pc || ins.drains || (match ins with | .switch .. => true | _ => false) ||
        (ins.nextPcs pc).all W)) = true := by
    intro pc ins hins
    have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
    have := List.all_eq_true.1 h pc (List.mem_range.2 hlt)
    simpa [hins] using this
  refine ⟨fun pc ins hins hen => ?_, fun pc ins hins hW hdr hns => ?_⟩
  · have := key pc ins hins
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    rcases this.1 with h1 | h1
    · simp [hen] at h1
    · exact h1
  · have := key pc ins hins
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    rcases this.2 with ((h1 | h1) | h1) | h1
    · simp [hW] at h1
    · simp [hdr] at h1
    · cases ins with
      | switch a b => exact absurd rfl (hns a b)
      | _ => simp at h1
    · exact List.all_eq_true.1 h1

/-! ## The machine without a switch is model/TSO.lean's -/

/-- A store buffer of model/TSO.lean as one of entries. -/
def ofBuf (b : Buf) : BufF := b.map fun e => Ent.st e.1 e.2.1 e.2.2

/-- A state of model/TSO.lean as a state of this machine. -/
def ofT (T : SysT n) : SysF n :=
  { g := T.g, cpu := T.cpu, buf := fun j => ofBuf (T.buf j), ctx := T.ctx }

theorem drain_ofBuf (g : Store) (x : Nat → Ctxt) (b : Buf) :
    drain (g, x) (ofBuf b) = (bufDrain g b, x) := by
  induction b generalizing g with
  | nil => rfl
  | cons e t ih => exact ih _

/-- No context operation in the program. -/
def noCtx (prog : List Instr) : Prop :=
  ∀ (pc : Nat) ins, prog[pc]? = some ins →
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p)

/-- No context operation, as a computation over the program. -/
def noCtxCheck (prog : List Instr) : Bool :=
  prog.all fun ins => match ins with | .switch .. => false | .ctxinit .. => false | _ => true

theorem noCtx.of_check {prog : List Instr} (h : noCtxCheck prog = true) : noCtx prog := by
  intro pc ins hins
  have := List.all_eq_true.1 h ins (List.mem_of_getElem? hins)
  constructor
  · intro a b he; subst he; simp at this
  · intro t p he; subst he; simp at this

/-- For a program with no context operation the hypotheses are
model/Lag.lean's four, of the words alone. -/
theorem Stable.of_noCtx {prog : List Instr} {W : Nat → Prop}
    {Stab : Sys n → Fin n → String → Nat → Prop} (hn : noCtx prog)
    (load : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) x r,
      prog[(s.cpu k).pc]? = some (Instr.load x r) → W (s.cpu k).pc →
      Stab s k r.name (r.eval (s.cpu k)))
    (own : ∀ s : Sys n, Reach prog (init n) s → ∀ (k : Fin n) (v : Nat) ins,
      prog[(s.cpu k).pc]? = some ins → W (s.cpu k).pc → ins.drains = false →
      ∀ w x, Stab (step prog s k v) k w x → Stab s k w x)
    (other : ∀ s : Sys n, Reach prog (init n) s → ∀ (k j : Fin n) (v : Nat), j ≠ k →
      ∀ w x, Stab s j w x → Stab (step prog s k v) j w x)
    (apart : ∀ s : Sys n, Reach prog (init n) s → ∀ i j : Fin n, i ≠ j → ∀ ins r,
      prog[(s.cpu i).pc]? = some ins → ins.wref? = some r →
      ¬ Stab s j r.name (r.eval (s.cpu i))) :
    Stable prog W Stab (fun _ _ _ => False) where
  resume := fun _ _ _ _ sa ld hins => absurd rfl ((hn _ _ hins).1 sa ld)
  load := load
  own := own
  other := other
  apart := apart
  cload := fun _ _ _ sa ld hins => absurd rfl ((hn _ _ hins).1 sa ld)
  cown := fun _ _ _ _ _ _ _ _ _ h => h
  cother := fun _ _ _ _ _ _ _ h => h
  capart := fun _ _ _ _ _ _ _ _ _ h => h

theorem ofT_upd_buf (T : SysT n) (i : Fin n) (b : Buf) :
    (fun j => ofBuf (upd T.buf i b j)) = upd (fun j => ofBuf (T.buf j)) i (ofBuf b) := by
  funext j
  by_cases hj : j = i <;> simp [upd_apply, hj]

theorem stepF_ofT {prog : List Instr} (hn : noCtx prog) (T : SysT n) (i : Fin n) (v : Nat) :
    stepF prog (ofT T) i v = ofT (stepT prog T i v) := by
  rcases hins : prog[(T.cpu i).pc]? with _ | ins
  · have h1 : stepT prog T i v = T := by unfold stepT; rw [hins]
    rw [h1]; exact stepF_none v hins
  · obtain ⟨hns, hnc⟩ := hn _ _ hins
    have hT : stepT prog T i v =
        { T with g := (execT T.g (T.buf i) (T.cpu i) v ins).1,
                 buf := upd T.buf i (execT T.g (T.buf i) (T.cpu i) v ins).2.1,
                 cpu := upd T.cpu i (execT T.g (T.buf i) (T.cpu i) v ins).2.2 } := by
      unfold stepT
      rw [hins]
      cases ins with
      | switch a b => exact absurd rfl (hns a b)
      | ctxinit t p => exact absurd rfl (hnc t p)
      | _ => rfl
    rcases ins.kinds with ⟨a, b, rfl⟩ | ⟨t, p, rfl⟩ | ⟨r, e, rfl⟩ | hl | hd
    · exact absurd rfl (hns a b)
    · exact absurd rfl (hnc t p)
    · rw [hT]
      have hF : stepF prog (ofT T) i v =
          { ofT T with buf := upd (ofT T).buf i ((ofT T).buf i ++
                         [Ent.st r.name (r.eval (T.cpu i)) (e.eval (T.cpu i))]),
                       cpu := upd T.cpu i { T.cpu i with pc := (T.cpu i).pc + 1 } } := by
        unfold stepF
        have : prog[((ofT T).cpu i).pc]? = some (Instr.store r e) := hins
        rw [this]; rfl
      rw [hF]
      simp only [ofT, execT, SysF.mk.injEq, true_and]
      rw [ofT_upd_buf]
      simp [ofBuf]
    · rw [hT, execT_local hl]
      have hF := stepF_local (prog := prog) (F := ofT T) (i := i) v (ins := ins) hins hl
      rw [hF]
      simp only [ofT, drain_ofBuf, SysF.mk.injEq, true_and, and_true]
      funext j
      by_cases hj : j = i <;> simp [upd_apply, hj]
    · rw [hT, execT_drain hd]
      have hF := stepF_drain (prog := prog) (F := ofT T) (i := i) v (ins := ins) hins hd
      rw [hF]
      simp only [ofT, drain_ofBuf, SysF.mk.injEq, true_and, and_true]
      exact (ofT_upd_buf T i []).symm

theorem flushF_ofT (T : SysT n) (i : Fin n) : flushF (ofT T) i = ofT (flushT T i) := by
  rcases hb : T.buf i with _ | ⟨e, rest⟩
  · have h1 : flushT T i = T := flushT_nil T i hb
    have h2 : (ofT T).buf i = [] := by simp [ofT, ofBuf, hb]
    rw [h1]; simp [flushF, h2]
  · have h2 : (ofT T).buf i = Ent.st e.1 e.2.1 e.2.2 :: ofBuf rest := by simp [ofT, ofBuf, hb]
    have hT : flushT T i = { T with g := T.g.set e.1 e.2.1 e.2.2, buf := upd T.buf i rest } := by
      simp [flushT, hb]
    have hF : flushF (ofT T) i =
        { ofT T with g := T.g.set e.1 e.2.1 e.2.2, ctx := T.ctx,
                     buf := upd (ofT T).buf i (ofBuf rest) } := by
      unfold flushF; rw [h2]; rfl
    rw [hT, hF]
    simp only [ofT, SysF.mk.injEq, true_and, and_true]
    exact (ofT_upd_buf T i rest).symm

/-- For a program with no context operation, every state of
model/TSO.lean's machine is a state of this one: the two machines are
one, and a theorem of the states this one reaches is a theorem of
x86-TSO as the rest of the tree has it. -/
theorem reachT_reachF {prog : List Instr} (hn : noCtx prog) {T : SysT n}
    (h : ReachT prog (initT n) T) : ReachF prog (initF n) (ofT T) := by
  induction h with
  | refl => exact ReachF.refl
  | exec i v _ ih => rw [← stepF_ofT hn]; exact ReachF.exec i v ih
  | flush i _ ih => rw [← flushF_ofT]; exact ReachF.flush i ih

/-! ## The race the theorem is for

CPU 0 stores a word, then saves itself as thread 1 and resumes thread
2, which it prepared; CPU 1 exchanges on the word. The save and the
store are both pending when CPU 0 is already running thread 2
(`pending_reaches`), and the drained state is SC-reachable all the
same. -/
namespace Check

def prog : List Instr :=
  [ .br (.eq .cpu (.lit 0)) 6,                 -- 0
    .ctxinit (.lit 2) 5,                       -- 1
    .xchg "_" (Ref.scalar "y") (.lit 1),       -- 2: drains; the context is published
    .store (Ref.scalar "x") (.lit 1),          -- 3
    .switch (.lit 1) (.lit 2),                 -- 4
    .jmp 7,                                    -- 5: thread 2 begins
    .xchg "old" (Ref.scalar "x") (.lit 2) ]    -- 6

def W (pc : Nat) : Bool := decide (pc = 1 ∨ pc = 2 ∨ 3 ≤ pc ∧ pc ≤ 5 ∨ 7 ≤ pc)

theorem windows : windowsCheck prog W = true := by decide

/-- Branch, prepare, exchange, store, switch on CPU 0. -/
def pending : SysF 2 :=
  stepF prog (stepF prog (stepF prog (stepF prog (stepF prog (initF 2) 0 0) 0 0) 0 0) 0 0) 0 0

theorem pending_reach : ReachF prog (initF 2) pending :=
  ReachF.exec 0 0 (ReachF.exec 0 0 (ReachF.exec 0 0 (ReachF.exec 0 0 (ReachF.exec 0 0 ReachF.refl))))

/-- CPU 0 runs thread 2 with its store and its own save pending, and
neither is in memory or in the table. -/
theorem pending_reaches :
    (pending.cpu 0).pc = 5 ∧ (pending.buf 0).length = 2 ∧ pending.g "x" 0 = 0 ∧
    (pending.ctx 1).pc = 0 ∧ (pending.view.ctx 1).pc = 5 ∧ pending.view.g "x" 0 = 1 := by
  decide

end Check

/-- info: 'Model.Switch.switch_tso' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms switch_tso

/-- info: 'Model.Switch.switch_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms switch_view

/-- info: 'Model.Switch.no_stale_load' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_stale_load

/-- info: 'Model.Switch.pending_save' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pending_save

/-- info: 'Model.Switch.reachT_reachF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reachT_reachF

end Switch
end Model
