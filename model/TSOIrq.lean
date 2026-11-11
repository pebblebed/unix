-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.DRF
import model.Lag
import model.Wait

/-!
# model/TSOIrq.lean

x86-TSO for the interrupt discipline: one store buffer a CPU, shared
by its two levels.

HACKING.md's recipe 12 models an interrupt on the CPU that runs the
code as a second agent: over `n + n` agents, agent `c` is CPU `c`'s
thread level and agent `n + c` its interrupt level, and a discipline
on the schedules says a stub starts only over an unmasked pc, runs to
its end, and the code under it does not move
(concurrency/xcall_irq.lean, scheduler/wakelist_irq.lean). Those are
theorems of the sequentially consistent semantics. model/TSO.lean
gives every agent a store buffer of its own, so its theorems of the
same programs (concurrency/xcall_tso.lean,
scheduler/wakelist_tso.lean) are about a machine in which a stub does
not see what the code under it has stored and not yet flushed. The
hardware has one buffer a CPU: a stub's load is forwarded from the
interrupted code's pending stores, its locked instruction drains
them, and what it leaves pending at its return is in the buffer the
interrupted code goes on with.

This module is that machine (`SysI`, `stepI`, `flushI`, `ReachI`):
model/TSO.lean's instruction semantics, `execT`, run by agent `a` on
the buffer of `cpuOf a`. Nothing drains the buffer when a stub starts
or when it ends: the model does not assume that interrupt delivery or
IRET serializes. If the hardware does drain there, its executions are
among these, the drain being flushes the environment may make at any
time; so a theorem of `ReachI` holds either way.

## The theorem

`share_sim`. Under the hypotheses below, every state `T` the shared
machine reaches under the discipline has a state `T'` that
model/TSO.lean's machine reaches over `n + n` agents, each with a
buffer of its own, with `T`'s memory, agents and contexts, and each
CPU's buffer an interleaving (`Merge`) of its two levels' buffers in
`T'`. `share_view` is the same of the drained view: `T'` with every
buffer empty and `T'.view = T.view`. So what a module has proved of
every `ReachT` state over any number of agents, it has proved of the
shared machine.

It is a simulation, step for step. A local instruction and a store
are the same step of `T'`; a flush of the shared buffer's oldest
store is a flush of whichever level's buffer holds it; a
read-modify-write, which drains the shared buffer, is the flushes of
both levels' buffers in the shared order and then the instruction.
The one step with no counterpart is a load forwarded from a store
the *other* level made: with a buffer of its own the agent would read
memory. So the hypothesis is that this never happens, and it is
asked in the strongest and cheapest form, which both clients meet:
*a load is made only when the other level has nothing pending.*

## The hypotheses (`Levels`)

About the discipline `D` (which agent may step, by the agents'
states), with `M` the masked pcs:

* `thrIdle`: a thread level steps only while its stub is idle (pc 0).
* `start`: a stub starts only while its thread level is outside `M`.
* `si`, `si0`, `sp`: an invariant `SI` of a stub's own state, kept by
  its allowed steps whatever it loads, with `SP` its pcs (a stub
  drains only, or wakes only: the modules' `StubAt`).

About the program text, checked by `decide` (`Text.of_check`):

* `SE`, the stub's pcs after its first draining instruction: entered
  only by a draining instruction, pc 0 not among them, and *every
  load of a stub is there*. Inside `SE` the thread level's buffer is
  empty (`Sim.e1`).
* `SQ`, the stub's pcs with none of its own stores pending: entered
  only by a draining instruction or from `SQ` by a non-store
  (`Sim.e2`). If pc 0 is in `SQ` a stub returns with nothing pending.
* `TQ`, the thread level's pcs at which no stub store is pending:
  entered only by a draining instruction, and inside `M`, so no stub
  runs there (`Sim.e3`).
* `thrLoad`: every load of the program is at a pc of `TQ`, or pc 0
  is in `SQ` (a thread level steps only while its stub is idle).

The cross-call's stub begins with its mailbox's exchange and
acknowledges with a locked add after its one store (`SE` the drain
past the exchange, `SQ` all but the acknowledgement, `TQ` empty). The
wake list's stub returns with its link's store pending, and a thread
level loads only in the drain, which is masked and begins with the
head's exchange (`TQ` the drain past it; `SE`, `SQ` empty).

That the hypothesis is not idle is `Fwd`, at the end: a two-line
program in which a stub loads the word the code under it has just
stored reaches, on the shared buffer, a state that no run with a
buffer an agent reaches.

## What it does not cover

* `switch` and `ctxinit` anywhere in the program (`Text.noCtx`), as
  model/Wait.lean.
* A load forwarded across levels. A protocol in which a stub reads a
  word the interrupted code may have pending (or the reverse) is not
  an instance; it needs the shared buffer in its own invariant.
* Nested interrupts and NMIs: two levels a CPU, as the discipline has.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model
namespace Irq

variable {n : Nat}

/-! ## Agents and CPUs -/

/-- CPU `c`'s thread level and interrupt level. -/
def thr (c : Fin n) : Fin (n + n) := ⟨c.val, by omega⟩
def stub (c : Fin n) : Fin (n + n) := ⟨n + c.val, by omega⟩

/-- The CPU an agent is a level of. -/
def cpuOf (a : Fin (n + n)) : Fin n :=
  if h : a.val < n then ⟨a.val, h⟩ else ⟨a.val - n, by have := a.isLt; omega⟩

@[simp] theorem cpuOf_thr (c : Fin n) : cpuOf (thr c) = c := by simp [cpuOf, thr]
@[simp] theorem cpuOf_stub (c : Fin n) : cpuOf (stub c) = c := by
  have : ¬ (n + c.val < n) := by omega
  apply Fin.ext; simp [cpuOf, stub, this]

theorem thr_ne_stub (c c' : Fin n) : thr c ≠ stub c' := fun e => by
  have := congrArg Fin.val e; simp [thr, stub] at this; omega
theorem thr_inj {c c' : Fin n} (e : thr c = thr c') : c = c' :=
  Fin.ext (by have := congrArg Fin.val e; simpa [thr] using this)
theorem stub_inj {c c' : Fin n} (e : stub c = stub c') : c = c' :=
  Fin.ext (by have := congrArg Fin.val e; simp [stub] at this; omega)

theorem agent_cases (a : Fin (n + n)) : (∃ c : Fin n, a = thr c) ∨ (∃ c : Fin n, a = stub c) := by
  by_cases h : a.val < n
  · exact Or.inl ⟨⟨a.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨a.val - n, by have := a.isLt; omega⟩, Fin.ext (by simp [stub]; omega)⟩

/-! ## The machine -/

/-- `n` CPUs: `n + n` agents, `n` store buffers. -/
structure SysI (n : Nat) where
  g   : Store
  cpu : Fin (n + n) → Cpu
  buf : Fin n → Buf
  ctx : Nat → Ctxt

/-- Agent `a` executes its next instruction, on its CPU's buffer. -/
def stepI (prog : List Instr) (s : SysI n) (a : Fin (n + n)) (v : Nat) : SysI n :=
  match prog[(s.cpu a).pc]? with
  | none => s
  | some (.switch save load) =>
      let c := s.cpu a
      let saved : Ctxt := { pc := c.pc + 1, l := c.l }
      let ctx' := upd s.ctx (save.eval c) saved
      let b := load.eval c
      { s with ctx := ctx', cpu := upd s.cpu a { c with pc := (ctx' b).pc, l := (ctx' b).l } }
  | some (.ctxinit t pc0) =>
      let c := s.cpu a
      { s with ctx := upd s.ctx (t.eval c) { pc := pc0, l := c.l },
               cpu := upd s.cpu a { c with pc := c.pc + 1 } }
  | some ins =>
      let r := execT s.g (s.buf (cpuOf a)) (s.cpu a) v ins
      { s with g := r.1, buf := upd s.buf (cpuOf a) r.2.1, cpu := upd s.cpu a r.2.2 }

/-- The oldest entry of CPU `c`'s buffer becomes visible. -/
def flushI (s : SysI n) (c : Fin n) : SysI n :=
  match s.buf c with
  | []        => s
  | e :: rest => { s with g := s.g.set e.1 e.2.1 e.2.2, buf := upd s.buf c rest }

def initI (n : Nat) : SysI n :=
  { g := fun _ _ => 0, cpu := fun i => { pc := 0, id := i.val, l := fun _ => 0 },
    buf := fun _ => [], ctx := fun _ => { pc := 0, l := fun _ => 0 } }

/-- A discipline: whether an agent may step with a choice, by the
agents' states. -/
abbrev Disc (n : Nat) := (Fin (n + n) → Cpu) → Fin (n + n) → Nat → Prop

/-- Reachability under a discipline. A flush is always allowed. -/
inductive ReachI (prog : List Instr) (D : Disc n) : SysI n → Prop
  | init : ReachI prog D (initI n)
  | exec {s : SysI n} (a : Fin (n + n)) (v : Nat) :
      ReachI prog D s → D s.cpu a v → ReachI prog D (stepI prog s a v)
  | flush {s : SysI n} (c : Fin n) : ReachI prog D s → ReachI prog D (flushI s c)

/-- The SC state a shared-buffer state stands for: every buffer
drained. -/
def SysI.view (s : SysI n) : Sys (n + n) :=
  { g := drainAll s.g s.buf, cpu := s.cpu, ctx := s.ctx }

@[simp] theorem SysI.view_g (s : SysI n) : s.view.g = drainAll s.g s.buf := rfl
@[simp] theorem SysI.view_cpu (s : SysI n) : s.view.cpu = s.cpu := rfl

theorem stepI_exec (prog : List Instr) (T : SysI n) (a : Fin (n + n)) (v : Nat) {ins : Instr}
    (hins : prog[(T.cpu a).pc]? = some ins)
    (hs : ∀ x y, ins ≠ Instr.switch x y) (hc : ∀ t p, ins ≠ Instr.ctxinit t p) :
    stepI prog T a v =
      { T with g := (execT T.g (T.buf (cpuOf a)) (T.cpu a) v ins).1,
               buf := upd T.buf (cpuOf a) (execT T.g (T.buf (cpuOf a)) (T.cpu a) v ins).2.1,
               cpu := upd T.cpu a (execT T.g (T.buf (cpuOf a)) (T.cpu a) v ins).2.2 } := by
  unfold stepI
  rw [hins]
  cases ins with
  | switch x y => exact absurd rfl (hs x y)
  | ctxinit t p => exact absurd rfl (hc t p)
  | _ => rfl

/-! ## Interleavings -/

/-- `m` is an interleaving of `a` and `b`, each in its order. -/
inductive Merge : Buf → Buf → Buf → Prop
  | nil : Merge [] [] []
  | left {a b m : Buf} (e : String × Nat × Nat) : Merge a b m → Merge (e :: a) b (e :: m)
  | right {a b m : Buf} (e : String × Nat × Nat) : Merge a b m → Merge a (e :: b) (e :: m)

theorem Merge.symm {a b m : Buf} (h : Merge a b m) : Merge b a m := by
  induction h with
  | nil => exact .nil
  | left e _ ih => exact .right e ih
  | right e _ ih => exact .left e ih

theorem Merge.id_left : ∀ a : Buf, Merge a [] a
  | [] => .nil
  | e :: t => .left e (Merge.id_left t)

theorem Merge.nil_right {a m : Buf} (h : Merge a [] m) : m = a := by
  generalize hb : ([] : Buf) = b at h
  induction h with
  | nil => rfl
  | left e _ ih => rw [ih hb]
  | right e _ _ => cases hb

theorem Merge.nil_left {b m : Buf} (h : Merge [] b m) : m = b := h.symm.nil_right

theorem Merge.of_nil {a b : Buf} (h : Merge a b []) : a = [] ∧ b = [] := by
  cases h; exact ⟨rfl, rfl⟩

theorem Merge.append_left {a b m : Buf} (h : Merge a b m) (st : Buf) :
    Merge (a ++ st) b (m ++ st) := by
  induction h with
  | nil => exact Merge.id_left st
  | left e _ ih => exact .left e ih
  | right e _ ih => exact .right e ih

/-- The oldest entry of an interleaving is the oldest of one side. -/
theorem Merge.head {a b m : Buf} {e : String × Nat × Nat} (h : Merge a b (e :: m)) :
    (∃ a', a = e :: a' ∧ Merge a' b m) ∨ (∃ b', b = e :: b' ∧ Merge a b' m) := by
  cases h with
  | left _ h' => exact Or.inl ⟨_, rfl, h'⟩
  | right _ h' => exact Or.inr ⟨_, rfl, h'⟩

/-! ## One instruction, on one buffer or another -/

/-- A draining instruction acts on the drained memory with an empty
buffer. -/
theorem execT_drains {ins : Instr} (h : ins.drains = true) (g : Store) (b : Buf) (c : Cpu)
    (v : Nat) : execT g b c v ins = execT (bufDrain g b) [] c v ins := by
  cases ins <;> simp_all [Instr.drains, execT] <;> rfl

/-- A draining instruction leaves the buffer empty. -/
theorem execT_drains_buf {ins : Instr} (h : ins.drains = true) (g : Store) (b : Buf) (c : Cpu)
    (v : Nat) : (execT g b c v ins).2.1 = [] := by
  cases ins <;> simp_all [Instr.drains, execT]

/-- An instruction that neither drains nor loads does the same to any
buffer: it appends what it stores, and nothing if it is no store. -/
theorem execT_app {ins : Instr} (hd : ins.drains = false) (hl : ∀ x r, ins ≠ Instr.load x r)
    (g : Store) (c : Cpu) (v : Nat) :
    ∃ st c', (∀ b, execT g b c v ins = (g, b ++ st, c')) ∧ (ins.isStore = false → st = []) := by
  cases ins with
  | load x r => exact absurd rfl (hl x r)
  | store r e => exact ⟨[(r.name, r.eval c, e.eval c)], _, fun b => rfl,
      fun h => by simp [Instr.isStore] at h⟩
  | fetchAdd x r e => simp [Instr.drains] at hd
  | cas x r a b => simp [Instr.drains] at hd
  | xchg x r e => simp [Instr.drains] at hd
  | fence => simp [Instr.drains] at hd
  | assign x e => exact ⟨[], (execT g [] c v (.assign x e)).2.2, fun b => by simp [execT], fun _ => rfl⟩
  | choose x e => exact ⟨[], (execT g [] c v (.choose x e)).2.2, fun b => by simp [execT], fun _ => rfl⟩
  | br k t => exact ⟨[], (execT g [] c v (.br k t)).2.2, fun b => by simp [execT], fun _ => rfl⟩
  | jmp t => exact ⟨[], (execT g [] c v (.jmp t)).2.2, fun b => by simp [execT], fun _ => rfl⟩
  | label t => exact ⟨[], (execT g [] c v (.label t)).2.2, fun b => by simp [execT], fun _ => rfl⟩
  | prim t => exact ⟨[], (execT g [] c v (.prim t)).2.2, fun b => by simp [execT], fun _ => rfl⟩
  | switch a t => exact ⟨[], (execT g [] c v (.switch a t)).2.2, fun b => by simp [execT], fun _ => rfl⟩
  | ctxinit a t => exact ⟨[], (execT g [] c v (.ctxinit a t)).2.2, fun b => by simp [execT], fun _ => rfl⟩

/-- What an instruction does to its agent is what the SC instruction
does on the memory the agent sees. -/
theorem execT_cpu (ins : Instr) (g : Store) (b : Buf) (c : Cpu) (v : Nat) :
    (execT g b c v ins).2.2 = (execInstr (bufDrain g b) c v ins).2 := by
  cases ins <;> simp [execT, execInstr, bufRead_eq_bufDrain]

/-! ## Flushing two buffers in a given order -/

theorem flushT_cons {m : Nat} (T : SysT m) (x : Fin m) {e : String × Nat × Nat} {rest : Buf}
    (h : T.buf x = e :: rest) :
    flushT T x = { T with g := T.g.set e.1 e.2.1 e.2.2, buf := upd T.buf x rest } := by
  simp [flushT, h]

/-- The machine with a buffer an agent can flush two agents' buffers
in any interleaving of them. -/
theorem flush_merge {prog : List Instr} {m : Nat} {x y : Fin m} (hxy : x ≠ y) :
    ∀ {a b mm : Buf}, Merge a b mm → ∀ T : SysT m, ReachT prog (initT m) T →
      T.buf x = a → T.buf y = b →
      ∃ T' : SysT m, ReachT prog (initT m) T' ∧ T'.g = bufDrain T.g mm ∧ T'.cpu = T.cpu ∧
        T'.ctx = T.ctx ∧ T'.buf x = [] ∧ T'.buf y = [] ∧
        ∀ z, z ≠ x → z ≠ y → T'.buf z = T.buf z := by
  intro a b mm h
  induction h with
  | nil => intro T hr hx hy; exact ⟨T, hr, rfl, rfl, rfl, hx, hy, fun _ _ _ => rfl⟩
  | @left a b mm e _ ih =>
    intro T hr hx hy
    obtain ⟨T', hr', hg, hc, hctx, h1, h2, h3⟩ := ih (flushT T x) (.flush x hr)
      (by rw [flushT_cons T x hx]; simp [upd_apply])
      (by rw [flushT_cons T x hx]; simp [upd_apply, Ne.symm hxy, hy])
    refine ⟨T', hr', ?_, ?_, ?_, h1, h2, fun z hzx hzy => ?_⟩
    · rw [hg, flushT_cons T x hx]; rfl
    · rw [hc, flushT_cons T x hx]
    · rw [hctx, flushT_cons T x hx]
    · rw [h3 z hzx hzy, flushT_cons T x hx]; simp [upd_apply, hzx]
  | @right a b mm e _ ih =>
    intro T hr hx hy
    obtain ⟨T', hr', hg, hc, hctx, h1, h2, h3⟩ := ih (flushT T y) (.flush y hr)
      (by rw [flushT_cons T y hy]; simp [upd_apply, hxy, hx])
      (by rw [flushT_cons T y hy]; simp [upd_apply])
    refine ⟨T', hr', ?_, ?_, ?_, h1, h2, fun z hzx hzy => ?_⟩
    · rw [hg, flushT_cons T y hy]; rfl
    · rw [hc, flushT_cons T y hy]
    · rw [hctx, flushT_cons T y hy]
    · rw [h3 z hzx hzy, flushT_cons T y hy]; simp [upd_apply, hzy]

/-! ## One step of the simulation

Agent `a` executes `ins` on the shared buffer `mm`, an interleaving
of its own buffer in `T'` and its partner `p`'s. If `ins` is a load,
the partner's buffer is empty. -/

theorem exec_sim {prog : List Instr} {m : Nat} {T' : SysT m} (hr : ReachT prog (initT m) T')
    {a p : Fin m} (hap : a ≠ p) {mm : Buf} (hm : Merge (T'.buf a) (T'.buf p) mm) (v : Nat)
    {ins : Instr} (hins : prog[(T'.cpu a).pc]? = some ins)
    (hs : ∀ x y, ins ≠ Instr.switch x y) (hc : ∀ t q, ins ≠ Instr.ctxinit t q)
    (hload : ∀ x r, ins = Instr.load x r → T'.buf p = []) :
    ∃ T'' : SysT m, ReachT prog (initT m) T'' ∧
      T''.g = (execT T'.g mm (T'.cpu a) v ins).1 ∧
      T''.cpu = upd T'.cpu a (execT T'.g mm (T'.cpu a) v ins).2.2 ∧
      T''.ctx = T'.ctx ∧
      Merge (T''.buf a) (T''.buf p) (execT T'.g mm (T'.cpu a) v ins).2.1 ∧
      (∀ z, z ≠ a → z ≠ p → T''.buf z = T'.buf z) ∧
      (ins.drains = true → T''.buf a = [] ∧ T''.buf p = []) ∧
      (ins.drains = false → T''.buf p = T'.buf p ∧ (ins.isStore = false → T''.buf a = T'.buf a)) := by
  by_cases hd : ins.drains = true
  · -- flush both buffers in the shared order, then the instruction
    obtain ⟨F, hrF, hg, hcpu, hctx, h1, h2, h3⟩ := flush_merge hap hm T' hr rfl rfl
    have hinsF : prog[(F.cpu a).pc]? = some ins := by rw [hcpu]; exact hins
    refine ⟨stepT prog F a v, .exec a v hrF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Wait.stepT_exec prog F a v hinsF hs hc, h1, hcpu, hg, execT_drains hd T'.g mm]
    · rw [Wait.stepT_exec prog F a v hinsF hs hc, h1, hcpu, hg, execT_drains hd T'.g mm]
    · rw [Wait.stepT_exec prog F a v hinsF hs hc, hctx]
    · rw [Wait.stepT_exec prog F a v hinsF hs hc, execT_drains_buf hd T'.g mm]
      simp only [upd_apply, ite_true, hap, Ne.symm hap, ite_false, h2, execT_drains_buf hd]
      exact .nil
    · intro z hza hzp
      rw [Wait.stepT_exec prog F a v hinsF hs hc]
      simp only [upd_apply, hza, ite_false]
      exact h3 z hza hzp
    · intro _
      rw [Wait.stepT_exec prog F a v hinsF hs hc]
      simp only [upd_apply, ite_true, Ne.symm hap, ite_false, h2, execT_drains_buf hd, and_self]
    · intro h; rw [hd] at h; cases h
  · have hd0 : ins.drains = false := by simpa using hd
    -- the same step, on the agent's own buffer
    have key : (execT T'.g mm (T'.cpu a) v ins).1 = (execT T'.g (T'.buf a) (T'.cpu a) v ins).1 ∧
        (execT T'.g mm (T'.cpu a) v ins).2.2 = (execT T'.g (T'.buf a) (T'.cpu a) v ins).2.2 ∧
        Merge (execT T'.g (T'.buf a) (T'.cpu a) v ins).2.1 (T'.buf p)
          (execT T'.g mm (T'.cpu a) v ins).2.1 := by
      by_cases hl : ∃ x r, ins = Instr.load x r
      · obtain ⟨x, r, rfl⟩ := hl
        have hp := hload x r rfl
        rw [hp] at hm
        rw [hm.nil_right, hp]
        exact ⟨rfl, rfl, by simpa [execT] using Merge.id_left _⟩
      · obtain ⟨st, c', hst, -⟩ := execT_app hd0 (fun x r e => hl ⟨x, r, e⟩) T'.g (T'.cpu a) v
        rw [hst mm, hst (T'.buf a)]
        exact ⟨rfl, rfl, hm.append_left st⟩
    refine ⟨stepT prog T' a v, .exec a v hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Wait.stepT_exec prog T' a v hins hs hc, key.1]
    · rw [Wait.stepT_exec prog T' a v hins hs hc, key.2.1]
    · rw [Wait.stepT_exec prog T' a v hins hs hc]
    · rw [Wait.stepT_exec prog T' a v hins hs hc]
      simp only [upd_apply, ite_true, Ne.symm hap, ite_false]
      exact key.2.2
    · intro z hza _
      rw [Wait.stepT_exec prog T' a v hins hs hc]
      simp only [upd_apply, hza, ite_false]
    · intro h; rw [hd0] at h; cases h
    · intro _
      rw [Wait.stepT_exec prog T' a v hins hs hc]
      simp only [upd_apply, ite_true, Ne.symm hap, ite_false, true_and]
      exact fun hst => execT_buf_keep hd0 hst

/-! ## The hypotheses -/

/-- The facts of the program text. -/
structure Text (prog : List Instr) (SP SE SQ TQ : Nat → Prop) : Prop where
  noCtx : ∀ (pc : Nat) ins, prog[pc]? = some ins →
    (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p)
  /-- `SE` is entered only by a draining instruction. -/
  seIn : ∀ (pc : Nat) ins, prog[pc]? = some ins → ins.drains = false →
    ∀ p' ∈ ins.nextPcs pc, SE p' → SE pc
  /-- A stub loads only inside `SE`. -/
  seLoad : ∀ (pc : Nat) x r, prog[pc]? = some (Instr.load x r) → SP pc → SE pc
  /-- A stub enters `SQ` by a draining instruction, or from `SQ` by an
  instruction that is no store. -/
  sqIn : ∀ (pc : Nat) ins, prog[pc]? = some ins → SP pc → ins.drains = false →
    ∀ p' ∈ ins.nextPcs pc, SP p' → SQ p' → SQ pc ∧ ins.isStore = false
  /-- `TQ` is entered only by a draining instruction. -/
  tqIn : ∀ (pc : Nat) ins, prog[pc]? = some ins → ins.drains = false →
    ∀ p' ∈ ins.nextPcs pc, TQ p' → TQ pc
  /-- Every load is inside `TQ`, or a stub returns with nothing
  pending. -/
  thrLoad : ∀ (pc : Nat) x r, prog[pc]? = some (Instr.load x r) → TQ pc ∨ SQ 0

/-- The discipline, the stub's own invariant and the text. -/
structure Levels (prog : List Instr) (D : Disc n) (M : Nat → Prop) (SI : Cpu → Prop)
    (SP SE SQ TQ : Nat → Prop) : Prop where
  text : Text prog SP SE SQ TQ
  /-- A thread level steps only while its stub is idle. -/
  thrIdle : ∀ (cpu : Fin (n + n) → Cpu) (c : Fin n) (v : Nat), D cpu (thr c) v →
    (cpu (stub c)).pc = 0
  /-- A stub starts only while its thread level is unmasked. -/
  start : ∀ (cpu : Fin (n + n) → Cpu) (c : Fin n) (v : Nat), D cpu (stub c) v →
    (cpu (stub c)).pc = 0 → ¬ M (cpu (thr c)).pc
  si0 : ∀ c : Cpu, c.pc = 0 → SI c
  /-- A stub's allowed step keeps `SI`, whatever it reads. -/
  si : ∀ (cpu : Fin (n + n) → Cpu) (c : Fin n) (v : Nat) (g : Store) ins, D cpu (stub c) v →
    prog[(cpu (stub c)).pc]? = some ins → SI (cpu (stub c)) →
    SI (execInstr g (cpu (stub c)) v ins).2
  sp : ∀ c : Cpu, SI c → SP c.pc
  se0 : ¬ SE 0
  tqM : ∀ pc, TQ pc → M pc

/-! ## The simulation's invariant -/

/-- `T'`, in which every agent has a buffer of its own, stands for the
shared-buffer state `T`. -/
structure Sim (prog : List Instr) (M : Nat → Prop) (SI : Cpu → Prop) (SE SQ TQ : Nat → Prop)
    (T : SysI n) (T' : SysT (n + n)) : Prop where
  reach : ReachT prog (initT (n + n)) T'
  g : T'.g = T.g
  cpu : T'.cpu = T.cpu
  ctx : T'.ctx = T.ctx
  /-- A CPU's buffer is an interleaving of its two levels'. -/
  merge : ∀ c, Merge (T'.buf (thr c)) (T'.buf (stub c)) (T.buf c)
  /-- An active stub is over an unmasked pc. -/
  unm : ∀ c, (T.cpu (stub c)).pc ≠ 0 → ¬ M (T.cpu (thr c)).pc
  sI : ∀ c, SI (T.cpu (stub c))
  /-- A stub past its first drain: nothing of its thread level's is
  pending. -/
  e1 : ∀ c, SE (T.cpu (stub c)).pc → T'.buf (thr c) = []
  /-- A stub at a pc of `SQ`: nothing of its own is pending. -/
  e2 : ∀ c, SQ (T.cpu (stub c)).pc → T'.buf (stub c) = []
  /-- A thread level at a pc of `TQ`: nothing of its stub's is pending. -/
  e3 : ∀ c, TQ (T.cpu (thr c)).pc → T'.buf (stub c) = []

section sim
variable {prog : List Instr} {D : Disc n} {M : Nat → Prop} {SI : Cpu → Prop}
  {SP SE SQ TQ : Nat → Prop}

theorem Sim.init (hL : Levels prog D M SI SP SE SQ TQ) :
    Sim prog M SI SE SQ TQ (initI n) (initT (n + n)) where
  reach := .refl
  g := rfl
  cpu := rfl
  ctx := rfl
  merge := fun _ => .nil
  unm := fun _ h => absurd rfl h
  sI := fun _ => hL.si0 _ rfl
  e1 := fun _ _ => rfl
  e2 := fun _ _ => rfl
  e3 := fun _ _ => rfl

/-- A flush of the shared buffer is a flush of the level that holds
its oldest store. -/
theorem Sim.flush {T : SysI n} {T' : SysT (n + n)} (h : Sim prog M SI SE SQ TQ T T') (c : Fin n) :
    ∃ T'', Sim prog M SI SE SQ TQ (flushI T c) T'' := by
  rcases hb : T.buf c with _ | ⟨e, rest⟩
  · exact ⟨T', by simpa [flushI, hb] using h⟩
  · have hT : flushI T c = { T with g := T.g.set e.1 e.2.1 e.2.2, buf := upd T.buf c rest } := by
      simp [flushI, hb]
    have hm := h.merge c
    rw [hb] at hm
    -- the agent whose buffer holds `e`, and the other
    have side : ∃ a p : Fin (n + n), a ≠ p ∧ ((a = thr c ∧ p = stub c) ∨ (a = stub c ∧ p = thr c)) ∧
        ∃ a', T'.buf a = e :: a' ∧ Merge a' (T'.buf p) rest := by
      rcases hm.head with ⟨a', ha, hm'⟩ | ⟨b', hb', hm'⟩
      · exact ⟨thr c, stub c, thr_ne_stub c c, Or.inl ⟨rfl, rfl⟩, a', ha, hm'⟩
      · exact ⟨stub c, thr c, (thr_ne_stub c c).symm, Or.inr ⟨rfl, rfl⟩, b', hb', hm'.symm⟩
    obtain ⟨a, p, hap, hwho, a', ha, hm'⟩ := side
    have hF := flushT_cons T' a ha
    have hbuf : ∀ z, (flushT T' a).buf z = if z = a then a' else T'.buf z := by
      intro z; rw [hF]; simp [upd_apply]
    have hshrink : ∀ z, T'.buf z = [] → (flushT T' a).buf z = [] := by
      intro z hz
      rw [hbuf]
      by_cases hza : z = a
      · rw [hza, ha] at hz; cases hz
      · simp [hza, hz]
    refine ⟨flushT T' a, ?_⟩
    rw [hT]
    refine ⟨.flush a h.reach, by rw [hF, h.g], by rw [hF, h.cpu], by rw [hF, h.ctx], fun c' => ?_,
      h.unm, h.sI, fun c' hc' => hshrink _ (h.e1 c' hc'), fun c' hc' => hshrink _ (h.e2 c' hc'),
      fun c' hc' => hshrink _ (h.e3 c' hc')⟩
    by_cases hcc : c' = c
    · subst hcc
      simp only [upd_apply, ite_true]
      rcases hwho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hbuf, hbuf]; simpa [(thr_ne_stub c' c').symm] using hm'
      · rw [hbuf, hbuf]; simpa [thr_ne_stub c' c'] using hm'.symm
    · have h1 : thr c' ≠ a := by
        rcases hwho with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact fun e => hcc (thr_inj e)
        · exact thr_ne_stub c' c
      have h2 : stub c' ≠ a := by
        rcases hwho with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact fun e => thr_ne_stub c c' e.symm
        · exact fun e => hcc (stub_inj e)
      simp only [upd_apply, hcc, ite_false]
      rw [hbuf, hbuf]; simpa [h1, h2] using h.merge c'

/-- A thread level's step. -/
theorem Sim.thrStep (hL : Levels prog D M SI SP SE SQ TQ) {T : SysI n} {T' : SysT (n + n)}
    (h : Sim prog M SI SE SQ TQ T T') (c : Fin n) (v : Nat) (hD : D T.cpu (thr c) v) :
    ∃ T'', Sim prog M SI SE SQ TQ (stepI prog T (thr c) v) T'' := by
  have hidle := hL.thrIdle T.cpu c v hD
  rcases hins : prog[(T.cpu (thr c)).pc]? with _ | ins
  · exact ⟨T', by simpa [stepI, hins] using h⟩
  obtain ⟨hs, hc⟩ := hL.text.noCtx _ ins hins
  have hT := stepI_exec prog T (thr c) v hins hs hc
  rw [cpuOf_thr] at hT
  have hins' : prog[(T'.cpu (thr c)).pc]? = some ins := by rw [h.cpu]; exact hins
  obtain ⟨T'', hr, hg, hcpu, hctx, hm, hoth, hdr, hnd⟩ :=
    exec_sim h.reach (thr_ne_stub c c) (h.merge c) v hins' hs hc (by
      rintro x r rfl
      rcases hL.text.thrLoad _ x r hins with ht | hq
      · exact h.e3 c ht
      · exact h.e2 c (by rw [hidle]; exact hq))
  rw [h.g, h.cpu] at hg hcpu hm
  have hpc := execT_pc_mem T.g (T.buf c) (T.cpu (thr c)) v ins
  refine ⟨T'', ?_⟩
  rw [hT]
  have hst : ∀ c', (upd T.cpu (thr c) (execT T.g (T.buf c) (T.cpu (thr c)) v ins).2.2) (stub c') =
      T.cpu (stub c') := fun c' => by simp [upd_apply, (thr_ne_stub c c').symm]
  have hth : ∀ c', c' ≠ c →
      (upd T.cpu (thr c) (execT T.g (T.buf c) (T.cpu (thr c)) v ins).2.2) (thr c') =
      T.cpu (thr c') := fun c' hcc => by
    have hne : thr c' ≠ thr c := fun e => hcc (thr_inj e)
    simp [upd_apply, hne]
  have hbo : ∀ c', c' ≠ c → T''.buf (thr c') = T'.buf (thr c') ∧ T''.buf (stub c') = T'.buf (stub c') :=
    fun c' hcc => ⟨hoth _ (fun e => hcc (thr_inj e)) (thr_ne_stub c' c),
      hoth _ (fun e => thr_ne_stub c c' e.symm) (fun e => hcc (stub_inj e))⟩
  -- the stub's buffer, after: empty if it was, or if the step drains
  have hsb : T'.buf (stub c) = [] → T''.buf (stub c) = [] := by
    intro he
    by_cases hd : ins.drains = true
    · exact (hdr hd).2
    · rw [(hnd (by simpa using hd)).1, he]
  refine ⟨hr, hg, hcpu, by rw [hctx, h.ctx], fun c' => ?_, fun c' hc' => ?_, fun c' => ?_,
    fun c' hc' => ?_, fun c' hc' => ?_, fun c' hc' => ?_⟩
  · by_cases hcc : c' = c
    · subst hcc; simpa [upd_apply] using hm
    · simpa [upd_apply, hcc, (hbo c' hcc).1, (hbo c' hcc).2] using h.merge c'
  · simp only [hst] at hc'
    by_cases hcc : c' = c
    · subst hcc; exact absurd hidle hc'
    · simp only [hth c' hcc]; exact h.unm c' hc'
  · simp only [hst]; exact h.sI c'
  · simp only [hst] at hc'
    by_cases hcc : c' = c
    · subst hcc; rw [hidle] at hc'; exact absurd hc' hL.se0
    · rw [(hbo c' hcc).1]; exact h.e1 c' hc'
  · simp only [hst] at hc'
    by_cases hcc : c' = c
    · subst hcc; exact hsb (h.e2 c' hc')
    · rw [(hbo c' hcc).2]; exact h.e2 c' hc'
  · by_cases hcc : c' = c
    · subst hcc
      simp only [upd_apply, ite_true] at hc'
      by_cases hd : ins.drains = true
      · exact (hdr hd).2
      · have hd0 : ins.drains = false := by simpa using hd
        exact hsb (h.e3 c' (hL.text.tqIn _ ins hins hd0 _ hpc hc'))
    · simp only [hth c' hcc] at hc'
      rw [(hbo c' hcc).2]; exact h.e3 c' hc'

/-- A stub's step. -/
theorem Sim.stubStep (hL : Levels prog D M SI SP SE SQ TQ) {T : SysI n} {T' : SysT (n + n)}
    (h : Sim prog M SI SE SQ TQ T T') (c : Fin n) (v : Nat) (hD : D T.cpu (stub c) v) :
    ∃ T'', Sim prog M SI SE SQ TQ (stepI prog T (stub c) v) T'' := by
  -- the thread level under it is outside `M`, now and after
  have hun : ¬ M (T.cpu (thr c)).pc := by
    by_cases h0 : (T.cpu (stub c)).pc = 0
    · exact hL.start T.cpu c v hD h0
    · exact h.unm c h0
  rcases hins : prog[(T.cpu (stub c)).pc]? with _ | ins
  · exact ⟨T', by simpa [stepI, hins] using h⟩
  obtain ⟨hs, hc⟩ := hL.text.noCtx _ ins hins
  have hT := stepI_exec prog T (stub c) v hins hs hc
  rw [cpuOf_stub] at hT
  have hins' : prog[(T'.cpu (stub c)).pc]? = some ins := by rw [h.cpu]; exact hins
  have hSP := hL.sp _ (h.sI c)
  obtain ⟨T'', hr, hg, hcpu, hctx, hm, hoth, hdr, hnd⟩ :=
    exec_sim h.reach (thr_ne_stub c c).symm (h.merge c).symm v hins' hs hc (by
      rintro x r rfl
      exact h.e1 c (hL.text.seLoad _ x r hins hSP))
  rw [h.g, h.cpu] at hg hcpu hm
  have hpc := execT_pc_mem T.g (T.buf c) (T.cpu (stub c)) v ins
  have hSI' : SI (execT T.g (T.buf c) (T.cpu (stub c)) v ins).2.2 := by
    rw [execT_cpu]; exact hL.si T.cpu c v _ ins hD hins (h.sI c)
  refine ⟨T'', ?_⟩
  rw [hT]
  have hth : ∀ c', (upd T.cpu (stub c) (execT T.g (T.buf c) (T.cpu (stub c)) v ins).2.2) (thr c') =
      T.cpu (thr c') := fun c' => by simp [upd_apply, thr_ne_stub c' c]
  have hst : ∀ c', c' ≠ c →
      (upd T.cpu (stub c) (execT T.g (T.buf c) (T.cpu (stub c)) v ins).2.2) (stub c') =
      T.cpu (stub c') := fun c' hcc => by
    have hne : stub c' ≠ stub c := fun e => hcc (stub_inj e)
    simp [upd_apply, hne]
  have hbo : ∀ c', c' ≠ c → T''.buf (thr c') = T'.buf (thr c') ∧ T''.buf (stub c') = T'.buf (stub c') :=
    fun c' hcc => ⟨hoth _ (thr_ne_stub c' c) (fun e => hcc (thr_inj e)),
      hoth _ (fun e => hcc (stub_inj e)) (fun e => thr_ne_stub c c' e.symm)⟩
  refine ⟨hr, hg, hcpu, by rw [hctx, h.ctx], fun c' => ?_, fun c' hc' => ?_, fun c' => ?_,
    fun c' hc' => ?_, fun c' hc' => ?_, fun c' hc' => ?_⟩
  · by_cases hcc : c' = c
    · subst hcc; simpa [upd_apply] using hm.symm
    · simpa [upd_apply, hcc, (hbo c' hcc).1, (hbo c' hcc).2] using h.merge c'
  · simp only [hth]
    by_cases hcc : c' = c
    · subst hcc; exact hun
    · simp only [hst c' hcc] at hc'; exact h.unm c' hc'
  · by_cases hcc : c' = c
    · subst hcc; simpa [upd_apply] using hSI'
    · simp only [hst c' hcc]; exact h.sI c'
  · by_cases hcc : c' = c
    · subst hcc
      simp only [upd_apply, ite_true] at hc'
      by_cases hd : ins.drains = true
      · exact (hdr hd).2
      · have hd0 : ins.drains = false := by simpa using hd
        rw [(hnd hd0).1]
        exact h.e1 c' (hL.text.seIn _ ins hins hd0 _ hpc hc')
    · simp only [hst c' hcc] at hc'
      rw [(hbo c' hcc).1]; exact h.e1 c' hc'
  · by_cases hcc : c' = c
    · subst hcc
      simp only [upd_apply, ite_true] at hc'
      by_cases hd : ins.drains = true
      · exact (hdr hd).1
      · have hd0 : ins.drains = false := by simpa using hd
        obtain ⟨hq, hns⟩ := hL.text.sqIn _ ins hins hSP hd0 _ hpc (hL.sp _ hSI') hc'
        rw [(hnd hd0).2 hns]
        exact h.e2 c' hq
    · simp only [hst c' hcc] at hc'
      rw [(hbo c' hcc).2]; exact h.e2 c' hc'
  · simp only [hth] at hc'
    by_cases hcc : c' = c
    · subst hcc; exact absurd (hL.tqM _ hc') hun
    · rw [(hbo c' hcc).2]; exact h.e3 c' hc'

/-- **A buffer a CPU is a buffer an agent, where no load crosses
levels.** Every state the shared-buffer machine reaches under the
discipline is stood for by a state model/TSO.lean's machine reaches
over `n + n` agents: the same memory, agents and contexts, and each
CPU's buffer an interleaving of its two levels' buffers there. -/
theorem share_sim (hL : Levels prog D M SI SP SE SQ TQ) {T : SysI n} (h : ReachI prog D T) :
    ∃ T' : SysT (n + n), Sim prog M SI SE SQ TQ T T' := by
  induction h with
  | init => exact ⟨_, Sim.init hL⟩
  | @exec s a v _ hD ih =>
    obtain ⟨T', hs⟩ := ih
    rcases agent_cases a with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact hs.thrStep hL c v hD
    · exact hs.stubStep hL c v hD
  | flush c _ ih =>
    obtain ⟨T', hs⟩ := ih
    exact hs.flush c

end sim

/-! ## The drained view -/

theorem flushI_cons (T : SysI n) (c : Fin n) {e : String × Nat × Nat} {rest : Buf}
    (h : T.buf c = e :: rest) :
    flushI T c = { T with g := T.g.set e.1 e.2.1 e.2.2, buf := upd T.buf c rest } := by
  simp [flushI, h]

/-- One CPU's buffer, flushed to its end. -/
theorem ReachI.drain1 {prog : List Instr} {D : Disc n} (c : Fin n) :
    ∀ (b : Buf) (T : SysI n), ReachI prog D T → T.buf c = b →
      ReachI prog D { T with g := bufDrain T.g b, buf := upd T.buf c [] }
  | [], T, h, hb => by
    have : upd T.buf c [] = T.buf := by rw [← hb]; exact upd_self T.buf c
    simpa [this] using h
  | e :: rest, T, h, hb => by
    have := ReachI.drain1 c rest (flushI T c) (.flush c h) (by rw [flushI_cons T c hb]; simp [upd_apply])
    rw [flushI_cons T c hb] at this
    have hu : upd (upd T.buf c rest) c [] = upd T.buf c [] := by
      funext z; by_cases hz : z = c <;> simp [upd_apply, hz]
    simpa [hu, bufDrain_cons] using this

theorem foldl_drain_congr (l : List (Fin n)) (buf buf' : Fin n → Buf)
    (h : ∀ j ∈ l, buf j = buf' j) (g : Store) :
    l.foldl (fun g j => bufDrain g (buf j)) g = l.foldl (fun g j => bufDrain g (buf' j)) g := by
  induction l generalizing g with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (List.mem_cons.2 (Or.inl rfl))]
    exact ih (fun j hj => h j (List.mem_cons.2 (Or.inr hj))) _

/-- The CPUs of a list, each flushed to its end, in the list's order. -/
theorem ReachI.drainL {prog : List Instr} {D : Disc n} :
    ∀ (l : List (Fin n)), l.Nodup → ∀ T : SysI n, ReachI prog D T →
      ReachI prog D { T with g := l.foldl (fun g j => bufDrain g (T.buf j)) T.g,
                             buf := fun j => if j ∈ l then [] else T.buf j }
  | [], _, T, h => by simpa using h
  | c :: t, hnd, T, h => by
    have hct : c ∉ t := (List.nodup_cons.1 hnd).1
    have := ReachI.drainL t (List.nodup_cons.1 hnd).2 _ (ReachI.drain1 c (T.buf c) T h rfl)
    have hg : t.foldl (fun g j => bufDrain g ((upd T.buf c []) j)) (bufDrain T.g (T.buf c)) =
        (c :: t).foldl (fun g j => bufDrain g (T.buf j)) T.g := by
      rw [List.foldl_cons]
      exact foldl_drain_congr t _ _ (fun j hj => by
        have : j ≠ c := fun e => hct (e ▸ hj)
        simp [upd_apply, this]) _
    have hb : (fun j => if j ∈ t then [] else (upd T.buf c []) j) =
        (fun j => if j ∈ c :: t then ([] : Buf) else T.buf j) := by
      funext j
      by_cases hjc : j = c
      · subst hjc; simp [upd_apply, hct]
      · simp [upd_apply, hjc]
    simp only [hg, hb] at this
    exact this

/-- Every buffer flushed: a reachable state, with the view's memory. -/
theorem ReachI.drained {prog : List Instr} {D : Disc n} {T : SysI n} (h : ReachI prog D T) :
    ReachI prog D { T with g := drainAll T.g T.buf, buf := fun _ => [] } := by
  have := ReachI.drainL (List.finRange n) (List.nodup_finRange n) T h
  simpa [drainAll, List.mem_finRange] using this

section view
variable {prog : List Instr} {D : Disc n} {M : Nat → Prop} {SI : Cpu → Prop}
  {SP SE SQ TQ : Nat → Prop}

/-- **The drained view of a shared-buffer state is the drained view of
a state with a buffer an agent**, and that state's buffers are empty. -/
theorem share_view (hL : Levels prog D M SI SP SE SQ TQ) {T : SysI n} (h : ReachI prog D T) :
    ∃ T' : SysT (n + n), ReachT prog (initT (n + n)) T' ∧ T'.view = T.view ∧ T'.cpu = T.cpu ∧
      ∀ j, T'.buf j = [] := by
  obtain ⟨T', hs⟩ := share_sim hL h.drained
  have hb : ∀ j, T'.buf j = [] := by
    intro j
    rcases agent_cases j with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (hs.merge c).of_nil.1
    · exact (hs.merge c).of_nil.2
  refine ⟨T', hs.reach, ?_, hs.cpu, hb⟩
  simp only [SysT.view, SysI.view, drainAll_nil _ _ hb, hs.g, hs.cpu, hs.ctx]

/-- While a stub is active its thread level is outside `M`. -/
theorem ReachI.unmasked (hL : Levels prog D M SI SP SE SQ TQ) {T : SysI n} (h : ReachI prog D T)
    (c : Fin n) (hs : (T.cpu (stub c)).pc ≠ 0) : ¬ M (T.cpu (thr c)).pc := by
  obtain ⟨T', hsim⟩ := share_sim hL h
  exact hsim.unm c hs

/-- A stub's own invariant holds. -/
theorem ReachI.stubInv (hL : Levels prog D M SI SP SE SQ TQ) {T : SysI n} (h : ReachI prog D T)
    (c : Fin n) : SI (T.cpu (stub c)) := by
  obtain ⟨T', hsim⟩ := share_sim hL h
  exact hsim.sI c

end view

/-! ## Memory against the view -/

/-- A word that reads differently once the buffers have drained is in
some CPU's buffer. -/
theorem view_ne {T : SysI n} {w : String} {x : Nat} (h : T.view.g w x ≠ T.g w x) :
    ∃ c, ∃ e ∈ T.buf c, e.1 = w ∧ e.2.1 = x := by
  refine Classical.byContradiction fun hno => h ?_
  rw [SysI.view_g, drainAll_at _ _ _ _ (fun j e he hh => hno ⟨j, e, he, hh⟩)]

/-! ## Checking the text -/

/-- The text's facts as one check of every instruction. -/
def textCheck (prog : List Instr) (SP SE SQ TQ : Nat → Bool) : Bool :=
  Wait.allPcs prog fun pc ins =>
    (match ins with
      | .switch _ _ => false
      | .ctxinit _ _ => false
      | .load _ _ => (!SP pc || SE pc) && (TQ pc || SQ 0)
      | _ => true) &&
    (ins.drains || (ins.nextPcs pc).all fun p' =>
      (!SE p' || SE pc) && (!TQ p' || TQ pc) &&
      (!(SP pc && SP p' && SQ p') || (SQ pc && !ins.isStore)))

theorem Text.of_check {prog : List Instr} {SP SE SQ TQ : Nat → Bool}
    (h : textCheck prog SP SE SQ TQ = true) :
    Text prog (fun pc => SP pc = true) (fun pc => SE pc = true) (fun pc => SQ pc = true)
      (fun pc => TQ pc = true) := by
  have at_ : ∀ {pc : Nat} {ins : Instr}, prog[pc]? = some ins → _ := fun hins =>
    Wait.allPcs_at h hins
  have edge : ∀ {pc : Nat} {ins : Instr}, prog[pc]? = some ins → ins.drains = false →
      ∀ p' ∈ ins.nextPcs pc, ((!SE p' || SE pc) && (!TQ p' || TQ pc) &&
        (!(SP pc && SP p' && SQ p') || (SQ pc && !ins.isStore))) = true := by
    intro pc ins hins hd p' hp'
    have := at_ hins
    simp only [Bool.and_eq_true, Bool.or_eq_true, hd, Bool.false_eq_true, false_or] at this
    exact List.all_eq_true.1 this.2 p' hp'
  refine ⟨fun pc ins hins => ?_, fun pc ins hins hd p' hp' hse => ?_, fun pc x r hins hsp => ?_,
    fun pc ins hins hsp hd p' hp' hsp' hsq => ?_, fun pc ins hins hd p' hp' htq => ?_,
    fun pc x r hins => ?_⟩
  · have := at_ hins
    simp only [Bool.and_eq_true] at this
    constructor
    · rintro a b rfl; simp at this
    · rintro t p rfl; simp at this
  · have := edge hins hd p' hp'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this.1.1 with h1 | h1
    · rw [hse] at h1; cases h1
    · exact h1
  · have := at_ hins
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this.1.1 with h1 | h1
    · rw [hsp] at h1; cases h1
    · exact h1
  · have := edge hins hd p' hp'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this.2 with h1 | h1
    · simp [hsp, hsp', hsq] at h1
    · exact h1
  · have := edge hins hd p' hp'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this.1.2 with h1 | h1
    · rw [htq] at h1; cases h1
    · exact h1
  · have := at_ hins
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    exact this.1.2

/-! ## Why a hypothesis is needed: a load forwarded across levels

The thread level stores `x`; its stub loads `x`. On the shared buffer
the stub reads the store while memory still holds 0
(`Fwd.shared_reaches`). With a buffer an agent no state has that
(`Fwd.own_forbids`): an agent that has read 1 read it from memory. So
the shared machine is not model/TSO.lean's over `n + n` agents in
general, and `Levels` is what makes it so. -/
namespace Fwd

def prog : List Instr :=
  [ .br (.eq .cpu (.lit 0)) 3,                 -- 0
    .store (Ref.scalar "x") (.lit 1),          -- 1
    .jmp 4,                                    -- 2
    .load "r" (Ref.scalar "x") ]               -- 3

/-- The stub has read 1 and memory holds 0. -/
def fwd (c : Cpu) (g : Store) : Prop := c.l "r" = 1 ∧ g "x" 0 = 0

/-- One buffer a CPU: the branch and the store (buffered), then the
stub's branch and its load, forwarded. -/
theorem shared_reaches : ∃ T : SysI 1, ReachI prog (fun _ _ _ => True) T ∧
    fwd (T.cpu (stub 0)) T.g :=
  ⟨_, .exec (stub 0) 0 (.exec (stub 0) 0 (.exec (thr 0) 0 (.exec (thr 0) 0 .init trivial) trivial)
        trivial) trivial,
   ⟨by decide, by decide⟩⟩

/-- A buffer an agent: agent 1 stores nothing, so what it loads is
memory, which holds 1 from the flush on. -/
def I (T : SysT 2) : Prop :=
  (T.cpu 0).id = 0 ∧ (T.cpu 1).id = 1 ∧ T.buf 1 = [] ∧
  ((T.cpu 0).pc ≤ 1 → T.buf 0 = []) ∧ (T.buf 0 = [] ∨ T.buf 0 = [("x", 0, 1)]) ∧
  ((T.cpu 1).l "r" = 1 → T.g "x" 0 = 1) ∧
  ((T.cpu 1).pc = 0 ∨ (T.cpu 1).pc = 3 ∨ 4 ≤ (T.cpu 1).pc) ∧
  ((T.cpu 0).pc = 0 ∨ (T.cpu 0).pc = 1 ∨ (T.cpu 0).pc = 2 ∨ 4 ≤ (T.cpu 0).pc)

theorem i0 : prog[0]? = some (.br (.eq .cpu (.lit 0)) 3) := rfl
theorem i1 : prog[1]? = some (.store (Ref.scalar "x") (.lit 1)) := rfl
theorem i2 : prog[2]? = some (.jmp 4) := rfl
theorem i3 : prog[3]? = some (.load "r" (Ref.scalar "x")) := rfl

theorem I_exec (T : SysT 2) (i : Fin 2) (v : Nat) (h : I T) : I (stepT prog T i v) := by
  obtain ⟨hid0, hid1, hb1, hbe, hb0, hr, hpc1, hpc0⟩ := h
  have halt : ∀ j : Fin 2, 4 ≤ (T.cpu j).pc → stepT prog T j v = T := by
    intro j hj
    have : prog[(T.cpu j).pc]? = none := by simp [prog]; omega
    simp [stepT, this]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases SB.fin2 i with rfl | rfl
  · rcases hpc0 with hp | hp | hp | hp
    · rw [Wait.stepT_exec prog T 0 v (by rw [hp]; exact i0) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)]
      simp only [I, execT, upd_apply, Cond.eval, Expr.eval, hid0, hp, h10]
      simp [hid1, hb1, hbe (by omega), hr, hpc1]
      exact hr
    · rw [Wait.stepT_exec prog T 0 v (by rw [hp]; exact i1) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)]
      simp only [I, execT, upd_apply, Cond.eval, Expr.eval, hid0, hp, h10]
      simp [hid1, hb1, hbe (by omega), hr, hpc1, Ref.scalar, Ref.eval]
      exact hr
    · rw [Wait.stepT_exec prog T 0 v (by rw [hp]; exact i2) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)]
      simp only [I, execT, upd_apply, Cond.eval, Expr.eval, hid0, hp, h10]
      simp [hid1, hb1, hb0, hr, hpc1]
      exact hr
    · rw [halt 0 hp]; exact ⟨hid0, hid1, hb1, hbe, hb0, hr, hpc1, Or.inr (Or.inr (Or.inr hp))⟩
  · rcases hpc1 with hp | hp | hp
    · rw [Wait.stepT_exec prog T 1 v (by rw [hp]; exact i0) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)]
      simp only [I, execT, upd_apply, Cond.eval, Expr.eval, hid1, hp, h10, Ne.symm h10]
      simp [hid0, hb1, hbe, hb0, hr, hpc0]
      exact ⟨hbe, hr⟩
    · rw [Wait.stepT_exec prog T 1 v (by rw [hp]; exact i3) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)]
      simp only [I, execT, upd_apply, Cond.eval, Expr.eval, hid1, hp, h10, Ne.symm h10]
      simp [hid0, hb1, hbe, hb0, hpc0, Ref.scalar, Ref.eval]
      exact hbe
    · rw [halt 1 hp]; exact ⟨hid0, hid1, hb1, hbe, hb0, hr, Or.inr (Or.inr hp), hpc0⟩

theorem I_flush (T : SysT 2) (i : Fin 2) (h : I T) : I (flushT T i) := by
  obtain ⟨hid0, hid1, hb1, hbe, hb0, hr, hpc1, hpc0⟩ := h
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases SB.fin2 i with rfl | rfl
  · rcases hb0 with hb | hb
    · rw [flushT_nil T 0 hb]; exact ⟨hid0, hid1, hb1, hbe, Or.inl hb, hr, hpc1, hpc0⟩
    · rw [flushT_cons T 0 hb]
      simp only [I, upd_apply, h10]
      simp [hid0, hid1, hb1, hpc1, hpc0, Store.set_def]
  · rw [flushT_nil T 1 hb1]; exact ⟨hid0, hid1, hb1, hbe, hb0, hr, hpc1, hpc0⟩

/-- With a buffer an agent it cannot happen. -/
theorem own_forbids {T : SysT 2} (h : ReachT prog (initT 2) T) : ¬ fwd (T.cpu 1) T.g := by
  have hi : I T := by
    induction h with
    | refl => simp [I, initT]
    | exec i v _ ih => exact I_exec _ i v ih
    | flush i _ ih => exact I_flush _ i ih
  intro ⟨h1, h0⟩
  have := hi.2.2.2.2.2.1 h1
  omega

/-- info: 'Model.Irq.Fwd.own_forbids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_forbids

end Fwd

/-- info: 'Model.Irq.share_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms share_sim

/-- info: 'Model.Irq.share_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms share_view

end Irq
end Model
