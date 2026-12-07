-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem

/-!
# model/TSO.lean

x86 total store order, operationally, for the flat form of
`model/Lang.lean`. The second semantics beside the sequentially
consistent one in `model/Sem.lean`; see "Memory model" there.

Each CPU has a store buffer: a FIFO of stores not yet visible to
other CPUs. A store appends to the buffer. A load reads this CPU's
newest buffered store to the location if there is one, else memory.
Read-modify-writes and `fence` drain the buffer first, then act on
memory. At any time the environment may flush the oldest entry of any
CPU's buffer to memory. This is the standard operational x86-TSO
(Sewell, Sarkar, Owens et al.), minus the lock prefix detail, which
the RMWs subsume.

What is here now: the semantics, and the store-buffering litmus test
that distinguishes it from SC. The protocol proofs in concurrency/,
threads/ and scheduler/ are against the SC semantics; porting them
is PLAN.md's "Memory model" item.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model

/-- A buffered store: name, index, value. Oldest first. -/
abbrev Buf := List (String × Nat × Nat)

structure SysT (n : Nat) where
  g   : Store
  cpu : Fin n → Cpu
  buf : Fin n → Buf
  ctx : Nat → Ctxt

/-- What a CPU with buffer `b` sees at a location: its own newest
buffered store there, else memory. -/
def bufRead (b : Buf) (g : Store) (name : String) (i : Nat) : Nat :=
  match b.reverse.find? (fun e => decide (e.1 = name ∧ e.2.1 = i)) with
  | some e => e.2.2
  | none   => g name i

/-- Memory after the whole buffer has drained, oldest first. -/
def bufDrain (g : Store) (b : Buf) : Store :=
  b.foldl (fun g e => g.set e.1 e.2.1 e.2.2) g

/-- One instruction on one CPU under TSO. -/
def execT (g : Store) (b : Buf) (c : Cpu) (v : Nat) : Instr → Store × Buf × Cpu
  | .assign x e => (g, b, { c with pc := c.pc + 1, l := upd c.l x (e.eval c) })
  | .load x r   =>
      (g, b, { c with pc := c.pc + 1, l := upd c.l x (bufRead b g r.name (r.eval c)) })
  | .store r e  => (g, b ++ [(r.name, r.eval c, e.eval c)], { c with pc := c.pc + 1 })
  | .fetchAdd x r e =>
      let g := bufDrain g b
      let i := r.eval c
      (g.set r.name i (g r.name i + e.eval c), [],
       { c with pc := c.pc + 1, l := upd c.l x (g r.name i) })
  | .cas x r a bb =>
      let g := bufDrain g b
      let i := r.eval c
      let old := g r.name i
      (if old = a.eval c then g.set r.name i (bb.eval c) else g, [],
       { c with pc := c.pc + 1, l := upd c.l x old })
  | .xchg x r e =>
      let g := bufDrain g b
      let i := r.eval c
      (g.set r.name i (e.eval c), [], { c with pc := c.pc + 1, l := upd c.l x (g r.name i) })
  | .fence      => (bufDrain g b, [], { c with pc := c.pc + 1 })
  | .switch _ _ => (g, b, { c with pc := c.pc + 1 })     -- handled by stepT
  | .ctxinit _ _ => (g, b, { c with pc := c.pc + 1 })
  | .choose x bound =>
      (g, b, { c with pc := c.pc + 1, l := upd c.l x (if v < bound.eval c then v else 0) })
  | .br cond ifFalse => (g, b, { c with pc := if cond.eval c then c.pc + 1 else ifFalse })
  | .jmp t      => (g, b, { c with pc := t })
  | .label _    => (g, b, { c with pc := c.pc + 1 })
  | .prim _     => (g, b, { c with pc := c.pc + 1 })

variable {n : Nat}

/-- CPU `i` executes its next instruction. -/
def stepT (prog : List Instr) (s : SysT n) (i : Fin n) (v : Nat) : SysT n :=
  match prog[(s.cpu i).pc]? with
  | none => s
  | some (.switch save load) =>
      let c := s.cpu i
      let saved : Ctxt := { pc := c.pc + 1, l := c.l }
      let ctx' := upd s.ctx (save.eval c) saved
      let b := load.eval c
      { s with ctx := ctx', cpu := upd s.cpu i { c with pc := (ctx' b).pc, l := (ctx' b).l } }
  | some (.ctxinit t pc0) =>
      let c := s.cpu i
      { s with ctx := upd s.ctx (t.eval c) { pc := pc0, l := c.l },
               cpu := upd s.cpu i { c with pc := c.pc + 1 } }
  | some ins =>
      let r := execT s.g (s.buf i) (s.cpu i) v ins
      { s with g := r.1, buf := upd s.buf i r.2.1, cpu := upd s.cpu i r.2.2 }

/-- The oldest entry of CPU `i`'s buffer becomes visible. -/
def flushT (s : SysT n) (i : Fin n) : SysT n :=
  match s.buf i with
  | []        => s
  | e :: rest => { s with g := s.g.set e.1 e.2.1 e.2.2, buf := upd s.buf i rest }

inductive ReachT (prog : List Instr) (init : SysT n) : SysT n → Prop
  | refl : ReachT prog init init
  | exec {s : SysT n} (i : Fin n) (v : Nat) : ReachT prog init s → ReachT prog init (stepT prog s i v)
  | flush {s : SysT n} (i : Fin n) : ReachT prog init s → ReachT prog init (flushT s i)

def initT (n : Nat) : SysT n :=
  { g := fun _ _ => 0, cpu := fun i => { pc := 0, id := i.val, l := fun _ => 0 },
    buf := fun _ => [], ctx := fun _ => { pc := 0, l := fun _ => 0 } }

/-! ## The all-RMW reduction

A program with no plain store never buffers anything: every write is
a read-modify-write, which acts on memory directly. For such a program
every TSO step is the SC step, so every TSO-reachable state is an
SC-reachable state, and every theorem proved under SC holds under TSO.
This is the formal half of the "single-location RMWs" argument the
modules make; the other half, plain stores whose readers are ordered
by locks or tolerate staleness, needs a data-race-freedom theorem
(PLAN.md, "Memory model"). -/

def Instr.isStore : Instr → Bool
  | .store _ _ => true
  | _ => false

/-- Every write in the program is a read-modify-write. Decidable, so a
module proves it of its `prog` by `decide`. -/
def storeFree (prog : List Instr) : Bool := prog.all fun i => !i.isStore

/-- A TSO state seen as an SC state: memory and CPUs, buffers dropped. -/
def SysT.toSC (s : SysT n) : Sys n := { g := s.g, cpu := s.cpu, ctx := s.ctx }

@[simp] theorem bufRead_nil (g : Store) (name : String) (i : Nat) :
    bufRead [] g name i = g name i := by simp [bufRead]
@[simp] theorem bufDrain_nil (g : Store) : bufDrain g [] = g := rfl

theorem execT_nil {ins : Instr} (h : ins.isStore = false) (g : Store) (c : Cpu) (v : Nat) :
    execT g [] c v ins = ((execInstr g c v ins).1, [], (execInstr g c v ins).2) := by
  cases ins <;> simp_all [execT, execInstr, Instr.isStore] <;> rfl

theorem stepT_nil {prog : List Instr} (hp : storeFree prog = true) (s : SysT n) (i : Fin n)
    (v : Nat) (hb : ∀ j, s.buf j = []) :
    (stepT prog s i v).toSC = step prog s.toSC i v ∧ ∀ j, (stepT prog s i v).buf j = [] := by
  cases hins : prog[(s.cpu i).pc]? with
  | none => simp [stepT, step, SysT.toSC, hins, hb]
  | some ins =>
    have hst : ins.isStore = false := by
      have := List.all_eq_true.1 hp ins (List.mem_of_getElem? hins)
      simpa using this
    cases ins with
    | switch a b => simp [stepT, step, SysT.toSC, hins, hb]
    | ctxinit t pc0 => simp [stepT, step, SysT.toSC, hins, hb]
    | _ =>
      simp only [stepT, step, SysT.toSC, hins, hb i, execT_nil hst]
      exact ⟨by first | rfl | trivial, fun j => by simp [upd_apply, hb]⟩

theorem flushT_nil (s : SysT n) (i : Fin n) (hb : s.buf i = []) : flushT s i = s := by
  simp [flushT, hb]

/-- For a store-free program, TSO reachability implies SC reachability
of the same memory and CPUs, with every buffer empty throughout. -/
theorem ReachT_storeFree {prog : List Instr} (hp : storeFree prog = true) {s : SysT n}
    (h : ReachT prog (initT n) s) : Reach prog (init n) s.toSC ∧ ∀ j, s.buf j = [] := by
  induction h with
  | refl => exact ⟨Reach.refl, fun _ => rfl⟩
  | exec i v _ ih =>
      obtain ⟨hr, hb⟩ := ih
      obtain ⟨he, hb'⟩ := stepT_nil hp _ i v hb
      exact ⟨by rw [he]; exact Reach.next i v hr, hb'⟩
  | @flush s' i _ ih =>
      obtain ⟨hr, hb⟩ := ih
      rw [flushT_nil s' i (hb i)]
      exact ⟨hr, hb⟩

/-! ## Store buffering

CPU 0 stores `x` then loads `y`; CPU 1 stores `y` then loads `x`.
Under SC one of them sees the other's store. Under TSO both can read
0, because both stores can still be in their buffers when the loads
run. This is the outcome Dekker-style protocols forbid, and the
reason a protocol that needs store-then-load order must `fence`. -/
namespace SB

def sb : Stmt :=
  .ite (.eq .cpu (.lit 0))
    (.seq (.store (Ref.scalar "x") (.lit 1)) (.load "r" (Ref.scalar "y")))
    (.seq (.store (Ref.scalar "y") (.lit 1)) (.load "r" (Ref.scalar "x")))

def prog : List Instr := compile sb 0

theorem prog_eq : prog =
    [ .br (.eq .cpu (.lit 0)) 4,              -- 0
      .store (Ref.scalar "x") (.lit 1),       -- 1
      .load "r" (Ref.scalar "y"),             -- 2
      .jmp 6,                                 -- 3
      .store (Ref.scalar "y") (.lit 1),       -- 4
      .load "r" (Ref.scalar "x") ] := by      -- 5
  decide

/-- Both CPUs are past their loads and both read 0. -/
def bothZero (c0 c1 : Cpu) : Prop :=
  3 ≤ c0.pc ∧ c1.pc = 6 ∧ c0.l "r" = 0 ∧ c1.l "r" = 0

/-- Under TSO it happens: branch, branch, store, store (both
buffered), load, load. -/
theorem tso_reaches : ∃ s : SysT 2, ReachT prog (initT 2) s ∧ bothZero (s.cpu 0) (s.cpu 1) :=
  ⟨_, ReachT.exec 1 0 (ReachT.exec 0 0 (ReachT.exec 1 0 (ReachT.exec 0 0
        (ReachT.exec 1 0 (ReachT.exec 0 0 ReachT.refl))))),
   ⟨by decide, by decide, by decide, by decide⟩⟩

/-- The SC invariant: a CPU past its store has made it visible, so a
CPU past its load read 1 unless the other had not stored yet; hence
not both can have read 0. Stated without implications so `omega` can
consume it. -/
def I (s : Sys 2) : Prop :=
  (s.cpu 0).id = 0 ∧ (s.cpu 1).id = 1 ∧
  ((s.cpu 0).pc = 0 ∨ (s.cpu 0).pc = 1 ∨ (s.cpu 0).pc = 2 ∨ (s.cpu 0).pc = 3 ∨ (s.cpu 0).pc = 6) ∧
  ((s.cpu 1).pc = 0 ∨ (s.cpu 1).pc = 4 ∨ (s.cpu 1).pc = 5 ∨ (s.cpu 1).pc = 6) ∧
  ((s.g "x" 0 = 1 ∧ 2 ≤ (s.cpu 0).pc) ∨ (s.g "x" 0 = 0 ∧ (s.cpu 0).pc ≤ 1)) ∧
  ((s.g "y" 0 = 1 ∧ 5 ≤ (s.cpu 1).pc) ∨ (s.g "y" 0 = 0 ∧ (s.cpu 1).pc ≤ 4)) ∧
  ((s.cpu 0).pc ≤ 2 ∨ (s.cpu 0).l "r" ≠ 0 ∨ (s.cpu 1).pc ≤ 5 ∨ (s.cpu 1).l "r" ≠ 0)

theorem I_init : I (init 2) := by
  simp [I, init]

theorem fin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide

theorem I_step (s : Sys 2) (k : Fin 2) (v : Nat) (h : I s) : I (step prog s k v) := by
  have h' := h
  obtain ⟨hid0, hid1, hpc0, hpc1, -, -, -⟩ := h'
  rcases fin2 k with rfl | rfl
  · rcases hpc0 with hp|hp|hp|hp|hp
    all_goals first
      | (have hnone : prog[(s.cpu (0 : Fin 2)).pc]? = none := by rw [prog_eq, hp]; rfl
         simp only [step, hnone]; exact ‹I s›)
      | (simp only [step, prog_eq, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar]
         unfold I at h ⊢
         simp +decide [upd_apply, Store.set_def, hid0, hid1, hp]
         omega)
  · rcases hpc1 with hp|hp|hp|hp
    all_goals first
      | (have hnone : prog[(s.cpu (1 : Fin 2)).pc]? = none := by rw [prog_eq, hp]; rfl
         simp only [step, hnone]; exact ‹I s›)
      | (simp only [step, prog_eq, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    execInstr, Expr.eval, Cond.eval, Ref.eval, Ref.scalar]
         unfold I at h ⊢
         simp +decide [upd_apply, Store.set_def, hid0, hid1, hp]
         omega)

/-- Under SC it cannot happen. -/
theorem sc_forbids {s : Sys 2} (h : Reach prog (init 2) s) : ¬ bothZero (s.cpu 0) (s.cpu 1) := by
  have hi := Reach.inv I_init (fun s k v hs => I_step s k v hs) h
  unfold I at hi; unfold bothZero; omega

/-- info: 'Model.SB.sc_forbids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sc_forbids

end SB
end Model
