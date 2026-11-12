-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# arch/x86_64/hal/entry.lean

The interrupt and exception entry, hal/entry.S, as a program of a
small stack machine, and what a delivery through it does to the
interrupted context. hal/entry_gen.lean prints entry.S from `stub`
and `common`, so the assembly is the model's program.

    stub_v:       [pushq $0]  pushq $v  jmp intr_common
    intr_common:  from ring 3: swapgs, and clac when SMAP is on
                  push the fifteen registers; cld
                  intr_dispatch(frame); sched_irq_exit()
                  to ring 3: user_return_prepare(frame); swapgs
                  pop the fifteen; drop vector and error; iretq

## The machine

The kernel stack is a list of words, its head at rsp: a push conses,
a pop takes the head, `8*i(%rsp)` is the i-th word. The processor's
delivery (`deliver`) puts ss, rsp, rflags, cs, rip and, for the
vectors of `hasErr`, an error code on it, and starts the vector's
stub. `iretq` takes the five back and the machine has resumed the
context they name (`out`).

A call of C is a step: the registers afterwards are whatever the
environment says (`clob`; every one is popped from the frame later,
so nothing here depends on it), and the stack is as it was, except
that intr_dispatch may have rewritten the twenty-two words of the
frame it was handed (`disp`). That is the contract of the three
callees, built into `step` and not proved: C called with a pointer
to the frame writes the frame or its own stack below it and returns
with rsp where it was (sched_irq_exit may switch threads and returns
when this one runs again, on this stack).

## Proved

* `frame_built`: from any delivery the machine reaches the call of
  intr_dispatch with the stack's first twenty-two words struct
  trap_frame (hal/trap.h) of the interrupted context, the vector and
  the error code (0 where the processor pushed none), rdi the
  frame's address; from ring 3 with GS swapped, and AC clear when
  SMAP is on.
* `kernel_path`: a delivery from ring 0 whose dispatch leaves a frame
  of ring 0 resumes exactly the context that frame names, GS as it
  was, the stack as the interrupted code had it, having called
  intr_dispatch and sched_irq_exit and nothing else.
* `entry_exit`: so an interrupt whose handler leaves the frame alone
  resumes the interrupted context exactly: every register, rflags,
  rsp. (arch/INVARIANTS.md, "entry and exit"; what hal/intr.lean
  takes when it says an interrupt changes nothing but a count.)
* `fault_lands`: and a page fault in ring 0 whose dispatch writes a
  landing to the frame's rip, which is what trap.c does with
  uaccess_fixup's answer (hal/uaccess_fixup.lean, `walk_is_fixup`),
  resumes at the landing with every register, rflags (AC among
  them) and rsp as they were at the fault. That is hal/uaccess.lean's
  `trap` for a page fault the table lands: `{ m with pc := l }`.
* `user_path`: a delivery from ring 3 whose dispatch leaves a frame
  of ring 3 resumes that frame's context with GS swapped back,
  having called user_return_prepare after sched_irq_exit.

## Read, not proved

The printer (hal/entry_gen.lean: one mnemonic an instruction, two
lines for the two compare-and-jumps); `deliver` (SDM vol. 3, 6.14:
what the processor pushes, and for which vectors an error code);
the contract of the three callees above; that intr_dispatch
(hal/trap.c, trusted) rewrites the frame as `fault_lands` supposes
when the vector is 14 and the frame is ring 0's; and the IDT sending
vector v to `stub v` (hal/idt.c, from the table this file's printer
emits).
-/

set_option warningAsError true

namespace Arch.Entry

/-! ## The program -/

inductive Reg where
  | rax | rbx | rcx | rdx | rsi | rdi | rbp
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- The three C functions the entry calls. -/
inductive Fn where
  | dispatch
  | schedExit
  | userPrep
  deriving DecidableEq, Repr

inductive Instr where
  /-- `pushq $v` -/
  | pushImm (v : Nat)
  | jmp (t : Nat)
  /-- `testl $3, 8*i(%rsp)` and `jz t`: to `t` when the word is a
  selector of ring 0. -/
  | testCsJz (i t : Nat)
  | swapgs
  /-- `cmpb $0, smap_enabled(%rip)` and `je t`. -/
  | smapJe (t : Nat)
  | clac
  | push (r : Reg)
  | pop (r : Reg)
  | cld
  | movRspRdi
  | call (f : Fn)
  /-- `addq $8*k, %rsp` -/
  | addRsp (k : Nat)
  | iretq
  deriving DecidableEq, Repr

/-- Vectors on which the processor pushes an error code. -/
def hasErr (v : Nat) : Bool := v ∈ [8, 10, 11, 12, 13, 14, 17, 21, 29, 30]

def stubLen (v : Nat) : Nat := if hasErr v then 2 else 3

/-- A vector's stub: a zero where the processor pushed no error
code, the vector, and the jump to the common code at `stubLen v`. -/
def stub (v : Nat) : List Instr :=
  (if hasErr v then [] else [.pushImm 0]) ++ [.pushImm v, .jmp (stubLen v)]

/-- Push order; struct trap_frame's fields are these reversed. -/
def saved : List Reg :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- pcs of the common code, from its base. -/
def atRegs : Nat := 4
def atDispatch : Nat := 21
def atReturnUser : Nat := 26
def atReturn : Nat := 27

/-- The common code, placed at `b`. -/
def common (b : Nat) : List Instr :=
  [.testCsJz 3 (b + atRegs), .swapgs, .smapJe (b + atRegs), .clac] ++
  saved.map .push ++
  [.cld, .movRspRdi, .call .dispatch, .call .schedExit,
   .testCsJz 18 (b + atReturn), .movRspRdi, .call .userPrep, .swapgs] ++
  saved.reverse.map .pop ++
  [.addRsp 2, .iretq]

/-- What vector `v`'s delivery runs. -/
def code (v : Nat) : List Instr := stub v ++ common (stubLen v)

/-! ## The machine -/

/-- A context: what an interrupt interrupts and what iretq resumes. -/
structure Ctx where
  reg : Reg → Nat
  rip : Nat
  cs : Nat
  rflags : Nat
  rsp : Nat
  ss : Nat

structure State where
  pc : Nat
  reg : Reg → Nat
  rsp : Nat
  stack : List Nat
  rflags : Nat
  /-- GS's base is not the one the delivery found. -/
  swapped : Bool
  calls : List Fn
  /-- The context iretq resumed, once it has. -/
  out : Option Ctx
  stuck : Bool

structure Env where
  smap : Bool
  /-- intr_dispatch's rewrite of the frame it is handed. -/
  disp : List Nat → List Nat
  /-- The registers after a call. -/
  clob : Fn → (Reg → Nat) → Reg → Nat

/-- Clear bit `b`. -/
def clr (b v : Nat) : Nat := if v.testBit b then v - 2 ^ b else v

def IF : Nat := 9
def DF : Nat := 10
def AC : Nat := 18

/-- struct trap_frame's length in words. -/
def FRAME : Nat := 22

def set (f : Reg → Nat) (r : Reg) (v : Nat) : Reg → Nat := fun q => if q = r then v else f q

/-- One instruction. -/
def exec (E : Env) (i : Instr) (s : State) : State :=
  match i with
  | .pushImm v => { s with stack := v :: s.stack, rsp := s.rsp - 8, pc := s.pc + 1 }
  | .jmp t => { s with pc := t }
  | .testCsJz k t =>
    match s.stack[k]? with
    | some w => { s with pc := if w % 4 = 0 then t else s.pc + 1 }
    | none => { s with stuck := true }
  | .swapgs => { s with swapped := !s.swapped, pc := s.pc + 1 }
  | .smapJe t => { s with pc := if E.smap = true then s.pc + 1 else t }
  | .clac => { s with rflags := clr AC s.rflags, pc := s.pc + 1 }
  | .push r => { s with stack := s.reg r :: s.stack, rsp := s.rsp - 8, pc := s.pc + 1 }
  | .pop r =>
    match s.stack with
    | w :: rest => { s with reg := set s.reg r w, stack := rest, rsp := s.rsp + 8, pc := s.pc + 1 }
    | [] => { s with stuck := true }
  | .cld => { s with rflags := clr DF s.rflags, pc := s.pc + 1 }
  | .movRspRdi => { s with reg := set s.reg .rdi s.rsp, pc := s.pc + 1 }
  | .call f =>
    { s with reg := E.clob f s.reg,
             stack := if f = .dispatch then E.disp (s.stack.take FRAME) ++ s.stack.drop FRAME
                      else s.stack,
             calls := f :: s.calls, pc := s.pc + 1 }
  | .addRsp k => { s with stack := s.stack.drop k, rsp := s.rsp + 8 * k, pc := s.pc + 1 }
  | .iretq =>
    match s.stack with
    | rip :: cs :: fl :: rsp :: ss :: rest =>
      { s with out := some ⟨s.reg, rip, cs, fl, rsp, ss⟩, stack := rest, rsp := rsp, rflags := fl }
    | _ => { s with stuck := true }

/-- The instruction at pc, or stuck off the code's end. -/
def step (E : Env) (c : List Instr) (s : State) : State :=
  match c[s.pc]? with
  | none => { s with stuck := true }
  | some i => exec E i s

/-- Steps until iretq, or `k` of them. -/
def run (E : Env) (c : List Instr) : Nat → State → State
  | 0, s => s
  | k + 1, s => if s.out.isSome ∨ s.stuck = true then s else run E c k (step E c s)

/-- The processor's delivery of vector `v` (error code `e` where it
has one) interrupting `x`, on a stack whose words are `rest` below
`top`: the five words and the code pushed, IF clear, the vector's
stub next. From ring 0 `rest` is the interrupted stack; from ring 3,
the thread's kernel stack from the TSS. -/
def deliver (v e : Nat) (x : Ctx) (top : Nat) (rest : List Nat) : State :=
  { pc := 0, reg := x.reg,
    rsp := top - 40 - (if hasErr v then 8 else 0),
    stack := (if hasErr v then [e] else []) ++ [x.rip, x.cs, x.rflags, x.rsp, x.ss] ++ rest,
    rflags := clr IF x.rflags, swapped := false, calls := [], out := none, stuck := false }

/-- The error word of the frame. -/
def errOf (v e : Nat) : Nat := if hasErr v then e else 0

/-- struct trap_frame (hal/trap.h) of a context, a vector and an
error word, lowest address first. -/
def frame (x : Ctx) (v e : Nat) : List Nat :=
  [x.reg .r15, x.reg .r14, x.reg .r13, x.reg .r12, x.reg .r11, x.reg .r10, x.reg .r9, x.reg .r8,
   x.reg .rbp, x.reg .rdi, x.reg .rsi, x.reg .rdx, x.reg .rcx, x.reg .rbx, x.reg .rax,
   v, e, x.rip, x.cs, x.rflags, x.rsp, x.ss]

theorem frame_length (x : Ctx) (v e : Nat) : (frame x v e).length = FRAME := rfl

theorem run_succ (E : Env) (c : List Instr) (k : Nat) (s : State) :
    run E c (k + 1) s = if s.out.isSome ∨ s.stuck = true then s else run E c k (step E c s) := rfl

theorem set_all (g : Reg → Nat) (y : Ctx) :
    set (set (set (set (set (set (set (set (set (set (set (set (set (set (set g
      .r15 (y.reg .r15)) .r14 (y.reg .r14)) .r13 (y.reg .r13)) .r12 (y.reg .r12))
      .r11 (y.reg .r11)) .r10 (y.reg .r10)) .r9 (y.reg .r9)) .r8 (y.reg .r8)) .rbp (y.reg .rbp))
      .rdi (y.reg .rdi)) .rsi (y.reg .rsi)) .rdx (y.reg .rdx)) .rcx (y.reg .rcx))
      .rbx (y.reg .rbx)) .rax (y.reg .rax) = y.reg := by
  funext q; cases q <;> simp [set]

/-! ## Stages

The code for a vector is one of two lists, by whether the processor
pushed an error code; each stage below is stated for a state known
by its fields and checked by unfolding. -/

/-- `code v` by the one fact about `v` its shape depends on. -/
def codeB (b : Bool) (v : Nat) : List Instr :=
  (if b then [] else [.pushImm 0]) ++ [.pushImm v, .jmp (if b then 2 else 3)] ++
  common (if b then 2 else 3)

def lenB (b : Bool) : Nat := if b then 2 else 3

theorem code_eq (v : Nat) : code v = codeB (hasErr v) v := by
  unfold code codeB stub stubLen
  cases hasErr v <;> rfl

theorem stubLen_eq (v : Nat) : stubLen v = lenB (hasErr v) := rfl

/-- A state that has neither resumed nor stuck. -/
def Live (s : State) : Prop := s.out = none ∧ s.stuck = false

theorem run_live (E : Env) (c : List Instr) (k : Nat) {s : State} (h : Live s) :
    run E c (k + 1) s = run E c k (step E c s) := by
  rw [run_succ, h.1, h.2]; rfl

theorem run_done (E : Env) (c : List Instr) (k : Nat) {s : State} (h : s.out.isSome = true) :
    run E c k s = s := by
  cases k with
  | zero => rfl
  | succ k => rw [run_succ, h]; rfl

theorem run_add (E : Env) (c : List Instr) (a b : Nat) (s : State) :
    run E c (a + b) s = run E c b (run E c a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.add_right_comm, run_succ, run_succ]
    split
    · rename_i h
      cases b with
      | zero => rfl
      | succ b => rw [run_succ]; simp only [h, ↓reduceIte]
    · exact ih _

/-- The delivery with the error code's presence a parameter. -/
def deliverB (b : Bool) (e : Nat) (x : Ctx) (top : Nat) (rest : List Nat) : State :=
  { pc := 0, reg := x.reg, rsp := top - 40 - (if b then 8 else 0),
    stack := (if b then [e] else []) ++ [x.rip, x.cs, x.rflags, x.rsp, x.ss] ++ rest,
    rflags := clr IF x.rflags, swapped := false, calls := [], out := none, stuck := false }

theorem deliver_eq (v e : Nat) (x : Ctx) (top : Nat) (rest : List Nat) :
    deliver v e x top rest = deliverB (hasErr v) e x top rest := rfl

/-- What the stages carry: where the machine is and what it holds. -/
structure At (s : State) (pc : Nat) (stack : List Nat) (sw : Bool) (calls : List Fn) : Prop where
  pc : s.pc = pc
  stack : s.stack = stack
  swapped : s.swapped = sw
  calls : s.calls = calls
  live : Live s

/-- The stub: the vector and an error word over the processor's
five. -/
theorem stub_run (E : Env) (b : Bool) (v e : Nat) (x : Ctx) (top : Nat) (rest : List Nat) :
    At (run E (codeB b v) (lenB b) (deliverB b e x top rest)) (lenB b)
      (v :: (if b then e else 0) :: x.rip :: x.cs :: x.rflags :: x.rsp :: x.ss :: rest) false [] ∧
    (run E (codeB b v) (lenB b) (deliverB b e x top rest)).reg = x.reg ∧
    (run E (codeB b v) (lenB b) (deliverB b e x top rest)).rflags = clr IF x.rflags := by
  cases b <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem step_eq (E : Env) {c : List Instr} {s : State} {i : Instr} (hi : c[s.pc]? = some i) :
    step E c s = exec E i s := by
  simp [step, hi]

/-- One step of a state written out: the instruction found by
unfolding, its effect by `exec`'s equations. -/
macro "one" : tactic => `(tactic|
  (rw [run_live _ _ _ ⟨rfl, rfl⟩, step_eq]
   case hi => exact rfl
   simp only [exec, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
     List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append,
     List.nil_append, FRAME, reduceCtorEq]))

theorem ctx_all (g : Reg → Nat) (y : Ctx) :
    (⟨set (set (set (set (set (set (set (set (set (set (set (set (set (set (set g
      .r15 (y.reg .r15)) .r14 (y.reg .r14)) .r13 (y.reg .r13)) .r12 (y.reg .r12))
      .r11 (y.reg .r11)) .r10 (y.reg .r10)) .r9 (y.reg .r9)) .r8 (y.reg .r8)) .rbp (y.reg .rbp))
      .rdi (y.reg .rdi)) .rsi (y.reg .rsi)) .rdx (y.reg .rdx)) .rcx (y.reg .rcx))
      .rbx (y.reg .rbx)) .rax (y.reg .rax), y.rip, y.cs, y.rflags, y.rsp, y.ss⟩ : Ctx) = y := by
  rw [set_all]

/-- From the common code's first instruction to the call of
intr_dispatch, entered from ring 0: the registers pushed. -/
theorem save_kernel (E : Env) (b : Bool) (v e : Nat) (x : Ctx) (rest : List Nat) (s : State)
    (sw : Bool) (cl : List Fn)
    (h : At s (lenB b) (v :: e :: x.rip :: x.cs :: x.rflags :: x.rsp :: x.ss :: rest) sw cl)
    (hr : s.reg = x.reg) (hx : x.cs % 4 = 0) :
    At (run E (codeB b v) 18 s) (lenB b + atDispatch) (frame x v e ++ rest) sw cl ∧
    (run E (codeB b v) 18 s).reg .rdi = (run E (codeB b v) 18 s).rsp := by
  obtain ⟨pc, reg, rsp, stack, fl, swd, calls, out, stuck⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 hr
  subst h1 h2 h3 h4 h5 h6 hr
  cases b
  all_goals
    one
    simp only [hx, ↓reduceIte]
    iterate 17 one
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The same entered from ring 3: GS swapped first, and AC cleared
when SMAP is on. -/
theorem save_user (E : Env) (b : Bool) (v e : Nat) (x : Ctx) (rest : List Nat) (s : State)
    (sw : Bool) (cl : List Fn)
    (h : At s (lenB b) (v :: e :: x.rip :: x.cs :: x.rflags :: x.rsp :: x.ss :: rest) sw cl)
    (hr : s.reg = x.reg) (hx : x.cs % 4 ≠ 0) :
    At (run E (codeB b v) (if E.smap = true then 21 else 20) s) (lenB b + atDispatch)
      (frame x v e ++ rest) (!sw) cl ∧
    (run E (codeB b v) (if E.smap = true then 21 else 20) s).reg .rdi =
      (run E (codeB b v) (if E.smap = true then 21 else 20) s).rsp ∧
    (E.smap = true → (run E (codeB b v) (if E.smap = true then 21 else 20) s).rflags =
      clr DF (clr AC s.rflags)) := by
  obtain ⟨pc, reg, rsp, stack, fl, swd, calls, out, stuck⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 hr
  subst h1 h2 h3 h4 h5 h6 hr
  obtain ⟨smap, disp, clob⟩ := E
  cases smap <;> cases b
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    one
    simp only [hx, ↓reduceIte]
  · iterate 19 one
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun h => by cases h⟩
  · iterate 19 one
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun h => by cases h⟩
  · iterate 20 one
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩
  · iterate 20 one
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩

/-- The two calls: the frame is what intr_dispatch made of it. -/
theorem calls_run (E : Env) (b : Bool) (v e : Nat) (x : Ctx) (rest : List Nat) (s : State)
    (sw : Bool) (cl : List Fn) (h : At s (lenB b + atDispatch) (frame x v e ++ rest) sw cl) :
    At (run E (codeB b v) 2 s) (lenB b + 23) (E.disp (frame x v e) ++ rest) sw
      (.schedExit :: .dispatch :: cl) := by
  obtain ⟨pc, reg, rsp, stack, fl, swd, calls, out, stuck⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  cases b
  all_goals
    simp only [frame, List.cons_append, List.nil_append]
    iterate 2 one
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The return to a frame of ring 0: the registers popped, the five
words taken by iretq. -/
theorem restore_kernel (E : Env) (b : Bool) (v v' e' : Nat) (y : Ctx) (rest : List Nat) (s : State)
    (sw : Bool) (cl : List Fn) (h : At s (lenB b + 23) (frame y v' e' ++ rest) sw cl)
    (hy : y.cs % 4 = 0) :
    (run E (codeB b v) 18 s).out = some y ∧ (run E (codeB b v) 18 s).stack = rest ∧
    (run E (codeB b v) 18 s).swapped = sw ∧ (run E (codeB b v) 18 s).calls = cl ∧
    (run E (codeB b v) 18 s).stuck = false := by
  obtain ⟨pc, reg, rsp, stack, fl, swd, calls, out, stuck⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  cases b
  all_goals
    simp only [frame, List.cons_append, List.nil_append]
    one
    simp only [hy, ↓reduceIte]
    iterate 17 one
    exact ⟨congrArg some (ctx_all _ y), rfl, rfl, rfl, rfl⟩

/-- The return to a frame of ring 3: user_return_prepare, GS swapped
back, then the same. -/
theorem restore_user (E : Env) (b : Bool) (v v' e' : Nat) (y : Ctx) (rest : List Nat) (s : State)
    (sw : Bool) (cl : List Fn) (h : At s (lenB b + 23) (frame y v' e' ++ rest) sw cl)
    (hy : y.cs % 4 ≠ 0) :
    (run E (codeB b v) 21 s).out = some y ∧ (run E (codeB b v) 21 s).stack = rest ∧
    (run E (codeB b v) 21 s).swapped = (!sw) ∧ (run E (codeB b v) 21 s).calls = .userPrep :: cl ∧
    (run E (codeB b v) 21 s).stuck = false := by
  obtain ⟨pc, reg, rsp, stack, fl, swd, calls, out, stuck⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  cases b
  all_goals
    simp only [frame, List.cons_append, List.nil_append]
    one
    simp only [hy, ↓reduceIte]
    iterate 20 one
    exact ⟨congrArg some (ctx_all _ y), rfl, rfl, rfl, rfl⟩

/-! ## The theorems -/

/-- Steps from the delivery to the call of intr_dispatch. -/
def toDispatch (E : Env) (v : Nat) (x : Ctx) : Nat :=
  stubLen v + (if x.cs % 4 = 0 then 18 else if E.smap = true then 21 else 20)

/-- At the call of intr_dispatch the stack's first words are struct
trap_frame of the interrupted context and rdi is their address; from
ring 3 GS is swapped, and AC is clear when SMAP is on. -/
theorem frame_built (E : Env) (v e : Nat) (x : Ctx) (top : Nat) (rest : List Nat) :
    At (run E (code v) (toDispatch E v x) (deliver v e x top rest)) (stubLen v + atDispatch)
      (frame x v (errOf v e) ++ rest) (decide (x.cs % 4 ≠ 0)) [] ∧
    (run E (code v) (toDispatch E v x) (deliver v e x top rest)).reg .rdi =
      (run E (code v) (toDispatch E v x) (deliver v e x top rest)).rsp ∧
    (x.cs % 4 ≠ 0 → E.smap = true →
      (run E (code v) (toDispatch E v x) (deliver v e x top rest)).rflags =
        clr DF (clr AC (clr IF x.rflags))) := by
  rw [code_eq, deliver_eq, toDispatch, stubLen_eq, run_add]
  obtain ⟨h1, h2, h3⟩ := stub_run E (hasErr v) v e x top rest
  by_cases hx : x.cs % 4 = 0
  · simp only [hx, ↓reduceIte, ne_eq, not_true_eq_false, decide_false, false_implies, and_true]
    exact save_kernel E _ v _ x rest _ false [] h1 h2 hx
  · simp only [hx, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, true_implies]
    obtain ⟨g1, g2, g3⟩ := save_user E _ v _ x rest _ false [] h1 h2 hx
    exact ⟨g1, g2, fun hs => by rw [g3 hs, h3]⟩

/-- A delivery from ring 0 whose dispatch leaves a frame of ring 0
resumes the context that frame names: GS as it was, the stack as the
interrupted code had it, intr_dispatch and sched_irq_exit called and
nothing else. -/
theorem kernel_path (E : Env) (v e : Nat) (x y : Ctx) (top : Nat) (rest : List Nat) (v' e' : Nat)
    (hx : x.cs % 4 = 0) (hy : y.cs % 4 = 0)
    (hd : E.disp (frame x v (errOf v e)) = frame y v' e') :
    (run E (code v) 64 (deliver v e x top rest)).out = some y ∧
    (run E (code v) 64 (deliver v e x top rest)).stack = rest ∧
    (run E (code v) 64 (deliver v e x top rest)).swapped = false ∧
    (run E (code v) 64 (deliver v e x top rest)).calls = [.schedExit, .dispatch] ∧
    (run E (code v) 64 (deliver v e x top rest)).stuck = false := by
  have hf := (frame_built E v e x top rest).1
  simp only [hx, ne_eq, not_true_eq_false, decide_false] at hf
  rw [code_eq, stubLen_eq] at hf
  have hc := calls_run E _ v _ x rest _ false [] hf
  rw [hd] at hc
  have hr := restore_kernel E _ v v' e' y rest _ false _ hc hy
  have hk : 64 = toDispatch E v x + 2 + 18 + (26 - stubLen v) := by
    simp only [toDispatch, hx, ↓reduceIte, stubLen]; split <;> rfl
  rw [code_eq, hk, run_add, run_add, run_add, run_done _ _ _ (by rw [hr.1]; rfl)]
  exact hr

/-- "Entry and exit": an interrupt of ring 0 whose handler leaves the
frame alone resumes the interrupted context exactly. -/
theorem entry_exit (E : Env) (v e : Nat) (x : Ctx) (top : Nat) (rest : List Nat)
    (hx : x.cs % 4 = 0) (hd : E.disp (frame x v (errOf v e)) = frame x v (errOf v e)) :
    (run E (code v) 64 (deliver v e x top rest)).out = some x ∧
    (run E (code v) 64 (deliver v e x top rest)).stack = rest ∧
    (run E (code v) 64 (deliver v e x top rest)).swapped = false :=
  have h := kernel_path E v e x x top rest v (errOf v e) hx hx hd
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- The vector of a page fault. -/
def PF : Nat := 14

/-- A page fault in ring 0 whose dispatch writes landing `l` to the
frame's rip resumes at `l` with every register, rflags and rsp as
they were at the fault: hal/uaccess.lean's `trap` for a fault the
table lands. -/
theorem fault_lands (E : Env) (e l : Nat) (x : Ctx) (top : Nat) (rest : List Nat)
    (hx : x.cs % 4 = 0) (hd : E.disp (frame x PF e) = frame { x with rip := l } PF e) :
    (run E (code PF) 64 (deliver PF e x top rest)).out = some { x with rip := l } ∧
    (run E (code PF) 64 (deliver PF e x top rest)).stack = rest ∧
    (run E (code PF) 64 (deliver PF e x top rest)).swapped = false :=
  have h := kernel_path E PF e x { x with rip := l } top rest PF e hx hx hd
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- A delivery from ring 3 whose dispatch leaves a frame of ring 3
resumes that frame's context with GS swapped back, having called
user_return_prepare after sched_irq_exit. -/
theorem user_path (E : Env) (v e : Nat) (x y : Ctx) (top : Nat) (rest : List Nat) (v' e' : Nat)
    (hx : x.cs % 4 ≠ 0) (hy : y.cs % 4 ≠ 0)
    (hd : E.disp (frame x v (errOf v e)) = frame y v' e') :
    (run E (code v) 64 (deliver v e x top rest)).out = some y ∧
    (run E (code v) 64 (deliver v e x top rest)).stack = rest ∧
    (run E (code v) 64 (deliver v e x top rest)).swapped = false ∧
    (run E (code v) 64 (deliver v e x top rest)).calls = [.userPrep, .schedExit, .dispatch] ∧
    (run E (code v) 64 (deliver v e x top rest)).stuck = false := by
  have hf := (frame_built E v e x top rest).1
  simp only [hx, ne_eq, not_false_eq_true, decide_true] at hf
  rw [code_eq, stubLen_eq] at hf
  have hc := calls_run E _ v _ x rest _ true [] hf
  rw [hd] at hc
  have hr := restore_user E _ v v' e' y rest _ true _ hc hy
  have hk' : 64 = toDispatch E v x + 2 + 21 +
      ((if E.smap = true then 20 else 21) - stubLen v) := by
    simp only [toDispatch, hx, ↓reduceIte, stubLen]; split <;> split <;> rfl
  rw [code_eq, hk', run_add, run_add, run_add, run_done _ _ _ (by rw [hr.1]; rfl)]
  exact hr

/-- info: 'Arch.Entry.frame_built' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms frame_built
/-- info: 'Arch.Entry.kernel_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kernel_path
/-- info: 'Arch.Entry.fault_lands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fault_lands
/-- info: 'Arch.Entry.user_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms user_path

end Arch.Entry
