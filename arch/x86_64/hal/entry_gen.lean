-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.entry

/-!
# arch/x86_64/hal/entry_gen.lean

The printer for hal/entry.S: a stub for each of the 256 vectors
(`stub v`), the common code (`common`, printed once: every stub's
jump is to it), and the table of stub addresses hal/idt.c builds the
gates from. The assembly is the model's program because the model
printed it; `make check` fails if the checked-in file is not what
this prints.

What is read is the printer: `asm`, one mnemonic an instruction
(two lines for each compare-and-jump); a stub's `jmp` printed as
`jmp intr_common` whatever its index, the common code's first
instruction being what `code v` has at `stubLen v`; the three labels
of the common code at `atRegs`, `atReturnUser` and `atReturn`, the
only pcs of it a jump names (`targets`); and the table, `.quad
stub_v` in vector order.
-/

set_option warningAsError true

namespace Arch.Entry

def Reg.asm : Reg → String
  | .rax => "%rax" | .rbx => "%rbx" | .rcx => "%rcx" | .rdx => "%rdx"
  | .rsi => "%rsi" | .rdi => "%rdi" | .rbp => "%rbp"
  | .r8 => "%r8" | .r9 => "%r9" | .r10 => "%r10" | .r11 => "%r11"
  | .r12 => "%r12" | .r13 => "%r13" | .r14 => "%r14" | .r15 => "%r15"

def Fn.asm : Fn → String
  | .dispatch => "intr_dispatch"
  | .schedExit => "sched_irq_exit"
  | .userPrep => "user_return_prepare"

/-- The labels of the common code, by pc from its base. -/
def labels : List (Nat × String) :=
  [(atRegs, ".Lintr_regs"), (atReturnUser, "intr_return_user"), (atReturn, "intr_return")]

/-- The one label another file names: hal/user_entry.S's user_enter
joins the return there. -/
def globals : List String := ["intr_return_user"]

def labelOf (pc : Nat) : String :=
  match labels.find? (·.1 == pc) with
  | some l => l.2
  | none => "intr_undefined_label"

/-- The jump targets of the common code placed at 0: each has a
label, so no `intr_undefined_label` is printed. -/
def targets : List Nat :=
  (common 0).filterMap fun
    | .testCsJz _ t => some t
    | .smapJe t => some t
    | .jmp t => some t
    | _ => none

theorem targets_labelled : ∀ t ∈ targets, (labels.find? (·.1 == t)).isSome = true := by decide

/-- The text of one instruction of the common code placed at 0, or
of a stub (whose one jump is to the common code). -/
def Instr.asm : Instr → List String
  | .pushImm v => [s!"    pushq ${v}"]
  | .jmp _ => ["    jmp intr_common"]
  | .testCsJz i t => [s!"    testl $3, {8 * i}(%rsp)", s!"    jz {labelOf t}"]
  | .swapgs => ["    swapgs"]
  | .smapJe t => ["    cmpb $0, smap_enabled(%rip)", s!"    je {labelOf t}"]
  | .clac => ["    clac"]
  | .push r => [s!"    pushq {r.asm}"]
  | .pop r => [s!"    popq {r.asm}"]
  | .cld => ["    cld"]
  | .movRspRdi => ["    movq %rsp, %rdi"]
  | .call f => [s!"    call {f.asm}"]
  | .addRsp k => [s!"    addq ${8 * k}, %rsp"]
  | .iretq => ["    iretq"]

def stubLines (v : Nat) : List String :=
  ["    .align 8", s!"stub_{v}:"] ++ (stub v).flatMap Instr.asm

def commonLines : List String :=
  (List.range (common 0).length).flatMap fun pc =>
    (match labels.find? (·.1 == pc) with
     | some l => (if globals.contains l.2 then [s!"    .globl {l.2}"] else []) ++ [s!"{l.2}:"]
     | none => []) ++
    (match (common 0)[pc]? with
     | some i => i.asm
     | none => [])

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Generated from arch/x86_64/hal/entry.lean by `lake build
 * entry_gen`. Do not edit. Interrupt and exception entry: the HAL's
 * \"entry and exit\" guarantee (arch/INVARIANTS.md).
 *
 * Every vector has a stub that pushes a zero where the CPU pushed no
 * error code, then the vector number, and jumps to intr_common,
 * which pushes all general registers and calls intr_dispatch(frame)
 * with a pointer to the resulting struct trap_frame (hal/trap.h). On
 * return the registers are restored from the frame and iretq resumes
 * the context it names.
 *
 * Ring 3. An entry from ring 3 (the frame's cs has RPL 3) swaps GS so
 * %gs is this CPU's CCB, and clears AC when SMAP is on; the CPU took
 * the stack from the TSS's rsp0. The return to ring 3, after
 * sched_irq_exit, calls user_return_prepare with the frame and swaps
 * GS back; hal/user_entry.S's user_enter joins at intr_return_user
 * with a frame it built. Interrupts are masked throughout the exit
 * path.
 *
 * Stack alignment: the CPU aligns rsp to 16 before pushing the 5-word
 * interrupt frame; with the error code that is 48 bytes. Vector (8)
 * plus 15 registers (120) make 128, so rsp is 0 mod 16 at each call.
 *
 * The Lean file holds the model, the proofs (frame_built: the frame
 * at the call; kernel_path, entry_exit, fault_lands, user_path: what
 * a delivery resumes) and entry_gen.lean the printer that produced
 * this text. */
"

def emit : String :=
  header ++ "\n    .section .text\n\n" ++
  "\n".intercalate ((List.range 256).flatMap stubLines) ++
  "\n\nintr_common:\n" ++
  "\n".intercalate commonLines ++
  "\n\n/* Table of stub addresses, indexed by vector; idt.c builds gates from it. */\n" ++
  "    .section .rodata\n    .align 8\n    .globl intr_stubs\nintr_stubs:\n" ++
  "\n".intercalate ((List.range 256).map fun v => s!"    .quad stub_{v}") ++ "\n"

end Arch.Entry

def main : IO Unit := IO.print Arch.Entry.emit
