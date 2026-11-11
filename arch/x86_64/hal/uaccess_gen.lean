-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.uaccess_table

/-!
# arch/x86_64/hal/uaccess_gen.lean

The printer for hal/uaccess_site.S: the two raw copies and the
`.uaccess_fixup` section, emitted from `image`, the object
hal/uaccess.lean's and uaccess_table.lean's theorems are about. The
assembly is the model's program because the model printed it; a site
added to the code without its table entry fails `image_complete`
before any text exists, and `make check` fails if the checked-in
file is not what this prints.

What is read is the printer: `Instr.asm`, one mnemonic an
instruction (two lines for `jnsmap`: the `cmpb` of `smap_enabled`
and the `je`), a local label at every pc a jump or a table entry
names (`referenced`), each entry point's symbol at its pc
(`entries`), and each table entry a `.quad` pair of its site's and
its landing's labels. `entries_routines`: the symbols hal/user.c
calls name the routines the theorems are about; `labels_defined`:
every pc a jump or the table names is a pc of the code.
-/

set_option warningAsError true

namespace Arch.Uaccess

/-- The entry points hal/user.c calls, by pc. -/
def entries : List (Nat × String) :=
  [(copyIn, "uaccess_copy_in_raw"), (copyOut, "uaccess_copy_out_raw")]

/-- Each entry symbol names a routine of the image. -/
theorem entries_routines : ∀ e ∈ entries, Routine image e.1 := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact routine_in
  · rcases List.mem_cons.1 he with rfl | he
    · exact routine_out
    · cases he

/-- A pc some jump or table entry names. -/
def referenced (I : Image) (pc : Nat) : Bool :=
  I.code.any (fun i => i == .jnsmap pc) || I.table.any (fun e => e.1 == pc || e.2 == pc)

/-- Every referenced pc is an instruction of the code. -/
theorem labels_defined :
    ∀ pc, pc < 64 → referenced image pc = true → pc < image.code.length := by decide

def label (pc : Nat) : String := s!".Luaccess_{pc}"

/-- The text of one instruction. -/
def Instr.asm : Instr → List String
  | .movRcxRdx => ["    movq %rdx, %rcx"]
  | .jnsmap t => ["    cmpb $0, smap_enabled(%rip)", s!"    je {label t}"]
  | .stac => ["    stac"]
  | .clac => ["    clac"]
  | .repMovsb => ["    rep movsb"]
  | .movRaxRcx => ["    movq %rcx, %rax"]
  | .ret => ["    ret"]

/-- The code: at each pc its entry symbol, its label, its text. -/
def codeLines (I : Image) : List String :=
  (List.range I.code.length).flatMap fun pc =>
    ((entries.filter (·.1 == pc)).flatMap fun e => ["", s!"    .globl {e.2}", s!"{e.2}:"]) ++
    (if referenced I pc then [s!"{label pc}:"] else []) ++
    (match I.code[pc]? with
     | some i => i.asm
     | none => [])

/-- The table: a site's label and its landing's. -/
def tableLines (I : Image) : List String :=
  I.table.map fun e => s!"    .quad {label e.1}, {label e.2}"

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Generated from arch/x86_64/hal/uaccess.lean by `lake build
 * uaccess_gen`. Do not edit. The user-access sites: the two raw
 * copies hal/user.c calls with the thread's space installed and
 * preemption off, one rep movsb each between stac and clac when SMAP
 * is on, and the fix-up table that sends a fault at a site (ring 0,
 * CR2 below USER_TOP) to the instruction after it, where rcx holds
 * the bytes not copied. The Lean files hold the model, the proofs
 * (uaccess.lean: a checked copy stays in its range and returns the
 * residue; uaccess_table.lean: the table is complete) and the printer
 * that produced this text (uaccess_gen.lean). */
"

def emit (I : Image) : String :=
  header ++ "\n    .section .text\n" ++
  String.intercalate "\n" (codeLines I) ++
  "\n\n    .section .uaccess_fixup, \"a\"\n    .balign 8\n" ++
  String.intercalate "\n" (tableLines I) ++ "\n"

end Arch.Uaccess

def main : IO Unit :=
  IO.print (Arch.Uaccess.emit Arch.Uaccess.image)
