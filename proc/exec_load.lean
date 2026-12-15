-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# proc/exec_load.lean

The hostile ELF walk emitted as exec_load.c. Header fields are
arbitrary words, reads and splices can fail. In every reachable
state no_wrap checks the arithmetic against uint64_t. Only the two
header reads are eager. Each nonempty segment gives one request to
replace whole pages of the unpublished mm in program header order.

The trusted primitive installs private VMAs for [page, split)
from fo, clipped at limit, and [split, stop) from anonymous zero
memory, or reports failure. A failed mm is discarded in full.
The site proofs cover the request, including the prefix before
p_vaddr and the limit on the final file page. The pager handles
actual EOF independently. See proc/INVARIANTS.md for the trusted
storage and the error contract. No shared stores (load_inv_tso).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.ExecLoad
open Model
variable {n : Nat}

/-! ## The program -/

def enoexec : Expr := .sym "ERR(ENOEXEC)" (2 ^ 64 - 8)
def enomem : Expr := .sym "ERR(ENOMEM)" (2 ^ 64 - 12)
/-- The image cannot be placed: the caller dies of SIGSEGV past its
point of no return, as on Linux. -/
def einval : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)
def pageSize : Expr := .sym "PAGE_SIZE" 4096
/-- The lowest address of the initial stack: no segment reaches it. -/
def stackBase : Expr := .sym "EXEC_STACK_BASE" 140737488285696
def userTop : Expr := .sym "USER_TOP" 140737488355328
/-- The lowest address a segment may have (Linux's mmap_min_addr). -/
def minAddr : Expr := .sym "EXEC_MIN_ADDR" 65536
/-- File offsets are below this (Linux's loff_t is signed). -/
def offMax : Expr := .sym "EXEC_OFF_MAX" (2 ^ 63)
def phMax : Expr := .sym "ELF_PHNUM_MAX" 73
def ehSize : Expr := .sym "ELF_EHDR_SIZE" 64
def phSize : Expr := .sym "ELF_PHDR_SIZE" 56
def ptLoad : Expr := .sym "PT_LOAD" 1
def protW : Expr := .sym "SPACE_PROT_W" 1
def protX : Expr := .sym "SPACE_PROT_X" 2

def word (x : String) : Stmt := .choose x (.lit (2 ^ 64))
def flag (x : String) : Stmt := .choose x (.lit 2)

def sizeCall : String := "len = exec_image_size(L)"
def readEhdrCall : String := "ok = exec_read_ehdr(L, eh)"
def staticCall : String := "ok = elf_ehdr_static(eh)"
def phoffCall : String := "phoff = elf_eh_phoff(eh)"
def phnumCall : String := "phnum = elf_eh_phnum(eh)"
def entryCall : String := "entry = elf_eh_entry(eh)"
def readPhdrsCall : String := "ok = exec_read_phdrs(L, ph, phoff, phnum)"
def ptypeCall : String := "ptype = elf_ph_type(ph, i)"
def pwCall : String := "pw = elf_ph_w(ph, i)"
def pxCall : String := "px = elf_ph_x(ph, i)"
def poffCall : String := "poff = elf_ph_offset(ph, i)"
def pvaCall : String := "pva = elf_ph_vaddr(ph, i)"
def pfszCall : String := "pfsz = elf_ph_filesz(ph, i)"
def pmszCall : String := "pmsz = elf_ph_memsz(ph, i)"
def mapCall : String :=
  "ok = exec_segment(L, page, split, stop, fo, limit, prot)"
def unlimited : Expr := .sym "UINT64_MAX" 18446744073709551615
def setCall : String := "exec_load_set(L, entry, phdr, end, phnum)"

/-- Statements in sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- `if c1 then s1 else if c2 then s2 ... else e`. -/
def chain : List (Cond × Stmt) → Stmt → Stmt
  | [], e => e
  | (c, s) :: r, e => .ite c s (chain r e)

/-- AT_PHDR: where the program headers are mapped, if this segment
holds them. -/
def notePhdr : Stmt :=
  .seq (.assign "fend" (.add (.var "poff") (.var "pfsz")))
    (.ite (.and (.or (.lt (.var "poff") (.var "phoff")) (.eq (.var "poff") (.var "phoff")))
                (.lt (.var "phoff") (.var "fend")))
      (.assign "phdr" (.add (.var "pva") (.sub (.var "phoff") (.var "poff")))) .skip)

/-- Round up once per boundary, including an aligned end. -/
def roundUp (x : Expr) : Expr :=
  let y := Expr.add x (.lit 4095)
  .sub y (.mod y pageSize)

/-- A segment that passed its checks: its permission, the image's
end, its file pages, the rest. -/
def place : Stmt :=
  seqs [
    .assign "prot" (.lit 0),
    .ite (.eq (.var "pw") (.lit 1)) (.assign "prot" protW) .skip,
    .ite (.eq (.var "px") (.lit 1)) (.assign "prot" protX) .skip,
    .assign "top" (.add (.var "pva") (.var "pmsz")),
    .ite (.lt (.var "end") (.var "top")) (.assign "end" (.var "top")) .skip,
    .assign "page" (.sub (.var "pva") (.var "vo")),
    .assign "fo" (.sub (.var "poff") (.var "vo")),
    .assign "stop" (roundUp (.var "top")),
    .assign "split" (.var "page"),
    .ite (.lt (.lit 0) (.var "pfsz"))
      (.assign "split" (roundUp (.add (.var "pva") (.var "pfsz")))) .skip,
    .assign "limit" unlimited,
    .ite (.lt (.var "pfsz") (.var "pmsz"))
      (.assign "limit" (.add (.var "poff") (.var "pfsz"))) .skip,
    .assign "ok" (.lit 1),
    .ite (.lt (.lit 0) (.var "pmsz")) (.call mapCall (flag "ok")) .skip,
    .ite (.eq (.var "ok") (.lit 0)) (.assign "r" enomem) notePhdr ]

/-- One PT_LOAD segment, its fields read. A segment writable and
executable is refused; one that cannot be placed (more file bytes
than memory, reaching the stack's base or wrapping, below
EXEC_MIN_ADDR, a file offset past EXEC_OFF_MAX or not congruent to
its address in the page) is ERR(EINVAL). -/
def segment : Stmt :=
  seqs [
    .assign "vo" (.mod (.var "pva") pageSize),
    .assign "fo" (.mod (.var "poff") pageSize),
    chain [
      (.and (.eq (.var "pw") (.lit 1)) (.eq (.var "px") (.lit 1)), .assign "r" enoexec),
      (.lt (.var "pmsz") (.var "pfsz"), .assign "r" einval),
      (.or (.lt stackBase (.var "pva")) (.eq (.var "pva") stackBase), .assign "r" einval),
      (.lt (.sub stackBase (.var "pva")) (.var "pmsz"), .assign "r" einval),
      (.lt (.var "pva") minAddr, .assign "r" einval),
      (.or (.lt offMax (.var "poff")) (.eq (.var "poff") offMax), .assign "r" einval),
      (.ne (.var "vo") (.var "fo"), .assign "r" einval) ]
      place ]

/-- The program headers, in order, until one fails. -/
def segments : Stmt :=
  .seq (.assign "i" (.lit 0))
  (.«while» (.and (.lt (.var "i") (.var "phnum")) (.eq (.var "r") (.lit 0)))
    (seqs [
      .call ptypeCall (word "ptype"),
      .ite (.eq (.var "ptype") ptLoad)
        (seqs [.call pwCall (flag "pw"), .call pxCall (flag "px"), .call poffCall (word "poff"),
               .call pvaCall (word "pva"), .call pfszCall (word "pfsz"),
               .call pmszCall (word "pmsz"), segment])
        .skip,
      .assign "i" (.add (.var "i") (.lit 1)) ]))

/-- The header read and found an x86-64 executable: its program
headers, at least one and at most a page of them, inside the file,
then the segments; an entry outside the user half cannot be entered. -/
def body : Stmt :=
  seqs [
    .call phoffCall (word "phoff"),
    .call phnumCall (.choose "phnum" (.lit (2 ^ 16))),
    .call entryCall (word "entry"),
    chain [
      (.or (.eq (.var "phnum") (.lit 0))
           (.or (.lt phMax (.var "phnum")) (.lt (.var "len") (.var "phoff"))), .assign "r" enoexec) ]
      (.seq (.assign "phbytes" (.mul (.var "phnum") phSize))
      (chain [
        (.lt (.sub (.var "len") (.var "phoff")) (.var "phbytes"), .assign "r" enoexec) ]
        (.seq (.call readPhdrsCall (flag "ok"))
        (.ite (.eq (.var "ok") (.lit 0)) (.assign "r" enoexec)
          (.seq segments
          (.ite (.and (.eq (.var "r") (.lit 0))
                      (.or (.lt userTop (.var "entry")) (.eq (.var "entry") userTop)))
            (.assign "r" einval) .skip)))))) ]

/-- `exec_elf_load(L, eh, ph)`. -/
def elfLoad : Stmt :=
  .block (seqs [
    .assign "r" (.lit 0),
    .assign "end" (.lit 0),
    .assign "phdr" (.lit 0),
    .call sizeCall (word "len"),
    chain [ (.lt (.var "len") ehSize, .assign "r" enoexec) ]
      (.seq (.call readEhdrCall (flag "ok"))
      (.ite (.eq (.var "ok") (.lit 0)) (.assign "r" enoexec)
        (.seq (.call staticCall (flag "ok"))
        (.ite (.eq (.var "ok") (.lit 0)) (.assign "r" enoexec) body)))),
    .ite (.eq (.var "r") (.lit 0)) (.prim setCall) .skip ])

/-- What every CPU in the proof runs, forever: any image. -/
def test : Stmt := .«while» .tt elfLoad

def prog : List Instr := compile test 0

/-- The flat program, as a literal: what the proofs name pcs of and
what proc/exec_load_sim.py reads. -/
def progL : List Instr :=
    [
      .br (.tt) 106,   -- 0
      .assign "r" (.lit 0),   -- 1
      .assign "end" (.lit 0),   -- 2
      .assign "phdr" (.lit 0),   -- 3
      .choose "len" (.lit 18446744073709551616),   -- 4
      .br (.lt (.var "len") (.sym "ELF_EHDR_SIZE" 64)) 8,   -- 5
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 6
      .jmp 102,   -- 7
      .choose "ok" (.lit 2),   -- 8
      .br (.eq (.var "ok") (.lit 0)) 12,   -- 9
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 10
      .jmp 102,   -- 11
      .choose "ok" (.lit 2),   -- 12
      .br (.eq (.var "ok") (.lit 0)) 16,   -- 13
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 14
      .jmp 102,   -- 15
      .choose "phoff" (.lit 18446744073709551616),   -- 16
      .choose "phnum" (.lit 65536),   -- 17
      .choose "entry" (.lit 18446744073709551616),   -- 18
      .br (.or (.eq (.var "phnum") (.lit 0)) (.or (.lt (.sym "ELF_PHNUM_MAX" 73) (.var "phnum")) (.lt (.var "len") (.var "phoff")))) 22,   -- 19
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 20
      .jmp 102,   -- 21
      .assign "phbytes" (.mul (.var "phnum") (.sym "ELF_PHDR_SIZE" 56)),   -- 22
      .br (.lt (.sub (.var "len") (.var "phoff")) (.var "phbytes")) 26,   -- 23
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 24
      .jmp 102,   -- 25
      .choose "ok" (.lit 2),   -- 26
      .br (.eq (.var "ok") (.lit 0)) 30,   -- 27
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 28
      .jmp 102,   -- 29
      .assign "i" (.lit 0),   -- 30
      .br (.and (.lt (.var "i") (.var "phnum")) (.eq (.var "r") (.lit 0))) 99,   -- 31
      .choose "ptype" (.lit 18446744073709551616),   -- 32
      .br (.eq (.var "ptype") (.sym "PT_LOAD" 1)) 97,   -- 33
      .choose "pw" (.lit 2),   -- 34
      .choose "px" (.lit 2),   -- 35
      .choose "poff" (.lit 18446744073709551616),   -- 36
      .choose "pva" (.lit 18446744073709551616),   -- 37
      .choose "pfsz" (.lit 18446744073709551616),   -- 38
      .choose "pmsz" (.lit 18446744073709551616),   -- 39
      .assign "vo" (.mod (.var "pva") (.sym "PAGE_SIZE" 4096)),   -- 40
      .assign "fo" (.mod (.var "poff") (.sym "PAGE_SIZE" 4096)),   -- 41
      .br (.and (.eq (.var "pw") (.lit 1)) (.eq (.var "px") (.lit 1))) 45,   -- 42
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 43
      .jmp 96,   -- 44
      .br (.lt (.var "pmsz") (.var "pfsz")) 48,   -- 45
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 46
      .jmp 96,   -- 47
      .br (.or (.lt (.sym "EXEC_STACK_BASE" 140737488285696) (.var "pva")) (.eq (.var "pva") (.sym "EXEC_STACK_BASE" 140737488285696))) 51,   -- 48
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 49
      .jmp 96,   -- 50
      .br (.lt (.sub (.sym "EXEC_STACK_BASE" 140737488285696) (.var "pva")) (.var "pmsz")) 54,   -- 51
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 52
      .jmp 96,   -- 53
      .br (.lt (.var "pva") (.sym "EXEC_MIN_ADDR" 65536)) 57,   -- 54
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 55
      .jmp 96,   -- 56
      .br (.or (.lt (.sym "EXEC_OFF_MAX" 9223372036854775808) (.var "poff")) (.eq (.var "poff") (.sym "EXEC_OFF_MAX" 9223372036854775808))) 60,   -- 57
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 58
      .jmp 96,   -- 59
      .br (.ne (.var "vo") (.var "fo")) 63,   -- 60
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 61
      .jmp 96,   -- 62
      .assign "prot" (.lit 0),   -- 63
      .br (.eq (.var "pw") (.lit 1)) 67,   -- 64
      .assign "prot" (.sym "SPACE_PROT_W" 1),   -- 65
      .jmp 67,   -- 66
      .br (.eq (.var "px") (.lit 1)) 70,   -- 67
      .assign "prot" (.sym "SPACE_PROT_X" 2),   -- 68
      .jmp 70,   -- 69
      .assign "top" (.add (.var "pva") (.var "pmsz")),   -- 70
      .br (.lt (.var "end") (.var "top")) 74,   -- 71
      .assign "end" (.var "top"),   -- 72
      .jmp 74,   -- 73
      .assign "page" (.sub (.var "pva") (.var "vo")),   -- 74
      .assign "fo" (.sub (.var "poff") (.var "vo")),   -- 75
      .assign "stop" (.sub (.add (.var "top") (.lit 4095)) (.mod (.add (.var "top") (.lit 4095)) (.sym "PAGE_SIZE" 4096))),   -- 76
      .assign "split" (.var "page"),   -- 77
      .br (.lt (.lit 0) (.var "pfsz")) 81,   -- 78
      .assign "split" (.sub (.add (.add (.var "pva") (.var "pfsz")) (.lit 4095)) (.mod (.add (.add (.var "pva") (.var "pfsz")) (.lit 4095)) (.sym "PAGE_SIZE" 4096))),   -- 79
      .jmp 81,   -- 80
      .assign "limit" (.sym "UINT64_MAX" 18446744073709551615),   -- 81
      .br (.lt (.var "pfsz") (.var "pmsz")) 85,   -- 82
      .assign "limit" (.add (.var "poff") (.var "pfsz")),   -- 83
      .jmp 85,   -- 84
      .assign "ok" (.lit 1),   -- 85
      .br (.lt (.lit 0) (.var "pmsz")) 89,   -- 86
      .choose "ok" (.lit 2),   -- 87
      .jmp 89,   -- 88
      .br (.eq (.var "ok") (.lit 0)) 92,   -- 89
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 90
      .jmp 96,   -- 91
      .assign "fend" (.add (.var "poff") (.var "pfsz")),   -- 92
      .br (.and (.or (.lt (.var "poff") (.var "phoff")) (.eq (.var "poff") (.var "phoff"))) (.lt (.var "phoff") (.var "fend"))) 96,   -- 93
      .assign "phdr" (.add (.var "pva") (.sub (.var "phoff") (.var "poff"))),   -- 94
      .jmp 96,   -- 95
      .jmp 97,   -- 96
      .assign "i" (.add (.var "i") (.lit 1)),   -- 97
      .jmp 31,   -- 98
      .br (.and (.eq (.var "r") (.lit 0)) (.or (.lt (.sym "USER_TOP" 140737488355328) (.var "entry")) (.eq (.var "entry") (.sym "USER_TOP" 140737488355328)))) 102,   -- 99
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 100
      .jmp 102,   -- 101
      .br (.eq (.var "r") (.lit 0)) 105,   -- 102
      .prim "exec_load_set(L, entry, phdr, end, phnum)",   -- 103
      .jmp 105,   -- 104
      .jmp 0   -- 105
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 16000 in
theorem prog_length : progL.length = 106 := by decide

/-! ## The invariant

By pc (progL). At 87 all arguments to exec_segment are live. -/
def InvCpu (c : Cpu) : Prop :=
  (5 ≤ c.pc ∧ c.pc ≤ 104 → c.l "len" < 18446744073709551616) ∧
  (3 ≤ c.pc ∧ c.pc ≤ 104 → c.l "end" ≤ 140737488285696) ∧
  (4 ≤ c.pc ∧ c.pc ≤ 104 → c.l "phdr" < 140737488285696) ∧
  (c.pc = 8 → 64 ≤ c.l "len") ∧
  (c.pc = 7 ∨ c.pc = 11 ∨ c.pc = 15 ∨ c.pc = 21 ∨ c.pc = 25 ∨ c.pc = 29 ∨ c.pc = 101 → c.l "r" ≠ 0) ∧
  (22 ≤ c.pc ∧ c.pc ≤ 101 → 1 ≤ c.l "phnum" ∧ c.l "phnum" ≤ 73 ∧ c.l "phoff" ≤ c.l "len") ∧
  (c.pc = 23 → c.l "phbytes" = c.l "phnum" * 56) ∧
  (26 ≤ c.pc ∧ c.pc ≤ 101 → c.l "phoff" + c.l "phnum" * 56 ≤ c.l "len") ∧
  (32 ≤ c.pc ∧ c.pc ≤ 97 → c.l "i" < c.l "phnum") ∧
  (35 ≤ c.pc ∧ c.pc ≤ 96 → c.l "pw" ≤ 1) ∧
  (36 ≤ c.pc ∧ c.pc ≤ 96 → c.l "px" ≤ 1) ∧
  (41 ≤ c.pc ∧ c.pc ≤ 95 → c.l "vo" = c.l "pva" % 4096) ∧
  (42 ≤ c.pc ∧ c.pc ≤ 60 → c.l "fo" = c.l "poff" % 4096) ∧
  (45 ≤ c.pc ∧ c.pc ≤ 95 → c.l "pw" + c.l "px" ≤ 1) ∧
  (48 ≤ c.pc ∧ c.pc ≤ 95 → c.l "pfsz" ≤ c.l "pmsz") ∧
  (51 ≤ c.pc ∧ c.pc ≤ 95 → c.l "pva" < 140737488285696) ∧
  (54 ≤ c.pc ∧ c.pc ≤ 95 → c.l "pva" + c.l "pmsz" ≤ 140737488285696) ∧
  (57 ≤ c.pc ∧ c.pc ≤ 95 → 65536 ≤ c.l "pva") ∧
  (60 ≤ c.pc ∧ c.pc ≤ 95 → c.l "poff" < 9223372036854775808) ∧
  (63 ≤ c.pc ∧ c.pc ≤ 95 → c.l "poff" % 4096 = c.l "pva" % 4096) ∧
  (c.pc = 64 → c.l "prot" = 0) ∧
  (c.pc = 65 → c.l "pw" = 1) ∧
  (c.pc = 66 ∨ c.pc = 67 → c.l "prot" = c.l "pw") ∧
  (c.pc = 68 → c.l "px" = 1 ∧ c.l "prot" = c.l "pw") ∧
  (69 ≤ c.pc ∧ c.pc ≤ 95 → c.l "prot" = c.l "pw" + 2 * c.l "px") ∧
  (71 ≤ c.pc ∧ c.pc ≤ 95 → c.l "top" = c.l "pva" + c.l "pmsz") ∧
  (75 ≤ c.pc ∧ c.pc ≤ 87 → c.l "page" + c.l "vo" = c.l "pva") ∧
  (76 ≤ c.pc ∧ c.pc ≤ 87 → c.l "fo" + c.l "vo" = c.l "poff") ∧
  (77 ≤ c.pc ∧ c.pc ≤ 87 → c.l "stop" = c.l "top" + 4095 - (c.l "top" + 4095) % 4096) ∧
  (c.pc = 78 → c.l "split" = c.l "page") ∧
  (c.pc = 79 → 0 < c.l "pfsz") ∧
  (80 ≤ c.pc ∧ c.pc ≤ 87 →
    (c.l "pfsz" = 0 ∧ c.l "split" = c.l "page") ∨
    (0 < c.l "pfsz" ∧ c.l "split" = c.l "pva" + c.l "pfsz" + 4095 -
      (c.l "pva" + c.l "pfsz" + 4095) % 4096)) ∧
  (c.pc = 82 → c.l "limit" = 18446744073709551615) ∧
  (c.pc = 83 → c.l "pfsz" < c.l "pmsz") ∧
  (84 ≤ c.pc ∧ c.pc ≤ 87 →
    (c.l "pfsz" = c.l "pmsz" ∧ c.l "limit" = 18446744073709551615) ∨
    (c.l "pfsz" < c.l "pmsz" ∧ c.l "limit" = c.l "poff" + c.l "pfsz")) ∧
  (c.pc = 87 → 0 < c.l "pmsz") ∧
  (c.pc = 93 → c.l "fend" = c.l "poff" + c.l "pfsz") ∧
  (c.pc = 94 → c.l "poff" ≤ c.l "phoff" ∧ c.l "phoff" < c.l "poff" + c.l "pfsz") ∧
  (c.pc = 102 → (c.l "r" = 0 → c.l "entry" < 140737488355328 ∧ 1 ≤ c.l "phnum" ∧ c.l "phnum" ≤ 73)) ∧
  (c.pc = 103 → c.l "entry" < 140737488355328 ∧ 1 ≤ c.l "phnum" ∧ c.l "phnum" ≤ 73)

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init]

/-- A step of CPU `k` leaves every other CPU as it was. -/
theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

/-- The closer for one pc, syscall/dispatch.lean's and files/rw.lean's:
rewrite the step, cut the old invariant down to the clauses holding
this pc, split a branch into its arms, cut the goal down, open the
expressions and the `upd`s, split the `if` a `choose` leaves in a
local's value, and leave the arithmetic to `omega`. -/
macro "ld_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      simp only [step, prog_eq, progL, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self, or_self,
                     or_false, false_or, or_true, true_or] at $hi:ident
      (try split)
        <;> (try simp only [InvCpu,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self,
                            or_self, or_false, false_or, or_true, true_or])
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false] at *)
        <;> (try split)
        <;> (try simp only [and_true, true_and])
        <;> (first | omega | trivial)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 28) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 0 .. 28 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       ld_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 28 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 56) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 28 .. 56 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       ld_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 56 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 84) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 56 .. 84 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       ld_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w3 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 84 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 100000) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 84 .. 106 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       ld_closer hp hi)
    | (have hc := h c
       have hnone : prog[(s.cpu c).pc]? = none := by
         rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
       simp only [step, hnone]; exact hc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    by_cases h0 : (s.cpu c).pc < 28
    · exact inv_step_w0 s c v h (by omega) h0
    by_cases h1 : (s.cpu c).pc < 56
    · exact inv_step_w1 s c v h (by omega) h1
    by_cases h2 : (s.cpu c).pc < 84
    · exact inv_step_w2 s c v h (by omega) h2
    by_cases h3 : (s.cpu c).pc < 100000
    · exact inv_step_w3 s c v h (by omega) h3
    · have hc := h c
      have hnone : prog[(s.cpu c).pc]? = none := by
        rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
      simp only [step, hnone]; exact hc
  · rw [step_other s k c v hck]; exact h c

/-- In every reachable state of any number of CPUs, every CPU
satisfies the invariant. -/
theorem load_inv (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c


/-! ## The sites -/

/-- Read one pc's facts out of the invariant. -/
macro "at_site " hc:ident hs:ident : tactic =>
  `(tactic| (
      simp only [InvCpu] at $hc:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self, or_self,
                 or_false, false_or, or_true, true_or] at $hc:ident
      omega))

/-- The header's read is inside the file. -/
theorem ehdr_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 8) : 64 ≤ (s.cpu c).l "len" := by
  have hc := load_inv n h c
  at_site hc hs

/-- The program headers' read is inside the file and the buffer. -/
theorem phdrs_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 26) :
    1 ≤ (s.cpu c).l "phnum" ∧ (s.cpu c).l "phnum" ≤ 73 ∧
    (s.cpu c).l "phoff" + (s.cpu c).l "phnum" * 56 ≤ (s.cpu c).l "len" := by
  have hc := load_inv n h c
  at_site hc hs

/-- A program header's field is read at an index that was read. -/
theorem field_index (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : 32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 39) :
    (s.cpu c).l "i" < (s.cpu c).l "phnum" ∧ (s.cpu c).l "phnum" ≤ 73 := by
  have hc := load_inv n h c
  have hp : (s.cpu c).pc = 32 ∨ (s.cpu c).pc = 33 ∨ (s.cpu c).pc = 34 ∨ (s.cpu c).pc = 35 ∨
      (s.cpu c).pc = 36 ∨ (s.cpu c).pc = 37 ∨ (s.cpu c).pc = 38 ∨ (s.cpu c).pc = 39 := by omega
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp <;> at_site hc hp

/-- The request partitions the rounded segment, including pure bss.
Both intervals have the same W^X permission. -/
theorem segment_interval (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 87) :
    let l := (s.cpu c).l
    65536 ≤ l "page" ∧ l "page" = l "pva" - l "pva" % 4096 ∧
    l "page" % 4096 = 0 ∧ l "split" % 4096 = 0 ∧ l "stop" % 4096 = 0 ∧
    l "page" ≤ l "split" ∧ l "split" ≤ l "stop" ∧ l "page" < l "stop" ∧
    l "pva" + l "pmsz" ≤ l "stop" ∧ l "stop" < l "pva" + l "pmsz" + 4096 ∧
    l "stop" ≤ 140737488285696 ∧
    (l "pfsz" = 0 ↔ l "split" = l "page") ∧
    (0 < l "pfsz" → l "pva" + l "pfsz" ≤ l "split" ∧
      l "split" < l "pva" + l "pfsz" + 4096) ∧
    l "prot" = l "pw" + 2 * l "px" ∧ l "prot" ≤ 2 := by
  have hc := load_inv n h c
  dsimp only
  at_site hc hs

/-- Even the leading prefix comes from the congruent file page. -/
theorem byte_source (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 87) (x : Nat)
    (lo : (s.cpu c).l "page" ≤ x) (hi : x < (s.cpu c).l "split") :
    let l := (s.cpu c).l
    l "fo" % 4096 = 0 ∧ l "fo" + (x - l "page") < 18446744073709551616 ∧
    l "fo" + (x - l "page") + l "pva" = l "poff" + x := by
  have hc := load_inv n h c
  dsimp only
  at_site hc hs

/-- Exactly which bytes survive ELF clipping, before applying EOF. -/
theorem clipped_tail (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 87) (x : Nat)
    (lo : (s.cpu c).l "page" ≤ x) (hi : x < (s.cpu c).l "split") :
    let l := (s.cpu c).l
    l "fo" + (x - l "page") < l "limit" ↔
      l "pfsz" = l "pmsz" ∨ x < l "pva" + l "pfsz" := by
  have hc := load_inv n h c
  dsimp only
  at_site hc hs

/-- What a successful load reports. -/
theorem set_result (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 103) :
    (s.cpu c).l "entry" < 140737488355328 ∧
    (s.cpu c).l "end" ≤ 140737488285696 ∧ (s.cpu c).l "phdr" < 140737488285696 ∧
    1 ≤ (s.cpu c).l "phnum" ∧ (s.cpu c).l "phnum" ≤ 73 := by
  have hc := load_inv n h c
  at_site hc hs

/-! ## No arithmetic wraps -/

/-- An expression's value in the model is its value in uint64_t. -/
def Fits (c : Cpu) : Expr → Prop
  | .add a b => Fits c a ∧ Fits c b ∧ a.eval c + b.eval c < 18446744073709551616
  | .mul a b => Fits c a ∧ Fits c b ∧ a.eval c * b.eval c < 18446744073709551616
  | .sub a b => Fits c a ∧ Fits c b ∧ b.eval c ≤ a.eval c
  | .mod a b => Fits c a ∧ Fits c b ∧ 0 < b.eval c
  | _ => True

def CondFits (c : Cpu) : Cond → Prop
  | .eq a b | .ne a b | .lt a b => Fits c a ∧ Fits c b
  | .and a b | .or a b => CondFits c a ∧ CondFits c b
  | .tt => True

def InstrFits (c : Cpu) : Instr → Prop
  | .assign _ e => Fits c e
  | .choose _ e => Fits c e
  | .br cnd _ => CondFits c cnd
  | _ => True

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- At every instruction of every reachable state, the arithmetic in
it does not wrap. -/
theorem no_wrap (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) {ins : Instr}
    (hins : prog[(s.cpu c).pc]? = some ins) : InstrFits (s.cpu c) ins := by
  have hi := load_inv n h c
  simp only [InvCpu] at hi
  rw [prog_eq] at hins
  pc_cases (s.cpu c).pc : 106 with hp
  all_goals first
    | (simp only [progL, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hins
       subst hins
       try simp only [hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
         and_false, true_implies, false_implies, implies_true, and_self, or_self,
         or_false, false_or, or_true, true_or] at hi
       simp only [InstrFits, CondFits, Fits, Expr.eval, true_and, and_true, and_self] <;>
         (first | trivial | omega))
    | (have hnone : progL[(s.cpu c).pc]? = none := by
         apply List.getElem?_eq_none; rw [prog_length]; omega
       rw [hnone] at hins; cases hins)

/-- info: 'Proc.ExecLoad.load_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms load_inv
/-- info: 'Proc.ExecLoad.no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_wrap

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by rw [prog_eq]; decide

/-- The invariant under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem load_inv_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    InvCpu (T.cpu c) :=
  load_inv n (ReachT_storeFree prog_storeFree h).1 c

/-! ## The sites are the only ones

The call texts of the body, in order: the calls given an offset into
the image, an index into the headers or a page of the new space are
the ones the theorems above are of. -/

def callTexts : Stmt → List String
  | .call t _ => [t]
  | .prim t => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

theorem calls_eq : callTexts elfLoad =
    [sizeCall, readEhdrCall, staticCall, phoffCall, phnumCall, entryCall, readPhdrsCall,
     ptypeCall, pwCall, pxCall, poffCall, pvaCall, pfszCall, pmszCall,
     mapCall, setCall] := by
  decide

/-- info: 'Proc.ExecLoad.prog_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms prog_eq
/-- info: 'Proc.ExecLoad.prog_length' does not depend on any axioms -/
#guard_msgs in #print axioms prog_length
/-- info: 'Proc.ExecLoad.inv_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inv_init
/-- info: 'Proc.ExecLoad.step_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms step_other
/-- info: 'Proc.ExecLoad.inv_step_w0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_step_w0
/-- info: 'Proc.ExecLoad.inv_step_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_step_w1
/-- info: 'Proc.ExecLoad.inv_step_w2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_step_w2
/-- info: 'Proc.ExecLoad.inv_step_w3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_step_w3
/-- info: 'Proc.ExecLoad.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_step
/-- info: 'Proc.ExecLoad.ehdr_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ehdr_within
/-- info: 'Proc.ExecLoad.phdrs_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phdrs_within
/-- info: 'Proc.ExecLoad.field_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms field_index
/-- info: 'Proc.ExecLoad.segment_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segment_interval
/-- info: 'Proc.ExecLoad.byte_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms byte_source
/-- info: 'Proc.ExecLoad.clipped_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clipped_tail
/-- info: 'Proc.ExecLoad.set_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_result
/-- info: 'Proc.ExecLoad.prog_storeFree' depends on axioms: [propext] -/
#guard_msgs in #print axioms prog_storeFree
/-- info: 'Proc.ExecLoad.load_inv_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms load_inv_tso
/-- info: 'Proc.ExecLoad.calls_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms calls_eq
end Proc.ExecLoad
