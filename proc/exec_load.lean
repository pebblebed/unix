-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# proc/exec_load.lean

The ELF loader's walk of an image a user supplies (proc/INVARIANTS.md,
"exec"): `exec_elf_load`, written in the shared language of
model/Lang.lean, proved against model/Sem.lean, and printed to
exec_load.c by exec_load_gen.lean. It reads the ELF header and the
program headers, checks them, and for each PT_LOAD segment asks for
the pages of the segment in the new space and reads the segment's
file bytes into their frames, a page at a time.

Every value the image supplies is hostile: the model draws each
header field and each program header's field as any number its C
type holds (`word`, a `choose` below 2^64; the header count below
2^16; a flag bit below 2), and a read or an allocation as succeeding
or not. What is proved is of every such image, in every reachable
state:

* `no_wrap`: no arithmetic wraps. At every instruction, every sum
  and product in it is below 2^64 and every difference has its
  subtrahend at most its minuend, so the model's natural numbers and
  the C's uint64_t compute the same values.
* `ehdr_within`, `phdrs_within`, `read_within`: every read of the
  image is inside the file: the header's 64 bytes, the program
  headers' `phnum * 56` at `phoff`, and each chunk of a segment
  `[src, src + nb)`, which is also inside the segment's file bytes,
  lands at the address the segment gives it (`src - p_offset =
  a - p_vaddr`) and fits the frame from its offset `po`
  (`po + nb ≤ PAGE_SIZE`).
* `field_index`: a program header's field is read at an index below
  the count read, at most ELF_PHNUM_MAX, the buffer's size.
* `frame_page`: every page asked of the new space is a page (a
  multiple of PAGE_SIZE), lies below the initial stack's base, hence
  inside the user half, and inside the segment's page-rounded
  extent, with the segment's permission, which is never writable and
  executable both.
* `set_result`: what a successful load reports: an entry in the user
  half and not 0, the image's end at most the stack's base, the
  program headers' address below it.

What the checks refuse, with ENOEXEC and nothing mapped beyond the
segments before: a file shorter than a header; a header that is not
an x86-64 ET_EXEC's (`elf_ehdr_static`); more than ELF_PHNUM_MAX
program headers, or headers past the file's end; a segment writable
and executable, with more file bytes than memory, with file bytes
past the file's end, or reaching the stack's base. A page that cannot
be had (memory, the image's page bound, or a page two segments share
with different permissions) or a read that fails is ENOMEM. Segments
may overlap and come in any order: a page two segments share with one
permission is the same frame, the later segment's file bytes over the
earlier's. What Linux does with each of these is the differential
test's (PLAN.md, the proof backlog, has what is owed).

What is assumed beyond the model, stated once here:

* The primitives (proc/exec_load_prims.h, trusted): the field
  getters return the fields of the header and of program header `i`
  as read; `exec_read_ehdr`, `exec_read_phdrs` and `exec_image_read`
  read exactly the bytes asked for or report failure;
  `exec_page_frame` returns the frame mapped at `page` with `prot`,
  making and mapping a zeroed one if none is, or nothing.
* The loops end because `exec_page_frame` gives at most
  EXEC_MAX_PAGES new pages to an image and each iteration moves to
  the next page: a bound in the primitive, not a theorem here.
* The program has no shared memory, so it is store-free
  (`prog_storeFree`) and the theorems hold under x86-TSO as under SC
  (`load_inv_tso`).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.ExecLoad
open Model

/-! ## The program -/

def enoexec : Expr := .sym "ERR(ENOEXEC)" (2 ^ 64 - 8)
def enomem : Expr := .sym "ERR(ENOMEM)" (2 ^ 64 - 12)
def pageSize : Expr := .sym "PAGE_SIZE" 4096
/-- The lowest address of the initial stack: no segment reaches it. -/
def stackBase : Expr := .sym "EXEC_STACK_BASE" 140737488285696
def userTop : Expr := .sym "USER_TOP" 140737488355328
def phMax : Expr := .sym "ELF_PHNUM_MAX" 16
def ehSize : Expr := .sym "ELF_EHDR_SIZE" 64
def phSize : Expr := .sym "ELF_PHDR_SIZE" 56
def ptLoad : Expr := .sym "PT_LOAD" 1
def protW : Expr := .sym "SPACE_PROT_W" 1
def protX : Expr := .sym "SPACE_PROT_X" 2

def word (x : String) : Stmt := .choose x (.lit (2 ^ 64))
def flag (x : String) : Stmt := .choose x (.lit 2)

def sizeCall : String := "len = exec_image_size(img)"
def readEhdrCall : String := "ok = exec_read_ehdr(img, eh)"
def staticCall : String := "ok = elf_ehdr_static(eh)"
def phoffCall : String := "phoff = elf_eh_phoff(eh)"
def phnumCall : String := "phnum = elf_eh_phnum(eh)"
def entryCall : String := "entry = elf_eh_entry(eh)"
def readPhdrsCall : String := "ok = exec_read_phdrs(img, ph, phoff, phnum)"
def ptypeCall : String := "ptype = elf_ph_type(ph, i)"
def pwCall : String := "pw = elf_ph_w(ph, i)"
def pxCall : String := "px = elf_ph_x(ph, i)"
def poffCall : String := "poff = elf_ph_offset(ph, i)"
def pvaCall : String := "pva = elf_ph_vaddr(ph, i)"
def pfszCall : String := "pfsz = elf_ph_filesz(ph, i)"
def pmszCall : String := "pmsz = elf_ph_memsz(ph, i)"
def frameCall : String := "fr = exec_page_frame(L, page, prot)"
def readCall : String := "rd = exec_image_read(img, src, fr, po, nb)"
def setCall : String := "exec_load_set(L, entry, phdr, end, phnum)"

/-- Cut the part of `[a, a + left)` in `a`'s page: `po` the offset in
the page, `page` its base, `nb` the bytes. -/
def cut : Stmt :=
  .seq (.assign "po" (.mod (.var "a") pageSize))
  (.seq (.assign "page" (.sub (.var "a") (.var "po")))
  (.seq (.assign "nb" (.sub pageSize (.var "po")))
        (.ite (.lt (.var "left") (.var "nb")) (.assign "nb" (.var "left")) .skip)))

def advance : Stmt :=
  .seq (.assign "a" (.add (.var "a") (.var "nb")))
       (.assign "left" (.sub (.var "left") (.var "nb")))

/-- The segment's file bytes, page by page into the frames. -/
def fileLoop : Stmt :=
  .«while» (.and (.lt (.lit 0) (.var "left")) (.eq (.var "ok") (.lit 1)))
    (.seq cut
    (.seq (.call frameCall (flag "fr"))
    (.ite (.eq (.var "fr") (.lit 0)) (.assign "ok" (.lit 0))
      (.seq (.call readCall (flag "rd"))
      (.ite (.eq (.var "rd") (.lit 0)) (.assign "ok" (.lit 0))
        (.seq advance (.assign "src" (.add (.var "src") (.var "nb")))))))))

/-- The rest of the segment: pages made, zero as made. -/
def zeroLoop : Stmt :=
  .«while» (.and (.lt (.lit 0) (.var "left")) (.eq (.var "ok") (.lit 1)))
    (.seq cut
    (.seq (.call frameCall (flag "fr"))
    (.ite (.eq (.var "fr") (.lit 0)) (.assign "ok" (.lit 0)) advance)))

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

/-- A segment that passed its checks: its permission, the image's
end, its file bytes, the rest. -/
def place : Stmt :=
  seqs [
    .assign "prot" (.lit 0),
    .ite (.eq (.var "pw") (.lit 1)) (.assign "prot" protW) .skip,
    .ite (.eq (.var "px") (.lit 1)) (.assign "prot" protX) .skip,
    .assign "top" (.add (.var "pva") (.var "pmsz")),
    .ite (.lt (.var "end") (.var "top")) (.assign "end" (.var "top")) .skip,
    .assign "a" (.var "pva"),
    .assign "left" (.var "pfsz"),
    .assign "src" (.var "poff"),
    .assign "ok" (.lit 1),
    fileLoop,
    .ite (.eq (.var "ok") (.lit 1))
      (.seq (.assign "left" (.sub (.var "pmsz") (.var "pfsz"))) zeroLoop) .skip,
    .ite (.eq (.var "ok") (.lit 0)) (.assign "r" enomem) notePhdr ]

/-- One PT_LOAD segment, its fields read. -/
def segment : Stmt :=
  chain [
    (.and (.eq (.var "pw") (.lit 1)) (.eq (.var "px") (.lit 1)), .assign "r" enoexec),
    (.or (.lt (.var "pmsz") (.var "pfsz")) (.lt (.var "len") (.var "poff")), .assign "r" enoexec),
    (.lt (.sub (.var "len") (.var "poff")) (.var "pfsz"), .assign "r" enoexec),
    (.or (.lt stackBase (.var "pva")) (.eq (.var "pva") stackBase), .assign "r" enoexec),
    (.lt (.sub stackBase (.var "pva")) (.var "pmsz"), .assign "r" enoexec) ]
    place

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
headers, bounded and inside the file, then the segments and the
entry. -/
def body : Stmt :=
  seqs [
    .call phoffCall (word "phoff"),
    .call phnumCall (.choose "phnum" (.lit (2 ^ 16))),
    .call entryCall (word "entry"),
    chain [
      (.or (.lt phMax (.var "phnum")) (.lt (.var "len") (.var "phoff")), .assign "r" enoexec) ]
      (.seq (.assign "phbytes" (.mul (.var "phnum") phSize))
      (chain [
        (.lt (.sub (.var "len") (.var "phoff")) (.var "phbytes"), .assign "r" enoexec) ]
        (.seq (.call readPhdrsCall (flag "ok"))
        (.ite (.eq (.var "ok") (.lit 0)) (.assign "r" enoexec)
          (.seq segments
          (.ite (.and (.eq (.var "r") (.lit 0))
                      (.or (.eq (.var "entry") (.lit 0))
                           (.or (.lt userTop (.var "entry")) (.eq (.var "entry") userTop))))
            (.assign "r" enoexec) .skip)))))) ]

/-- `exec_elf_load(L, img, eh, ph)`. -/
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
      .br .tt 123,   -- 0
      .assign "r" (.lit 0),   -- 1
      .assign "end" (.lit 0),   -- 2
      .assign "phdr" (.lit 0),   -- 3
      .choose "len" (.lit 18446744073709551616),   -- 4
      .br (.lt (.var "len") (.sym "ELF_EHDR_SIZE" 64)) 8,   -- 5
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 6
      .jmp 119,   -- 7
      .choose "ok" (.lit 2),   -- 8
      .br (.eq (.var "ok") (.lit 0)) 12,   -- 9
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 10
      .jmp 119,   -- 11
      .choose "ok" (.lit 2),   -- 12
      .br (.eq (.var "ok") (.lit 0)) 16,   -- 13
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 14
      .jmp 119,   -- 15
      .choose "phoff" (.lit 18446744073709551616),   -- 16
      .choose "phnum" (.lit 65536),   -- 17
      .choose "entry" (.lit 18446744073709551616),   -- 18
      .br (.or (.lt (.sym "ELF_PHNUM_MAX" 16) (.var "phnum")) (.lt (.var "len") (.var "phoff"))) 22,   -- 19
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 20
      .jmp 119,   -- 21
      .assign "phbytes" (.mul (.var "phnum") (.sym "ELF_PHDR_SIZE" 56)),   -- 22
      .br (.lt (.sub (.var "len") (.var "phoff")) (.var "phbytes")) 26,   -- 23
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 24
      .jmp 119,   -- 25
      .choose "ok" (.lit 2),   -- 26
      .br (.eq (.var "ok") (.lit 0)) 30,   -- 27
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 28
      .jmp 119,   -- 29
      .assign "i" (.lit 0),   -- 30
      .br (.and (.lt (.var "i") (.var "phnum")) (.eq (.var "r") (.lit 0))) 116,   -- 31
      .choose "ptype" (.lit 18446744073709551616),   -- 32
      .br (.eq (.var "ptype") (.sym "PT_LOAD" 1)) 114,   -- 33
      .choose "pw" (.lit 2),   -- 34
      .choose "px" (.lit 2),   -- 35
      .choose "poff" (.lit 18446744073709551616),   -- 36
      .choose "pva" (.lit 18446744073709551616),   -- 37
      .choose "pfsz" (.lit 18446744073709551616),   -- 38
      .choose "pmsz" (.lit 18446744073709551616),   -- 39
      .br (.and (.eq (.var "pw") (.lit 1)) (.eq (.var "px") (.lit 1))) 43,   -- 40
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 41
      .jmp 113,   -- 42
      .br (.or (.lt (.var "pmsz") (.var "pfsz")) (.lt (.var "len") (.var "poff"))) 46,   -- 43
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 44
      .jmp 113,   -- 45
      .br (.lt (.sub (.var "len") (.var "poff")) (.var "pfsz")) 49,   -- 46
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 47
      .jmp 113,   -- 48
      .br (.or (.lt (.sym "EXEC_STACK_BASE" 140737488285696) (.var "pva")) (.eq (.var "pva") (.sym "EXEC_STACK_BASE" 140737488285696))) 52,   -- 49
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 50
      .jmp 113,   -- 51
      .br (.lt (.sub (.sym "EXEC_STACK_BASE" 140737488285696) (.var "pva")) (.var "pmsz")) 55,   -- 52
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 53
      .jmp 113,   -- 54
      .assign "prot" (.lit 0),   -- 55
      .br (.eq (.var "pw") (.lit 1)) 59,   -- 56
      .assign "prot" (.sym "SPACE_PROT_W" 1),   -- 57
      .jmp 59,   -- 58
      .br (.eq (.var "px") (.lit 1)) 62,   -- 59
      .assign "prot" (.sym "SPACE_PROT_X" 2),   -- 60
      .jmp 62,   -- 61
      .assign "top" (.add (.var "pva") (.var "pmsz")),   -- 62
      .br (.lt (.var "end") (.var "top")) 66,   -- 63
      .assign "end" (.var "top"),   -- 64
      .jmp 66,   -- 65
      .assign "a" (.var "pva"),   -- 66
      .assign "left" (.var "pfsz"),   -- 67
      .assign "src" (.var "poff"),   -- 68
      .assign "ok" (.lit 1),   -- 69
      .br (.and (.lt (.lit 0) (.var "left")) (.eq (.var "ok") (.lit 1))) 89,   -- 70
      .assign "po" (.mod (.var "a") (.sym "PAGE_SIZE" 4096)),   -- 71
      .assign "page" (.sub (.var "a") (.var "po")),   -- 72
      .assign "nb" (.sub (.sym "PAGE_SIZE" 4096) (.var "po")),   -- 73
      .br (.lt (.var "left") (.var "nb")) 77,   -- 74
      .assign "nb" (.var "left"),   -- 75
      .jmp 77,   -- 76
      .choose "fr" (.lit 2),   -- 77
      .br (.eq (.var "fr") (.lit 0)) 81,   -- 78
      .assign "ok" (.lit 0),   -- 79
      .jmp 88,   -- 80
      .choose "rd" (.lit 2),   -- 81
      .br (.eq (.var "rd") (.lit 0)) 85,   -- 82
      .assign "ok" (.lit 0),   -- 83
      .jmp 88,   -- 84
      .assign "a" (.add (.var "a") (.var "nb")),   -- 85
      .assign "left" (.sub (.var "left") (.var "nb")),   -- 86
      .assign "src" (.add (.var "src") (.var "nb")),   -- 87
      .jmp 70,   -- 88
      .br (.eq (.var "ok") (.lit 1)) 106,   -- 89
      .assign "left" (.sub (.var "pmsz") (.var "pfsz")),   -- 90
      .br (.and (.lt (.lit 0) (.var "left")) (.eq (.var "ok") (.lit 1))) 105,   -- 91
      .assign "po" (.mod (.var "a") (.sym "PAGE_SIZE" 4096)),   -- 92
      .assign "page" (.sub (.var "a") (.var "po")),   -- 93
      .assign "nb" (.sub (.sym "PAGE_SIZE" 4096) (.var "po")),   -- 94
      .br (.lt (.var "left") (.var "nb")) 98,   -- 95
      .assign "nb" (.var "left"),   -- 96
      .jmp 98,   -- 97
      .choose "fr" (.lit 2),   -- 98
      .br (.eq (.var "fr") (.lit 0)) 102,   -- 99
      .assign "ok" (.lit 0),   -- 100
      .jmp 104,   -- 101
      .assign "a" (.add (.var "a") (.var "nb")),   -- 102
      .assign "left" (.sub (.var "left") (.var "nb")),   -- 103
      .jmp 91,   -- 104
      .jmp 106,   -- 105
      .br (.eq (.var "ok") (.lit 0)) 109,   -- 106
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 107
      .jmp 113,   -- 108
      .assign "fend" (.add (.var "poff") (.var "pfsz")),   -- 109
      .br (.and (.or (.lt (.var "poff") (.var "phoff")) (.eq (.var "poff") (.var "phoff"))) (.lt (.var "phoff") (.var "fend"))) 113,   -- 110
      .assign "phdr" (.add (.var "pva") (.sub (.var "phoff") (.var "poff"))),   -- 111
      .jmp 113,   -- 112
      .jmp 114,   -- 113
      .assign "i" (.add (.var "i") (.lit 1)),   -- 114
      .jmp 31,   -- 115
      .br (.and (.eq (.var "r") (.lit 0)) (.or (.eq (.var "entry") (.lit 0)) (.or (.lt (.sym "USER_TOP" 140737488355328) (.var "entry")) (.eq (.var "entry") (.sym "USER_TOP" 140737488355328))))) 119,   -- 116
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 117
      .jmp 119,   -- 118
      .br (.eq (.var "r") (.lit 0)) 122,   -- 119
      .prim "exec_load_set(L, entry, phdr, end, phnum)",   -- 120
      .jmp 122,   -- 121
      .jmp 0   -- 122
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

theorem prog_length : progL.length = 123 := by decide

/-! ## The invariant

By pc (`progL`). What the image supplies is any number; what the
checks leave is what the clauses say: the program headers inside the
file and the buffer (22 to 118), a segment's file bytes inside the
file and its extent below the stack's base (46 to 112), the
permission (56 to 112), and in the two loops (70 to 88, 91 to 104)
the part of the segment still to place, cut at a page boundary. -/
def InvCpu (c : Cpu) : Prop :=
  (5 ≤ c.pc ∧ c.pc ≤ 121 → c.l "len" < 18446744073709551616) ∧
  (3 ≤ c.pc ∧ c.pc ≤ 121 → c.l "end" ≤ 140737488285696) ∧
  (4 ≤ c.pc ∧ c.pc ≤ 121 → c.l "phdr" < 140737488285696) ∧
  (c.pc = 8 → 64 ≤ c.l "len") ∧
  (c.pc = 7 ∨ c.pc = 11 ∨ c.pc = 15 ∨ c.pc = 21 ∨ c.pc = 25 ∨ c.pc = 29 ∨ c.pc = 118 → c.l "r" ≠ 0) ∧
  (22 ≤ c.pc ∧ c.pc ≤ 118 → c.l "phnum" ≤ 16 ∧ c.l "phoff" ≤ c.l "len") ∧
  (c.pc = 23 → c.l "phbytes" = c.l "phnum" * 56) ∧
  (26 ≤ c.pc ∧ c.pc ≤ 118 → c.l "phoff" + c.l "phnum" * 56 ≤ c.l "len") ∧
  (32 ≤ c.pc ∧ c.pc ≤ 114 → c.l "i" < c.l "phnum") ∧
  (35 ≤ c.pc ∧ c.pc ≤ 113 → c.l "pw" ≤ 1) ∧
  (36 ≤ c.pc ∧ c.pc ≤ 113 → c.l "px" ≤ 1) ∧
  (43 ≤ c.pc ∧ c.pc ≤ 112 → c.l "pw" + c.l "px" ≤ 1) ∧
  (46 ≤ c.pc ∧ c.pc ≤ 112 → c.l "pfsz" ≤ c.l "pmsz" ∧ c.l "poff" ≤ c.l "len") ∧
  (49 ≤ c.pc ∧ c.pc ≤ 112 → c.l "poff" + c.l "pfsz" ≤ c.l "len") ∧
  (52 ≤ c.pc ∧ c.pc ≤ 112 → c.l "pva" < 140737488285696) ∧
  (55 ≤ c.pc ∧ c.pc ≤ 112 → c.l "pva" + c.l "pmsz" ≤ 140737488285696) ∧
  (c.pc = 56 → c.l "prot" = 0) ∧
  (c.pc = 57 → c.l "pw" = 1) ∧
  (c.pc = 58 ∨ c.pc = 59 → c.l "prot" = c.l "pw") ∧
  (c.pc = 60 → c.l "px" = 1 ∧ c.l "prot" = c.l "pw") ∧
  (61 ≤ c.pc ∧ c.pc ≤ 112 → c.l "prot" = c.l "pw" + 2 * c.l "px") ∧
  (63 ≤ c.pc ∧ c.pc ≤ 64 → c.l "top" = c.l "pva" + c.l "pmsz") ∧
  (67 ≤ c.pc ∧ c.pc ≤ 105 → c.l "pva" ≤ c.l "a") ∧
  (c.pc = 67 → c.l "a" = c.l "pva") ∧
  (c.pc = 68 → c.l "a" = c.l "pva" ∧ c.l "left" = c.l "pfsz") ∧
  (c.pc = 69 → c.l "a" = c.l "pva" ∧ c.l "left" = c.l "pfsz" ∧ c.l "src" = c.l "poff") ∧
  ((70 ≤ c.pc ∧ c.pc ≤ 85) ∨ c.pc = 88 →
    c.l "a" + c.l "left" = c.l "pva" + c.l "pfsz" ∧ c.l "src" + c.l "left" = c.l "poff" + c.l "pfsz") ∧
  (c.pc = 86 → c.l "a" + c.l "left" = c.l "pva" + c.l "pfsz" + c.l "nb" ∧
    c.l "src" + c.l "left" = c.l "poff" + c.l "pfsz" ∧ c.l "nb" ≤ c.l "left") ∧
  (c.pc = 87 → c.l "a" + c.l "left" = c.l "pva" + c.l "pfsz" ∧
    c.l "src" + c.l "left" + c.l "nb" = c.l "poff" + c.l "pfsz") ∧
  (71 ≤ c.pc ∧ c.pc ≤ 85 → 0 < c.l "left") ∧
  (72 ≤ c.pc ∧ c.pc ≤ 85 → c.l "po" = c.l "a" % 4096) ∧
  (73 ≤ c.pc ∧ c.pc ≤ 85 → c.l "page" + c.l "po" = c.l "a") ∧
  (c.pc = 74 → c.l "nb" + c.l "po" = 4096) ∧
  (c.pc = 75 → c.l "po" + c.l "left" < 4096) ∧
  (76 ≤ c.pc ∧ c.pc ≤ 85 → c.l "po" + c.l "nb" ≤ 4096 ∧ 1 ≤ c.l "nb" ∧ c.l "nb" ≤ c.l "left") ∧
  (c.pc = 89 → c.l "a" + c.l "left" = c.l "pva" + c.l "pfsz" ∧ (c.l "ok" = 1 → c.l "left" = 0)) ∧
  (c.pc = 90 → c.l "a" = c.l "pva" + c.l "pfsz") ∧
  ((91 ≤ c.pc ∧ c.pc ≤ 102) ∨ c.pc = 104 → c.l "a" + c.l "left" = c.l "pva" + c.l "pmsz") ∧
  (c.pc = 103 → c.l "a" + c.l "left" = c.l "pva" + c.l "pmsz" + c.l "nb" ∧ c.l "nb" ≤ c.l "left") ∧
  (92 ≤ c.pc ∧ c.pc ≤ 102 → 0 < c.l "left") ∧
  (93 ≤ c.pc ∧ c.pc ≤ 102 → c.l "po" = c.l "a" % 4096) ∧
  (94 ≤ c.pc ∧ c.pc ≤ 102 → c.l "page" + c.l "po" = c.l "a") ∧
  (c.pc = 95 → c.l "nb" + c.l "po" = 4096) ∧
  (c.pc = 96 → c.l "po" + c.l "left" < 4096) ∧
  (97 ≤ c.pc ∧ c.pc ≤ 102 → c.l "po" + c.l "nb" ≤ 4096 ∧ 1 ≤ c.l "nb" ∧ c.l "nb" ≤ c.l "left") ∧
  (c.pc = 110 → c.l "fend" = c.l "poff" + c.l "pfsz") ∧
  (c.pc = 111 → c.l "poff" ≤ c.l "phoff" ∧ c.l "phoff" < c.l "poff" + c.l "pfsz") ∧
  (c.pc = 119 → (c.l "r" = 0 → 0 < c.l "entry" ∧ c.l "entry" < 140737488355328 ∧ c.l "phnum" ≤ 16)) ∧
  (c.pc = 120 → 0 < c.l "entry" ∧ c.l "entry" < 140737488355328 ∧ c.l "phnum" ≤ 16)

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
    (hlo : 0 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 31) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 0 .. 31 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       ld_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 31 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 62) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 31 .. 62 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       ld_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 62 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 93) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 62 .. 93 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       ld_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w3 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 93 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 100000) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 93 .. 123 with hp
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
    by_cases h0 : (s.cpu c).pc < 31
    · exact inv_step_w0 s c v h (by omega) h0
    by_cases h1 : (s.cpu c).pc < 62
    · exact inv_step_w1 s c v h (by omega) h1
    by_cases h2 : (s.cpu c).pc < 93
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
    (s.cpu c).l "phnum" ≤ 16 ∧
    (s.cpu c).l "phoff" + (s.cpu c).l "phnum" * 56 ≤ (s.cpu c).l "len" := by
  have hc := load_inv n h c
  at_site hc hs

/-- A program header's field is read at an index that was read. -/
theorem field_index (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : 32 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 39) :
    (s.cpu c).l "i" < (s.cpu c).l "phnum" ∧ (s.cpu c).l "phnum" ≤ 16 := by
  have hc := load_inv n h c
  have hp : (s.cpu c).pc = 32 ∨ (s.cpu c).pc = 33 ∨ (s.cpu c).pc = 34 ∨ (s.cpu c).pc = 35 ∨
      (s.cpu c).pc = 36 ∨ (s.cpu c).pc = 37 ∨ (s.cpu c).pc = 38 ∨ (s.cpu c).pc = 39 := by omega
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp <;> at_site hc hp

/-- A page asked of the new space: a page, below the stack's base,
inside the segment's page-rounded extent, with its permission. -/
theorem frame_page (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 77 ∨ (s.cpu c).pc = 98) :
    (s.cpu c).l "page" % 4096 = 0 ∧
    (s.cpu c).l "page" + 4096 ≤ 140737488285696 ∧
    (s.cpu c).l "pva" - (s.cpu c).l "pva" % 4096 ≤ (s.cpu c).l "page" ∧
    (s.cpu c).l "page" < (s.cpu c).l "pva" + (s.cpu c).l "pmsz" ∧
    (s.cpu c).l "prot" = (s.cpu c).l "pw" + 2 * (s.cpu c).l "px" ∧
    (s.cpu c).l "prot" ≤ 2 := by
  have hc := load_inv n h c
  rcases hs with hs | hs <;> at_site hc hs

/-- A read of a segment's file bytes: inside the file and the
segment's bytes, to the address the segment gives them, inside the
frame. -/
theorem read_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 81) :
    (s.cpu c).l "src" + (s.cpu c).l "nb" ≤ (s.cpu c).l "len" ∧
    (s.cpu c).l "poff" ≤ (s.cpu c).l "src" ∧
    (s.cpu c).l "src" + (s.cpu c).l "nb" ≤ (s.cpu c).l "poff" + (s.cpu c).l "pfsz" ∧
    (s.cpu c).l "src" + (s.cpu c).l "pva" = (s.cpu c).l "a" + (s.cpu c).l "poff" ∧
    (s.cpu c).l "page" + (s.cpu c).l "po" = (s.cpu c).l "a" ∧
    (s.cpu c).l "po" + (s.cpu c).l "nb" ≤ 4096 := by
  have hc := load_inv n h c
  at_site hc hs

/-- What a successful load reports. -/
theorem set_result (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 120) :
    0 < (s.cpu c).l "entry" ∧ (s.cpu c).l "entry" < 140737488355328 ∧
    (s.cpu c).l "end" ≤ 140737488285696 ∧ (s.cpu c).l "phdr" < 140737488285696 ∧
    (s.cpu c).l "phnum" ≤ 16 := by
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
  pc_cases (s.cpu c).pc : 123 with hp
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
     frameCall, readCall, frameCall, setCall] := by
  decide

end Proc.ExecLoad
