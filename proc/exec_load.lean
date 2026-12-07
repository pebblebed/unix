-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# proc/exec_load.lean

The ELF loader's walk of an image a user supplies (proc/INVARIANTS.md,
"An image is hostile"): `exec_elf_load`, written in the shared
language of model/Lang.lean, proved against model/Sem.lean, and
printed to exec_load.c by exec_load_gen.lean. It reads the ELF header
and the program headers, checks them, and places each PT_LOAD segment
in the new space as Linux's mappings place it: the segment's file
pages are whole pages of the file, from the page of its address to
the page of its last file byte, each the file's page at the congruent
offset (zero past the file's end); the rest of the last file page is
zeroed if the segment is writable; and zero pages follow to its
memory size (the .bss), each mapped by `exec_zero_page` with no frame
of its own: a frame is taken when the page is first written (PLAN.md,
n1c). A page takes the permission of the segment that placed it
last, and a later segment's pages replace an earlier one's contents,
as a later mapping does.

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
* `ehdr_within`, `phdrs_within`, `fill_within`: every read of the
  image is inside the file: the header's 64 bytes, the program
  headers' `phnum * 56` at `phoff`, and each file page, at most a
  page from a page boundary of the file `fo`, inside the file or
  nothing at all, and the page of the file the segment puts at that
  address (`fo + p_vaddr = page + p_offset`).
* `field_index`: a program header's field is read at an index below
  the count read, at most ELF_PHNUM_MAX, the buffer's size.
* `frame_page`, `tail_page`: every page asked of the new space, a
  frame for a file page or the tail (`exec_page_frame`) or a zero
  page past the file's (`exec_zero_page`), is a page (a multiple of
  PAGE_SIZE), at or above EXEC_MIN_ADDR, below the initial stack's
  base, hence inside the user half, and inside the segment's
  page-rounded extent, with the segment's permission, which is never
  writable and executable both.
* `zero_tail`: the tail zeroed begins inside its page, where the
  segment's file bytes end.
* `set_result`: what a successful load reports: an entry in the user
  half, the image's end at most the stack's base, the program
  headers' address below it.

The outcomes are Linux's, the reference kernel being the oracle
(user/t_exec.c over tools/mkhostile.py's images, in the differential
test). ERR(ENOEXEC), with nothing changed for the caller: a file
shorter than a header; a header without the magic or not an x86-64
ET_EXEC's (`elf_ehdr_static`); no program headers, more than a page
of them, or headers past the file's end. ERR(EINVAL), which the
caller turns into its death by SIGSEGV past the point of no return,
as Linux does where it finds these: a segment with more file bytes
than memory; reaching the stack's base or wrapping; below
EXEC_MIN_ADDR; with a file offset at or past EXEC_OFF_MAX or not
congruent to its address in the page; an entry outside the user
half. ERR(ENOMEM): a page that cannot be had (memory, or one of the
image's two page bounds, below), or a read that fails. Segments may
overlap, share pages and come in any order. Three things differ
from Linux, the first by choice: a segment writable and executable
is ERR(ENOEXEC) where Linux runs it; the zero pages past a
segment's file bytes take the segment's permission where Linux makes
them writable; and a file page wholly past the file's end is a zero
page where Linux's raises SIGBUS when touched (owed: vm/ has no such
page).

What is assumed beyond the model, stated once here:

* The primitives (proc/exec_load_prims.h, trusted): the field
  getters return the fields of the header and of program header `i`
  as read; `exec_read_ehdr`, `exec_read_phdrs` and `exec_page_fill`
  read exactly the bytes asked for or report failure;
  `exec_page_frame` returns a frame of the image's own mapped at
  `page`, with `prot`, making and mapping a zeroed one if none is (or
  if the page holds only the zero frame), or nothing;
  `exec_zero_page` makes `page` a zero page with `prot` that takes a
  frame only when written, or reports failure; `exec_frame_zero`
  zeroes its frame from an offset.
* How much an image may take is the primitives' bound, not a theorem
  here: `exec_page_frame` makes at most EXEC_MAX_PAGES frames for an
  image (the pages filled from the file, the tails, the stack's), and
  `exec_zero_page` maps at most EXEC_ZERO_MAX_PAGES zero pages, which
  bounds the page tables they take. A segment's memory size is
  otherwise bounded by the user half's addresses alone (it ends at or
  below the stack's base, `place`'s checks). Each loop moves its page
  up a page at a time towards a bound below the stack's base, so it
  ends; that too is said, not proved.
* The program has no shared memory, so it is store-free
  (`prog_storeFree`) and the theorems hold under x86-TSO as under SC
  (`load_inv_tso`).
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
def tailFrameCall : String := "fr = exec_page_frame(L, zpage, prot)"
def fillCall : String := "rd = exec_page_fill(img, fo, fr, nb)"
def zeroTailCall : String := "exec_frame_zero(fr, zo)"
def zeroPageCall : String := "zr = exec_zero_page(L, page, prot)"
def setCall : String := "exec_load_set(L, entry, phdr, end, phnum)"

/-- The bytes the file has for the page at file offset `fo`: what is
left of the file there, a page at most, none past its end. -/
def cut : Stmt :=
  .seq (.assign "nb" (.lit 0))
    (.ite (.lt (.var "fo") (.var "len"))
      (.seq (.assign "nb" (.sub (.var "len") (.var "fo")))
            (.ite (.lt pageSize (.var "nb")) (.assign "nb" pageSize) .skip))
      .skip)

/-- The segment's file pages, whole, as a mapping of the file has
them: each page of `[page, fe)` takes the file's page at `fo`, with
the segment's permission, whatever was there before. -/
def fileLoop : Stmt :=
  .«while» (.and (.lt (.var "page") (.var "fe")) (.eq (.var "ok") (.lit 1)))
    (.seq (.call frameCall (flag "fr"))
    (.ite (.eq (.var "fr") (.lit 0)) (.assign "ok" (.lit 0))
      (.seq cut
      (.seq (.call fillCall (flag "rd"))
      (.ite (.eq (.var "rd") (.lit 0)) (.assign "ok" (.lit 0))
        (.seq (.assign "page" (.add (.var "page") pageSize))
              (.assign "fo" (.add (.var "fo") pageSize))))))))

/-- The pages past the file's: zero, with the segment's permission,
whatever was there before. -/
def zeroLoop : Stmt :=
  .«while» (.and (.lt (.var "page") (.var "top")) (.eq (.var "ok") (.lit 1)))
    (.seq (.call zeroPageCall (flag "zr"))
    (.ite (.eq (.var "zr") (.lit 0)) (.assign "ok" (.lit 0))
      (.assign "page" (.add (.var "page") pageSize))))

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

/-- The memory past the file bytes: the rest of the last file page is
zeroed if the segment is writable, and the pages after it are zero
pages. -/
def zeroPart : Stmt :=
  seqs [
    .assign "zs" (.add (.var "pva") (.var "pfsz")),
    .assign "zo" (.mod (.var "zs") pageSize),
    .ite (.and (.lt (.lit 0) (.var "pfsz")) (.and (.eq (.var "pw") (.lit 1)) (.ne (.var "zo") (.lit 0))))
      (seqs [
        .assign "zpage" (.sub (.var "zs") (.var "zo")),
        .call tailFrameCall (flag "fr"),
        .ite (.eq (.var "fr") (.lit 0)) (.assign "ok" (.lit 0)) (.prim zeroTailCall) ])
      .skip,
    .assign "page" (.var "zs"),
    .ite (.ne (.var "zo") (.lit 0))
      (.assign "page" (.add (.sub (.var "zs") (.var "zo")) pageSize)) .skip,
    zeroLoop ]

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
    .assign "ok" (.lit 1),
    .ite (.lt (.lit 0) (.var "pfsz"))
      (seqs [
        .assign "fo" (.sub (.var "poff") (.var "vo")),
        .assign "fe" (.add (.var "pva") (.var "pfsz")),
        fileLoop ])
      .skip,
    .ite (.and (.eq (.var "ok") (.lit 1)) (.lt (.var "pfsz") (.var "pmsz"))) zeroPart .skip,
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
      .br .tt 139,   -- 0
      .assign "r" (.lit 0),   -- 1
      .assign "end" (.lit 0),   -- 2
      .assign "phdr" (.lit 0),   -- 3
      .choose "len" (.lit 18446744073709551616),   -- 4
      .br (.lt (.var "len") (.sym "ELF_EHDR_SIZE" 64)) 8,   -- 5
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 6
      .jmp 135,   -- 7
      .choose "ok" (.lit 2),   -- 8
      .br (.eq (.var "ok") (.lit 0)) 12,   -- 9
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 10
      .jmp 135,   -- 11
      .choose "ok" (.lit 2),   -- 12
      .br (.eq (.var "ok") (.lit 0)) 16,   -- 13
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 14
      .jmp 135,   -- 15
      .choose "phoff" (.lit 18446744073709551616),   -- 16
      .choose "phnum" (.lit 65536),   -- 17
      .choose "entry" (.lit 18446744073709551616),   -- 18
      .br (.or (.eq (.var "phnum") (.lit 0)) (.or (.lt (.sym "ELF_PHNUM_MAX" 73) (.var "phnum")) (.lt (.var "len") (.var "phoff")))) 22,   -- 19
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 20
      .jmp 135,   -- 21
      .assign "phbytes" (.mul (.var "phnum") (.sym "ELF_PHDR_SIZE" 56)),   -- 22
      .br (.lt (.sub (.var "len") (.var "phoff")) (.var "phbytes")) 26,   -- 23
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 24
      .jmp 135,   -- 25
      .choose "ok" (.lit 2),   -- 26
      .br (.eq (.var "ok") (.lit 0)) 30,   -- 27
      .assign "r" (.sym "ERR(ENOEXEC)" 18446744073709551608),   -- 28
      .jmp 135,   -- 29
      .assign "i" (.lit 0),   -- 30
      .br (.and (.lt (.var "i") (.var "phnum")) (.eq (.var "r") (.lit 0))) 132,   -- 31
      .choose "ptype" (.lit 18446744073709551616),   -- 32
      .br (.eq (.var "ptype") (.sym "PT_LOAD" 1)) 130,   -- 33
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
      .jmp 129,   -- 44
      .br (.lt (.var "pmsz") (.var "pfsz")) 48,   -- 45
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 46
      .jmp 129,   -- 47
      .br (.or (.lt (.sym "EXEC_STACK_BASE" 140737488285696) (.var "pva")) (.eq (.var "pva") (.sym "EXEC_STACK_BASE" 140737488285696))) 51,   -- 48
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 49
      .jmp 129,   -- 50
      .br (.lt (.sub (.sym "EXEC_STACK_BASE" 140737488285696) (.var "pva")) (.var "pmsz")) 54,   -- 51
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 52
      .jmp 129,   -- 53
      .br (.lt (.var "pva") (.sym "EXEC_MIN_ADDR" 65536)) 57,   -- 54
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 55
      .jmp 129,   -- 56
      .br (.or (.lt (.sym "EXEC_OFF_MAX" 9223372036854775808) (.var "poff")) (.eq (.var "poff") (.sym "EXEC_OFF_MAX" 9223372036854775808))) 60,   -- 57
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 58
      .jmp 129,   -- 59
      .br (.ne (.var "vo") (.var "fo")) 63,   -- 60
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 61
      .jmp 129,   -- 62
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
      .assign "ok" (.lit 1),   -- 75
      .br (.lt (.lit 0) (.var "pfsz")) 99,   -- 76
      .assign "fo" (.sub (.var "poff") (.var "vo")),   -- 77
      .assign "fe" (.add (.var "pva") (.var "pfsz")),   -- 78
      .br (.and (.lt (.var "page") (.var "fe")) (.eq (.var "ok") (.lit 1))) 98,   -- 79
      .choose "fr" (.lit 2),   -- 80
      .br (.eq (.var "fr") (.lit 0)) 84,   -- 81
      .assign "ok" (.lit 0),   -- 82
      .jmp 97,   -- 83
      .assign "nb" (.lit 0),   -- 84
      .br (.lt (.var "fo") (.var "len")) 91,   -- 85
      .assign "nb" (.sub (.var "len") (.var "fo")),   -- 86
      .br (.lt (.sym "PAGE_SIZE" 4096) (.var "nb")) 90,   -- 87
      .assign "nb" (.sym "PAGE_SIZE" 4096),   -- 88
      .jmp 90,   -- 89
      .jmp 91,   -- 90
      .choose "rd" (.lit 2),   -- 91
      .br (.eq (.var "rd") (.lit 0)) 95,   -- 92
      .assign "ok" (.lit 0),   -- 93
      .jmp 97,   -- 94
      .assign "page" (.add (.var "page") (.sym "PAGE_SIZE" 4096)),   -- 95
      .assign "fo" (.add (.var "fo") (.sym "PAGE_SIZE" 4096)),   -- 96
      .jmp 79,   -- 97
      .jmp 99,   -- 98
      .br (.and (.eq (.var "ok") (.lit 1)) (.lt (.var "pfsz") (.var "pmsz"))) 122,   -- 99
      .assign "zs" (.add (.var "pva") (.var "pfsz")),   -- 100
      .assign "zo" (.mod (.var "zs") (.sym "PAGE_SIZE" 4096)),   -- 101
      .br (.and (.lt (.lit 0) (.var "pfsz")) (.and (.eq (.var "pw") (.lit 1)) (.ne (.var "zo") (.lit 0)))) 110,   -- 102
      .assign "zpage" (.sub (.var "zs") (.var "zo")),   -- 103
      .choose "fr" (.lit 2),   -- 104
      .br (.eq (.var "fr") (.lit 0)) 108,   -- 105
      .assign "ok" (.lit 0),   -- 106
      .jmp 109,   -- 107
      .prim "exec_frame_zero(fr, zo)",   -- 108
      .jmp 110,   -- 109
      .assign "page" (.var "zs"),   -- 110
      .br (.ne (.var "zo") (.lit 0)) 114,   -- 111
      .assign "page" (.add (.sub (.var "zs") (.var "zo")) (.sym "PAGE_SIZE" 4096)),   -- 112
      .jmp 114,   -- 113
      .br (.and (.lt (.var "page") (.var "top")) (.eq (.var "ok") (.lit 1))) 121,   -- 114
      .choose "zr" (.lit 2),   -- 115
      .br (.eq (.var "zr") (.lit 0)) 119,   -- 116
      .assign "ok" (.lit 0),   -- 117
      .jmp 120,   -- 118
      .assign "page" (.add (.var "page") (.sym "PAGE_SIZE" 4096)),   -- 119
      .jmp 114,   -- 120
      .jmp 122,   -- 121
      .br (.eq (.var "ok") (.lit 0)) 125,   -- 122
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 123
      .jmp 129,   -- 124
      .assign "fend" (.add (.var "poff") (.var "pfsz")),   -- 125
      .br (.and (.or (.lt (.var "poff") (.var "phoff")) (.eq (.var "poff") (.var "phoff"))) (.lt (.var "phoff") (.var "fend"))) 129,   -- 126
      .assign "phdr" (.add (.var "pva") (.sub (.var "phoff") (.var "poff"))),   -- 127
      .jmp 129,   -- 128
      .jmp 130,   -- 129
      .assign "i" (.add (.var "i") (.lit 1)),   -- 130
      .jmp 31,   -- 131
      .br (.and (.eq (.var "r") (.lit 0)) (.or (.lt (.sym "USER_TOP" 140737488355328) (.var "entry")) (.eq (.var "entry") (.sym "USER_TOP" 140737488355328)))) 135,   -- 132
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 133
      .jmp 135,   -- 134
      .br (.eq (.var "r") (.lit 0)) 138,   -- 135
      .prim "exec_load_set(L, entry, phdr, end, phnum)",   -- 136
      .jmp 138,   -- 137
      .jmp 0   -- 138
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 16000 in
theorem prog_length : progL.length = 139 := by decide

/-! ## The invariant

By pc (`progL`). What the image supplies is any number; what the
checks leave is what the clauses say: the program headers inside the
file and the buffer (22 to 134), a segment's extent between
EXEC_MIN_ADDR and the stack's base with its file offset congruent to
its address (48 to 128), the permission (64 to 128), and in the two
loops (79 to 98, 114 to 121) the page being placed, a page of the
segment, and the file's page for it. -/
def InvCpu (c : Cpu) : Prop :=
  (5 ≤ c.pc ∧ c.pc ≤ 137 → c.l "len" < 18446744073709551616) ∧
  (3 ≤ c.pc ∧ c.pc ≤ 137 → c.l "end" ≤ 140737488285696) ∧
  (4 ≤ c.pc ∧ c.pc ≤ 137 → c.l "phdr" < 140737488285696) ∧
  (c.pc = 8 → 64 ≤ c.l "len") ∧
  (c.pc = 7 ∨ c.pc = 11 ∨ c.pc = 15 ∨ c.pc = 21 ∨ c.pc = 25 ∨ c.pc = 29 ∨ c.pc = 134 → c.l "r" ≠ 0) ∧
  (22 ≤ c.pc ∧ c.pc ≤ 134 → 1 ≤ c.l "phnum" ∧ c.l "phnum" ≤ 73 ∧ c.l "phoff" ≤ c.l "len") ∧
  (c.pc = 23 → c.l "phbytes" = c.l "phnum" * 56) ∧
  (26 ≤ c.pc ∧ c.pc ≤ 134 → c.l "phoff" + c.l "phnum" * 56 ≤ c.l "len") ∧
  (32 ≤ c.pc ∧ c.pc ≤ 130 → c.l "i" < c.l "phnum") ∧
  (35 ≤ c.pc ∧ c.pc ≤ 129 → c.l "pw" ≤ 1) ∧
  (36 ≤ c.pc ∧ c.pc ≤ 129 → c.l "px" ≤ 1) ∧
  (41 ≤ c.pc ∧ c.pc ≤ 128 → c.l "vo" = c.l "pva" % 4096) ∧
  (42 ≤ c.pc ∧ c.pc ≤ 60 → c.l "fo" = c.l "poff" % 4096) ∧
  (45 ≤ c.pc ∧ c.pc ≤ 128 → c.l "pw" + c.l "px" ≤ 1) ∧
  (48 ≤ c.pc ∧ c.pc ≤ 128 → c.l "pfsz" ≤ c.l "pmsz") ∧
  (51 ≤ c.pc ∧ c.pc ≤ 128 → c.l "pva" < 140737488285696) ∧
  (54 ≤ c.pc ∧ c.pc ≤ 128 → c.l "pva" + c.l "pmsz" ≤ 140737488285696) ∧
  (57 ≤ c.pc ∧ c.pc ≤ 128 → 65536 ≤ c.l "pva") ∧
  (60 ≤ c.pc ∧ c.pc ≤ 128 → c.l "poff" < 9223372036854775808) ∧
  (63 ≤ c.pc ∧ c.pc ≤ 128 → c.l "poff" % 4096 = c.l "pva" % 4096) ∧
  (c.pc = 64 → c.l "prot" = 0) ∧
  (c.pc = 65 → c.l "pw" = 1) ∧
  (c.pc = 66 ∨ c.pc = 67 → c.l "prot" = c.l "pw") ∧
  (c.pc = 68 → c.l "px" = 1 ∧ c.l "prot" = c.l "pw") ∧
  (69 ≤ c.pc ∧ c.pc ≤ 128 → c.l "prot" = c.l "pw" + 2 * c.l "px") ∧
  (71 ≤ c.pc ∧ c.pc ≤ 128 → c.l "top" = c.l "pva" + c.l "pmsz") ∧
  ((75 ≤ c.pc ∧ c.pc ≤ 110) ∨ (113 ≤ c.pc ∧ c.pc ≤ 122) → c.l "page" % 4096 = 0 ∧ c.l "pva" ≤ c.l "page" + c.l "pva" % 4096) ∧
  (75 ≤ c.pc ∧ c.pc ≤ 77 → c.l "page" + c.l "vo" = c.l "pva") ∧
  ((78 ≤ c.pc ∧ c.pc ≤ 95) ∨ c.pc = 97 ∨ c.pc = 98 → c.l "fo" + c.l "pva" = c.l "page" + c.l "poff") ∧
  (c.pc = 96 → c.l "fo" + c.l "pva" + 4096 = c.l "page" + c.l "poff" ∧
    c.l "page" ≤ 140737488285696) ∧
  (79 ≤ c.pc ∧ c.pc ≤ 98 → c.l "fe" = c.l "pva" + c.l "pfsz") ∧
  (80 ≤ c.pc ∧ c.pc ≤ 95 → c.l "page" < c.l "fe") ∧
  (c.pc = 85 → c.l "nb" = 0) ∧
  (c.pc = 86 → c.l "fo" < c.l "len") ∧
  (c.pc = 87 → c.l "nb" + c.l "fo" = c.l "len" ∧ 0 < c.l "nb") ∧
  (c.pc = 88 → c.l "fo" + 4096 < c.l "len") ∧
  (89 ≤ c.pc ∧ c.pc ≤ 95 → c.l "nb" ≤ 4096 ∧ (c.l "nb" = 0 ∨ c.l "fo" + c.l "nb" ≤ c.l "len")) ∧
  (101 ≤ c.pc ∧ c.pc ≤ 121 → c.l "zs" = c.l "pva" + c.l "pfsz" ∧ c.l "pfsz" < c.l "pmsz") ∧
  (c.pc = 100 → c.l "pfsz" < c.l "pmsz") ∧
  (102 ≤ c.pc ∧ c.pc ≤ 121 → c.l "zo" = c.l "zs" % 4096) ∧
  (c.pc = 103 → c.l "zo" ≠ 0 ∧ 0 < c.l "pfsz") ∧
  (104 ≤ c.pc ∧ c.pc ≤ 109 → c.l "zpage" + c.l "zo" = c.l "zs" ∧ c.l "zo" ≠ 0 ∧ 0 < c.l "pfsz") ∧
  (c.pc = 111 → c.l "page" = c.l "zs") ∧
  (c.pc = 112 → c.l "page" = c.l "zs" ∧ c.l "zo" ≠ 0) ∧
  (115 ≤ c.pc ∧ c.pc ≤ 119 → c.l "page" < c.l "top") ∧
  (c.pc = 126 → c.l "fend" = c.l "poff" + c.l "pfsz") ∧
  (c.pc = 127 → c.l "poff" ≤ c.l "phoff" ∧ c.l "phoff" < c.l "poff" + c.l "pfsz") ∧
  (c.pc = 135 → (c.l "r" = 0 → c.l "entry" < 140737488355328 ∧ 1 ≤ c.l "phnum" ∧ c.l "phnum" ≤ 73)) ∧
  (c.pc = 136 → c.l "entry" < 140737488355328 ∧ 1 ≤ c.l "phnum" ∧ c.l "phnum" ≤ 73)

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
    (hlo : 84 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 112) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 84 .. 112 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       ld_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w4 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 112 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 100000) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 112 .. 139 with hp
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
    by_cases h3 : (s.cpu c).pc < 112
    · exact inv_step_w3 s c v h (by omega) h3
    by_cases h4 : (s.cpu c).pc < 100000
    · exact inv_step_w4 s c v h (by omega) h4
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

/-- A page asked of the new space, for a file page (80, a frame) or
a zero page (115, no frame until it is written): a page, at or above EXEC_MIN_ADDR, below the stack's base, inside
the segment's page-rounded extent, with its permission. -/
theorem frame_page (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 80 ∨ (s.cpu c).pc = 115) :
    (s.cpu c).l "page" % 4096 = 0 ∧
    65536 ≤ (s.cpu c).l "page" ∧
    (s.cpu c).l "page" + 4096 ≤ 140737488285696 ∧
    (s.cpu c).l "pva" - (s.cpu c).l "pva" % 4096 ≤ (s.cpu c).l "page" ∧
    (s.cpu c).l "page" < (s.cpu c).l "pva" + (s.cpu c).l "pmsz" ∧
    (s.cpu c).l "prot" = (s.cpu c).l "pw" + 2 * (s.cpu c).l "px" ∧
    (s.cpu c).l "prot" ≤ 2 := by
  have hc := load_inv n h c
  rcases hs with hs | hs <;> at_site hc hs

/-- The page whose tail past the file bytes is zeroed: likewise, and
one of the segment's file pages. -/
theorem tail_page (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 104) :
    (s.cpu c).l "zpage" % 4096 = 0 ∧
    65536 ≤ (s.cpu c).l "zpage" ∧
    (s.cpu c).l "zpage" + 4096 ≤ 140737488285696 ∧
    (s.cpu c).l "pva" - (s.cpu c).l "pva" % 4096 ≤ (s.cpu c).l "zpage" ∧
    (s.cpu c).l "zpage" < (s.cpu c).l "pva" + (s.cpu c).l "pfsz" ∧
    (s.cpu c).l "prot" = (s.cpu c).l "pw" + 2 * (s.cpu c).l "px" := by
  have hc := load_inv n h c
  at_site hc hs

/-- A file page read into its frame: at most a page, inside the file
or nothing, from a page boundary of the file, the page of the file
that the segment puts at this address. -/
theorem fill_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 91) :
    (s.cpu c).l "nb" ≤ 4096 ∧
    ((s.cpu c).l "nb" = 0 ∨ (s.cpu c).l "fo" + (s.cpu c).l "nb" ≤ (s.cpu c).l "len") ∧
    (s.cpu c).l "fo" % 4096 = 0 ∧
    (s.cpu c).l "fo" + (s.cpu c).l "pva" = (s.cpu c).l "page" + (s.cpu c).l "poff" := by
  have hc := load_inv n h c
  at_site hc hs

/-- The tail zeroed starts inside its page, where the file bytes end. -/
theorem zero_tail (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 108) :
    0 < (s.cpu c).l "zo" ∧ (s.cpu c).l "zo" < 4096 ∧
    (s.cpu c).l "zpage" + (s.cpu c).l "zo" = (s.cpu c).l "pva" + (s.cpu c).l "pfsz" := by
  have hc := load_inv n h c
  at_site hc hs

/-- What a successful load reports. -/
theorem set_result (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 136) :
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
  pc_cases (s.cpu c).pc : 139 with hp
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
     frameCall, fillCall, tailFrameCall, zeroTailCall, zeroPageCall, setCall] := by
  decide

end Proc.ExecLoad
