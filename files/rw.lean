-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# files/rw.lean

The file layer's copies between user memory and an open file
(files/INVARIANTS.md, "User memory"): `vfs_read_user`,
`vfs_write_user` and `vfs_getdents_user`, one chunk loop over the
calling thread's chunk buffer, written in the shared language of
`model/Lang.lean`, proved against `model/Sem.lean`, and printed to
`rw.c` by `rw_gen.lean`.

The dispatcher (syscall/dispatch.lean) checks that `[p, p + n)` lies
inside the user half and hands the whole range to one of these
three. Each moves the range in chunks of at most SYS_WRITE_MAX bytes
through the thread's chunk buffer: a read asks the file for a chunk
(`file_read_chunk`, which fills the buffer from the file's `read`
operation and reports the count delivered, at most the chunk asked
for, or an error) and copies it out at `p + i`; a write copies a
chunk in at `p + i` and hands it to the file (`file_write_chunk`, the
count accepted or an error); getdents64 is a read whose chunk is
whole directory records (`file_getdents_chunk`). The loop ends at the
range's end, at a short chunk (end of file, a line of a terminal, a
pipe with no more to give), at a fault, or at the file's error; the
result is the count moved, or, when nothing was, the error.

A read's copy out that faults (PLAN.md, p2) asks the file what of
the chunk it keeps (`file_read_keep`, files/vfs.c): the copied
prefix, the reference kernel's count for a regular file, a terminal
and /dev/zero, with a positioned file's position moved back over the
rest; or none for a file whose read is whole or not at all. The read
counts what is kept and ends with EFAULT, which the result turns
into the count when it is not zero. getdents64's keep is none
(`file_getdents_keep`), its loop as before.

The staged write (PLAN.md, the pipe's row, g7a, as the owner decided
it on 2026-11-12). A write of more than SYS_WRITE_MAX bytes to a pipe
(`file_is_pipe`) takes one frame for itself before its first copy
(`frame_alloc(FRAME_OWNER_STAGE)`, which never waits), and moves the
range in pieces of up to PIPE_BUF through it: each piece copied in
whole (`vfs_copy_in_stage`, syscall/ucopy.lean) and handed to the pipe
as one write (`file_write_stage`), which the pipe keeps whole
(files/pipe.lean's `write_atomic`), so a write of up to PIPE_BUF is
atomic against other writers as on Linux. No frame: ENOMEM, nothing
having been written (Linux's pipe_write, fs/pipe.c, `ret ? : -ENOMEM`
at its alloc_page). The frame is given back at the one way out of the
loop, whichever way it ended (`frame_free`); the ghost `held` counts
the stage frames the CPU holds, up at the take and down at the free,
for the ledger (files/rw_sim.py counts both on every exit; that each
run frees what it took is files/rw_ledger.lean, `returned`). A write of at most
SYS_WRITE_MAX, or to any other file, goes through the chunk buffer as
before and takes no frame.

What is proved (`copy_within`): at each call of a copy primitive,
in every reachable state of any number of CPUs under any `n`, the
chunk lies inside `[0, n)` relative to `p` and is at most
SYS_WRITE_MAX long: `i + got ≤ n` at the copy out, `i + k ≤ n` at
the copy in, with `got ≤ 256` and `k ≤ 256`; and at the stage's copy
in, `i + k ≤ n` with `k ≤ 4096`, PIPE_BUF, on a write of more than
SYS_WRITE_MAX (`copy_stage_within`). With the dispatcher's
`p + n ≤ USER_TOP` at its call (dispatch.lean's `read_checked` and
`write_checked`), every byte the file layer touches in user memory
is inside the user half and inside the range the program named,
which is what makes the file layer's implementations (a
filesystem's `read`, a device's, a pipe's) free of user memory
altogether: they see the chunk buffer and nothing else.

What is assumed beyond the model, stated once here:

* `file_read_chunk`, `file_write_chunk` and `file_getdents_chunk`
  deliver at most the `k` bytes asked for: the model draws `got`
  below `k + 1`, and the C checks the implementation's answer
  against the contract and panics on a violation
  (files/vfs.c; files/INVARIANTS.md, "file_ops"). Their error is a
  second result, `err`, zero or an error value; the model sees it
  as zero or not.
* The copy primitives (`vfs_copy_out_chunk`, `vfs_copy_in_chunk`)
  move through the HAL's user-access sites with the chunk buffer as
  the kernel side and return the count they could not copy, zero on
  success; the model sees zero or not (`left`). `vfs_copy_in_stage`
  is the same with the stage frame's bytes as the kernel side.
* `file_read_keep` and `file_getdents_keep` answer at most the
  chunk's `got`: the model draws `kept` below `got + 1`; the C
  answers `got - left` or 0, with `0 < left ≤ got` checked (a panic
  outside it).
* `file_is_pipe` answers zero or not; `frame_alloc` answers
  FRAME_NONE (0) or a frame, which the model sees as 1;
  `file_write_stage` is `file_write_chunk` over the frame's bytes
  with PIPE_BUF for SYS_WRITE_MAX (files/vfs.c), and `frame_free`
  gives the frame back and touches no local.
* The arguments are natural numbers; in C they are uint64_t and the
  dispatcher has established `n ≤ USER_TOP` and `p + n ≤ USER_TOP`,
  so `n - i` with `i < n` and `p + i` do not wrap.
* The program has no shared memory: the chunk buffer is the calling
  thread's own (threads/thread.h), the stage frame is the calling
  thread's from its take to its free, and the file and the frame
  allocator are reached through the primitives, so the program is store-free (`prog_storeFree`)
  and the theorem holds under x86-TSO as under SC
  (`copy_within_tso`, by `Model.ReachT_storeFree`).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.RW
open Model

/-! ## The program -/

/-- `SYS_WRITE_MAX`: the chunk buffer's size and the most bytes one
copy moves. -/
def chunkMax : Expr := .sym "SYS_WRITE_MAX" 256
def efault : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)

/-- The texts of the calls. The chunk calls leave `got` (at most
`k`) and `err` (zero, or the error); the copies leave `left`. -/
def readChunkCall : String := "got = file_read_chunk(f, k, &err)"
def writeChunkCall : String := "got = file_write_chunk(f, k, &err)"
def getdentsChunkCall : String := "got = file_getdents_chunk(f, k, &err)"
def copyOutCall : String := "left = vfs_copy_out_chunk(p + i, got)"
def copyInCall : String := "left = vfs_copy_in_chunk(p + i, k)"

/-- A chunk call's results: a count up to `k` and an error flag. -/
def chunkResult : Stmt :=
  .seq (.choose "got" (.add (.var "k") (.lit 1))) (.choose "err" (.lit 2))
/-- A copy's result: the count left, zero or not. -/
def flag (x : String) : Stmt := .choose x (.lit 2)

/-- Cut the next chunk: `k = min(n - i, SYS_WRITE_MAX)`. -/
def cut : Stmt :=
  .seq (.assign "k" (.sub (.var "n") (.var "i")))
       (.ite (.lt chunkMax (.var "k")) (.assign "k" chunkMax) .skip)

/-- Stop with an error: `more = 0`, `ret = e`. -/
def stop (e : Expr) : Stmt := .seq (.assign "more" (.lit 0)) (.assign "ret" e)

/-- After a chunk of `got` bytes moved: advance, and stop at a short
chunk. -/
def advance : Stmt :=
  .seq (.assign "i" (.add (.var "i") (.var "got")))
       (.ite (.lt (.var "got") (.var "k")) (.assign "more" (.lit 0)) .skip)

/-- The result: the count moved, or the error when nothing moved. -/
def result : Stmt :=
  .ite (.or (.eq (.var "ret") (.lit 0)) (.ne (.var "i") (.lit 0))) (.assign "ret" (.var "i")) .skip

/-- The texts of the keep calls (files/vfs.c): after a copy out that
left `left` of the chunk's `got` bytes uncopied, what of the chunk
the read counts (`kept`, at most `got`). For a read, the copied
prefix, `got - left`, the uncopied rest given back to a positioned
file (its position moved back by `left`, under the position lock the
call holds), or none for a file whose read is whole or not at all (a
record file's, an eventfd's); for getdents64, none (a directory's
position is its records', not its bytes'). The text of a call is not
an instruction, so the two loops still compile alike. -/
def readKeepCall : String := "kept = file_read_keep(f, got, left)"
def getdentsKeepCall : String := "kept = file_getdents_keep(f, got, left)"

/-- A keep call's result: a count up to `got`. -/
def keepResult : Stmt := .choose "kept" (.add (.var "got") (.lit 1))

/-- After a copy out that faulted: count what the file keeps, and
stop with EFAULT (the result is the count when it is not zero). -/
def faulted (keep : String) : Stmt :=
  .seq (.call keep keepResult)
  (.seq (.assign "i" (.add (.var "i") (.var "kept"))) (stop efault))

/-- The read loop over a chunk call: ask the file for a chunk, copy
it out, until `n` bytes, a short chunk, a fault or an error. -/
def readLoop (chunk keep : String) : Stmt :=
  .block (
  .seq (.assign "i" (.lit 0))
  (.seq (.assign "more" (.lit 1))
  (.seq (.assign "ret" (.lit 0))
  (.seq (.«while» (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1)))
     (.seq cut
     (.seq (.call chunk chunkResult)
     (.ite (.ne (.var "err") (.lit 0))
        (stop (.var "err"))
        (.ite (.eq (.var "got") (.lit 0))
           (.assign "more" (.lit 0))
           (.seq (.call copyOutCall (flag "left"))
              (.ite (.ne (.var "left") (.lit 0)) (faulted keep) advance)))))))
  result))))

/-- The texts of the staged write's calls (files/vfs.c, files/vfs.h,
syscall/ucopy.lean): whether the file is a pipe, the frame taken and
given back, the copy into it and the hand-over of one piece. -/
def isPipeCall : String := "st = file_is_pipe(f)"
def takeCall : String := "fr = frame_alloc(FRAME_OWNER_STAGE)"
def freeCall : String := "frame_free(fr)"
def stageCopyCall : String := "left = vfs_copy_in_stage(fr, p + i, k)"
def stageWriteCall : String := "got = file_write_stage(f, fr, k, &err)"

/-- `PIPE_BUF`: the stage's piece, the most bytes one hand-over to a
pipe moves and the most it keeps whole. -/
def stageMax : Expr := .sym "PIPE_BUF" 4096
def frameNone : Expr := .sym "FRAME_NONE" 0
def enomem : Expr := .sym "ERR(ENOMEM)" (2 ^ 64 - 12)

/-- The frame's result: none (0) or one, counted in the ghost `held`,
the frames this CPU holds as a stage. -/
def takeResult : Stmt :=
  .seq (.choose "fr" (.lit 2))
       (.ghost (.ite (.ne (.var "fr") frameNone) (.assign "held" (.add (.var "held") (.lit 1))) .skip))
/-- The frame given back. -/
def freeResult : Stmt := .ghost (.assign "held" (.sub (.var "held") (.lit 1)))

/-- Cut the next piece: `k = min(n - i, PIPE_BUF)`. -/
def cutStage : Stmt :=
  .seq (.assign "k" (.sub (.var "n") (.var "i")))
       (.ite (.lt stageMax (.var "k")) (.assign "k" stageMax) .skip)

/-- One chunk through the thread's chunk buffer, as before the stage. -/
def chunkStep : Stmt :=
  .seq cut
  (.seq (.call copyInCall (flag "left"))
  (.ite (.ne (.var "left") (.lit 0))
     (stop efault)
     (.seq (.call writeChunkCall chunkResult)
        (.ite (.ne (.var "err") (.lit 0)) (stop (.var "err")) advance))))

/-- One piece through the stage: copied in whole, handed over whole. -/
def stageStep : Stmt :=
  .seq cutStage
  (.seq (.call stageCopyCall (flag "left"))
  (.ite (.ne (.var "left") (.lit 0))
     (stop efault)
     (.seq (.call stageWriteCall chunkResult)
        (.ite (.ne (.var "err") (.lit 0)) (stop (.var "err")) advance))))

/-- The write loop: a write of more than SYS_WRITE_MAX bytes to a pipe
takes a frame first (none: ENOMEM, nothing written) and moves pieces
of up to PIPE_BUF through it; any other write copies a chunk in and
hands it to the file, as before. Either way until `n` bytes, a short
piece, a fault or an error; the frame, if one was taken, is given back
at the one way out of the loop. -/
def writeLoop : Stmt :=
  .block (
  .seq (.assign "i" (.lit 0))
  (.seq (.assign "more" (.lit 1))
  (.seq (.assign "ret" (.lit 0))
  (.seq (.assign "fr" frameNone)
  (.seq (.assign "st" (.lit 0))
  (.seq (.ite (.lt chunkMax (.var "n")) (.call isPipeCall (flag "st")) .skip)
  (.seq (.ite (.ne (.var "st") (.lit 0))
          (.seq (.call takeCall takeResult)
                (.ite (.eq (.var "fr") frameNone) (stop enomem) .skip))
          .skip)
  (.seq (.«while» (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1)))
     (.ite (.ne (.var "st") (.lit 0)) stageStep chunkStep))
  (.seq (.ite (.ne (.var "fr") frameNone) (.call freeCall freeResult) .skip)
  result)))))))))

/-- The three functions' bodies. -/
def readUser : Stmt := readLoop readChunkCall readKeepCall
def getdentsUser : Stmt := readLoop getdentsChunkCall getdentsKeepCall
def writeUser : Stmt := writeLoop

/-- What every CPU in the proof runs, forever: any `n`, then a read
and a write. The text of a chunk call is not an instruction, so
getdents compiles to the read's instructions (`getdents_eq`). -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "n" (.lit (2 ^ 64)))
    (.seq readUser writeUser))

def prog : List Instr := compile test 0

theorem getdents_eq : compile getdentsUser 0 = compile readUser 0 := by decide

set_option maxRecDepth 8000 in
theorem prog_eq : prog =
    [
      .br .tt 101,   -- 0
      .choose "n" (.lit 18446744073709551616),   -- 1
      .assign "i" (.lit 0),   -- 2
      .assign "more" (.lit 1),   -- 3
      .assign "ret" (.lit 0),   -- 4
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1))) 31,   -- 5
      .assign "k" (.sub (.var "n") (.var "i")),   -- 6
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 10,   -- 7
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 8
      .jmp 10,   -- 9
      .choose "got" (.add (.var "k") (.lit 1)),   -- 10
      .choose "err" (.lit 2),   -- 11
      .br (.ne (.var "err") (.lit 0)) 16,   -- 12
      .assign "more" (.lit 0),   -- 13
      .assign "ret" (.var "err"),   -- 14
      .jmp 30,   -- 15
      .br (.eq (.var "got") (.lit 0)) 19,   -- 16
      .assign "more" (.lit 0),   -- 17
      .jmp 30,   -- 18
      .choose "left" (.lit 2),   -- 19
      .br (.ne (.var "left") (.lit 0)) 26,   -- 20
      .choose "kept" (.add (.var "got") (.lit 1)),   -- 21
      .assign "i" (.add (.var "i") (.var "kept")),   -- 22
      .assign "more" (.lit 0),   -- 23
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 24
      .jmp 30,   -- 25
      .assign "i" (.add (.var "i") (.var "got")),   -- 26
      .br (.lt (.var "got") (.var "k")) 30,   -- 27
      .assign "more" (.lit 0),   -- 28
      .jmp 30,   -- 29
      .jmp 5,   -- 30
      .br (.or (.eq (.var "ret") (.lit 0)) (.ne (.var "i") (.lit 0))) 34,   -- 31
      .assign "ret" (.var "i"),   -- 32
      .jmp 34,   -- 33
      .assign "i" (.lit 0),   -- 34
      .assign "more" (.lit 1),   -- 35
      .assign "ret" (.lit 0),   -- 36
      .assign "fr" (.sym "FRAME_NONE" 0),   -- 37
      .assign "st" (.lit 0),   -- 38
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "n")) 42,   -- 39
      .choose "st" (.lit 2),   -- 40
      .jmp 42,   -- 41
      .br (.ne (.var "st") (.lit 0)) 52,   -- 42
      .choose "fr" (.lit 2),   -- 43
      .br (.ne (.var "fr") (.sym "FRAME_NONE" 0)) 47,   -- 44
      .assign "held" (.add (.var "held") (.lit 1)),   -- 45
      .jmp 47,   -- 46
      .br (.eq (.var "fr") (.sym "FRAME_NONE" 0)) 51,   -- 47
      .assign "more" (.lit 0),   -- 48
      .assign "ret" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 49
      .jmp 51,   -- 50
      .jmp 52,   -- 51
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1))) 94,   -- 52
      .br (.ne (.var "st") (.lit 0)) 74,   -- 53
      .assign "k" (.sub (.var "n") (.var "i")),   -- 54
      .br (.lt (.sym "PIPE_BUF" 4096) (.var "k")) 58,   -- 55
      .assign "k" (.sym "PIPE_BUF" 4096),   -- 56
      .jmp 58,   -- 57
      .choose "left" (.lit 2),   -- 58
      .br (.ne (.var "left") (.lit 0)) 63,   -- 59
      .assign "more" (.lit 0),   -- 60
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 61
      .jmp 73,   -- 62
      .choose "got" (.add (.var "k") (.lit 1)),   -- 63
      .choose "err" (.lit 2),   -- 64
      .br (.ne (.var "err") (.lit 0)) 69,   -- 65
      .assign "more" (.lit 0),   -- 66
      .assign "ret" (.var "err"),   -- 67
      .jmp 73,   -- 68
      .assign "i" (.add (.var "i") (.var "got")),   -- 69
      .br (.lt (.var "got") (.var "k")) 73,   -- 70
      .assign "more" (.lit 0),   -- 71
      .jmp 73,   -- 72
      .jmp 93,   -- 73
      .assign "k" (.sub (.var "n") (.var "i")),   -- 74
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 78,   -- 75
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 76
      .jmp 78,   -- 77
      .choose "left" (.lit 2),   -- 78
      .br (.ne (.var "left") (.lit 0)) 83,   -- 79
      .assign "more" (.lit 0),   -- 80
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 81
      .jmp 93,   -- 82
      .choose "got" (.add (.var "k") (.lit 1)),   -- 83
      .choose "err" (.lit 2),   -- 84
      .br (.ne (.var "err") (.lit 0)) 89,   -- 85
      .assign "more" (.lit 0),   -- 86
      .assign "ret" (.var "err"),   -- 87
      .jmp 93,   -- 88
      .assign "i" (.add (.var "i") (.var "got")),   -- 89
      .br (.lt (.var "got") (.var "k")) 93,   -- 90
      .assign "more" (.lit 0),   -- 91
      .jmp 93,   -- 92
      .jmp 52,   -- 93
      .br (.ne (.var "fr") (.sym "FRAME_NONE" 0)) 97,   -- 94
      .assign "held" (.sub (.var "held") (.lit 1)),   -- 95
      .jmp 97,   -- 96
      .br (.or (.eq (.var "ret") (.lit 0)) (.ne (.var "i") (.lit 0))) 100,   -- 97
      .assign "ret" (.var "i"),   -- 98
      .jmp 100,   -- 99
      .jmp 0   -- 100
    ] := by
  decide

/-! ## The sites

The pcs of the two copies, each the `choose` its call body compiles
to. -/

def siteCopyOut : Nat := 19      -- left = vfs_copy_out_chunk(p + i, got), the read loop's
def siteCopyIn : Nat := 78       -- left = vfs_copy_in_chunk(p + i, k), the write loop's
def siteStageIn : Nat := 58      -- left = vfs_copy_in_stage(fr, p + i, k), the staged write's

theorem sites_are_calls :
    prog[siteCopyOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteCopyIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteStageIn]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

/-- The chunk loops' bookkeeping, by pc (prog_eq): inside a loop
`i ≤ n`; once the chunk is cut `i + k ≤ n`, and `k ≤ SYS_WRITE_MAX`
once it is capped; after the chunk call `got ≤ k`. The read loop is
pcs 5 to 30, its cut 6 to 9, its chunk call 10, its copy 19, its
fault's keep 21 (`kept ≤ got` after it) and count 22, and its advance
26. The write loop's test of the file is 39 to 41 (asked only
of a write of more than SYS_WRITE_MAX, so `st` is zero or `n` above
it from 42 on), the frame's take 42 to 51, the loop 52 to 93: its
staged piece (`st` not zero) 54 to 73, cut 54 to 57, copy 58, hand-over
63, advance 69; its chunk 74 to 93, cut 74 to 77, copy 78, chunk call
83, advance 89; the free 94 to 96. -/
def InvCpu (c : Cpu) : Prop :=
  (3 ≤ c.pc ∧ c.pc ≤ 4 → c.l "i" ≤ c.l "n") ∧
  (5 ≤ c.pc ∧ c.pc ≤ 30 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 6 → c.l "i" < c.l "n") ∧
  (c.pc = 7 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 8 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (9 ≤ c.pc ∧ c.pc ≤ 10 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (11 ≤ c.pc ∧ c.pc ≤ 22 → c.l "got" ≤ c.l "k" ∧ c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 22 → c.l "kept" ≤ c.l "got") ∧
  (c.pc = 26 → c.l "got" ≤ c.l "k" ∧ c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (35 ≤ c.pc ∧ c.pc ≤ 51 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 39 → c.l "st" = 0) ∧
  (40 ≤ c.pc ∧ c.pc ≤ 41 → 256 < c.l "n") ∧
  (42 ≤ c.pc ∧ c.pc ≤ 93 → c.l "st" = 0 ∨ 256 < c.l "n") ∧
  (52 ≤ c.pc ∧ c.pc ≤ 93 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 53 → c.l "i" < c.l "n") ∧
  (54 ≤ c.pc ∧ c.pc ≤ 72 → c.l "st" ≠ 0) ∧
  (c.pc = 54 → c.l "i" < c.l "n") ∧
  (c.pc = 55 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 56 → 4096 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (57 ≤ c.pc ∧ c.pc ≤ 63 → c.l "k" ≤ 4096 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (64 ≤ c.pc ∧ c.pc ≤ 69 → c.l "got" ≤ c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 74 → c.l "i" < c.l "n") ∧
  (c.pc = 75 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 76 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (77 ≤ c.pc ∧ c.pc ≤ 83 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (84 ≤ c.pc ∧ c.pc ≤ 89 → c.l "got" ≤ c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n")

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

/-- The closer for one pc, syscall/dispatch.lean's: rewrite the step,
cut the old invariant down to the clauses holding this pc, split a
branch into its arms, cut the goal down, open the expressions and the
`upd`s, split the `if` a `choose` leaves in a local's value, and leave
the arithmetic to `omega`. -/
macro "rw_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      simp only [step, prog_eq, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self] at $hi:ident
      (try split)
        <;> (try simp only [InvCpu, siteCopyOut, siteCopyIn,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self])
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false, and_true,
                            true_and] at *)
        <;> (try split)
        <;> omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hw : (s.cpu c).pc < 34) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 34 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, siteCopyOut, siteCopyIn] at hi
       rw_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 34 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 68) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 34 .. 68 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, siteCopyOut, siteCopyIn] at hi
       rw_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 68 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 68 .. 101 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, siteCopyOut, siteCopyIn] at hi
       rw_closer hp hi)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 34 ∨ (34 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 68) ∨
                       68 ≤ (s.cpu c).pc) with hw | hw | hw
    · exact inv_step_w0 s c v h hw
    · exact inv_step_w1 s c v h hw.1 hw.2
    · exact inv_step_w2 s c v h hw
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU
satisfies the invariant. -/
theorem copy_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-- Read one pc's facts out of the invariant. -/
macro "at_site " hc:ident hs:ident : tactic =>
  `(tactic| (
      simp only [InvCpu, siteCopyOut, siteCopyIn] at $hc:ident $hs:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self] at $hc:ident
      omega))

/-- The read loop's copy out: the chunk `[p + i, p + i + got)` is at
most SYS_WRITE_MAX bytes and lies inside `[p, p + n)`. -/
theorem copy_out_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteCopyOut) :
    (s.cpu c).l "got" ≤ 256 ∧ (s.cpu c).l "i" + (s.cpu c).l "got" ≤ (s.cpu c).l "n" := by
  have hc := copy_within n h c
  at_site hc hs

/-- The write loop's copy in: the chunk `[p + i, p + i + k)` likewise. -/
theorem copy_in_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteCopyIn) :
    (s.cpu c).l "k" ≤ 256 ∧ (s.cpu c).l "i" + (s.cpu c).l "k" ≤ (s.cpu c).l "n" := by
  have hc := copy_within n h c
  at_site hc hs

/-- The staged write's copy in: the piece `[p + i, p + i + k)` is at
most PIPE_BUF bytes, the stage frame's, and lies inside `[p, p + n)`;
and the write is one of more than SYS_WRITE_MAX bytes, so a write of
at most that goes through the chunk buffer as before the stage. -/
theorem copy_stage_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteStageIn) :
    (s.cpu c).l "k" ≤ 4096 ∧ (s.cpu c).l "i" + (s.cpu c).l "k" ≤ (s.cpu c).l "n" ∧
    256 < (s.cpu c).l "n" := by
  have hc := copy_within n h c
  simp only [InvCpu, siteStageIn] at hc hs
  simp only [hs, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
             and_false, true_implies, false_implies, implies_true, and_self] at hc
  omega

/-- info: 'Files.RW.copy_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_within

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-- The invariant under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem copy_within_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    InvCpu (T.cpu c) :=
  copy_within n (ReachT_storeFree prog_storeFree h).1 c

/-- info: 'Files.RW.copy_within_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_within_tso
/-- info: 'Files.RW.copy_stage_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_stage_within

/-! ## The sites are the only ones

The call texts of the three bodies: the two copies are the only calls
given a user address; the chunk calls take the file and a count. -/

def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

theorem calls_eq :
    callTexts readUser = [readChunkCall, copyOutCall, readKeepCall] ∧
    callTexts getdentsUser = [getdentsChunkCall, copyOutCall, getdentsKeepCall] ∧
    callTexts writeUser = [isPipeCall, takeCall, stageCopyCall, stageWriteCall, copyInCall,
                           writeChunkCall, freeCall] := by
  decide

end Files.RW
