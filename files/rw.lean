-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Seq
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
through the thread's chunk buffer. A read peeks (PLAN.md, p3): it
asks the file for the next chunk of the piece it is reading
(`file_read_peek`, files/vfs.c: at most `k` bytes, `i - done` bytes
into the piece, with `n - done` still wanted, and allowed to wait
only for the call's first byte, `i == 0`), copies it out at `p + i`,
and when the file says the bytes end the piece (`end`) commits it
(`file_read_commit`) and counts it (`done = i`). A piece is the
reference kernel's unit of a read (fs/pipe.c: the rest of a pipe
buffer, or of the request); a file whose read consumes what it
delivers has pieces of one chunk and a commit that does nothing, as
every file has but a pipe's read end, whose pieces are its records'
(files/pipe2.lean's peek and commit; PLAN.md, p3). The file says when the call stops (`fin`): at a short chunk (end of file,
a line of a terminal), as before. A write copies a chunk in at `p + i`
and hands it to the file (`file_write_chunk`, the count accepted or an
error); getdents64 is the read's loop over a chunk of whole directory
records (`file_getdents_chunk`), with no commit. The loop ends at the
range's end, at the file's stop, at a chunk of nothing that ends no
piece, at a fault, or at the file's error; a read's result is the
count committed, a write's the count moved, or, when there is none,
the error.

A read's copy out that faults (PLAN.md, p2) asks the file what of
the open piece it keeps (`file_read_keep`, files/vfs.c): for a piece
of one chunk, the copied prefix, the reference kernel's count for a
regular file, a terminal and /dev/zero, with a positioned file's
position moved back over the rest; none for a file whose read is
whole or not at all; and none of a pipe's piece, which stays in the
pipe whole, as the reference kernel leaves it (files/pipe2_bytes.lean,
`efault_keeps`). The read counts what
is kept and ends with EFAULT, which the result turns into the count
when it is not zero. getdents64's keep is none
(`file_getdents_keep`).

The staged write (PLAN.md, the pipe's row, g7a, as the owner decided
it on 2026-11-12). Above SYS_WRITE_MAX a pipe, record or batched
file (`file_stages_write`) takes a frame before its first copy
(`frame_alloc(FRAME_OWNER_STAGE)`, which never waits), and moves the
range in pieces of up to PIPE_BUF through it (`vfs_copy_in_stage`,
syscall/ucopy.lean). FUSE gathers pieces into batches. On a fault
`fault_prefix` bounds the bytes available from the last copy.
A pipe takes each complete piece as one write (`file_write_stage`)
(files/pipe2_bytes.lean's `write_atomic`), so a write of up to PIPE_BUF is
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
altogether: they see the chunk buffer and nothing else. And of the
read's count (`count_within`, `done_writes`): it changes only at its
reset, at a commit, where it becomes `i`, the bytes copied out, and
at a fault's keep, by at most the open piece's bytes copied; and it
is at most `n` when it is answered.

What is assumed beyond the model, stated once here:

* `file_read_peek`, `file_write_chunk` and `file_getdents_chunk`
  deliver at most the `k` bytes asked for: the model draws `got`
  below `k + 1`, and the C checks the implementation's answer
  against the contract and panics on a violation
  (files/vfs.c; files/INVARIANTS.md, "file_ops"). Their error is a
  second result, `err`, zero or an error value; the model sees it
  as zero or not. The read's peek and getdents64's chunk also answer
  `end` and `fin`, each zero or not; `file_read_commit` answers
  nothing and changes no local.
* The copy primitives (`vfs_copy_out_chunk`, `vfs_copy_in_chunk`)
  move through the HAL's user-access sites with the chunk buffer as
  the kernel side and return the count they could not copy, zero on
  success. The model sees the uncopied suffix on input and only
  zero or nonzero on output. `vfs_copy_in_stage` uses the stage
  frame as the kernel side.
* `file_read_keep` and `file_getdents_keep` answer at most the open
  piece's bytes, `i - done + got`: the model draws `kept` below that
  plus one; the C answers `got - left` or 0, with `0 < left ≤ got`
  and an open piece of this chunk alone checked (a panic outside
  them).
* `file_read_begin`, `file_read_end`, `file_write_begin` and
  `file_write_end`, the call's bracket (a pipe's call mutex), change
  no local except the last, which answers the final result (a large
  record commits here); `file_write_fault` answers any value,
  which the model draws (`ret`) and the result turns into the count
  when one was written before.
* `file_stages_write` answers zero or not; `frame_alloc` answers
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
variable {n : Nat}

/-! ## The program -/

/-- `SYS_WRITE_MAX`: the chunk buffer's size and the most bytes one
copy moves. -/
def chunkMax : Expr := .sym "SYS_WRITE_MAX" 256
def efault : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)

/-- The texts of the calls. The write's chunk call leaves `got` (at
most `k`) and `err` (zero, or the error); the read's peek and
getdents64's chunk call leave `end` and `fin` besides; the commit
leaves nothing; the copies leave `left`. -/
def readPeekCall : String := "got = file_read_peek(f, i - done, k, n - done, i == 0, &end, &fin, &err)"
def readCommitCall : String := "file_read_commit(f, i - done)"
def writeChunkCall : String := "got = file_write_chunk(f, k, &err)"
def getdentsChunkCall : String := "got = file_getdents_chunk(f, k, &end, &fin, &err)"
def copyOutCall : String := "left = vfs_copy_out_chunk(p + i, got)"
def copyInCall : String := "left = vfs_copy_in_chunk(p + i, k)"

/-- A chunk call's results: a count up to `k` and an error flag. -/
def chunkResult : Stmt :=
  .seq (.choose "got" (.add (.var "k") (.lit 1))) (.choose "err" (.lit 2))
/-- A copy's result: the count left, zero or not. -/
def flag (x : String) : Stmt := .choose x (.lit 2)

/-- A peek's results: a count up to `k`, whether the bytes end the
current piece, whether the call stops after them, and an error flag. -/
def peekResult : Stmt :=
  .seq (.choose "got" (.add (.var "k") (.lit 1)))
  (.seq (flag "end") (.seq (flag "fin") (.choose "err" (.lit 2))))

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

/-- A read's result: the count committed, or the error when nothing was. -/
def readResult : Stmt :=
  .ite (.or (.eq (.var "ret") (.lit 0)) (.ne (.var "done") (.lit 0))) (.assign "ret" (.var "done")) .skip

/-- The texts of the keep calls (files/vfs.c): after a copy out that
left `left` of the chunk's `got` bytes uncopied, what of the open
piece (`i - done` bytes copied before this chunk, and this chunk) the
read counts (`kept`). For a piece of one chunk, the copied prefix,
`got - left`, the uncopied rest given back to a positioned file (its
position moved back by `left`, under the position lock the call
holds), or none for a file whose read is whole or not at all (a
record file's, an eventfd's); for a pipe's piece, none; for
getdents64, none (a directory's position is its records', not its
bytes'). The text of a call is not an instruction, so the two loops
still compile alike. -/
def readKeepCall : String := "kept = file_read_keep(f, i - done, got, left)"
def getdentsKeepCall : String := "kept = file_getdents_keep(f, i - done, got, left)"

/-- A keep call's result: a count up to the open piece's bytes. -/
def keepResult : Stmt :=
  .choose "kept" (.add (.sub (.var "i") (.var "done")) (.add (.var "got") (.lit 1)))

/-- After a copy out that faulted: count what the file keeps of the
open piece, and stop with EFAULT (the result is the count when it is
not zero). -/
def faulted (keep : String) : Stmt :=
  .seq (.call keep keepResult)
  (.seq (.assign "done" (.add (.var "done") (.var "kept"))) (stop efault))

/-- After a chunk: a piece that ended is committed and counted; the
call stops when the file says so, or when it gave nothing and ended no
piece (`got + end == 0`, `end` being 0 or 1: one comparison, where
`got == 0 && end == 0` under the `||` would want parentheses). -/
def afterPiece (commit : Stmt) : Stmt :=
  .seq (.ite (.ne (.var "end") (.lit 0)) (.seq commit (.assign "done" (.var "i"))) .skip)
       (.ite (.or (.ne (.var "fin") (.lit 0)) (.eq (.add (.var "got") (.var "end")) (.lit 0)))
          (.assign "more" (.lit 0)) .skip)

/-- The read loop over a peek: ask the file for the next chunk of the
current piece, copy it out, commit the piece when it ends, until `n`
bytes, the file's stop, a fault or an error. `i` is where the next
chunk goes, `done` the bytes committed, `[done, i)` the open piece. -/
def readLoop (peek keep : String) (commit : Stmt) : Stmt :=
  .block (
  .seq (.assign "i" (.lit 0))
  (.seq (.assign "done" (.lit 0))
  (.seq (.assign "more" (.lit 1))
  (.seq (.assign "ret" (.lit 0))
  (.seq (.«while» (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1)))
     (.seq cut
     (.seq (.call peek peekResult)
     (.ite (.ne (.var "err") (.lit 0))
        (stop (.var "err"))
        (.seq (.ite (.ne (.var "got") (.lit 0))
                 (.seq (.call copyOutCall (flag "left"))
                    (.ite (.ne (.var "left") (.lit 0)) (faulted keep)
                       (.assign "i" (.add (.var "i") (.var "got")))))
                 .skip)
              (.ite (.eq (.var "more") (.lit 1)) (afterPiece commit) .skip))))))
  readResult)))))

/-- The texts of the staged write's calls (files/vfs.c, files/vfs.h,
syscall/ucopy.lean): whether the file stages writes, the frame taken and
given back, the copy into it and the hand-over of one piece. -/
def stagesWriteCall : String := "st = file_stages_write(f)"
/-- The texts of the call's bracket (files/vfs.c): a pipe's call mutex
taken for the whole call, as the reference kernel's pipe mutex, and
given back. The write bracket also gathers large records. Its end
answers the final result, the only instruction of the bracket. -/
def readBeginCall : String := "file_read_begin(f)"
def readEndCall : String := "file_read_end(f)"
def writeBeginCall : String := "file_write_begin(f, n)"
def writeEndCall : String := "ret = file_write_end(f, n, ret)"
/-- A copy in that faulted is the file's to answer (files/vfs.c): a
pipe answers as the reference kernel's pipe_write does a write whose
copy faults (files/pipe2.lean, `writeFault`: EFAULT, with an empty
record when the bytes would have taken a new one; EPIPE with no
reader; EAGAIN or a wait for a slot). A batched file keeps the
copied prefix and other files answer EFAULT. The
result is the call's error when nothing was written before. -/
def writeFaultCall : String := "ret = file_write_fault(f, n - i, i, fr, k - left)"
def takeCall : String := "fr = frame_alloc(FRAME_OWNER_STAGE)"
def freeCall : String := "frame_free(fr)"
def stageCopyCall : String := "left = vfs_copy_in_stage(fr, p + i, k)"
def stageWriteCall : String := "got = file_write_stage(f, fr, k, n, &err)"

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

/-- A copy in's fault: the file's answer is the call's error. -/
def stopFault : Stmt :=
  .seq (.assign "more" (.lit 0)) (.call writeFaultCall (.choose "ret" (.lit (2 ^ 64))))

/-- The uncopied suffix leaves a prefix for a batched file. -/
def copyLeft : Stmt := .choose "left" (.add (.var "k") (.lit 1))

/-- One chunk through the thread's chunk buffer, as before the stage. -/
def chunkStep : Stmt :=
  .seq cut
  (.seq (.call copyInCall copyLeft)
  (.ite (.ne (.var "left") (.lit 0))
     stopFault
     (.seq (.call writeChunkCall chunkResult)
        (.ite (.ne (.var "err") (.lit 0)) (stop (.var "err")) advance))))

/-- One piece through the stage: copied in whole, handed over whole. -/
def stageStep : Stmt :=
  .seq cutStage
  (.seq (.call stageCopyCall copyLeft)
  (.ite (.ne (.var "left") (.lit 0))
     stopFault
     (.seq (.call stageWriteCall chunkResult)
        (.ite (.ne (.var "err") (.lit 0)) (stop (.var "err")) advance))))

/-- The write loop: a write of more than SYS_WRITE_MAX bytes to a staged
file takes a frame first (none: ENOMEM, nothing written) and moves pieces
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
  (.seq (.ite (.lt chunkMax (.var "n")) (.call stagesWriteCall (flag "st")) .skip)
  (.seq (.ite (.ne (.var "st") (.lit 0))
          (.seq (.call takeCall takeResult)
                (.ite (.eq (.var "fr") frameNone) (stop enomem) .skip))
          .skip)
  (.seq (.«while» (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1)))
     (.ite (.ne (.var "st") (.lit 0)) stageStep chunkStep))
  (.seq (.ite (.ne (.var "fr") frameNone) (.call freeCall freeResult) .skip)
  result)))))))))

/-- The three functions' bodies. -/
def readUser : Stmt :=
  .seq (.call readBeginCall .skip)
  (.seq (readLoop readPeekCall readKeepCall (.call readCommitCall .skip)) (.call readEndCall .skip))
def getdentsUser : Stmt := readLoop getdentsChunkCall getdentsKeepCall .skip
def writeUser : Stmt :=
  .seq (.call writeBeginCall .skip) (.seq writeLoop (.call writeEndCall (.choose "ret" (.lit (2 ^ 64)))))

/-- What every CPU in the proof runs, forever: any `n`, then a read
and a write. The text of a chunk call is not an instruction, so
getdents compiles to the read's instructions (`getdents_eq`), the
commit, a call with no result, to none. -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "n" (.lit (2 ^ 64)))
    (.seq readUser writeUser))

def prog : List Instr := compile test 0

theorem getdents_eq : compile getdentsUser 0 = compile readUser 0 := by decide

set_option maxRecDepth 8000 in
theorem prog_eq : prog =
    [
      .br .tt 109,   -- 0
      .choose "n" (.lit 18446744073709551616),   -- 1
      .assign "i" (.lit 0),   -- 2
      .assign "done" (.lit 0),   -- 3
      .assign "more" (.lit 1),   -- 4
      .assign "ret" (.lit 0),   -- 5
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1))) 38,   -- 6
      .assign "k" (.sub (.var "n") (.var "i")),   -- 7
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 11,   -- 8
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 9
      .jmp 11,   -- 10
      .choose "got" (.add (.var "k") (.lit 1)),   -- 11
      .choose "end" (.lit 2),   -- 12
      .choose "fin" (.lit 2),   -- 13
      .choose "err" (.lit 2),   -- 14
      .br (.ne (.var "err") (.lit 0)) 19,   -- 15
      .assign "more" (.lit 0),   -- 16
      .assign "ret" (.var "err"),   -- 17
      .jmp 37,   -- 18
      .br (.ne (.var "got") (.lit 0)) 29,   -- 19
      .choose "left" (.lit 2),   -- 20
      .br (.ne (.var "left") (.lit 0)) 27,   -- 21
      .choose "kept" (.add (.sub (.var "i") (.var "done")) (.add (.var "got") (.lit 1))),   -- 22
      .assign "done" (.add (.var "done") (.var "kept")),   -- 23
      .assign "more" (.lit 0),   -- 24
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 25
      .jmp 28,   -- 26
      .assign "i" (.add (.var "i") (.var "got")),   -- 27
      .jmp 29,   -- 28
      .br (.eq (.var "more") (.lit 1)) 37,   -- 29
      .br (.ne (.var "end") (.lit 0)) 33,   -- 30
      .assign "done" (.var "i"),   -- 31
      .jmp 33,   -- 32
      .br (.or (.ne (.var "fin") (.lit 0)) (.eq (.add (.var "got") (.var "end")) (.lit 0))) 36,   -- 33
      .assign "more" (.lit 0),   -- 34
      .jmp 36,   -- 35
      .jmp 37,   -- 36
      .jmp 6,   -- 37
      .br (.or (.eq (.var "ret") (.lit 0)) (.ne (.var "done") (.lit 0))) 41,   -- 38
      .assign "ret" (.var "done"),   -- 39
      .jmp 41,   -- 40
      .assign "i" (.lit 0),   -- 41
      .assign "more" (.lit 1),   -- 42
      .assign "ret" (.lit 0),   -- 43
      .assign "fr" (.sym "FRAME_NONE" 0),   -- 44
      .assign "st" (.lit 0),   -- 45
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "n")) 49,   -- 46
      .choose "st" (.lit 2),   -- 47
      .jmp 49,   -- 48
      .br (.ne (.var "st") (.lit 0)) 59,   -- 49
      .choose "fr" (.lit 2),   -- 50
      .br (.ne (.var "fr") (.sym "FRAME_NONE" 0)) 54,   -- 51
      .assign "held" (.add (.var "held") (.lit 1)),   -- 52
      .jmp 54,   -- 53
      .br (.eq (.var "fr") (.sym "FRAME_NONE" 0)) 58,   -- 54
      .assign "more" (.lit 0),   -- 55
      .assign "ret" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 56
      .jmp 58,   -- 57
      .jmp 59,   -- 58
      .br (.and (.lt (.var "i") (.var "n")) (.eq (.var "more") (.lit 1))) 101,   -- 59
      .br (.ne (.var "st") (.lit 0)) 81,   -- 60
      .assign "k" (.sub (.var "n") (.var "i")),   -- 61
      .br (.lt (.sym "PIPE_BUF" 4096) (.var "k")) 65,   -- 62
      .assign "k" (.sym "PIPE_BUF" 4096),   -- 63
      .jmp 65,   -- 64
      .choose "left" (.add (.var "k") (.lit 1)),   -- 65
      .br (.ne (.var "left") (.lit 0)) 70,   -- 66
      .assign "more" (.lit 0),   -- 67
      .choose "ret" (.lit 18446744073709551616),   -- 68
      .jmp 80,   -- 69
      .choose "got" (.add (.var "k") (.lit 1)),   -- 70
      .choose "err" (.lit 2),   -- 71
      .br (.ne (.var "err") (.lit 0)) 76,   -- 72
      .assign "more" (.lit 0),   -- 73
      .assign "ret" (.var "err"),   -- 74
      .jmp 80,   -- 75
      .assign "i" (.add (.var "i") (.var "got")),   -- 76
      .br (.lt (.var "got") (.var "k")) 80,   -- 77
      .assign "more" (.lit 0),   -- 78
      .jmp 80,   -- 79
      .jmp 100,   -- 80
      .assign "k" (.sub (.var "n") (.var "i")),   -- 81
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "k")) 85,   -- 82
      .assign "k" (.sym "SYS_WRITE_MAX" 256),   -- 83
      .jmp 85,   -- 84
      .choose "left" (.add (.var "k") (.lit 1)),   -- 85
      .br (.ne (.var "left") (.lit 0)) 90,   -- 86
      .assign "more" (.lit 0),   -- 87
      .choose "ret" (.lit 18446744073709551616),   -- 88
      .jmp 100,   -- 89
      .choose "got" (.add (.var "k") (.lit 1)),   -- 90
      .choose "err" (.lit 2),   -- 91
      .br (.ne (.var "err") (.lit 0)) 96,   -- 92
      .assign "more" (.lit 0),   -- 93
      .assign "ret" (.var "err"),   -- 94
      .jmp 100,   -- 95
      .assign "i" (.add (.var "i") (.var "got")),   -- 96
      .br (.lt (.var "got") (.var "k")) 100,   -- 97
      .assign "more" (.lit 0),   -- 98
      .jmp 100,   -- 99
      .jmp 59,   -- 100
      .br (.ne (.var "fr") (.sym "FRAME_NONE" 0)) 104,   -- 101
      .assign "held" (.sub (.var "held") (.lit 1)),   -- 102
      .jmp 104,   -- 103
      .br (.or (.eq (.var "ret") (.lit 0)) (.ne (.var "i") (.lit 0))) 107,   -- 104
      .assign "ret" (.var "i"),   -- 105
      .jmp 107,   -- 106
      .choose "ret" (.lit 18446744073709551616),   -- 107
      .jmp 0   -- 108
    ] := by
  decide

/-! ## The sites

The pcs of the two copies, each the `choose` its call body compiles
to. -/

def siteCopyOut : Nat := 20      -- left = vfs_copy_out_chunk(p + i, got), the read loop's
def siteCopyIn : Nat := 85       -- left = vfs_copy_in_chunk(p + i, k), the write loop's
def siteStageIn : Nat := 65      -- left = vfs_copy_in_stage(fr, p + i, k), the staged write's
def siteCount : Nat := 39        -- ret = done, the read's count answered

theorem sites_are_calls :
    prog[siteCopyOut]? = some (.choose "left" (.lit 2)) ∧
    prog[siteCopyIn]? = some (.choose "left" (.add (.var "k") (.lit 1))) ∧
    prog[siteStageIn]? = some (.choose "left" (.add (.var "k") (.lit 1))) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

/-- The chunk loops' bookkeeping, by pc (prog_eq). The read loop is
pcs 6 to 37: its cut 7 to 10, its peek 11 to 14, its copy 20, its
fault's keep 22 (`kept` at most the open piece's bytes after it) and
count 23, its advance 27, its commit 31; inside it `i ≤ n` and
`done ≤ n`, and `done ≤ i` while `more` is 1, save between the keep's
count and the stop (23, 24), where `done` may pass `i` by the chunk's
bytes; `more` is 1 from the loop's test to the peek's error branch
and on the copy's way; after the peek `got ≤ k`, and `i + k ≤ n` with
`k ≤ SYS_WRITE_MAX` once the chunk is cut and capped; at the answer
(38 to 40) `done ≤ n`. The write loop's test of the file is 46 to 48
(asked only of a write of more than SYS_WRITE_MAX, so `st` is zero or
`n` above it from 49 on), the frame's take 49 to 58, the loop 59 to
100: its staged piece (`st` not zero) 61 to 80, cut 61 to 64, copy
65, hand-over 70, advance 76; its chunk 81 to 100, cut 81 to 84, copy
85, chunk call 90, advance 96; the free 101 to 103. -/
def InvCpu (c : Cpu) : Prop :=
  (3 ≤ c.pc ∧ c.pc ≤ 5 → c.l "i" ≤ c.l "n") ∧
  (4 ≤ c.pc ∧ c.pc ≤ 5 → c.l "done" ≤ c.l "i") ∧
  (6 ≤ c.pc ∧ c.pc ≤ 37 ∧ c.pc ≠ 23 ∧ c.pc ≠ 24 →
    c.l "i" ≤ c.l "n" ∧ c.l "done" ≤ c.l "n" ∧ (c.l "more" = 1 → c.l "done" ≤ c.l "i")) ∧
  (7 ≤ c.pc ∧ c.pc ≤ 16 → c.l "more" = 1) ∧
  (19 ≤ c.pc ∧ c.pc ≤ 22 → c.l "more" = 1) ∧
  (c.pc = 7 → c.l "i" < c.l "n") ∧
  (c.pc = 8 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 9 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (10 ≤ c.pc ∧ c.pc ≤ 11 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (12 ≤ c.pc ∧ c.pc ≤ 22 → c.l "got" ≤ c.l "k" ∧ c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 23 → c.l "kept" ≤ c.l "i" - c.l "done" + c.l "got" ∧ c.l "done" ≤ c.l "i" ∧
    c.l "got" ≤ c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 24 → c.l "i" ≤ c.l "n" ∧ c.l "done" ≤ c.l "n") ∧
  (c.pc = 27 → c.l "got" ≤ c.l "k" ∧ c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (38 ≤ c.pc ∧ c.pc ≤ 40 → c.l "done" ≤ c.l "n") ∧
  (42 ≤ c.pc ∧ c.pc ≤ 58 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 46 → c.l "st" = 0) ∧
  (47 ≤ c.pc ∧ c.pc ≤ 48 → 256 < c.l "n") ∧
  (49 ≤ c.pc ∧ c.pc ≤ 100 → c.l "st" = 0 ∨ 256 < c.l "n") ∧
  (59 ≤ c.pc ∧ c.pc ≤ 100 → c.l "i" ≤ c.l "n") ∧
  (c.pc = 60 → c.l "i" < c.l "n") ∧
  (61 ≤ c.pc ∧ c.pc ≤ 79 → c.l "st" ≠ 0) ∧
  (c.pc = 61 → c.l "i" < c.l "n") ∧
  (c.pc = 62 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 63 → 4096 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (64 ≤ c.pc ∧ c.pc ≤ 70 → c.l "k" ≤ 4096 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (66 ≤ c.pc ∧ c.pc ≤ 68 → c.l "left" ≤ c.l "k") ∧
  (71 ≤ c.pc ∧ c.pc ≤ 76 → c.l "got" ≤ c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 81 → c.l "i" < c.l "n") ∧
  (c.pc = 82 → c.l "i" + c.l "k" ≤ c.l "n") ∧
  (c.pc = 83 → 256 < c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (84 ≤ c.pc ∧ c.pc ≤ 90 → c.l "k" ≤ 256 ∧ c.l "i" + c.l "k" ≤ c.l "n") ∧
  (86 ≤ c.pc ∧ c.pc ≤ 88 → c.l "left" ≤ c.l "k") ∧
  (91 ≤ c.pc ∧ c.pc ≤ 96 → c.l "got" ≤ c.l "k" ∧ c.l "i" + c.l "k" ≤ c.l "n")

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
    (hw : (s.cpu c).pc < 41) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 41 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, siteCopyOut, siteCopyIn] at hi
       rw_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 41 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 75) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 41 .. 75 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu, siteCopyOut, siteCopyIn] at hi
       rw_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 75 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 75 .. 109 with hp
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
    rcases (by omega : (s.cpu c).pc < 41 ∨ (41 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 75) ∨
                       75 ≤ (s.cpu c).pc) with hw | hw | hw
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

/-- At either fault hand-over the copied prefix cannot underflow
or extend past the checked user range. -/
theorem fault_prefix (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 68 ∨ (s.cpu c).pc = 88) :
    (s.cpu c).l "left" ≤ (s.cpu c).l "k" ∧
    (s.cpu c).l "i" + ((s.cpu c).l "k" - (s.cpu c).l "left") ≤ (s.cpu c).l "n" := by
  have hc := copy_within n h c
  rcases hs with hs | hs <;> at_site hc hs

/-- A read's count, where it is answered, is at most the bytes asked
for. -/
theorem count_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteCount) : (s.cpu c).l "done" ≤ (s.cpu c).l "n" := by
  have hc := copy_within n h c
  simp only [InvCpu, siteCount] at hc hs
  simp only [hs, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
             and_false, true_implies, false_implies, implies_true, and_self] at hc
  omega

/-- Whether an instruction assigns the local `x`. -/
def assignsLocal (x : String) : Instr → Bool
  | .assign y _ | .load y _ | .fetchAdd y _ _ | .cas y _ _ _ | .xchg y _ _ | .choose y _ => y == x
  | _ => false

/-- The read's count changes at three instructions only: its reset,
a fault's keep (by `kept`, at most the open piece's bytes copied),
and a commit, where it becomes `i`, the bytes copied out, after the
commit's call (`readCommitCall`, which compiles to no instruction).
The answer is the count (`siteCount`). -/
theorem done_writes :
    ((List.range prog.length).filter fun i => (prog[i]?.map (assignsLocal "done")).getD false) =
      [3, 23, 31] ∧
    prog[3]? = some (.assign "done" (.lit 0)) ∧
    prog[23]? = some (.assign "done" (.add (.var "done") (.var "kept"))) ∧
    prog[31]? = some (.assign "done" (.var "i")) ∧
    prog[siteCount]? = some (.assign "ret" (.var "done")) := by
  simp only [prog_eq, siteCount]; decide

/-- info: 'Files.RW.copy_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copy_within
/-- info: 'Files.RW.count_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_within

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
    callTexts readUser = [readBeginCall, readPeekCall, copyOutCall, readKeepCall, readCommitCall,
                          readEndCall] ∧
    callTexts getdentsUser = [getdentsChunkCall, copyOutCall, getdentsKeepCall] ∧
    callTexts writeUser = [writeBeginCall, stagesWriteCall, takeCall, stageCopyCall, writeFaultCall,
                           stageWriteCall, copyInCall, writeFaultCall, writeChunkCall, freeCall,
                           writeEndCall] := by
  decide

/-- The outer retry guard. The caller has already closed the
    current bracket. Progress includes all earlier vectors. -/
def retryGuard : Stmt :=
  .ite (.and (.lt (.var "used") (.sym "UACCESS_PREFAULT_RETRIES" 2))
    (.and (.eq (.var "progress") (.lit 0))
          (.ne (.var "miss") (.lit 0))))
    (.assign "retry" (.lit 1)) (.assign "retry" (.lit 0))

def retryProg : List Instr := compile retryGuard 0

open Model.Seq in
theorem retry_guard (id : Nat) (l : Loc) :
    Tr (fun _ _ => none) id retryGuard.size (fun _ x => x = l) retryGuard
      (fun _ x => x "retry" ≠ 0 ↔
        l "used" + 1 ≤ 2 ∧ l "progress" = 0 ∧ l "miss" ≠ 0) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [retryGuard, wp, Cond.eval, Expr.eval]
    grind)

/-- Once input is staged a write that crosses the old EOF must
    pass the tail gate. Test without adding the possibly huge offset. -/
def growth : Stmt :=
  .ite (.and (.ne (.var "len") (.lit 0))
    (.or (.ne (.var "append") (.lit 0))
      (.or (.lt (.var "size") (.var "off"))
           (.lt (.sub (.var "size") (.var "off")) (.var "len")))))
    (.assign "r" (.lit 1)) (.assign "r" (.lit 0))

def growthProg : List Instr := compile growth 0

open Model.Seq in
theorem growth_gate (id : Nat) (l : Loc) :
    Tr (fun _ _ => none) id growth.size (fun _ x => x = l) growth
      (fun _ x => x "r" ≠ 0 ↔ l "len" ≠ 0 ∧
        (l "append" ≠ 0 ∨ l "size" < l "off" + l "len")) :=
  Tr.wp (fun _ _ h => by
    subst h
    simp [growth, wp, Cond.eval, Expr.eval]
    grind)

end Files.RW
