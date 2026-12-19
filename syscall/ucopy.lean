-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# syscall/ucopy.lean

The bodies between a primitive's call and the raw user copy. The
dispatcher (syscall/dispatch.lean) proves each call that takes a user
pointer is reached with a checked range, and
arch/x86_64/hal/uaccess.lean what the raw copy does with a range it is
given; between them stood trusted C that turned the one into the
other: the structure copies through the thread's scratch area, the
word copies, the file layer's chunk copies, getrandom's chunk, and the
string copy of a path, an argument or an environment string. Those
bodies are here, written in `model/Lang.lean`, proved against
`model/Sem.lean`, and printed to `ucopy.c` by `ucopy_gen.lean`.

Every body asks the HAL for a copy in one shape: it assigns the user
address to the local `u` and the length to the local `len`, and its
next statement is the call `left = uaccess_copy_in(kbuf, (const void
*)u, len)` or `left = uaccess_copy_out((void *)u, kbuf, len)`. So the
range a copy is asked for is two locals of the model at the call, and
what is read of the C is one line's shape, the same at all eleven sites.

## The bodies

* `copy_in_scratch(p, n)`, `copy_out_scratch(p, n)`: `n` bytes
  between `[p, p + n)` and the thread's scratch area; more than
  SCRATCH_LEN is a panic and no copy.
* `vfs_copy_in_chunk(p, n)`, `vfs_copy_out_chunk(p, n)`: the same
  with the thread's chunk buffer and SYS_WRITE_MAX (files/rw.lean's
  two copies).
* `copy_out_random(p, n)`: getrandom's chunk, filled into the chunk
  buffer by a primitive that sees no user address, then copied out.
* `copy_in_word(p, w)`: eight bytes at `p` into `*w`.
* `copy_out_word(p, st)`: the low four bytes of `st` to `p`.
* `copy_in_str(dst, src, max)`: a NUL-terminated string of at most
  `max` bytes, one byte a copy, stopping at the NUL, so no byte past
  it is asked for; `exec_path(p)` is the same loop into the thread's
  path buffer with EXEC_STR_MAX.
* `fpu_image_in(img, p)`: rt_sigreturn's floating-point image,
  FPSTATE_LEN bytes at `p` into the buffer hal/fpu_image.c gives it.
* `vfs_copy_in_stage(fr, p, n)`: the chunk copy in at the cap
  PIPE_BUF, into the frame `fr` a pipe write took for its stage
  (files/rw.lean); more than PIPE_BUF is a panic and no copy.

## What is proved

`copies_within`: in every reachable state of any number of CPUs, under
any arguments, a CPU at one of the ten copy calls (`sites`) holds
`Within`: with `[base, base + span)` the range the body's arguments
name (`p` and `n`; `p` and eight or four; `src` and `max`; `p` and
EXEC_STR_MAX; `p` and FPSTATE_LEN),

    base ≤ u   and   u + len ≤ base + span   and   len ≤ cap

where `cap` is the size of the kernel buffer the call names (512,
256, 8, 4, the one byte `dst[i]` with `i < max`, or the image's
512). The statement is
over natural numbers, and `u + len ≤ base + span` is what keeps the
C from wrapping: a caller whose range ends at or below USER_TOP (the
dispatcher's `sites_checked`; syscall/ucopy_sites.lean joins the two)
has every `u` and every `u + len` below 2^47, and the only arithmetic
on a user address in the bodies is `src + i` with `i < max`.
`calls_eq`: the ten are the only calls of the copy routines in the
bodies, and the bodies' other calls take no user address.
`stage_within` and `calls_stage` are the same for the eleventh, the
stage's copy, with `[p, p + n)` and the cap PIPE_BUF; it is kept out of
`sites`, whose rows syscall/ucopy_sites.lean joins to the dispatcher's
one by one, until that join has a row for it.

The program has no shared memory (the buffers are the calling
thread's own and are reached by the calls' text), so it is store-free
and the theorem holds under x86-TSO as under SC (`copies_within_tso`).

## What is read, not proved

* The call's text passes `u` and `len` in the places named above;
  the kernel side is the buffer the text names, of at least `cap`
  bytes, the thread's own and mapped (threads/thread.h, `struct
  exec_buf`; the eight bytes `w` points to and the four of the local
  `word`; `&dst[i]` inside the `max` bytes the caller gave; `img`,
  FPSTATE_LEN bytes of hal/fpu_image.c's; `frame_virt(fr)`, the
  FRAME_SIZE bytes of a frame the caller took and holds).
* `left` is the HAL's residue, zero or not; `c = dst[i]` reads the
  byte the copy just wrote.
* A panic does not return (the model continues past it having made
  no copy).
* `exec_path`'s loop is `copy_in_str`'s statement with `src = p` and
  `max = EXEC_STR_MAX` bound by ghost assignments and the buffer in
  its texts; `exec_path_eq` says the two bodies compile alike but for
  those bindings.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Syscall.Ucopy
open Model

/-! ## The program -/

def scratchLen : Expr := .sym "SCRATCH_LEN" 512
def chunkMax : Expr := .sym "SYS_WRITE_MAX" 256
def strMax : Expr := .sym "EXEC_STR_MAX" 256
def efault : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)
def e2big : Expr := .sym "ERR(E2BIG)" (2 ^ 64 - 7)

/-- A copy's result: the count left, zero or not. -/
def flag (x : String) : Stmt := .choose x (.lit 2)

/-- The one shape of a copy in: `u` and `len` assigned, then the call
with them. `kbuf` is the text of the kernel buffer. -/
def copyIn (kbuf : String) (u len : Expr)
    (fn : String := "uaccess_copy_in") : Stmt :=
  .seq (.assign "u" u)
  (.seq (.assign "len" len)
        (.call s!"left = {fn}({kbuf}, (const void *)u, len)" (flag "left")))

/-- The one shape of a copy out. -/
def copyOut (kbuf : String) (u len : Expr) (file : Bool := false) : Stmt :=
  let fn := if file then "uaccess_file_out" else "uaccess_copy_out"
  .seq (.assign "u" u)
  (.seq (.assign "len" len)
        (.call s!"left = {fn}((void *)u, {kbuf}, len)" (flag "left")))

/-- A body that moves `n` bytes at `p` through a buffer of `cap`
bytes: more than `cap` is a panic, and nothing is copied. -/
def bounded (cap : Expr) (panic : String) (copy : Stmt) : Stmt :=
  .ite (.lt cap (.var "n"))
    (.seq (.prim panic) (.assign "left" (.var "n")))
    copy

def copyInScratch : Stmt :=
  bounded scratchLen "panic_scratch_in" (copyIn "ucopy_scratch()" (.var "p") (.var "n"))
def copyOutScratch : Stmt :=
  bounded scratchLen "panic_scratch_out" (copyOut "ucopy_scratch()" (.var "p") (.var "n"))
def copyInChunk : Stmt :=
  bounded chunkMax "panic_chunk_in" (copyIn "ucopy_chunk()" (.var "p") (.var "n") "uaccess_file_in")
def copyOutChunk : Stmt :=
  bounded chunkMax "panic_chunk_out" (copyOut "ucopy_chunk()" (.var "p") (.var "n") true)

/-- getrandom's chunk: the bytes into the chunk buffer, then out. -/
def randomFillCall : String := "random_fill_chunk(n)"
def copyOutRandom : Stmt :=
  bounded chunkMax "panic_random"
    (.seq (.call randomFillCall .skip) (copyOut "ucopy_chunk()" (.var "p") (.var "n")))

/-- Eight bytes at `p` into `*w`, or a zero terminator for a null
exec vector: 0, or EFAULT. -/
def copyInWord : Stmt :=
  .seq (copyIn "w" (.var "p") (.lit 8) "ucopy_word_in")
  (.seq (.assign "ret" (.lit 0))
        (.ite (.ne (.var "left") (.lit 0)) (.assign "ret" efault) .skip))

/-- The low four bytes of `st` to `p`. -/
def narrowCall : String := "word = (uint32_t)st"
def copyOutWord : Stmt :=
  .seq (.call narrowCall .skip) (copyOut "&word" (.var "p") (.lit 4))

/-- The byte the copy wrote. -/
def byteCall (dst : String) : String := s!"c = (uint8_t){dst}[i]"

/-- The string loop: one byte a copy at `src + i` while `i < max`,
ending at the byte that is NUL (0), at a fault (EFAULT), or at `max`
bytes with no NUL (E2BIG). `dst` is the text of the kernel buffer. -/
def strLoop (dst : String) : Stmt :=
  .seq (.assign "i" (.lit 0))
  (.seq (.assign "more" (.lit 1))
  (.seq (.assign "ret" e2big)
  (.«while» (.and (.lt (.var "i") (.var "max")) (.eq (.var "more") (.lit 1)))
     (.seq (copyIn s!"&{dst}[i]" (.add (.var "src") (.var "i")) (.lit 1))
     (.ite (.ne (.var "left") (.lit 0))
        (.seq (.assign "ret" efault) (.assign "more" (.lit 0)))
        (.seq (.call (byteCall dst) (.choose "c" (.lit 256)))
        (.ite (.eq (.var "c") (.lit 0))
           (.seq (.assign "ret" (.lit 0)) (.assign "more" (.lit 0)))
           (.assign "i" (.add (.var "i") (.lit 1))))))))))

def copyInStr : Stmt := strLoop "dst"

/-- `exec_path(p)`: the string loop into the thread's path buffer,
`src` and `max` bound to `p` and EXEC_STR_MAX. The C has them as
ordinary locals; nothing else differs from `copy_in_str`. -/
def execPath : Stmt :=
  .seq (.assign "src" (.var "p"))
  (.seq (.assign "max" strMax) (strLoop "ucopy_path()"))

theorem exec_path_eq :
    compile execPath 0 =
      [.assign "src" (.var "p"), .assign "max" strMax] ++ compile copyInStr 2 := by
  decide

/-- rt_sigreturn's floating-point image: FPSTATE_LEN bytes at `p`
into the caller's buffer `img`, which hal/fpu_image.c checks before the
thread's area takes it. -/
def fpstateLen : Expr := .sym "FPSTATE_LEN" 512
def copyInImage : Stmt := copyIn "img" (.var "p") fpstateLen

/-- A pipe write's stage (files/rw.lean's staged write; PLAN.md, the
pipe's row, g7a): the chunk copy in imitated at the cap PIPE_BUF, into
the bytes of the frame `fr` the write took for itself
(`frame_virt(fr)`, one frame of FRAME_SIZE bytes, mapped by the
direct map, held by the calling thread alone until it gives it back). -/
def stageMax : Expr := .sym "PIPE_BUF" 4096
def copyInStage : Stmt :=
  bounded stageMax "panic_stage_in" (copyIn "frame_virt(fr)" (.var "p") (.var "n") "uaccess_file_in")

/-- Any 64-bit value. -/
def anyWord (x : String) : Stmt := .choose x (.lit (2 ^ 64))

/-- What every CPU in the proof runs, forever: any arguments, then
each body. -/
def test : Stmt :=
  .«while» .tt
    (.seq (anyWord "p") (.seq (anyWord "n") (.seq (anyWord "src") (.seq (anyWord "max")
    (.seq copyInScratch (.seq copyOutScratch (.seq copyInChunk (.seq copyOutChunk
    (.seq copyOutRandom (.seq copyInWord (.seq copyOutWord (.seq copyInStr
    (.seq (anyWord "p") (.seq execPath (.seq copyInImage copyInStage)))))))))))))))

def prog : List Instr := compile test 0

set_option maxRecDepth 8000 in
theorem prog_eq : prog =
    [
      .br .tt 100,   -- 0
      .choose "p" (.lit 18446744073709551616),   -- 1
      .choose "n" (.lit 18446744073709551616),   -- 2
      .choose "src" (.lit 18446744073709551616),   -- 3
      .choose "max" (.lit 18446744073709551616),   -- 4
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 9,   -- 5
      .prim "panic_scratch_in",   -- 6
      .assign "left" (.var "n"),   -- 7
      .jmp 12,   -- 8
      .assign "u" (.var "p"),   -- 9
      .assign "len" (.var "n"),   -- 10
      .choose "left" (.lit 2),   -- 11
      .br (.lt (.sym "SCRATCH_LEN" 512) (.var "n")) 16,   -- 12
      .prim "panic_scratch_out",   -- 13
      .assign "left" (.var "n"),   -- 14
      .jmp 19,   -- 15
      .assign "u" (.var "p"),   -- 16
      .assign "len" (.var "n"),   -- 17
      .choose "left" (.lit 2),   -- 18
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "n")) 23,   -- 19
      .prim "panic_chunk_in",   -- 20
      .assign "left" (.var "n"),   -- 21
      .jmp 26,   -- 22
      .assign "u" (.var "p"),   -- 23
      .assign "len" (.var "n"),   -- 24
      .choose "left" (.lit 2),   -- 25
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "n")) 30,   -- 26
      .prim "panic_chunk_out",   -- 27
      .assign "left" (.var "n"),   -- 28
      .jmp 33,   -- 29
      .assign "u" (.var "p"),   -- 30
      .assign "len" (.var "n"),   -- 31
      .choose "left" (.lit 2),   -- 32
      .br (.lt (.sym "SYS_WRITE_MAX" 256) (.var "n")) 37,   -- 33
      .prim "panic_random",   -- 34
      .assign "left" (.var "n"),   -- 35
      .jmp 40,   -- 36
      .assign "u" (.var "p"),   -- 37
      .assign "len" (.var "n"),   -- 38
      .choose "left" (.lit 2),   -- 39
      .assign "u" (.var "p"),   -- 40
      .assign "len" (.lit 8),   -- 41
      .choose "left" (.lit 2),   -- 42
      .assign "ret" (.lit 0),   -- 43
      .br (.ne (.var "left") (.lit 0)) 47,   -- 44
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 45
      .jmp 47,   -- 46
      .assign "u" (.var "p"),   -- 47
      .assign "len" (.lit 4),   -- 48
      .choose "left" (.lit 2),   -- 49
      .assign "i" (.lit 0),   -- 50
      .assign "more" (.lit 1),   -- 51
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 52
      .br (.and (.lt (.var "i") (.var "max")) (.eq (.var "more") (.lit 1))) 68,   -- 53
      .assign "u" (.add (.var "src") (.var "i")),   -- 54
      .assign "len" (.lit 1),   -- 55
      .choose "left" (.lit 2),   -- 56
      .br (.ne (.var "left") (.lit 0)) 61,   -- 57
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 58
      .assign "more" (.lit 0),   -- 59
      .jmp 67,   -- 60
      .choose "c" (.lit 256),   -- 61
      .br (.eq (.var "c") (.lit 0)) 66,   -- 62
      .assign "ret" (.lit 0),   -- 63
      .assign "more" (.lit 0),   -- 64
      .jmp 67,   -- 65
      .assign "i" (.add (.var "i") (.lit 1)),   -- 66
      .jmp 53,   -- 67
      .choose "p" (.lit 18446744073709551616),   -- 68
      .assign "src" (.var "p"),   -- 69
      .assign "max" (.sym "EXEC_STR_MAX" 256),   -- 70
      .assign "i" (.lit 0),   -- 71
      .assign "more" (.lit 1),   -- 72
      .assign "ret" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 73
      .br (.and (.lt (.var "i") (.var "max")) (.eq (.var "more") (.lit 1))) 89,   -- 74
      .assign "u" (.add (.var "src") (.var "i")),   -- 75
      .assign "len" (.lit 1),   -- 76
      .choose "left" (.lit 2),   -- 77
      .br (.ne (.var "left") (.lit 0)) 82,   -- 78
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 79
      .assign "more" (.lit 0),   -- 80
      .jmp 88,   -- 81
      .choose "c" (.lit 256),   -- 82
      .br (.eq (.var "c") (.lit 0)) 87,   -- 83
      .assign "ret" (.lit 0),   -- 84
      .assign "more" (.lit 0),   -- 85
      .jmp 88,   -- 86
      .assign "i" (.add (.var "i") (.lit 1)),   -- 87
      .jmp 74,   -- 88
      .assign "u" (.var "p"),   -- 89
      .assign "len" (.sym "FPSTATE_LEN" 512),   -- 90
      .choose "left" (.lit 2),   -- 91
      .br (.lt (.sym "PIPE_BUF" 4096) (.var "n")) 96,   -- 92
      .prim "panic_stage_in",   -- 93
      .assign "left" (.var "n"),   -- 94
      .jmp 99,   -- 95
      .assign "u" (.var "p"),   -- 96
      .assign "len" (.var "n"),   -- 97
      .choose "left" (.lit 2),   -- 98
      .jmp 0   -- 99
    ] := by
  decide

/-! ## The sites

The pcs of the ten copy calls, each the `choose` its call's body
compiles to, with the range the body's arguments name and the size
of the kernel buffer the call's text names. -/

/-- The way a copy goes. -/
inductive Dir where
  | fromUser
  | toUser
  deriving DecidableEq, Repr

structure Site where
  pc : Nat
  dir : Dir
  /-- The user range the body was called with, from its arguments. -/
  base : Cpu → Nat
  span : Cpu → Nat
  /-- The bytes of kernel buffer the call's text names. -/
  cap : Nat

def siteScratchIn : Nat := 11    -- copy_in_scratch
def siteScratchOut : Nat := 18   -- copy_out_scratch
def siteChunkIn : Nat := 25      -- vfs_copy_in_chunk
def siteChunkOut : Nat := 32     -- vfs_copy_out_chunk
def siteRandom : Nat := 39       -- copy_out_random
def siteWordIn : Nat := 42       -- copy_in_word
def siteWordOut : Nat := 49      -- copy_out_word
def siteStr : Nat := 56          -- copy_in_str, one byte
def sitePath : Nat := 77         -- exec_path, one byte
def siteImage : Nat := 91        -- fpu_image_in

def sites : List Site := [
  ⟨siteScratchIn, .fromUser, fun c => c.l "p", fun c => c.l "n", 512⟩,
  ⟨siteScratchOut, .toUser, fun c => c.l "p", fun c => c.l "n", 512⟩,
  ⟨siteChunkIn, .fromUser, fun c => c.l "p", fun c => c.l "n", 256⟩,
  ⟨siteChunkOut, .toUser, fun c => c.l "p", fun c => c.l "n", 256⟩,
  ⟨siteRandom, .toUser, fun c => c.l "p", fun c => c.l "n", 256⟩,
  ⟨siteWordIn, .fromUser, fun c => c.l "p", fun _ => 8, 8⟩,
  ⟨siteWordOut, .toUser, fun c => c.l "p", fun _ => 4, 4⟩,
  ⟨siteStr, .fromUser, fun c => c.l "src", fun c => c.l "max", 1⟩,
  ⟨sitePath, .fromUser, fun c => c.l "p", fun _ => 256, 1⟩,
  ⟨siteImage, .fromUser, fun c => c.l "p", fun _ => 512, 512⟩
]

theorem sites_are_calls :
    ∀ σ ∈ sites, prog[σ.pc]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-- The instruction before each site assigns `len` and the one before
that `u`: the call follows its two assignments with nothing between. -/
theorem sites_follow_assigns :
    ∀ σ ∈ sites, (∃ e, prog[σ.pc - 1]? = some (.assign "len" e)) ∧
                 (∃ e, prog[σ.pc - 2]? = some (.assign "u" e)) := by
  rw [prog_eq]
  simp only [sites, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
             siteScratchIn, siteScratchOut, siteChunkIn, siteChunkOut, siteRandom, siteWordIn,
             siteWordOut, siteStr, sitePath, siteImage]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- What a CPU at a site holds: the copy it is about to ask for is
inside the range its body's arguments name, and no longer than the
kernel buffer. -/
def Within (σ : Site) (c : Cpu) : Prop :=
  σ.base c ≤ c.l "u" ∧ c.l "u" + c.l "len" ≤ σ.base c + σ.span c ∧ c.l "len" ≤ σ.cap

/-! ## The invariant -/

/-- The bodies' bookkeeping, by pc (prog_eq). A bounded body's copy
is reached with `n` at most the buffer; from the assignment of `u`
to the call `u` is the argument, and at the call `len` is the
length. In a string loop the copy is reached with `i < max`, and
`exec_path`'s `src` and `max` are `p` and EXEC_STR_MAX from their
binding on. -/
def InvCpu (c : Cpu) : Prop :=
  (9 ≤ c.pc ∧ c.pc ≤ 11 → c.l "n" ≤ 512) ∧
  (10 ≤ c.pc ∧ c.pc ≤ 11 → c.l "u" = c.l "p") ∧
  (c.pc = 11 → c.l "len" = c.l "n") ∧
  (16 ≤ c.pc ∧ c.pc ≤ 18 → c.l "n" ≤ 512) ∧
  (17 ≤ c.pc ∧ c.pc ≤ 18 → c.l "u" = c.l "p") ∧
  (c.pc = 18 → c.l "len" = c.l "n") ∧
  (23 ≤ c.pc ∧ c.pc ≤ 25 → c.l "n" ≤ 256) ∧
  (24 ≤ c.pc ∧ c.pc ≤ 25 → c.l "u" = c.l "p") ∧
  (c.pc = 25 → c.l "len" = c.l "n") ∧
  (30 ≤ c.pc ∧ c.pc ≤ 32 → c.l "n" ≤ 256) ∧
  (31 ≤ c.pc ∧ c.pc ≤ 32 → c.l "u" = c.l "p") ∧
  (c.pc = 32 → c.l "len" = c.l "n") ∧
  (37 ≤ c.pc ∧ c.pc ≤ 39 → c.l "n" ≤ 256) ∧
  (38 ≤ c.pc ∧ c.pc ≤ 39 → c.l "u" = c.l "p") ∧
  (c.pc = 39 → c.l "len" = c.l "n") ∧
  (41 ≤ c.pc ∧ c.pc ≤ 42 → c.l "u" = c.l "p") ∧
  (c.pc = 42 → c.l "len" = 8) ∧
  (48 ≤ c.pc ∧ c.pc ≤ 49 → c.l "u" = c.l "p") ∧
  (c.pc = 49 → c.l "len" = 4) ∧
  (54 ≤ c.pc ∧ c.pc ≤ 56 → c.l "i" < c.l "max") ∧
  (55 ≤ c.pc ∧ c.pc ≤ 56 → c.l "u" = c.l "src" + c.l "i") ∧
  (c.pc = 56 → c.l "len" = 1) ∧
  (70 ≤ c.pc ∧ c.pc ≤ 88 → c.l "src" = c.l "p") ∧
  (71 ≤ c.pc ∧ c.pc ≤ 88 → c.l "max" = 256) ∧
  (75 ≤ c.pc ∧ c.pc ≤ 77 → c.l "i" < c.l "max") ∧
  (76 ≤ c.pc ∧ c.pc ≤ 77 → c.l "u" = c.l "src" + c.l "i") ∧
  (c.pc = 77 → c.l "len" = 1) ∧
  (90 ≤ c.pc ∧ c.pc ≤ 91 → c.l "u" = c.l "p") ∧
  (c.pc = 91 → c.l "len" = 512) ∧
  (96 ≤ c.pc ∧ c.pc ≤ 98 → c.l "n" ≤ 4096) ∧
  (97 ≤ c.pc ∧ c.pc ≤ 98 → c.l "u" = c.l "p") ∧
  (c.pc = 98 → c.l "len" = c.l "n")

variable {n : Nat}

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

/-- The closer for one pc, files/rw.lean's: rewrite the step, cut the
old invariant down to the clauses holding this pc, split a branch
into its arms, cut the goal down, open the expressions and the
`upd`s, split the `if` a `choose` leaves in a local's value, and leave
the arithmetic to `omega`. -/
macro "uc_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      simp only [step, prog_eq, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self] at $hi:ident
      (try split)
        <;> (try simp only [InvCpu,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self])
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false, and_true,
                            true_and] at *)
        <;> (try split)
        <;> omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hw : (s.cpu c).pc < 30) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 30 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       uc_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 30 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 60) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 30 .. 60 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       uc_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 60 ≤ (s.cpu c).pc) : InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 60 .. 100 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       uc_closer hp hi)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 30 ∨ (30 ≤ (s.cpu c).pc ∧ (s.cpu c).pc < 60) ∨
                       60 ≤ (s.cpu c).pc) with hw | hw | hw
    · exact inv_step_w0 s c v h hw
    · exact inv_step_w1 s c v h hw.1 hw.2
    · exact inv_step_w2 s c v h hw
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU
satisfies the invariant. -/
theorem inv_reach (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

theorem within_of_inv {cpu : Cpu} (hc : InvCpu cpu) {σ : Site} (hσ : σ ∈ sites)
    (hpc : cpu.pc = σ.pc) : Within σ cpu := by
  simp only [InvCpu] at hc
  simp only [sites, List.mem_cons, List.mem_nil_iff, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [siteScratchIn, siteScratchOut, siteChunkIn, siteChunkOut, siteRandom, siteWordIn,
                siteWordOut, siteStr, sitePath, siteImage] at hpc
     simp only [hpc, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
                true_implies, false_implies, implies_true, and_self] at hc
     simp only [Within]
     omega)

/-- In every reachable state of any number of CPUs, under any
arguments, a CPU at a copy call asks for a copy inside the range its
body's arguments name, no longer than the kernel buffer. -/
theorem copies_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    {σ : Site} (hσ : σ ∈ sites) (hpc : (s.cpu c).pc = σ.pc) : Within σ (s.cpu c) :=
  within_of_inv (inv_reach n h c) hσ hpc

/-- The stage's copy (`vfs_copy_in_stage`), kept apart from `sites`,
whose ten rows syscall/ucopy_sites.lean pairs with the dispatcher's
sites one by one; the join of this one to files/rw.lean's staged write
and the dispatcher's write is owed there (PLAN.md, the pipe's row). -/
def siteStage : Nat := 98        -- vfs_copy_in_stage
def stageSite : Site := ⟨siteStage, .fromUser, fun c => c.l "p", fun c => c.l "n", 4096⟩

theorem stage_is_call :
    prog[siteStage]? = some (.choose "left" (.lit 2)) ∧
    (∃ e, prog[siteStage - 1]? = some (.assign "len" e)) ∧
    (∃ e, prog[siteStage - 2]? = some (.assign "u" e)) := by
  rw [prog_eq]; exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- In every reachable state, a CPU at the stage's copy asks for a
copy inside `[p, p + n)`, at most PIPE_BUF bytes: the frame's. -/
theorem stage_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = siteStage) : Within stageSite (s.cpu c) := by
  have hc := inv_reach n h c
  simp only [InvCpu] at hc
  simp only [siteStage] at hpc
  simp only [hpc, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
             true_implies, false_implies, implies_true, and_self] at hc
  simp only [Within, stageSite]
  omega

/-- The string loops' kernel side: the byte written is `dst[i]` with
`i < max`, inside the `max` bytes the caller gave (`exec_path`'s
path buffer has EXEC_STR_MAX). -/
theorem str_index (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    ((s.cpu c).pc = siteStr → (s.cpu c).l "i" < (s.cpu c).l "max") ∧
    ((s.cpu c).pc = sitePath → (s.cpu c).l "i" < 256) := by
  have hc := inv_reach n h c
  simp only [InvCpu] at hc
  refine ⟨fun hpc => ?_, fun hpc => ?_⟩ <;>
    (simp only [siteStr, sitePath] at hpc
     simp only [hpc, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
                true_implies, false_implies, implies_true, and_self] at hc
     omega)

/-- info: 'Syscall.Ucopy.copies_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copies_within
/-- info: 'Syscall.Ucopy.stage_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stage_within

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-- The theorem under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem copies_within_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n)
    {σ : Site} (hσ : σ ∈ sites) (hpc : (T.cpu c).pc = σ.pc) : Within σ (T.cpu c) :=
  copies_within n (ReachT_storeFree prog_storeFree h).1 c hσ hpc

/-- info: 'Syscall.Ucopy.copies_within_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copies_within_tso

/-! ## The sites are the only ones

The call texts of the bodies: a copy routine is named only by the
ten calls of the one shape; the others (the chunk's fill, the
narrowing of a status, the read of the byte copied) take no user
address. -/

def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

def bodies : List Stmt :=
  [copyInScratch, copyOutScratch, copyInChunk, copyOutChunk, copyOutRandom, copyInWord,
   copyOutWord, copyInStr, execPath, copyInImage]

theorem calls_eq :
    bodies.map callTexts =
      [["left = uaccess_copy_in(ucopy_scratch(), (const void *)u, len)"],
       ["left = uaccess_copy_out((void *)u, ucopy_scratch(), len)"],
       ["left = uaccess_file_in(ucopy_chunk(), (const void *)u, len)"],
       ["left = uaccess_file_out((void *)u, ucopy_chunk(), len)"],
       ["random_fill_chunk(n)", "left = uaccess_copy_out((void *)u, ucopy_chunk(), len)"],
       ["left = ucopy_word_in(w, (const void *)u, len)"],
       ["word = (uint32_t)st", "left = uaccess_copy_out((void *)u, &word, len)"],
       ["left = uaccess_copy_in(&dst[i], (const void *)u, len)", "c = (uint8_t)dst[i]"],
       ["left = uaccess_copy_in(&ucopy_path()[i], (const void *)u, len)",
        "c = (uint8_t)ucopy_path()[i]"],
       ["left = uaccess_copy_in(img, (const void *)u, len)"]] := by
  decide

/-- The stage's one call: a copy in, of the one shape, into the frame. -/
theorem calls_stage :
    callTexts copyInStage = ["left = uaccess_file_in(frame_virt(fr), (const void *)u, len)"] := by
  decide

end Syscall.Ucopy
