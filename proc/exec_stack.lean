-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# proc/exec_stack.lean

The initial stack of a new image (proc/INVARIANTS.md, "An image is
hostile"): `exec_stack_build`, written in the shared language of
model/Lang.lean, proved against model/Sem.lean, and printed to
exec_stack.c by exec_stack_gen.lean. It visits the layout pages,
copies the argument and environment strings to the top of the stack,
and lays the vectors out below them as the SysV x86-64 ABI has them:
argc, argv and its terminator, envp and its terminator, the auxiliary
vector, with rsp at argc and 16-byte aligned.

The counts and every string's size are checked here, before any
copy: more than EXEC_ARGV_MAX arguments or environment strings, or a
string whose size is 0 or more than EXEC_ARG_STR_MAX, or a total above
EXEC_ARG_MAX, is ERR(E2BIG). The model draws both counts and each
size as any 64-bit number, so what
is proved rests on these checks and not on what filled the exec
buffer. In every reachable state:

* `no_wrap`: no arithmetic wraps, as in proc/exec_load.lean.
* `put_within`, `random_within`, `word_within`, `auxv_within`: every
  write lies inside the stack's mapping, `[EXEC_STACK_BASE,
  USER_STACK_TOP)`; the vectors lie at or above rsp and below the
  strings, each word aligned.
* `arg_slot`, `env_slot`: a string is read from, and its address
  kept in, a slot below the arrays' sizes: arguments in the first
  EXEC_ARGV_MAX slots, the environment in the next.
* `frame_site`: the calls cover the EXEC_STACK_PAGES window.
* `done_rsp`: rsp is 16-byte aligned and inside the stack.

So a stack always fits: the strings take at most EXEC_ARG_MAX
bytes and the vectors at most 1041 words, well inside the
EXEC_STACK_PAGES pages, and no write is refused for room.

What is assumed beyond the model: the primitives
(proc/exec_stack_prims.h, trusted) do what their names say with the
arguments given, `exec_str_size` returning the size of the string in
the slot, its terminator counted. The program has no shared memory,
so it is store-free (`prog_storeFree`) and the theorems hold under
x86-TSO as under SC (`stack_inv_tso`).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.ExecStack
open Model
variable {n : Nat}

/-! ## The program -/

def e2big : Expr := .sym "ERR(E2BIG)" (2 ^ 64 - 7)
def enomem : Expr := .sym "ERR(ENOMEM)" (2 ^ 64 - 12)
def pageSize : Expr := .sym "PAGE_SIZE" 4096
def stackBase : Expr := .sym "EXEC_STACK_BASE" 140737488207872
def stackTop : Expr := .sym "USER_STACK_TOP" 140737488351232
def stackPages : Expr := .sym "EXEC_STACK_PAGES" 35
def argvMax : Expr := .sym "EXEC_ARGV_MAX" 512
def packMax : Expr := .sym "EXEC_ARG_MAX" 131072
def strMax : Expr := .sym "EXEC_ARG_STR_MAX" 4096
/-- argc, the two terminators and the auxiliary vector's seven pairs. -/
def fixedWords : Expr := .sym "EXEC_STACK_FIXED_WORDS" 17
def auxBytes : Expr := .sym "EXEC_AUXV_BYTES" 112

def word (x : String) : Stmt := .choose x (.lit (2 ^ 64))
def flag (x : String) : Stmt := .choose x (.lit 2)

def frameCall : String := "ok = exec_stack_frame(sb, i, page)"
def argSizeCall : String := "n = exec_str_size(b, i)"
def envSizeCall : String := "n = exec_str_size(b, slot)"
def argPutCall : String := "exec_stack_put(sb, sp, b, i, n)"
def envPutCall : String := "exec_stack_put(sb, sp, b, slot, n)"
def argNoteCall : String := "exec_stack_note(sb, i, sp)"
def envNoteCall : String := "exec_stack_note(sb, slot, sp)"
def randomCall : String := "exec_stack_random(sb, sp)"
def argcWordCall : String := "exec_stack_word(sb, at, argc)"
def argNotedCall : String := "w = exec_stack_noted(sb, i)"
def envNotedCall : String := "w = exec_stack_noted(sb, slot)"
def wordCall : String := "exec_stack_word(sb, at, w)"
def nullCall : String := "exec_stack_word(sb, at, 0)"
def auxvCall : String := "exec_stack_auxv(sb, at, rnd)"
def doneCall : String := "exec_stack_done(sb, sp)"

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def next8 : Stmt := .assign "at" (.add (.var "at") (.lit 8))

/-- Visit the layout window. The primitive skips unused pages. -/
def frames : Stmt :=
  seqs [
    .assign "i" (.lit 0),
    .assign "ok" (.lit 1),
    .«while» (.and (.lt (.var "i") stackPages) (.eq (.var "ok") (.lit 1)))
      (seqs [
        .assign "page" (.add stackBase (.mul (.var "i") pageSize)),
        .call frameCall (flag "ok"),
        .ite (.eq (.var "ok") (.lit 1)) (.assign "i" (.add (.var "i") (.lit 1))) .skip ]) ]

/-- One string, down from `sp`. Write the remaining byte count as
`sp + packMax - stackTop` so C evaluates it in the same order. -/
def putString (sizeCall putCall noteCall : String) : Stmt :=
  .seq (.call sizeCall (word "n"))
    (.ite (.or (.eq (.var "n") (.lit 0)) (.or (.lt strMax (.var "n"))
        (.lt (.sub (.add (.var "sp") packMax) stackTop) (.var "n")))) (.assign "r" e2big)
      (seqs [
        .assign "sp" (.sub (.var "sp") (.var "n")),
        .prim putCall,
        .prim noteCall ]))

/-- The strings, top down: the arguments, then the environment. -/
def strings : Stmt :=
  seqs [
    .assign "sp" stackTop,
    .assign "i" (.lit 0),
    .«while» (.and (.lt (.var "i") (.var "argc")) (.eq (.var "r") (.lit 0)))
      (.seq (putString argSizeCall argPutCall argNoteCall)
            (.assign "i" (.add (.var "i") (.lit 1)))),
    .assign "j" (.lit 0),
    .«while» (.and (.lt (.var "j") (.var "envc")) (.eq (.var "r") (.lit 0)))
      (seqs [
        .assign "slot" (.add argvMax (.var "j")),
        putString envSizeCall envPutCall envNoteCall,
        .assign "j" (.add (.var "j") (.lit 1)) ]) ]

/-- The vectors below the strings: argc, argv and its terminator,
envp and its terminator, the auxiliary vector; rsp at argc, 16-byte
aligned. -/
def vectors : Stmt :=
  seqs [
    .assign "sp" (.sub (.var "sp") (.lit 16)),
    .prim randomCall,
    .assign "rnd" (.var "sp"),
    .assign "words" (.add (.add (.var "argc") (.var "envc")) fixedWords),
    .assign "sp" (.sub (.var "sp") (.mod (.var "sp") (.lit 16))),
    .ite (.ne (.mod (.var "words") (.lit 2)) (.lit 0)) (.assign "sp" (.sub (.var "sp") (.lit 8))) .skip,
    .assign "sp" (.sub (.var "sp") (.mul (.var "words") (.lit 8))),
    .assign "at" (.var "sp"),
    .prim argcWordCall,
    next8,
    .assign "i" (.lit 0),
    .«while» (.lt (.var "i") (.var "argc"))
      (seqs [ .call argNotedCall (word "w"), .prim wordCall, next8,
              .assign "i" (.add (.var "i") (.lit 1)) ]),
    .prim nullCall,
    next8,
    .assign "j" (.lit 0),
    .«while» (.lt (.var "j") (.var "envc"))
      (seqs [ .assign "slot" (.add argvMax (.var "j")),
              .call envNotedCall (word "w"), .prim wordCall, next8,
              .assign "j" (.add (.var "j") (.lit 1)) ]),
    .prim nullCall,
    next8,
    .prim auxvCall,
    .prim doneCall ]

/-- `exec_stack_build(sb, b, argc, envc)`. -/
def stackBuild : Stmt :=
  .block (seqs [
    .assign "r" (.lit 0),
    .ite (.or (.lt argvMax (.var "argc")) (.lt argvMax (.var "envc"))) (.assign "r" e2big)
      (seqs [
        frames,
        .ite (.eq (.var "ok") (.lit 0)) (.assign "r" enomem)
          (.seq strings (.ite (.eq (.var "r") (.lit 0)) vectors .skip)) ]) ])

/-- What every CPU in the proof runs, forever: any counts. -/
def test : Stmt :=
  .«while» .tt (seqs [word "argc", word "envc", stackBuild])

def prog : List Instr := compile test 0

/-- The flat program, as a literal: what the proofs name pcs of and
what proc/exec_stack_sim.py reads. -/
def progL : List Instr :=
    [
      .br .tt 79,   -- 0
      .choose "argc" (.lit 18446744073709551616),   -- 1
      .choose "envc" (.lit 18446744073709551616),   -- 2
      .assign "r" (.lit 0),   -- 3
      .br (.or (.lt (.sym "EXEC_ARGV_MAX" 512) (.var "argc")) (.lt (.sym "EXEC_ARGV_MAX" 512) (.var "envc"))) 7,   -- 4
      .assign "r" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 5
      .jmp 78,   -- 6
      .assign "i" (.lit 0),   -- 7
      .assign "ok" (.lit 1),   -- 8
      .br (.and (.lt (.var "i") (.sym "EXEC_STACK_PAGES" 35)) (.eq (.var "ok") (.lit 1))) 16,   -- 9
      .assign "page" (.add (.sym "EXEC_STACK_BASE" 140737488207872) (.mul (.var "i") (.sym "PAGE_SIZE" 4096))),   -- 10
      .choose "ok" (.lit 2),   -- 11
      .br (.eq (.var "ok") (.lit 1)) 15,   -- 12
      .assign "i" (.add (.var "i") (.lit 1)),   -- 13
      .jmp 15,   -- 14
      .jmp 9,   -- 15
      .br (.eq (.var "ok") (.lit 0)) 19,   -- 16
      .assign "r" (.sym "ERR(ENOMEM)" 18446744073709551604),   -- 17
      .jmp 78,   -- 18
      .assign "sp" (.sym "USER_STACK_TOP" 140737488351232),   -- 19
      .assign "i" (.lit 0),   -- 20
      .br (.and (.lt (.var "i") (.var "argc")) (.eq (.var "r") (.lit 0))) 31,   -- 21
      .choose "n" (.lit 18446744073709551616),   -- 22
      .br (.or (.eq (.var "n") (.lit 0)) (.or (.lt (.sym "EXEC_ARG_STR_MAX" 4096) (.var "n")) (.lt (.sub (.add (.var "sp") (.sym "EXEC_ARG_MAX" 131072)) (.sym "USER_STACK_TOP" 140737488351232)) (.var "n")))) 26,   -- 23
      .assign "r" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 24
      .jmp 29,   -- 25
      .assign "sp" (.sub (.var "sp") (.var "n")),   -- 26
      .prim "exec_stack_put(sb, sp, b, i, n)",   -- 27
      .prim "exec_stack_note(sb, i, sp)",   -- 28
      .assign "i" (.add (.var "i") (.lit 1)),   -- 29
      .jmp 21,   -- 30
      .assign "j" (.lit 0),   -- 31
      .br (.and (.lt (.var "j") (.var "envc")) (.eq (.var "r") (.lit 0))) 43,   -- 32
      .assign "slot" (.add (.sym "EXEC_ARGV_MAX" 512) (.var "j")),   -- 33
      .choose "n" (.lit 18446744073709551616),   -- 34
      .br (.or (.eq (.var "n") (.lit 0)) (.or (.lt (.sym "EXEC_ARG_STR_MAX" 4096) (.var "n")) (.lt (.sub (.add (.var "sp") (.sym "EXEC_ARG_MAX" 131072)) (.sym "USER_STACK_TOP" 140737488351232)) (.var "n")))) 38,   -- 35
      .assign "r" (.sym "ERR(E2BIG)" 18446744073709551609),   -- 36
      .jmp 41,   -- 37
      .assign "sp" (.sub (.var "sp") (.var "n")),   -- 38
      .prim "exec_stack_put(sb, sp, b, slot, n)",   -- 39
      .prim "exec_stack_note(sb, slot, sp)",   -- 40
      .assign "j" (.add (.var "j") (.lit 1)),   -- 41
      .jmp 32,   -- 42
      .br (.eq (.var "r") (.lit 0)) 78,   -- 43
      .assign "sp" (.sub (.var "sp") (.lit 16)),   -- 44
      .prim "exec_stack_random(sb, sp)",   -- 45
      .assign "rnd" (.var "sp"),   -- 46
      .assign "words" (.add (.add (.var "argc") (.var "envc")) (.sym "EXEC_STACK_FIXED_WORDS" 17)),   -- 47
      .assign "sp" (.sub (.var "sp") (.mod (.var "sp") (.lit 16))),   -- 48
      .br (.ne (.mod (.var "words") (.lit 2)) (.lit 0)) 52,   -- 49
      .assign "sp" (.sub (.var "sp") (.lit 8)),   -- 50
      .jmp 52,   -- 51
      .assign "sp" (.sub (.var "sp") (.mul (.var "words") (.lit 8))),   -- 52
      .assign "at" (.var "sp"),   -- 53
      .prim "exec_stack_word(sb, at, argc)",   -- 54
      .assign "at" (.add (.var "at") (.lit 8)),   -- 55
      .assign "i" (.lit 0),   -- 56
      .br (.lt (.var "i") (.var "argc")) 63,   -- 57
      .choose "w" (.lit 18446744073709551616),   -- 58
      .prim "exec_stack_word(sb, at, w)",   -- 59
      .assign "at" (.add (.var "at") (.lit 8)),   -- 60
      .assign "i" (.add (.var "i") (.lit 1)),   -- 61
      .jmp 57,   -- 62
      .prim "exec_stack_word(sb, at, 0)",   -- 63
      .assign "at" (.add (.var "at") (.lit 8)),   -- 64
      .assign "j" (.lit 0),   -- 65
      .br (.lt (.var "j") (.var "envc")) 73,   -- 66
      .assign "slot" (.add (.sym "EXEC_ARGV_MAX" 512) (.var "j")),   -- 67
      .choose "w" (.lit 18446744073709551616),   -- 68
      .prim "exec_stack_word(sb, at, w)",   -- 69
      .assign "at" (.add (.var "at") (.lit 8)),   -- 70
      .assign "j" (.add (.var "j") (.lit 1)),   -- 71
      .jmp 66,   -- 72
      .prim "exec_stack_word(sb, at, 0)",   -- 73
      .assign "at" (.add (.var "at") (.lit 8)),   -- 74
      .prim "exec_stack_auxv(sb, at, rnd)",   -- 75
      .prim "exec_stack_done(sb, sp)",   -- 76
      .jmp 78,   -- 77
      .jmp 0   -- 78
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 16000 in
theorem prog_length : progL.length = 79 := by decide

/-! ## The invariant -/

def InvCpu (c : Cpu) : Prop :=
  (7 ≤ c.pc ∧ c.pc ≤ 77 → c.l "argc" ≤ 512 ∧ c.l "envc" ≤ 512) ∧
  (8 ≤ c.pc ∧ c.pc ≤ 15 → c.l "i" ≤ 35) ∧
  (10 ≤ c.pc ∧ c.pc ≤ 13 → c.l "i" < 35) ∧
  (c.pc = 11 → c.l "page" = 140737488207872 + c.l "i" * 4096) ∧
  (c.pc = 20 → c.l "sp" = 140737488351232) ∧
  ((21 ≤ c.pc ∧ c.pc ≤ 26) ∨ c.pc = 30 → 140737488351232 ≤ c.l "sp" + 131072 ∧ c.l "sp" ≤ 140737488351232 ∧ c.l "i" ≤ c.l "argc") ∧
  (22 ≤ c.pc ∧ c.pc ≤ 29 → c.l "i" < c.l "argc") ∧
  (c.pc = 26 → 140737488351232 + c.l "n" ≤ c.l "sp" + 131072 ∧ 1 ≤ c.l "n" ∧ c.l "n" ≤ 4096) ∧
  (27 ≤ c.pc ∧ c.pc ≤ 28 → 140737488351232 ≤ c.l "sp" + 131072 ∧ c.l "sp" + c.l "n" ≤ 140737488351232 ∧ 1 ≤ c.l "n" ∧ c.l "n" ≤ 4096) ∧
  (c.pc = 29 → 140737488351232 ≤ c.l "sp" + 131072 ∧ c.l "sp" ≤ 140737488351232) ∧
  (c.pc = 31 → 140737488351232 ≤ c.l "sp" + 131072 ∧ c.l "sp" ≤ 140737488351232) ∧
  ((32 ≤ c.pc ∧ c.pc ≤ 38) ∨ c.pc = 42 →
    140737488351232 ≤ c.l "sp" + 131072 ∧ c.l "sp" ≤ 140737488351232 ∧ c.l "j" ≤ c.l "envc") ∧
  (33 ≤ c.pc ∧ c.pc ≤ 41 → c.l "j" < c.l "envc") ∧
  (34 ≤ c.pc ∧ c.pc ≤ 40 → c.l "slot" = 512 + c.l "j") ∧
  (c.pc = 38 → 140737488351232 + c.l "n" ≤ c.l "sp" + 131072 ∧ 1 ≤ c.l "n" ∧ c.l "n" ≤ 4096) ∧
  (39 ≤ c.pc ∧ c.pc ≤ 40 →
    140737488351232 ≤ c.l "sp" + 131072 ∧ c.l "sp" + c.l "n" ≤ 140737488351232 ∧ 1 ≤ c.l "n" ∧ c.l "n" ≤ 4096) ∧
  (c.pc = 41 → 140737488351232 ≤ c.l "sp" + 131072 ∧ c.l "sp" ≤ 140737488351232) ∧
  (c.pc = 43 ∨ c.pc = 44 → 140737488351232 ≤ c.l "sp" + 131072 ∧ c.l "sp" ≤ 140737488351232) ∧
  (c.pc = 45 ∨ c.pc = 46 → 140737488351232 ≤ c.l "sp" + 131088 ∧ c.l "sp" + 16 ≤ 140737488351232) ∧
  (47 ≤ c.pc ∧ c.pc ≤ 77 → 140737488351232 ≤ c.l "rnd" + 131088 ∧ c.l "rnd" + 16 ≤ 140737488351232) ∧
  (c.pc = 47 ∨ c.pc = 48 → c.l "sp" = c.l "rnd") ∧
  (48 ≤ c.pc ∧ c.pc ≤ 77 → c.l "words" = c.l "argc" + c.l "envc" + 17) ∧
  (c.pc = 49 → c.l "sp" % 16 = 0 ∧ c.l "sp" ≤ c.l "rnd" ∧ c.l "rnd" < c.l "sp" + 16) ∧
  (c.pc = 50 → c.l "sp" % 16 = 0 ∧ c.l "sp" ≤ c.l "rnd" ∧ c.l "rnd" < c.l "sp" + 16 ∧ c.l "words" % 2 = 1) ∧
  (c.pc = 51 → c.l "sp" % 16 = 8 ∧ c.l "sp" + 8 ≤ c.l "rnd" ∧ c.l "rnd" < c.l "sp" + 24 ∧ c.l "words" % 2 = 1) ∧
  (c.pc = 52 → (c.l "sp" + c.l "words" * 8) % 16 = 0 ∧ c.l "sp" ≤ c.l "rnd" ∧ c.l "rnd" < c.l "sp" + 24) ∧
  (53 ≤ c.pc ∧ c.pc ≤ 77 → c.l "sp" % 16 = 0 ∧ c.l "sp" + c.l "words" * 8 ≤ c.l "rnd" ∧ c.l "rnd" < c.l "sp" + c.l "words" * 8 + 24) ∧
  (c.pc = 54 ∨ c.pc = 55 → c.l "at" = c.l "sp") ∧
  (c.pc = 56 → c.l "at" = c.l "sp" + 8) ∧
  ((57 ≤ c.pc ∧ c.pc ≤ 60) ∨ c.pc = 62 → c.l "at" = c.l "sp" + 8 + 8 * c.l "i" ∧ c.l "i" ≤ c.l "argc") ∧
  (58 ≤ c.pc ∧ c.pc ≤ 61 → c.l "i" < c.l "argc") ∧
  (c.pc = 61 → c.l "at" = c.l "sp" + 16 + 8 * c.l "i") ∧
  (c.pc = 63 ∨ c.pc = 64 → c.l "at" = c.l "sp" + 8 + 8 * c.l "argc") ∧
  (c.pc = 65 → c.l "at" = c.l "sp" + 16 + 8 * c.l "argc") ∧
  ((66 ≤ c.pc ∧ c.pc ≤ 70) ∨ c.pc = 72 → c.l "at" = c.l "sp" + 16 + 8 * c.l "argc" + 8 * c.l "j" ∧ c.l "j" ≤ c.l "envc") ∧
  (67 ≤ c.pc ∧ c.pc ≤ 71 → c.l "j" < c.l "envc") ∧
  (68 ≤ c.pc ∧ c.pc ≤ 70 → c.l "slot" = 512 + c.l "j") ∧
  (c.pc = 71 → c.l "at" = c.l "sp" + 24 + 8 * c.l "argc" + 8 * c.l "j") ∧
  (c.pc = 73 ∨ c.pc = 74 → c.l "at" = c.l "sp" + 16 + 8 * c.l "argc" + 8 * c.l "envc") ∧
  (c.pc = 75 → c.l "at" = c.l "sp" + 24 + 8 * c.l "argc" + 8 * c.l "envc")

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
macro "sk_closer " hp:ident hi:ident : tactic =>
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
    (hlo : 0 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 27) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 0 .. 27 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sk_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 27 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 54) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 27 .. 54 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sk_closer hp hi)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem inv_step_w2 (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s)
    (hlo : 54 ≤ (s.cpu c).pc) (hhi : (s.cpu c).pc < 100000) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 54 .. 79 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       sk_closer hp hi)
    | (have hc := h c
       have hnone : prog[(s.cpu c).pc]? = none := by
         rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
       simp only [step, hnone]; exact hc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    by_cases h0 : (s.cpu c).pc < 27
    · exact inv_step_w0 s c v h (by omega) h0
    by_cases h1 : (s.cpu c).pc < 54
    · exact inv_step_w1 s c v h (by omega) h1
    by_cases h2 : (s.cpu c).pc < 100000
    · exact inv_step_w2 s c v h (by omega) h2
    · have hc := h c
      have hnone : prog[(s.cpu c).pc]? = none := by
        rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
      simp only [step, hnone]; exact hc
  · rw [step_other s k c v hck]; exact h c

/-- In every reachable state of any number of CPUs, every CPU
satisfies the invariant. -/
theorem stack_inv (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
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

/-- A page inside the initial EXEC_STACK_PAGES window. -/
theorem frame_site (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 11) :
    (s.cpu c).l "i" < 35 ∧ (s.cpu c).l "page" = 140737488207872 + (s.cpu c).l "i" * 4096 ∧
    (s.cpu c).l "page" + 4096 ≤ 140737488351232 := by
  have hc := stack_inv n h c
  at_site hc hs

/-- A string's copy: at most EXEC_ARG_STR_MAX bytes, inside the stack. -/
theorem put_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 27 ∨ (s.cpu c).pc = 39) :
    140737488207872 ≤ (s.cpu c).l "sp" ∧ (s.cpu c).l "sp" + (s.cpu c).l "n" ≤ 140737488351232 ∧
    1 ≤ (s.cpu c).l "n" ∧ (s.cpu c).l "n" ≤ 4096 := by
  have hc := stack_inv n h c
  rcases hs with hs | hs <;> at_site hc hs

/-- An argument's slot in the pack and in the pointers' array. -/
theorem arg_slot (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 22 ∨ (s.cpu c).pc = 27 ∨ (s.cpu c).pc = 28 ∨ (s.cpu c).pc = 58) :
    (s.cpu c).l "i" < 512 := by
  have hc := stack_inv n h c
  rcases hs with hs | hs | hs | hs <;> at_site hc hs

/-- An environment string's slot, after the arguments'. -/
theorem env_slot (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 34 ∨ (s.cpu c).pc = 39 ∨ (s.cpu c).pc = 40 ∨ (s.cpu c).pc = 68) :
    (s.cpu c).l "slot" = 512 + (s.cpu c).l "j" ∧ (s.cpu c).l "slot" < 1024 := by
  have hc := stack_inv n h c
  rcases hs with hs | hs | hs | hs <;> at_site hc hs

/-- The sixteen random bytes: inside the stack. -/
theorem random_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 45) :
    140737488207872 ≤ (s.cpu c).l "sp" ∧ (s.cpu c).l "sp" + 16 ≤ 140737488351232 := by
  have hc := stack_inv n h c
  at_site hc hs

/-- A word of the vectors: inside the stack, aligned, at or above rsp
and below the strings. -/
theorem word_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 54 ∨ (s.cpu c).pc = 59 ∨ (s.cpu c).pc = 63 ∨ (s.cpu c).pc = 69 ∨
      (s.cpu c).pc = 73) :
    140737488207872 ≤ (s.cpu c).l "at" ∧ (s.cpu c).l "sp" ≤ (s.cpu c).l "at" ∧
    (s.cpu c).l "at" + 8 ≤ (s.cpu c).l "rnd" ∧ (s.cpu c).l "rnd" + 16 ≤ 140737488351232 ∧
    (s.cpu c).l "at" % 8 = 0 := by
  have hc := stack_inv n h c
  rcases hs with hs | hs | hs | hs | hs <;> at_site hc hs

/-- The auxiliary vector's seven pairs: inside the stack, below the
strings. -/
theorem auxv_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 75) :
    140737488207872 ≤ (s.cpu c).l "at" ∧ (s.cpu c).l "at" + 112 ≤ (s.cpu c).l "rnd" ∧
    (s.cpu c).l "rnd" + 16 ≤ 140737488351232 := by
  have hc := stack_inv n h c
  at_site hc hs

/-- rsp: 16-byte aligned, inside the stack. -/
theorem done_rsp (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 76) :
    (s.cpu c).l "sp" % 16 = 0 ∧ 140737488207872 ≤ (s.cpu c).l "sp" ∧
    (s.cpu c).l "sp" < 140737488351232 := by
  have hc := stack_inv n h c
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
  have hi := stack_inv n h c
  simp only [InvCpu] at hi
  rw [prog_eq] at hins
  pc_cases (s.cpu c).pc : 79 with hp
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

/-- info: 'Proc.ExecStack.stack_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stack_inv
/-- info: 'Proc.ExecStack.no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_wrap

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by rw [prog_eq]; decide

/-- The invariant under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem stack_inv_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    InvCpu (T.cpu c) :=
  stack_inv n (ReachT_storeFree prog_storeFree h).1 c

end Proc.ExecStack
