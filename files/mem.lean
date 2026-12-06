-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics

/-!
# files/mem.lean

The memory devices, /dev/null and /dev/zero (files/INVARIANTS.md,
"Devices"): the first implementations of the file layer's `file_ops`
contract, written in the shared language of `model/Lang.lean`,
proved against `model/Sem.lean`, and printed to `mem.c` by
`mem_gen.lean`; files/memdev.c registers them under major 1.

An implementation of `read(f, buf, n)` fills at most `n` bytes of
the kernel buffer `buf` and returns the count it filled; an
implementation of `write(f, buf, n)` reads at most `n` bytes of it
and returns the count it accepted (files/INVARIANTS.md, "file_ops").
Neither touches user memory: the copies are files/rw.lean's. Here
`mem_zero_read` stores a zero at each index below `n` and returns
`n`; `mem_null_read` returns 0, the end of the file; `mem_write`
accepts everything and returns `n`.

What is proved (`zero_in_bounds`): at /dev/zero's store, in every
reachable state of any number of CPUs under any `n`, the index is
below `n`: the implementation writes inside the buffer it was given,
which is its half of the contract; the count returned is `n` by
the text (`ret = n` follows the loop). That the stored bytes are
zero is read off the text too: the one store writes a literal 0.

Memory ordering: the proof here is under SC; files/mem_tso.lean
carries the theorem to x86-TSO (model/Lag.lean: the program has no
load, so nothing reads past a buffered store).

Assumed beyond the model: `buf` is the calling thread's chunk buffer
(threads/thread.h), so the store is a plain C assignment with no
concurrent reader; the model's `buf` is one array shared by every
CPU, which the theorem does not read, so nothing is claimed about
its contents across CPUs. `n` is at most SYS_WRITE_MAX in C (the
chunk loop's bound, files/rw.lean); the proof needs no bound.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Mem
open Model
variable {n : Nat}

/-! ## The program -/

/-- /dev/zero's read: zero `buf[0 .. n)`, return `n`. -/
def zeroRead : Stmt :=
  .seq (.assign "i" (.lit 0))
  (.seq (.«while» (.lt (.var "i") (.var "n"))
     (.seq (.store (.at "buf" (.var "i")) (.lit 0))
           (.assign "i" (.add (.var "i") (.lit 1)))))
  (.assign "ret" (.var "n")))

/-- /dev/null's read: the end of the file. -/
def nullRead : Stmt := .assign "ret" (.lit 0)

/-- Both devices' write: everything accepted. -/
def memWrite : Stmt := .assign "ret" (.var "n")

/-- What every CPU in the proof runs, forever: any `n`, then the
three bodies. -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "n" (.lit (2 ^ 64)))
    (.seq zeroRead (.seq nullRead memWrite)))

def prog : List Instr := compile test 0

theorem prog_eq : prog =
    [
      .br .tt 11,   -- 0
      .choose "n" (.lit 18446744073709551616),   -- 1
      .assign "i" (.lit 0),   -- 2
      .br (.lt (.var "i") (.var "n")) 7,   -- 3
      .store (Ref.at "buf" (.var "i")) (.lit 0),   -- 4
      .assign "i" (.add (.var "i") (.lit 1)),   -- 5
      .jmp 3,   -- 6
      .assign "ret" (.var "n"),   -- 7
      .assign "ret" (.lit 0),   -- 8
      .assign "ret" (.var "n"),   -- 9
      .jmp 0   -- 10
    ] := by
  decide

/-! ## The invariant and the theorem -/

/-- /dev/zero's store, pc 4 (prog_eq). -/
def siteStore : Nat := 4

theorem site_is_store : prog[siteStore]? = some (.store (Ref.at "buf" (.var "i")) (.lit 0)) := by
  rw [prog_eq]; decide

/-- At the store the index is below `n`: the loop's test, carried
one instruction. -/
def InvCpu (c : Cpu) : Prop := c.pc = siteStore → c.l "i" < c.l "n"

def Inv (s : Sys n) : Prop := ∀ c, InvCpu (s.cpu c)

theorem inv_init (n : Nat) : Inv (init n) := by
  intro c; simp [InvCpu, init, siteStore]

theorem step_other (s : Sys n) (k c : Fin n) (v : Nat) (hck : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step
  split
  · rfl
  · simp [hck]
  · simp [hck]
  · simp [hck]

set_option maxHeartbeats 1000000 in
theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    have hi := h c
    simp only [InvCpu, siteStore] at hi
    pc_cases (s.cpu c).pc : 11 with hp
    all_goals first
      | (simp only [step, prog_eq, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    execInstr, Cond.eval, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                    bne_iff_ne, Ref.eval, Ref.at, Ref.eval_at, Ref.at_name, upd_same]
         try simp only [hp, Nat.reduceEqDiff, true_implies, false_implies] at hi
         (try split)
           <;> (try simp only [InvCpu, siteStore, Nat.reduceAdd, Nat.reduceEqDiff, true_implies,
                               false_implies, implies_true])
           <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false] at *)
           <;> (try split)
           <;> omega)
      | (have hc := h c
         step_halted prog prog_eq hc (s.cpu c).pc)
  · rw [step_other s k c v hck]; exact h c

/-- In every reachable state of any number of CPUs, a CPU at
/dev/zero's store has its index below `n`: the device writes inside
the buffer it was given. -/
theorem zero_in_bounds (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteStore) : (s.cpu c).l "i" < (s.cpu c).l "n" :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c hs

/-- info: 'Files.Mem.zero_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms zero_in_bounds

end Files.Mem
