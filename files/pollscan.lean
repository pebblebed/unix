-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics

/-!
# files/pollscan.lean

One scan of poll's and ppoll's pollfds, read from the caller's
memory a pollfd at a time: `poll_scan_user(p, nfds)`, written in the
shared language of `model/Lang.lean`, proved against
`model/Sem.lean`, and printed to `pollscan.c` by `pollscan_gen.lean`
(PLAN.md, c24).

The dispatcher (syscall/dispatch.lean) checks that `nfds` is at most
POLL_MAX_FDS, which is FD_MAX, the table's size and RLIMIT_NOFILE
(1024), and that `[p, p + 8 * nfds)` lies inside the user half, and
hands the range to sys_poll or sys_ppoll (files/calls.c, trusted),
whose scan-and-wait loop calls this function once a scan with the
same `p` and `nfds`. Each pass of the loop copies the `i`th pollfd,
eight bytes at `q = p + POLLFD_LEN * i`, into the thread's scratch
area (`copy_in_scratch`), has it examined (`poll_one`: the file's
poll operation, its revents left in the scratch area's first two
bytes, the answer one when they are not zero) and copies its revents
back, two bytes at `q + POLLFD_REVENTS` (`copy_out_scratch`), the
one field Linux writes. The scan ends after `nfds` pollfds or at a
fault, whose answer is EFAULT; otherwise the count of pollfds with
events.

Where the pollfds are kept while the call runs: nowhere but the
caller's memory. A scan reads each one again, so no frame is taken
for them and none is given back: there is nothing to free on any
path, and no ENOMEM. The scratch area holds one pollfd at a time;
the price is a copy in and a copy out a pollfd a scan, where Linux
copies the array in once and the revents out once at the end
(syscall/ABI.md says what a program can see of the difference).

What is proved, in every reachable state of any number of CPUs
under any `p` and `nfds`:

* `copy_in_within`: at the copy in, `q = p + 8 * i` and
  `i + 1 ≤ nfds`, so `[q, q + 8)` is inside `[p, p + 8 * nfds)`;
* `copy_out_within`: at the copy out the same, so the revents'
  `[q + 6, q + 8)` is inside it too;
* `passes_bounded`: the loop has made at most `nfds` passes (the
  ghost `pass`, one up at each pass's start), so a scan makes at
  most `nfds` calls of `poll_one` and `2 * nfds` copies: its length
  grows with the count, and nothing else of it does (it holds no
  lock: each `poll_one` takes and drops its descriptor on its own);
* `ready_bounded`: the count is at most the pollfds scanned,
  `ready ≤ i ≤ nfds`, so a count is never read as an error value;
* `result_is`: at the return the answer is EFAULT or `ready`.

What is assumed beyond the model, stated once here:

* The copy primitives (`copy_in_scratch`, `copy_out_scratch`,
  syscall/ucopy.lean) move through the HAL's user-access sites with
  the scratch area as the kernel side and return the count they
  could not copy, zero on success; the model sees zero or not
  (`left`). `poll_one` (files/calls.c) answers zero or one
  (`r`) and touches only the scratch area, the descriptor table and
  the file it looks up.
* The arguments are natural numbers; in C they are uint64_t and the
  dispatcher has established `nfds ≤ 1024` and `p + 8 * nfds ≤
  USER_TOP`, so `p + 8 * i` and `q + 6` do not wrap.
* The program has no shared memory: the scratch area is the calling
  thread's own, so the program is store-free (`prog_storeFree`) and
  the theorems hold under x86-TSO as under SC (`scan_tso`, by
  `Model.ReachT_storeFree`).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.PollScan
open Model
variable {n : Nat}

/-! ## The program -/

/-- `POLLFD_LEN`: a pollfd's bytes (fd, events, revents). -/
def pollfdLen : Expr := .sym "POLLFD_LEN" 8
def efault : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)

/-- The texts of the calls: the pollfd in, examined, its revents out.
Each copy leaves `left`; the examination leaves `r`. -/
def copyInCall : String := "left = copy_in_scratch(q, POLLFD_LEN)"
def oneCall : String := "r = poll_one()"
def copyOutCall : String := "left = copy_out_scratch(q + POLLFD_REVENTS, POLLFD_REVENTS_LEN)"

/-- A copy's result: the count left, zero or not. -/
def flag (x : String) : Stmt := .choose x (.lit 2)

/-- Stop at a fault: `more = 0`, `ret = EFAULT`. -/
def stop : Stmt := .seq (.assign "more" (.lit 0)) (.assign "ret" efault)

/-- One pass: the `i`th pollfd in, examined, its revents out, then
the next. -/
def pass : Stmt :=
  .seq (.ghost (.assign "pass" (.add (.var "pass") (.lit 1))))
  (.seq (.assign "q" (.add (.var "p") (.mul pollfdLen (.var "i"))))
  (.seq (.call copyInCall (flag "left"))
  (.ite (.ne (.var "left") (.lit 0))
     stop
     (.seq (.call oneCall (flag "r"))
     (.seq (.assign "ready" (.add (.var "ready") (.var "r")))
     (.seq (.call copyOutCall (flag "left"))
        (.ite (.ne (.var "left") (.lit 0)) stop
           (.assign "i" (.add (.var "i") (.lit 1))))))))))

/-- The scan: every pollfd once, until `nfds` or a fault; the count
with events, or EFAULT. -/
def scan : Stmt :=
  .block (
  .seq (.assign "i" (.lit 0))
  (.seq (.assign "ready" (.lit 0))
  (.seq (.assign "more" (.lit 1))
  (.seq (.assign "ret" (.lit 0))
  (.seq (.ghost (.assign "pass" (.lit 0)))
  (.seq (.«while» (.and (.lt (.var "i") (.var "nfds")) (.eq (.var "more") (.lit 1))) pass)
  (.ite (.eq (.var "ret") (.lit 0)) (.assign "ret" (.var "ready")) .skip)))))))

/-- What every CPU in the proof runs, forever: any range, then a
scan. -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "p" (.lit (2 ^ 64)))
    (.seq (.choose "nfds" (.lit (2 ^ 64)))
    scan))

def prog : List Instr := compile test 0

set_option maxRecDepth 8000 in
theorem prog_eq : prog =
    [
      .br .tt 29,   -- 0
      .choose "p" (.lit 18446744073709551616),   -- 1
      .choose "nfds" (.lit 18446744073709551616),   -- 2
      .assign "i" (.lit 0),   -- 3
      .assign "ready" (.lit 0),   -- 4
      .assign "more" (.lit 1),   -- 5
      .assign "ret" (.lit 0),   -- 6
      .assign "pass" (.lit 0),   -- 7
      .br (.and (.lt (.var "i") (.var "nfds")) (.eq (.var "more") (.lit 1))) 25,   -- 8
      .assign "pass" (.add (.var "pass") (.lit 1)),   -- 9
      .assign "q" (.add (.var "p") (.mul (.sym "POLLFD_LEN" 8) (.var "i"))),   -- 10
      .choose "left" (.lit 2),   -- 11
      .br (.ne (.var "left") (.lit 0)) 16,   -- 12
      .assign "more" (.lit 0),   -- 13
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 14
      .jmp 24,   -- 15
      .choose "r" (.lit 2),   -- 16
      .assign "ready" (.add (.var "ready") (.var "r")),   -- 17
      .choose "left" (.lit 2),   -- 18
      .br (.ne (.var "left") (.lit 0)) 23,   -- 19
      .assign "more" (.lit 0),   -- 20
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 21
      .jmp 24,   -- 22
      .assign "i" (.add (.var "i") (.lit 1)),   -- 23
      .jmp 8,   -- 24
      .br (.eq (.var "ret") (.lit 0)) 28,   -- 25
      .assign "ret" (.var "ready"),   -- 26
      .jmp 28,   -- 27
      .jmp 0   -- 28
    ] := by
  decide

/-! ## The sites

The pcs of the two copies and of the examination, each the `choose`
its call body compiles to, and of the return. -/

def siteCopyIn : Nat := 11       -- left = copy_in_scratch(q, POLLFD_LEN)
def siteOne : Nat := 16          -- r = poll_one()
def siteCopyOut : Nat := 18      -- left = copy_out_scratch(q + POLLFD_REVENTS, POLLFD_REVENTS_LEN)
def siteReturn : Nat := 28       -- the scan's end, `ret` its answer

theorem sites_are_calls :
    prog[siteCopyIn]? = some (.choose "left" (.lit 2)) ∧
    prog[siteOne]? = some (.choose "r" (.lit 2)) ∧
    prog[siteCopyOut]? = some (.choose "left" (.lit 2)) := by
  rw [prog_eq]; decide

/-! ## The invariant -/

/-- EFAULT's value, as the program has it. -/
def EFAULT : Nat := 18446744073709551602

/-- At the loop's test and after it: still going, with every pass so
far one pollfd and the count at most the pollfds scanned; or stopped
at a fault in the pass after the `i`th, which may have counted its
pollfd. -/
def Top (c : Cpu) : Prop :=
  (c.l "more" = 1 ∧ c.l "ret" = 0 ∧ c.l "i" ≤ c.l "nfds" ∧ c.l "ready" ≤ c.l "i" ∧
     c.l "pass" = c.l "i") ∨
  (c.l "more" = 0 ∧ c.l "ret" = EFAULT ∧ c.l "i" < c.l "nfds" ∧ c.l "ready" ≤ c.l "i" + 1 ∧
     c.l "pass" = c.l "i" + 1)

/-- The scan's bookkeeping, by pc (prog_eq): the set-up 3 to 7, the
loop's test 8, a pass 9 to 24 (its count 9, the address 10, the copy
in 11 and its fault 13 to 15, the examination 16 and the count 17,
the copy out 18 and its fault 20 to 22, the next pollfd 23), the
answer 25 to 28. -/
def InvCpu (c : Cpu) : Prop :=
  (4 ≤ c.pc ∧ c.pc ≤ 7 → c.l "i" = 0) ∧
  (5 ≤ c.pc ∧ c.pc ≤ 7 → c.l "ready" = 0) ∧
  (6 ≤ c.pc ∧ c.pc ≤ 7 → c.l "more" = 1) ∧
  (c.pc = 7 → c.l "ret" = 0) ∧
  (c.pc = 8 → Top c) ∧
  (24 ≤ c.pc ∧ c.pc ≤ 25 → Top c) ∧
  (9 ≤ c.pc ∧ c.pc ≤ 13 → c.l "more" = 1 ∧ c.l "ret" = 0) ∧
  (c.pc = 14 → c.l "more" = 0 ∧ c.l "ret" = 0) ∧
  (c.pc = 15 → c.l "more" = 0 ∧ c.l "ret" = EFAULT) ∧
  (16 ≤ c.pc ∧ c.pc ≤ 20 → c.l "more" = 1 ∧ c.l "ret" = 0) ∧
  (c.pc = 21 → c.l "more" = 0 ∧ c.l "ret" = 0) ∧
  (c.pc = 22 → c.l "more" = 0 ∧ c.l "ret" = EFAULT) ∧
  (c.pc = 23 → c.l "more" = 1 ∧ c.l "ret" = 0) ∧
  (9 ≤ c.pc ∧ c.pc ≤ 23 → c.l "i" < c.l "nfds") ∧
  (9 ≤ c.pc ∧ c.pc ≤ 17 → c.l "ready" ≤ c.l "i") ∧
  (18 ≤ c.pc ∧ c.pc ≤ 23 → c.l "ready" ≤ c.l "i" + 1) ∧
  (c.pc = 9 → c.l "pass" = c.l "i") ∧
  (10 ≤ c.pc ∧ c.pc ≤ 23 → c.l "pass" = c.l "i" + 1) ∧
  (11 ≤ c.pc ∧ c.pc ≤ 23 → c.l "q" = c.l "p" + 8 * c.l "i") ∧
  (c.pc = 17 → c.l "r" ≤ 1) ∧
  (c.pc = 26 → c.l "ret" = 0 ∧ c.l "ready" ≤ c.l "nfds" ∧ c.l "pass" ≤ c.l "nfds") ∧
  (27 ≤ c.pc ∧ c.pc ≤ 28 → (c.l "ret" = EFAULT ∨ (c.l "ret" = c.l "ready" ∧ c.l "ready" ≤ c.l "nfds")) ∧
     c.l "pass" ≤ c.l "nfds") ∧
  (8 ≤ c.pc → c.l "pass" ≤ c.l "nfds") ∧
  (8 ≤ c.pc ∧ c.pc ≤ 26 → c.l "ready" ≤ c.l "nfds")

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
`upd`s, split the `if` a `choose` leaves in a local's value, and
leave the arithmetic to `omega`. -/
macro "scan_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      simp only [step, prog_eq, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self] at $hi:ident
      (try split)
        <;> (try simp only [InvCpu, Top, EFAULT,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self])
        <;> (try simp only [Top, EFAULT] at $hi:ident)
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false, and_true,
                            true_and] at *)
        <;> (try split)
        <;> omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem inv_step_cpu (s : Sys n) (c : Fin n) (v : Nat) (h : Inv s) :
    InvCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 29 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [InvCpu] at hi
       scan_closer hp hi)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    exact inv_step_cpu s c v h
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU
satisfies the invariant. -/
theorem scan_inv (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    InvCpu (s.cpu c) :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h c

/-- Read one pc's facts out of the invariant. -/
macro "at_site " hc:ident hs:ident : tactic =>
  `(tactic| (
      simp only [InvCpu, Top, EFAULT, siteCopyIn, siteCopyOut, siteReturn] at $hc:ident $hs:ident
      simp only [$hs:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                 and_false, true_implies, false_implies, implies_true, and_self] at $hc:ident
      omega))

/-- The copy in: the pollfd `[q, q + 8)` is the `i`th, `q = p + 8 i`
with `i < nfds`, so it lies inside `[p, p + 8 nfds)`. -/
theorem copy_in_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteCopyIn) :
    (s.cpu c).l "q" = (s.cpu c).l "p" + 8 * (s.cpu c).l "i" ∧
    (s.cpu c).l "i" + 1 ≤ (s.cpu c).l "nfds" := by
  have hc := scan_inv n h c
  at_site hc hs

/-- The copy out: the same pollfd, so its revents `[q + 6, q + 8)`
lie inside the range too. -/
theorem copy_out_within (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteCopyOut) :
    (s.cpu c).l "q" = (s.cpu c).l "p" + 8 * (s.cpu c).l "i" ∧
    (s.cpu c).l "i" + 1 ≤ (s.cpu c).l "nfds" := by
  have hc := scan_inv n h c
  at_site hc hs

/-- From the loop's test on, the scan has made at most `nfds` passes:
at most `nfds` examinations and `2 * nfds` copies. -/
theorem passes_bounded (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : 8 ≤ (s.cpu c).pc) : (s.cpu c).l "pass" ≤ (s.cpu c).l "nfds" := by
  have hc := scan_inv n h c
  simp only [InvCpu] at hc
  exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs

/-- The count is at most the pollfds there are, from the loop's test
to the answer. -/
theorem ready_bounded (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : 8 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 26) : (s.cpu c).l "ready" ≤ (s.cpu c).l "nfds" := by
  have hc := scan_inv n h c
  simp only [InvCpu] at hc
  exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hs

/-- The answer: EFAULT, or the count, which is at most `nfds`. -/
theorem result_is (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = siteReturn) :
    (s.cpu c).l "ret" = EFAULT ∨
      ((s.cpu c).l "ret" = (s.cpu c).l "ready" ∧ (s.cpu c).l "ready" ≤ (s.cpu c).l "nfds") := by
  have hc := scan_inv n h c
  simp only [EFAULT]
  at_site hc hs

/-- info: 'Files.PollScan.scan_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_inv

/-! ## Memory ordering -/

/-- The program stores to no shared word. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-- The invariant under x86 total store order, by reduction: with no
store there is nothing to buffer. -/
theorem scan_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    InvCpu (T.cpu c) :=
  scan_inv n (ReachT_storeFree prog_storeFree h).1 c

/-- info: 'Files.PollScan.scan_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_tso

/-! ## The sites are the only ones

The call texts of the scan: the two copies are the only calls given
a user address; the examination takes nothing. -/

def callTexts : Stmt → List String
  | .call t _ => [t]
  | .seq a b => callTexts a ++ callTexts b
  | .ite _ t e => callTexts t ++ callTexts e
  | .«while» _ b | .ghost b | .block b => callTexts b
  | _ => []

theorem calls_eq : callTexts scan = [copyInCall, oneCall, copyOutCall] := by
  decide

end Files.PollScan
