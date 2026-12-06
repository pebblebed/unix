-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import model.Count
import model.Tactics

/-!
# concurrency/xcall.lean

Cross-calls: one CPU asks a set of others to each run a handler and
acknowledge, and waits for every acknowledgement
(concurrency/INVARIANTS.md, "Cross-call" and "Cross-calls (the Solaris
discipline)"; PLAN.md, proof backlog). Written in `model/Lang.lean`,
proved against `model/Sem.lean`, printed to `xcall.c`. The TLB
shootdown is its first client: vm/tlb.lean's `ack` of every CPU in the
set is this module's "every counted mailbox runs the handler once
before the call returns".

The structure. Each CPU `m` has a mailbox, a head word `head[m]`. A
request `r` is on its initiator's stack for the call and has a link
per CPU, `next[r, m]`, so that it can be on every target's mailbox at
once; `done[r]` counts acknowledgements; `op[r]`, `arg[r]`, `arg2[r]`
are what the handler is given. In the model a request is its
initiator's id plus 2, 0 is no request and 1 is a pending link.

The protocol. The initiator, for each target `t`:

    k = k + 1;  was = intr_disable();
    next[r, t] = PENDING;  old = xchg(head[t], r);  next[r, t] = old;
    intr_set(was);  send the interrupt;

then it runs the handler itself if it is in the set, and waits until
`done[r] == k`, draining its own mailbox meanwhile. A drain, in the
interrupt's stub or in that wait:

    cur = xchg(head[m], 0);
    while (cur != 0) {
        nxt = next[cur, m]; while (nxt == PENDING) nxt = next[cur, m];
        read op, arg, arg2 of cur;  run the handler;
        done[cur] += 1;            /* cur may be gone after this */
        cur = nxt;
    }

It is the wake list's exchange (scheduler/wakelist.lean) per mailbox,
with a count in place of the thread state, and with two things the
wake list does not have: the node is on a stack that its owner leaves,
and the drainer may be an interrupt on a CPU that is itself pushing.

What is proved, for any number of agents up to 4096 under every
interleaving of a test in which each agent forever either issues a
cross-call of its own request, with any arguments, to any set of
mailboxes, or drains any mailbox:

* `run_owed`: a handler runs only where the mailbox owes the request
  a run, and with the arguments its initiator was called with.
  `push_fresh`: a mailbox is counted only when it owes nothing. So
  each counted mailbox runs the handler exactly once per request.
* `wait_covers`: outside its call an agent's request is owed by no
  mailbox and held by no drain: the wait returns only after the last
  handler has run and been acknowledged.
* `no_use_after_return`: a drain that holds a request, from the read
  of its link to its acknowledgement, holds one whose initiator is
  inside the call. The acknowledgement is the last access; the
  initiator's frame is never read after it returns.
* `count_eq`: acknowledgements made, mailboxes owing and agents
  between a run and its acknowledgement add up to the pushes counted.
* `pending_has_linker`: a drain whose request's link reads pending
  has the initiator at the link's store, inside the window it masked.

An agent is not a CPU. The test lets any agent drain any mailbox at
any time, so an interrupt's stub on CPU `m` while `m`'s own code is
anywhere, a waiting initiator's drain included, is one of its
interleavings: the proof covers every nesting. What an interrupt adds
to that, that the interrupted code does not move meanwhile, matters to
progress only, and is concurrency/xcall_irq.lean: with the push window
masked no drain waits on a CPU that cannot move (`spin_runnable`), and
with it open two CPUs calling each other deadlock (`lax_deadlock`),
which the hand-written code this module replaces did (found
2026-11-10; its window was guarded by preemption being off).

The `owe` words are the proof's. `owe[r, m]` is set by a ghost store
when the initiator counts mailbox `m` and cleared by the body of the
handler's call: the handler's one modelled effect is that it has run.
The handlers themselves are trusted C (concurrency/xcall_handlers.c,
the enumeration of arch/x86_64/INVARIANTS.md).

Assumptions beyond the model. The request is the caller's frame
(xcall.h's `xcall2`) and one agent has one request at a time: the
caller is not preempted (the first statement) and no handler issues a
cross-call. `smp_online()` and the test of the CPU set are `choose`s:
the proof is for any bound up to the stride and any set. No wrap. On
memory ordering this is the wake list's kind of module (PLAN.md,
"Memory model"): SC here; every store another CPU reads is followed,
before that CPU can find the request, by a locked instruction of the
storer (the arguments and the pending mark by the exchange), except
the link's own store, which a drain waits for. The TSO form is
concurrency/xcall_tso.lean, by model/Wait.lean: these theorems of
the states x86-TSO reaches, and that no store to the request is in
its initiator's buffer when the initiator returns.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall
open Model

variable {n : Nat}

/-! ## Constants and the program -/

/-- The stride of a request's per-CPU words in the model: the link of
request `r` on mailbox `m` is word `r * STRIDE + m`. The C has no such
number (the word is `r->next[m]`); the proofs need only that every
mailbox index is below it. -/
def STRIDE : Nat := 4096
/-- An empty mailbox, and the end of a chain. -/
def cNONE : Expr := .sym "XCALL_NONE" 0
/-- The link of a request that has been exchanged in and not yet
linked. Neither a request nor 0: requests are 2 and up. -/
def PENDING : Nat := 1
def cPEND : Expr := .sym "XCALL_LINK_PENDING" PENDING

def v (x : String) : Expr := .var x
def slot (r m : Expr) : Expr := .add (.mul r (.sym "XCALL_STRIDE" STRIDE)) m
def headOf (m : Expr) : Ref := Ref.at "head" m
def nextOf (r m : Expr) : Ref := Ref.at "next" (slot r m)
def oweOf (r m : Expr) : Ref := Ref.at "owe" (slot r m)
def doneOf (r : Expr) : Ref := Ref.at "done" r
def opOf (r : Expr) : Ref := Ref.at "op" r
def argOf (r : Expr) : Ref := Ref.at "arg" r
def arg2Of (r : Expr) : Ref := Ref.at "arg2" r

def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

/-- The drain of mailbox `m`: take the whole list with one exchange
and walk the private chain. For each request: wait out a link that
still reads pending, read the arguments, run the handler, and only
then acknowledge; nothing of the request is read after that. -/
def drainOn : Stmt :=
  seqs [
    .xchg "cur" (headOf (v "m")) cNONE,
    .«while» (.ne (v "cur") cNONE) (seqs [
      .load "nxt" (nextOf (v "cur") (v "m")),
      .«while» (.eq (v "nxt") cPEND)
        (.seq (.prim "pause") (.load "nxt" (nextOf (v "cur") (v "m")))),
      .load "o" (opOf (v "cur")),
      .load "a1" (argOf (v "cur")),
      .load "a2" (arg2Of (v "cur")),
      .call "xcall_run(o, a1, a2)" (.store (oweOf (v "cur") (v "m")) (.lit 0)),
      .fetchAdd "_" (doneOf (v "cur")) (.lit 1),
      .assign "cur" (v "nxt")])]

/-- `xcall_drain()`: this CPU's mailbox. The cross-call stub's body,
and what a waiting initiator runs. -/
def drain : Stmt := .seq (.assign "m" .cpu) drainOn

/-- `xcall_issue(r, op, arg, arg2, cpus)`: the request `r` is the
caller's, on its stack. -/
def issue : Stmt :=
  seqs [
    .prim "preempt_disable",
    .store (opOf (v "r")) (v "op"),
    .store (argOf (v "r")) (v "arg"),
    .store (arg2Of (v "r")) (v "arg2"),
    .store (doneOf (v "r")) (.lit 0),
    .assign "k" (.lit 0),
    .call "online = smp_online()" (.choose "online" (.lit (STRIDE + 1))),
    .assign "t" (.lit 0),
    .«while» (.lt (v "t") (v "online")) (seqs [
      .call "inset = xcall_member(cpus, t)" (.choose "inset" (.lit 2)),
      .ite (.and (.ne (v "t") .cpu) (.ne (v "inset") (.lit 0)))
        (seqs [
          .ghost (.store (oweOf (v "r") (v "t")) (.lit 1)),
          .assign "k" (.add (v "k") (.lit 1)),
          .prim "intr_off",
          .store (nextOf (v "r") (v "t")) cPEND,
          .xchg "old" (headOf (v "t")) (v "r"),
          .store (nextOf (v "r") (v "t")) (v "old"),
          .prim "intr_on",
          .prim "send"])
        .skip,
      .assign "t" (.add (v "t") (.lit 1))]),
    .prim "run_self",
    .load "d" (doneOf (v "r")),
    .«while» (.ne (v "d") (v "k")) (seqs [
      .call "xcall_drain()" drain,
      .prim "pause",
      .load "d" (doneOf (v "r"))]),
    .prim "preempt_enable"]

/-- What every agent in the proof runs, forever: a cross-call of its
own request with any arguments to any set of mailboxes, or a drain of
any mailbox (an interrupt's stub on that CPU). -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "do" (.lit 2))
      (.ite (.eq (v "do") (.lit 0))
        (seqs [
          .assign "r" (.add .cpu (.lit 2)),
          .choose "op" (.lit 4),
          .choose "arg" (.lit 4294967296),
          .choose "arg2" (.lit 4294967296),
          issue])
        (.seq (.choose "m" (.lit STRIDE)) drainOn)))

def prog : List Instr := compile test 0

/-- The flat form, so pcs can be named in the invariant. -/
theorem prog_eq : prog =
    [
      .br .tt 68,   -- 0
      .choose "do" (.lit 2),   -- 1
      .br (.eq (.var "do") (.lit 0)) 52,   -- 2
      .assign "r" (.add .cpu (.lit 2)),   -- 3
      .choose "op" (.lit 4),   -- 4
      .choose "arg" (.lit 4294967296),   -- 5
      .choose "arg2" (.lit 4294967296),   -- 6
      .prim "preempt_disable",   -- 7
      .store (Ref.at "op" (.var "r")) (.var "op"),   -- 8
      .store (Ref.at "arg" (.var "r")) (.var "arg"),   -- 9
      .store (Ref.at "arg2" (.var "r")) (.var "arg2"),   -- 10
      .store (Ref.at "done" (.var "r")) (.lit 0),   -- 11
      .assign "k" (.lit 0),   -- 12
      .choose "online" (.lit 4097),   -- 13
      .assign "t" (.lit 0),   -- 14
      .br (.lt (.var "t") (.var "online")) 29,   -- 15
      .choose "inset" (.lit 2),   -- 16
      .br (.and (.ne (.var "t") .cpu) (.ne (.var "inset") (.lit 0))) 27,   -- 17
      .store (Ref.at "owe" (.add (.mul (.var "r") (.sym "XCALL_STRIDE" 4096)) (.var "t"))) (.lit 1),   -- 18
      .assign "k" (.add (.var "k") (.lit 1)),   -- 19
      .prim "intr_off",   -- 20
      .store (Ref.at "next" (.add (.mul (.var "r") (.sym "XCALL_STRIDE" 4096)) (.var "t"))) (.sym "XCALL_LINK_PENDING" 1),   -- 21
      .xchg "old" (Ref.at "head" (.var "t")) (.var "r"),   -- 22
      .store (Ref.at "next" (.add (.mul (.var "r") (.sym "XCALL_STRIDE" 4096)) (.var "t"))) (.var "old"),   -- 23
      .prim "intr_on",   -- 24
      .prim "send",   -- 25
      .jmp 27,   -- 26
      .assign "t" (.add (.var "t") (.lit 1)),   -- 27
      .jmp 15,   -- 28
      .prim "run_self",   -- 29
      .load "d" (Ref.at "done" (.var "r")),   -- 30
      .br (.ne (.var "d") (.var "k")) 50,   -- 31
      .assign "m" .cpu,   -- 32
      .xchg "cur" (Ref.at "head" (.var "m")) (.sym "XCALL_NONE" 0),   -- 33
      .br (.ne (.var "cur") (.sym "XCALL_NONE" 0)) 47,   -- 34
      .load "nxt" (Ref.at "next" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))),   -- 35
      .br (.eq (.var "nxt") (.sym "XCALL_LINK_PENDING" 1)) 40,   -- 36
      .prim "pause",   -- 37
      .load "nxt" (Ref.at "next" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))),   -- 38
      .jmp 36,   -- 39
      .load "o" (Ref.at "op" (.var "cur")),   -- 40
      .load "a1" (Ref.at "arg" (.var "cur")),   -- 41
      .load "a2" (Ref.at "arg2" (.var "cur")),   -- 42
      .store (Ref.at "owe" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))) (.lit 0),   -- 43
      .fetchAdd "_" (Ref.at "done" (.var "cur")) (.lit 1),   -- 44
      .assign "cur" (.var "nxt"),   -- 45
      .jmp 34,   -- 46
      .prim "pause",   -- 47
      .load "d" (Ref.at "done" (.var "r")),   -- 48
      .jmp 31,   -- 49
      .prim "preempt_enable",   -- 50
      .jmp 67,   -- 51
      .choose "m" (.lit 4096),   -- 52
      .xchg "cur" (Ref.at "head" (.var "m")) (.sym "XCALL_NONE" 0),   -- 53
      .br (.ne (.var "cur") (.sym "XCALL_NONE" 0)) 67,   -- 54
      .load "nxt" (Ref.at "next" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))),   -- 55
      .br (.eq (.var "nxt") (.sym "XCALL_LINK_PENDING" 1)) 60,   -- 56
      .prim "pause",   -- 57
      .load "nxt" (Ref.at "next" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))),   -- 58
      .jmp 56,   -- 59
      .load "o" (Ref.at "op" (.var "cur")),   -- 60
      .load "a1" (Ref.at "arg" (.var "cur")),   -- 61
      .load "a2" (Ref.at "arg2" (.var "cur")),   -- 62
      .store (Ref.at "owe" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))) (.lit 0),   -- 63
      .fetchAdd "_" (Ref.at "done" (.var "cur")) (.lit 1),   -- 64
      .assign "cur" (.var "nxt"),   -- 65
      .jmp 54,   -- 66
      .jmp 0   -- 67
    ] := by
  decide

/-! ## Roles

Below, the stride is written 4096 and a pending link 1, so that `omega`
and `simp` see numbers. -/

/-- A drain's pc, the stub's copy (53..66) read as the waiting
initiator's (33..46); 0 outside both. -/
def dq (c : Cpu) : Nat :=
  if 33 ≤ c.pc ∧ c.pc ≤ 46 then c.pc else if 53 ≤ c.pc ∧ c.pc ≤ 66 then c.pc - 20 else 0

/-- The root of an agent's private chain: `cur` while it walks, `nxt`
from the handler's run to the advance, 0 when it is not draining. -/
def droot (c : Cpu) : Nat :=
  if (34 ≤ dq c ∧ dq c ≤ 43) ∨ dq c = 46 then c.l "cur"
  else if dq c = 44 ∨ dq c = 45 then c.l "nxt" else 0

/-- The mailbox an agent drains. -/
def mb (c : Cpu) : Nat := c.l "m"

/-- Agent `c` has counted request `ρ` for mailbox `m` and not yet
exchanged it in. -/
def prep (c : Cpu) (ρ m : Nat) : Prop := 19 ≤ c.pc ∧ c.pc ≤ 22 ∧ c.l "r" = ρ ∧ c.l "t" = m
/-- Agent `c` has exchanged `ρ` into mailbox `m` and is about to link
it to `b`: the one instruction of the masked window that remains. -/
def linkTo (c : Cpu) (ρ m b : Nat) : Prop := c.pc = 23 ∧ c.l "r" = ρ ∧ c.l "t" = m ∧ c.l "old" = b

/-- 1 when the agent has run `ρ`'s handler and not yet acknowledged. -/
def hold (ρ : Nat) (c : Cpu) : Nat := if dq c = 44 ∧ c.l "cur" = ρ then 1 else 0
/-- How many agents are between `ρ`'s handler and its acknowledgement. -/
def held (s : Sys n) (ρ : Nat) : Nat := cpuSum s.cpu (hold ρ)

/-- The successor of request `a` on mailbox `m`: its link, or while
the link reads pending, what its linker is about to write. -/
def Succ (s : Sys n) (m a b : Nat) : Prop :=
  (s.g "next" (a * 4096 + m) ≠ 1 ∧ s.g "next" (a * 4096 + m) = b) ∨
  (s.g "next" (a * 4096 + m) = 1 ∧ ∃ c, linkTo (s.cpu c) a m b)

/-- The number of mailboxes below `M` that owe `ρ` a handler run. -/
def owed (g : Store) (ρ : Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => owed g ρ M + (if g "owe" (ρ * 4096 + M) = 1 then 1 else 0)

theorem owed_congr {g g' : Store} {ρ : Nat} :
    ∀ M, (∀ j, j < M → g' "owe" (ρ * 4096 + j) = g "owe" (ρ * 4096 + j)) → owed g' ρ M = owed g ρ M
  | 0, _ => rfl
  | M + 1, h => by
    simp only [owed, owed_congr M (fun j hj => h j (by omega)), h M (by omega)]

theorem owed_set {g : Store} {ρ j x : Nat} :
    ∀ M, j < M → owed (g.set "owe" (ρ * 4096 + j) x) ρ M + (if g "owe" (ρ * 4096 + j) = 1 then 1 else 0)
                = owed g ρ M + (if x = 1 then 1 else 0)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | M + 1, h => by
    simp only [owed]
    by_cases hjm : j = M
    · subst hjm
      have e : owed (g.set "owe" (ρ * 4096 + j) x) ρ j = owed g ρ j :=
        owed_congr j (fun i hi => by simp [Store.set_def]; omega)
      simp only [Store.set_def, and_self, ite_true, e]
      omega
    · have ih := owed_set (g := g) (ρ := ρ) (x := x) M (by omega : j < M)
      have hm : (g.set "owe" (ρ * 4096 + j) x) "owe" (ρ * 4096 + M) = g "owe" (ρ * 4096 + M) := by
        simp [Store.set_def]; omega
      rw [hm]; omega

theorem owed_pos {g : Store} {ρ : Nat} : ∀ M j, j < M → g "owe" (ρ * 4096 + j) = 1 → 1 ≤ owed g ρ M
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | M + 1, j, h, e => by
    simp only [owed]
    by_cases hjm : j = M
    · subst hjm; simp [e]
    · have := owed_pos (g := g) (ρ := ρ) M j (by omega) e; omega

theorem owed_zero {g : Store} {ρ : Nat} {M : Nat} (hz : owed g ρ M = 0) (j : Nat) (hj : j < M) :
    g "owe" (ρ * 4096 + j) ≠ 1 := fun e => by
  have := owed_pos (g := g) (ρ := ρ) M j hj e; omega

@[simp] theorem owed_set_other {g : Store} {w : String} {i x ρ : Nat} (hw : w ≠ "owe") :
    ∀ M, owed (g.set w i x) ρ M = owed g ρ M := fun M =>
  owed_congr M (fun j _ => by simp [Store.set_def, Ne.symm hw])

theorem owed_init (ρ : Nat) : ∀ M, owed (fun _ _ => 0) ρ M = 0
  | 0 => rfl
  | M + 1 => by simp [owed, owed_init ρ M]

/-! ## The invariant -/

/-- What an agent's cross-call satisfies at each pc; `H ρ` is how many
agents hold `ρ` between its handler and its acknowledgement. The
request is `c.id + 2`. The second clause is the count: acknowledgements
made, mailboxes that owe a run and agents about to acknowledge add up
to the pushes counted. -/
def IniOK (g : Store) (H : Nat → Nat) (c : Cpu) : Prop :=
  ((4 ≤ c.pc ∧ c.pc ≤ 51) → c.l "r" = c.id + 2) ∧
  ((13 ≤ c.pc ∧ c.pc ≤ 49) →
    g "done" (c.id + 2) + owed g (c.id + 2) 4096 + H (c.id + 2) = c.l "k" + (if c.pc = 19 then 1 else 0)) ∧
  (¬ (13 ≤ c.pc ∧ c.pc ≤ 49) → owed g (c.id + 2) 4096 = 0 ∧ H (c.id + 2) = 0) ∧
  (c.pc = 12 → g "done" (c.id + 2) = 0) ∧
  ((c.pc = 31 ∨ c.pc = 49) → c.l "d" ≤ g "done" (c.id + 2)) ∧
  ((13 ≤ c.pc ∧ c.pc ≤ 28) → ∀ j,
    (if c.pc ≤ 14 then 0 else c.l "t" + (if 19 ≤ c.pc ∧ c.pc ≤ 27 then 1 else 0)) ≤ j → j < 4096 →
    g "owe" ((c.id + 2) * 4096 + j) ≠ 1) ∧
  ((14 ≤ c.pc ∧ c.pc ≤ 28) → c.l "online" ≤ 4096) ∧
  ((16 ≤ c.pc ∧ c.pc ≤ 27) → c.l "t" < c.l "online") ∧
  ((9 ≤ c.pc ∧ c.pc ≤ 51) → g "op" (c.id + 2) = c.l "op") ∧
  ((10 ≤ c.pc ∧ c.pc ≤ 51) → g "arg" (c.id + 2) = c.l "arg") ∧
  ((11 ≤ c.pc ∧ c.pc ≤ 51) → g "arg2" (c.id + 2) = c.l "arg2") ∧
  ((c.pc = 22 ∨ c.pc = 23) → g "next" ((c.id + 2) * 4096 + c.l "t") = 1) ∧
  ((19 ≤ c.pc ∧ c.pc ≤ 22) → g "owe" ((c.id + 2) * 4096 + c.l "t") = 1) ∧
  (c.pc = 23 → c.l "old" ≠ 1)

/-- What a drain satisfies at each of its pcs. -/
def DrnOK (n : Nat) (g : Store) (c : Cpu) : Prop :=
  ((33 ≤ dq c ∧ dq c ≤ 46) → c.l "m" < 4096) ∧
  ((35 ≤ dq c ∧ dq c ≤ 43) → c.l "cur" ≠ 0) ∧
  ((dq c = 36 ∨ dq c = 39) → c.l "nxt" = 1 ∨ g "next" (c.l "cur" * 4096 + c.l "m") = c.l "nxt") ∧
  ((40 ≤ dq c ∧ dq c ≤ 43) → c.l "nxt" ≠ 1 ∧ g "next" (c.l "cur" * 4096 + c.l "m") = c.l "nxt") ∧
  (dq c = 44 → 2 ≤ c.l "cur" ∧ c.l "cur" < n + 2) ∧
  ((41 ≤ dq c ∧ dq c ≤ 43) → c.l "o" = g "op" (c.l "cur")) ∧
  ((42 ≤ dq c ∧ dq c ≤ 43) → c.l "a1" = g "arg" (c.l "cur")) ∧
  (dq c = 43 → c.l "a2" = g "arg2" (c.l "cur"))

/-- The witness: the list hanging off each mailbox, and each agent's
private chain. -/
structure Lists (n : Nat) where
  LH : Nat → List Nat
  LD : Fin n → List Nat

/-- Request `ρ` is on mailbox `m`: on its list, or on the private
chain of an agent draining it. -/
def Lists.on (L : Lists n) (s : Sys n) (ρ m : Nat) : Prop :=
  ρ ∈ L.LH m ∨ ∃ c, mb (s.cpu c) = m ∧ ρ ∈ L.LD c

structure ListsOK (s : Sys n) (L : Lists n) : Prop where
  chH  : ∀ m, Chain (Succ s m) (s.g "head" m) (L.LH m)
  chD  : ∀ c, Chain (Succ s (mb (s.cpu c))) (droot (s.cpu c)) (L.LD c)
  nodH : ∀ m, (L.LH m).Nodup
  nodD : ∀ c, (L.LD c).Nodup
  HD   : ∀ m c ρ, ρ ∈ L.LH m → mb (s.cpu c) = m → ρ ∉ L.LD c
  DD   : ∀ c c' ρ, c ≠ c' → mb (s.cpu c) = mb (s.cpu c') → ρ ∈ L.LD c → ρ ∉ L.LD c'
  memO : ∀ ρ m, L.on s ρ m → s.g "owe" (ρ * 4096 + m) = 1
  memB : ∀ ρ m, L.on s ρ m → 2 ≤ ρ ∧ ρ < n + 2 ∧ m < 4096
  memP : ∀ ρ m c, L.on s ρ m → ¬ prep (s.cpu c) ρ m

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  ini   : ∀ c, IniOK s.g (held s) (s.cpu c)
  drn   : ∀ c, DrnOK n s.g (s.cpu c)
  lists : ∃ L : Lists n, ListsOK s L

theorem IniOK.self {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (4 ≤ c.pc ∧ c.pc ≤ 51) → c.l "r" = c.id + 2 := h.1
theorem IniOK.eqn {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (13 ≤ c.pc ∧ c.pc ≤ 49) →
    g "done" (c.id + 2) + owed g (c.id + 2) 4096 + H (c.id + 2) = c.l "k" + (if c.pc = 19 then 1 else 0) := h.2.1
theorem IniOK.clean {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    ¬ (13 ≤ c.pc ∧ c.pc ≤ 49) → owed g (c.id + 2) 4096 = 0 ∧ H (c.id + 2) = 0 := h.2.2.1
theorem IniOK.d12 {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    c.pc = 12 → g "done" (c.id + 2) = 0 := h.2.2.2.1
theorem IniOK.dle {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (c.pc = 31 ∨ c.pc = 49) → c.l "d" ≤ g "done" (c.id + 2) := h.2.2.2.2.1
theorem IniOK.fresh {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (13 ≤ c.pc ∧ c.pc ≤ 28) → ∀ j,
    (if c.pc ≤ 14 then 0 else c.l "t" + (if 19 ≤ c.pc ∧ c.pc ≤ 27 then 1 else 0)) ≤ j → j < 4096 →
    g "owe" ((c.id + 2) * 4096 + j) ≠ 1 := h.2.2.2.2.2.1
theorem IniOK.onl {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (14 ≤ c.pc ∧ c.pc ≤ 28) → c.l "online" ≤ 4096 := h.2.2.2.2.2.2.1
theorem IniOK.tlt {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (16 ≤ c.pc ∧ c.pc ≤ 27) → c.l "t" < c.l "online" := h.2.2.2.2.2.2.2.1
theorem IniOK.op {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (9 ≤ c.pc ∧ c.pc ≤ 51) → g "op" (c.id + 2) = c.l "op" := h.2.2.2.2.2.2.2.2.1
theorem IniOK.arg {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (10 ≤ c.pc ∧ c.pc ≤ 51) → g "arg" (c.id + 2) = c.l "arg" := h.2.2.2.2.2.2.2.2.2.1
theorem IniOK.arg2 {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (11 ≤ c.pc ∧ c.pc ≤ 51) → g "arg2" (c.id + 2) = c.l "arg2" := h.2.2.2.2.2.2.2.2.2.2.1
theorem IniOK.pend {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (c.pc = 22 ∨ c.pc = 23) → g "next" ((c.id + 2) * 4096 + c.l "t") = 1 := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem IniOK.owe1 {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    (19 ≤ c.pc ∧ c.pc ≤ 22) → g "owe" ((c.id + 2) * 4096 + c.l "t") = 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IniOK.oldne {g : Store} {H : Nat → Nat} {c : Cpu} (h : IniOK g H c) :
    c.pc = 23 → c.l "old" ≠ 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem DrnOK.mlt {n : Nat} {g : Store} {c : Cpu} (h : DrnOK n g c) :
    (33 ≤ dq c ∧ dq c ≤ 46) → c.l "m" < 4096 := h.1
theorem DrnOK.cur0 {n : Nat} {g : Store} {c : Cpu} (h : DrnOK n g c) :
    (35 ≤ dq c ∧ dq c ≤ 43) → c.l "cur" ≠ 0 := h.2.1
theorem DrnOK.nx1 {n : Nat} {g : Store} {c : Cpu} (h : DrnOK n g c) :
    (dq c = 36 ∨ dq c = 39) → c.l "nxt" = 1 ∨ g "next" (c.l "cur" * 4096 + c.l "m") = c.l "nxt" := h.2.2.1
theorem DrnOK.nx2 {n : Nat} {g : Store} {c : Cpu} (h : DrnOK n g c) :
    (40 ≤ dq c ∧ dq c ≤ 43) → c.l "nxt" ≠ 1 ∧ g "next" (c.l "cur" * 4096 + c.l "m") = c.l "nxt" := h.2.2.2.1
theorem DrnOK.val {n : Nat} {g : Store} {c : Cpu} (h : DrnOK n g c) :
    dq c = 44 → 2 ≤ c.l "cur" ∧ c.l "cur" < n + 2 := h.2.2.2.2.1
theorem DrnOK.o {n : Nat} {g : Store} {c : Cpu} (h : DrnOK n g c) :
    (41 ≤ dq c ∧ dq c ≤ 43) → c.l "o" = g "op" (c.l "cur") := h.2.2.2.2.2.1
theorem DrnOK.a1 {n : Nat} {g : Store} {c : Cpu} (h : DrnOK n g c) :
    (42 ≤ dq c ∧ dq c ≤ 43) → c.l "a1" = g "arg" (c.l "cur") := h.2.2.2.2.2.2.1
theorem DrnOK.a2 {n : Nat} {g : Store} {c : Cpu} (h : DrnOK n g c) :
    dq c = 43 → c.l "a2" = g "arg2" (c.l "cur") := h.2.2.2.2.2.2.2

/-! ## What the invariant gives -/

theorem ids_upd {s : Sys n} (k : Fin n) (c' : Cpu) (h : ∀ c, (s.cpu c).id = c.val)
    (hid : c'.id = (s.cpu k).id) : ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_apply, hid, h]
  · simp [upd_apply, hck, h]

/-- The head of a private chain is on the agent's mailbox. -/
theorem ListsOK.root_on {s : Sys n} {L : Lists n} (hL : ListsOK s L) (c : Fin n)
    (h0 : droot (s.cpu c) ≠ 0) : L.on s (droot (s.cpu c)) (mb (s.cpu c)) :=
  Or.inr ⟨c, rfl, (hL.chD c).head_mem h0⟩

/-- A request on a mailbox has its initiator inside the call, between
the first count and the end of the wait: its frame is live. -/
theorem Inv.on_live {s : Sys n} (h : Inv s) {L : Lists n} (hL : ListsOK s L) {ρ m : Nat}
    (hon : L.on s ρ m) :
    ∃ i : Fin n, i.val + 2 = ρ ∧ 13 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 49 ∧ (s.cpu i).l "r" = ρ := by
  obtain ⟨h2, hn, hm⟩ := hL.memB ρ m hon
  refine ⟨⟨ρ - 2, by omega⟩, by simp; omega, ?_⟩
  have hi := h.ini ⟨ρ - 2, by omega⟩
  have hid := h.ids ⟨ρ - 2, by omega⟩
  simp only at hid
  have he : (s.cpu ⟨ρ - 2, by omega⟩).id + 2 = ρ := by omega
  have hpos := owed_pos (g := s.g) (ρ := ρ) 4096 m hm (hL.memO ρ m hon)
  have hr : 13 ≤ (s.cpu ⟨ρ - 2, by omega⟩).pc ∧ (s.cpu ⟨ρ - 2, by omega⟩).pc ≤ 49 := by
    refine Classical.byContradiction fun hc => ?_
    have := (hi.clean hc).1; rw [he] at this; omega
  exact ⟨hr.1, hr.2, by have := hi.self (by omega); omega⟩

/-- An agent between a handler and its acknowledgement: the same. -/
theorem Inv.hold_live {s : Sys n} (h : Inv s) (c : Fin n) (hq : dq (s.cpu c) = 44) :
    ∃ i : Fin n, i.val + 2 = (s.cpu c).l "cur" ∧ 13 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 49 ∧
      (s.cpu i).l "r" = (s.cpu c).l "cur" := by
  obtain ⟨h2, hn⟩ := (h.drn c).val hq
  refine ⟨⟨(s.cpu c).l "cur" - 2, by omega⟩, by simp; omega, ?_⟩
  have hi := h.ini ⟨(s.cpu c).l "cur" - 2, by omega⟩
  have hid := h.ids ⟨(s.cpu c).l "cur" - 2, by omega⟩
  simp only at hid
  have he : (s.cpu ⟨(s.cpu c).l "cur" - 2, by omega⟩).id + 2 = (s.cpu c).l "cur" := by omega
  have hge := cpuSum_ge s.cpu (hold ((s.cpu c).l "cur")) c
  have h1 : hold ((s.cpu c).l "cur") (s.cpu c) = 1 := by simp [hold, hq]
  have hr : 13 ≤ (s.cpu ⟨(s.cpu c).l "cur" - 2, by omega⟩).pc ∧
      (s.cpu ⟨(s.cpu c).l "cur" - 2, by omega⟩).pc ≤ 49 := by
    refine Classical.byContradiction fun hc => ?_
    have := (hi.clean hc).2; rw [he] at this; unfold held at this; omega
  exact ⟨hr.1, hr.2, by have := hi.self (by omega); omega⟩

/-- At most one agent links a given request. -/
theorem Inv.link_unique {s : Sys n} (h : Inv s) {c c' : Fin n} {ρ m b m' b' : Nat}
    (h1 : linkTo (s.cpu c) ρ m b) (h2 : linkTo (s.cpu c') ρ m' b') : c = c' := by
  have a1 := (h.ini c).self (by have := h1.1; omega)
  have a2 := (h.ini c').self (by have := h2.1; omega)
  have i1 := h.ids c; have i2 := h.ids c'
  have e1 := h1.2.1; have e2 := h2.2.1
  exact Fin.ext (by omega)

theorem Succ_functional {s : Sys n} (h : Inv s) {m a b b' : Nat}
    (h1 : Succ s m a b) (h2 : Succ s m a b') : b = b' := by
  rcases h1 with ⟨hn, e⟩ | ⟨hn, c, hc⟩ <;> rcases h2 with ⟨hn', e'⟩ | ⟨hn', c', hc'⟩
  · omega
  · exact absurd hn' hn
  · exact absurd hn hn'
  · have := h.link_unique hc hc'; subst this
    have := hc.2.2.2; have := hc'.2.2.2; omega

/-! ## Preservation: frames -/

theorem chain_nil_root {R : Nat → Nat → Prop} {r : Nat} (hc : Chain R r []) : r = 0 := by
  cases hc; rfl

theorem held_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) (ρ : Nat) :
    held { s with g := g', cpu := upd s.cpu k c' } ρ + hold ρ (s.cpu k) = held s ρ + hold ρ c' :=
  cpuSum_upd s.cpu k c' (hold ρ)

/-- An agent's clauses read its own request's words only: they
survive a step that keeps the count's sum, the acknowledgements only
growing, a clean request clean, and the arguments and the link. -/
theorem IniOK.frame {g g' : Store} {H H' : Nat → Nat} {c : Cpu} (h : IniOK g H c)
    (hsum : g' "done" (c.id + 2) + owed g' (c.id + 2) 4096 + H' (c.id + 2)
      = g "done" (c.id + 2) + owed g (c.id + 2) 4096 + H (c.id + 2))
    (hclean : owed g (c.id + 2) 4096 = 0 → H (c.id + 2) = 0 →
      owed g' (c.id + 2) 4096 = 0 ∧ H' (c.id + 2) = 0 ∧ g' "done" (c.id + 2) = g "done" (c.id + 2))
    (hmono : g "done" (c.id + 2) ≤ g' "done" (c.id + 2))
    (hfresh : ∀ j, j < 4096 → g "owe" ((c.id + 2) * 4096 + j) ≠ 1 → g' "owe" ((c.id + 2) * 4096 + j) ≠ 1)
    (howe1 : (19 ≤ c.pc ∧ c.pc ≤ 22) → g' "owe" ((c.id + 2) * 4096 + c.l "t") = 1)
    (hop : (9 ≤ c.pc ∧ c.pc ≤ 51) → g' "op" (c.id + 2) = g "op" (c.id + 2))
    (harg : (10 ≤ c.pc ∧ c.pc ≤ 51) → g' "arg" (c.id + 2) = g "arg" (c.id + 2))
    (harg2 : (11 ≤ c.pc ∧ c.pc ≤ 51) → g' "arg2" (c.id + 2) = g "arg2" (c.id + 2))
    (hnext : (c.pc = 22 ∨ c.pc = 23) →
      g' "next" ((c.id + 2) * 4096 + c.l "t") = g "next" ((c.id + 2) * 4096 + c.l "t")) :
    IniOK g' H' c := by
  refine ⟨h.self, ?_, ?_, ?_, ?_, ?_, h.onl, h.tlt, ?_, ?_, ?_, ?_, howe1, h.oldne⟩
  · intro hr; have := h.eqn hr; omega
  · intro hr; have := h.clean hr; have := hclean this.1 this.2; omega
  · intro hr; have := h.d12 hr; have := h.clean (by omega); have := hclean this.1 this.2; omega
  · intro hr; have := h.dle hr; omega
  · intro hr j hj hj'; exact hfresh j hj' (h.fresh hr j hj hj')
  · intro hr; rw [hop hr]; exact h.op hr
  · intro hr; rw [harg hr]; exact h.arg hr
  · intro hr; rw [harg2 hr]; exact h.arg2 hr
  · intro hr; rw [hnext hr]; exact h.pend hr

/-- The same, for a step that writes none of the request's count. -/
theorem IniOK.frame0 {g g' : Store} {H H' : Nat → Nat} {c : Cpu} (h : IniOK g H c)
    (hdone : g' "done" (c.id + 2) = g "done" (c.id + 2))
    (howe : ∀ j, j < 4096 → g' "owe" ((c.id + 2) * 4096 + j) = g "owe" ((c.id + 2) * 4096 + j))
    (hH : H' (c.id + 2) = H (c.id + 2))
    (hop : (9 ≤ c.pc ∧ c.pc ≤ 51) → g' "op" (c.id + 2) = g "op" (c.id + 2))
    (harg : (10 ≤ c.pc ∧ c.pc ≤ 51) → g' "arg" (c.id + 2) = g "arg" (c.id + 2))
    (harg2 : (11 ≤ c.pc ∧ c.pc ≤ 51) → g' "arg2" (c.id + 2) = g "arg2" (c.id + 2))
    (hnext : (c.pc = 22 ∨ c.pc = 23) →
      g' "next" ((c.id + 2) * 4096 + c.l "t") = g "next" ((c.id + 2) * 4096 + c.l "t")) :
    IniOK g' H' c := by
  have ho : owed g' (c.id + 2) 4096 = owed g (c.id + 2) 4096 := owed_congr 4096 howe
  refine h.frame (by omega) (fun a b => by omega) (by omega) (fun j hj hne => by rw [howe j hj]; exact hne)
    (fun hr => ?_) hop harg harg2 hnext
  have := h.onl (by omega); have := h.tlt (by omega)
  rw [howe _ (by omega)]; exact h.owe1 hr

/-- A drain's clauses read the link and the arguments of its `cur`. -/
theorem DrnOK.frame {n : Nat} {g g' : Store} {c : Cpu} (h : DrnOK n g c)
    (hnext : (dq c = 36 ∨ dq c = 39 ∨ (40 ≤ dq c ∧ dq c ≤ 43)) →
      g' "next" (c.l "cur" * 4096 + c.l "m") = g "next" (c.l "cur" * 4096 + c.l "m") ∨
      (dq c ≤ 39 ∧ c.l "nxt" = 1))
    (hop : (41 ≤ dq c ∧ dq c ≤ 43) → g' "op" (c.l "cur") = g "op" (c.l "cur"))
    (harg : (41 ≤ dq c ∧ dq c ≤ 43) → g' "arg" (c.l "cur") = g "arg" (c.l "cur"))
    (harg2 : (41 ≤ dq c ∧ dq c ≤ 43) → g' "arg2" (c.l "cur") = g "arg2" (c.l "cur")) :
    DrnOK n g' c := by
  refine ⟨h.mlt, h.cur0, ?_, ?_, h.val, ?_, ?_, ?_⟩
  · intro hr
    rcases hnext (by omega) with e | e
    · rw [e]; exact h.nx1 hr
    · exact Or.inl e.2
  · intro hr
    rcases hnext (by omega) with e | e
    · rw [e]; exact h.nx2 hr
    · omega
  · intro hr; rw [hop hr]; exact h.o hr
  · intro hr; rw [harg (by omega)]; exact h.a1 hr
  · intro hr; rw [harg2 (by omega)]; exact h.a2 hr

theorem Succ_congr {s : Sys n} {k : Fin n} {c' : Cpu} {g' : Store} (m a : Nat)
    (hnext : g' "next" (a * 4096 + m) = s.g "next" (a * 4096 + m))
    (hlink : ∀ b, linkTo c' a m b ↔ linkTo (s.cpu k) a m b) (b : Nat) :
    Succ { s with g := g', cpu := upd s.cpu k c' } m a b ↔ Succ s m a b := by
  have hl : (∃ c, linkTo (upd s.cpu k c' c) a m b) ↔ (∃ c, linkTo (s.cpu c) a m b) := by
    constructor
    · rintro ⟨c, hc⟩; by_cases hck : c = k
      · subst hck; exact ⟨c, (hlink b).1 (by simpa [upd_apply] using hc)⟩
      · exact ⟨c, by simpa [upd_apply, hck] using hc⟩
    · rintro ⟨c, hc⟩; by_cases hck : c = k
      · subst hck; exact ⟨c, by simpa [upd_apply] using (hlink b).2 hc⟩
      · exact ⟨c, by simpa [upd_apply, hck] using hc⟩
  simp only [Succ, hnext]
  rw [hl]

/-- A step that leaves the lists as they are: the heads, the
successor of every request on a mailbox and the chain roots are kept,
and the caller supplies the per-agent clauses. -/
theorem Inv.same {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hhead : ∀ m, g' "head" m = s.g "head" m)
    (hsucc : ∀ L, ListsOK s L → ∀ ρ m, L.on s ρ m → ∀ b,
      Succ { s with g := g', cpu := upd s.cpu k c' } m ρ b ↔ Succ s m ρ b)
    (hroot : droot c' = droot (s.cpu k))
    (hmb : mb c' = mb (s.cpu k) ∨ droot (s.cpu k) = 0)
    (hprepN : ∀ L, ListsOK s L → ∀ ρ m, L.on s ρ m → ¬ prep c' ρ m)
    (howe : ∀ L, ListsOK s L → ∀ ρ m, L.on s ρ m → g' "owe" (ρ * 4096 + m) = 1)
    (hini : ∀ c, IniOK g' (held { s with g := g', cpu := upd s.cpu k c' }) (upd s.cpu k c' c))
    (hdrn : ∀ c, DrnOK n g' (upd s.cpu k c' c)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨L, hL⟩ := h.lists
  have hmbs : ∀ c, mb (upd s.cpu k c' c) = mb (s.cpu c) ∨ L.LD c = [] := by
    intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact hmb.imp id (fun h0 => by have := hL.chD c; rw [h0] at this; exact this.zero)
    · exact Or.inl (by simp [upd_apply, hck])
  have hon : ∀ ρ m, L.on { s with g := g', cpu := upd s.cpu k c' } ρ m ↔ L.on s ρ m := by
    intro ρ m; unfold Lists.on
    constructor
    · rintro (h1 | ⟨c, hc, hm⟩)
      · exact Or.inl h1
      · rcases hmbs c with e | e
        · exact Or.inr ⟨c, by rw [← e]; exact hc, hm⟩
        · rw [e] at hm; simp at hm
    · rintro (h1 | ⟨c, hc, hm⟩)
      · exact Or.inl h1
      · rcases hmbs c with e | e
        · exact Or.inr ⟨c, by show mb (upd s.cpu k c' c) = m; rw [e]; exact hc, hm⟩
        · rw [e] at hm; simp at hm
  refine ⟨ids_upd k c' h.ids hid, hini, hdrn, L, ?_⟩
  refine ⟨?_, ?_, hL.nodH, hL.nodD, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; show Chain (Succ _ m) (g' "head" m) (L.LH m); rw [hhead]
    exact (hL.chH m).congr_on fun a ha b => (hsucc L hL a m (Or.inl ha) b).symm
  · intro c
    show Chain (Succ _ (mb (upd s.cpu k c' c))) (droot (upd s.cpu k c' c)) (L.LD c)
    have hr : droot (upd s.cpu k c' c) = droot (s.cpu c) := by
      by_cases hck : c = k
      · subst hck; simp only [upd_same, hroot]
      · simp [upd_apply, hck]
    rw [hr]
    rcases hmbs c with e | e
    · rw [e]; exact (hL.chD c).congr_on fun a ha b => (hsucc L hL a _ (Or.inr ⟨c, rfl, ha⟩) b).symm
    · have hc := hL.chD c
      rw [e] at hc ⊢
      rw [chain_nil_root hc]; exact .nil
  · intro m c ρ h1 h2 h3
    rcases hmbs c with e | e
    · exact hL.HD m c ρ h1 (by rw [← e]; exact h2) h3
    · rw [e] at h3; simp at h3
  · intro c c2 ρ hne h2 h3 h4
    rcases hmbs c with e | e
    · rcases hmbs c2 with e2 | e2
      · exact hL.DD c c2 ρ hne (by rw [← e, ← e2]; exact h2) h3 h4
      · rw [e2] at h4; simp at h4
    · rw [e] at h3; simp at h3
  · intro ρ m ho; exact howe L hL ρ m ((hon ρ m).1 ho)
  · intro ρ m ho; exact hL.memB ρ m ((hon ρ m).1 ho)
  · intro ρ m c ho
    show ¬ prep (upd s.cpu k c' c) ρ m
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hprepN L hL ρ m ((hon ρ m).1 ho)
    · rw [upd_ne _ _ _ _ hck]; exact hL.memP ρ m c ((hon ρ m).1 ho)

/-- A step that changes only agent `k`'s pc and locals, its roles as
they were. -/
theorem Inv.local {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id)
    (hprep : ∀ ρ m, prep c' ρ m ↔ prep (s.cpu k) ρ m)
    (hlink : ∀ ρ m b, linkTo c' ρ m b ↔ linkTo (s.cpu k) ρ m b)
    (hroot : droot c' = droot (s.cpu k))
    (hmb : mb c' = mb (s.cpu k) ∨ droot (s.cpu k) = 0)
    (hhold : ∀ ρ, hold ρ c' = hold ρ (s.cpu k))
    (hini : IniOK s.g (held s) c')
    (hdrn : DrnOK n s.g c') :
    Inv { s with cpu := upd s.cpu k c' } := by
  have hH : held { s with g := s.g, cpu := upd s.cpu k c' } = held s := by
    funext ρ; have := held_upd s k c' s.g ρ; rw [hhold ρ] at this; omega
  refine h.same k c' s.g hid (fun _ => rfl) (fun L hL ρ m _ b => Succ_congr m ρ rfl (hlink ρ m) b)
    hroot hmb (fun L hL ρ m ho hp => hL.memP ρ m k ho ((hprep ρ m).1 hp)) (fun L hL => hL.memO) ?_ ?_
  · intro c; rw [hH]; by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hini
    · rw [upd_ne _ _ _ _ hck]; exact h.ini c
  · intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hdrn
    · rw [upd_ne _ _ _ _ hck]; exact h.drn c

theorem held_same {s : Sys n} {k : Fin n} {c' : Cpu} (g' : Store)
    (hhold : ∀ ρ, hold ρ c' = hold ρ (s.cpu k)) :
    held { s with g := g', cpu := upd s.cpu k c' } = held s := by
  funext ρ; have := held_upd s k c' g' ρ; rw [hhold ρ] at this; omega

theorem ids_ne {s : Sys n} (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id :=
  fun e => hck (Fin.ext (by have := h.ids c; have := h.ids k; omega))

theorem upd_all {s : Sys n} {k : Fin n} {c' : Cpu} {P : Cpu → Prop}
    (hk : P c') (ho : ∀ c, c ≠ k → P (s.cpu c)) : ∀ c, P (upd s.cpu k c' c) := by
  intro c; by_cases hck : c = k
  · subst hck; simpa [upd_apply] using hk
  · rw [upd_ne _ _ _ _ hck]; exact ho c hck

/-- The request a drain is walking has its initiator inside the call. -/
theorem Inv.cur_live {s : Sys n} (h : Inv s) (c : Fin n)
    (hq : 35 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 43) :
    ∃ i : Fin n, i.val + 2 = (s.cpu c).l "cur" ∧ 13 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 49 ∧
      (s.cpu i).l "r" = (s.cpu c).l "cur" := by
  obtain ⟨L, hL⟩ := h.lists
  have hr : droot (s.cpu c) = (s.cpu c).l "cur" := by
    have : (34 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 43) ∨ dq (s.cpu c) = 46 := Or.inl (by omega)
    simp [droot, this]
  have := hL.root_on c (by rw [hr]; exact (h.drn c).cur0 hq)
  rw [hr] at this
  exact h.on_live hL this

/-- So it is not the request of an agent outside its call. -/
theorem Inv.cur_ne {s : Sys n} (h : Inv s) (c k : Fin n)
    (hq : 35 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 43)
    (hk : ¬ (13 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 49)) : (s.cpu c).l "cur" ≠ (s.cpu k).id + 2 := by
  obtain ⟨i, hi, h1, h2, _⟩ := h.cur_live c hq
  intro e
  have : i = k := Fin.ext (by have := h.ids k; omega)
  subst this; exact hk ⟨h1, h2⟩

/-! ## Preservation: the stores -/

/-- The argument words (pcs 8, 9, 10): the request is on no mailbox,
so no drain is reading them. -/
theorem Inv.argStore {s : Sys n} (h : Inv s) (k : Fin n) (w : String) (p : Nat)
    (hp : (s.cpu k).pc = p) (hw : (w = "op" ∧ p = 8) ∨ (w = "arg" ∧ p = 9) ∨ (w = "arg2" ∧ p = 10)) :
    Inv { s with g := s.g.set w ((s.cpu k).l "r") ((s.cpu k).l w),
                 cpu := upd s.cpu k { s.cpu k with pc := p + 1 } } := by
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := (h.ini k).self (by omega)
  have hout : ¬ (13 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 49) := by omega
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · refine h.same k _ _ rfl (fun m => by simp [Store.set_def])
      (fun L hL ρ m _ b => Succ_congr m ρ (by simp [Store.set_def]) (fun b => by simp [linkTo, hp]) b)
      (by simp [droot, dq, hp]) (Or.inl rfl)
      (fun L hL ρ m _ hpr => by simp [prep] at hpr)
      (fun L hL ρ m ho => by simp [Store.set_def]; exact hL.memO ρ m ho) ?_ ?_
    · rw [held_same]
      case hhold => intro ρ; simp [hold, dq, hp]
      refine upd_all ?_ (fun c hck => ?_)
      · have hi := h.ini k
        simp [IniOK, hp, Store.set_def, hr] at hi ⊢
        simp_all
      · have hne := ids_ne h hck
        exact (h.ini c).frame0 (by simp [Store.set_def]) (fun j _ => by simp [Store.set_def]) rfl
          (fun _ => by simp [Store.set_def, hr, hne]) (fun _ => by simp [Store.set_def, hr, hne])
          (fun _ => by simp [Store.set_def, hr, hne]) (fun _ => by simp [Store.set_def])
    · refine upd_all (by simp [DrnOK, dq]) (fun c _ => ?_)
      have hcn : (41 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 43) → (s.cpu c).l "cur" ≠ (s.cpu k).id + 2 :=
        fun hq => h.cur_ne c k (by omega) hout
      exact (h.drn c).frame (fun _ => Or.inl (by simp [Store.set_def]))
        (fun hq => by simp [Store.set_def, hr, hcn hq]) (fun hq => by simp [Store.set_def, hr, hcn hq])
        (fun hq => by simp [Store.set_def, hr, hcn hq])

/-- The acknowledgement count's reset (pc 11). -/
theorem Inv.doneInit {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 11) :
    Inv { s with g := s.g.set "done" ((s.cpu k).l "r") 0,
                 cpu := upd s.cpu k { s.cpu k with pc := 11 + 1 } } := by
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := (h.ini k).self (by omega)
  refine h.same k _ _ rfl (fun m => by simp [Store.set_def])
    (fun L hL ρ m _ b => Succ_congr m ρ (by simp [Store.set_def]) (fun b => by simp [linkTo, hp]) b)
    (by simp [droot, dq, hp]) (Or.inl rfl)
    (fun L hL ρ m _ hpr => by simp [prep] at hpr)
    (fun L hL ρ m ho => by simp [Store.set_def]; exact hL.memO ρ m ho) ?_ ?_
  · rw [held_same]
    case hhold => intro ρ; simp [hold, dq, hp]
    refine upd_all ?_ (fun c hck => ?_)
    · have hi := h.ini k
      simp [IniOK, hp, Store.set_def, hr] at hi ⊢
      simp_all
    · have hne := ids_ne h hck
      exact (h.ini c).frame0 (by simp [Store.set_def, hr, hne]) (fun j _ => by simp [Store.set_def]) rfl
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  · refine upd_all (by simp [DrnOK, dq]) (fun c _ => ?_)
    exact (h.drn c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

/-- Counting a mailbox (pc 18, the ghost store): the mailbox did not
owe this request a run, so the count grows by one and the request is
on no list of it. -/
theorem Inv.oweSet {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 18) :
    Inv { s with g := s.g.set "owe" ((s.cpu k).l "r" * 4096 + (s.cpu k).l "t") 1,
                 cpu := upd s.cpu k { s.cpu k with pc := 18 + 1 } } := by
  have hi := h.ini k
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := hi.self (by omega)
  have ht : (s.cpu k).l "t" < 4096 := by have := hi.onl (by omega); have := hi.tlt (by omega); omega
  have hfr := hi.fresh (by omega)
  simp only [hp] at hfr
  have hne : s.g "owe" (((s.cpu k).id + 2) * 4096 + (s.cpu k).l "t") ≠ 1 := hfr _ (by simp) ht
  have hos := owed_set (g := s.g) (ρ := (s.cpu k).id + 2) (j := (s.cpu k).l "t") (x := 1) 4096 ht
  simp [hne] at hos
  rw [hr]
  refine h.same k _ _ rfl (fun m => by simp [Store.set_def])
    (fun L hL ρ m _ b => Succ_congr m ρ (by simp [Store.set_def]) (fun b => by simp [linkTo, hp]) b)
    (by simp [droot, dq, hp]) (Or.inl rfl)
    (fun L hL ρ m ho hpr => ?_)
    (fun L hL ρ m ho => by rw [Store.set_def]; split; rfl; exact hL.memO ρ m ho) ?_ ?_
  · simp [prep, hr] at hpr
    obtain ⟨e1, e2⟩ := hpr
    rw [← e1, ← e2] at ho
    exact hne (hL.memO _ _ ho)
  · rw [held_same]
    case hhold => intro ρ; simp [hold, dq, hp]
    refine upd_all ?_ (fun c hck => ?_)
    · simp [IniOK, hp, Store.set_def, hr] at hi ⊢
      refine ⟨?_, ?_, ?_⟩
      · omega
      · intro j hj hj'
        exact ⟨by omega, hi.2.1 j (by omega) hj'⟩
      · simp_all
    · have hne' := ids_ne h hck
      have hx : ∀ j, j < 4096 → ¬ ((s.cpu c).id + 2) * 4096 + j = ((s.cpu k).id + 2) * 4096 + (s.cpu k).l "t" :=
        fun j hj => by omega
      exact (h.ini c).frame0 (by simp [Store.set_def]) (fun j hj => by simp [Store.set_def, hx j hj]) rfl
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
  · refine upd_all (by simp [DrnOK, dq]) (fun c _ => ?_)
    exact (h.drn c).frame (fun _ => Or.inl (by simp [Store.set_def]))
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

/-- The pending mark (pc 21): the link of a request on no list of
that mailbox. -/
theorem Inv.pendStore {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 21) :
    Inv { s with g := s.g.set "next" ((s.cpu k).l "r" * 4096 + (s.cpu k).l "t") 1,
                 cpu := upd s.cpu k { s.cpu k with pc := 21 + 1 } } := by
  have hi := h.ini k
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := hi.self (by omega)
  have ht : (s.cpu k).l "t" < 4096 := by have := hi.onl (by omega); have := hi.tlt (by omega); omega
  have hnon : ∀ L, ListsOK s L → ∀ ρ m, L.on s ρ m →
      ¬ ρ * 4096 + m = ((s.cpu k).id + 2) * 4096 + (s.cpu k).l "t" := by
    intro L hL ρ m ho e
    have hm := (hL.memB ρ m ho).2.2
    have e1 : ρ = (s.cpu k).id + 2 := by omega
    have e2 : m = (s.cpu k).l "t" := by omega
    exact hL.memP ρ m k ho ⟨by omega, by omega, by omega, e2.symm⟩
  rw [hr]
  refine h.same k _ _ rfl (fun m => by simp [Store.set_def])
    (fun L hL ρ m ho b => Succ_congr m ρ (by simp [Store.set_def, hnon L hL ρ m ho])
      (fun b => by simp [linkTo, hp]) b)
    (by simp [droot, dq, hp]) (Or.inl rfl)
    (fun L hL ρ m ho hpr => hL.memP ρ m k ho (by simp [prep, hp] at hpr ⊢; exact hpr))
    (fun L hL ρ m ho => by simp [Store.set_def]; exact hL.memO ρ m ho) ?_ ?_
  · rw [held_same]
    case hhold => intro ρ; simp [hold, dq, hp]
    refine upd_all ?_ (fun c hck => ?_)
    · simp [IniOK, hp, Store.set_def, hr] at hi ⊢
      simp_all
    · have hne' := ids_ne h hck
      refine (h.ini c).frame0 (by simp [Store.set_def]) (fun j hj => by simp [Store.set_def]) rfl
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun hq => ?_)
      have := (h.ini c).onl (by omega); have := (h.ini c).tlt (by omega)
      have hx : ¬ ((s.cpu c).id + 2) * 4096 + (s.cpu c).l "t" = ((s.cpu k).id + 2) * 4096 + (s.cpu k).l "t" := by
        omega
      simp [Store.set_def, hx]
  · obtain ⟨L, hL⟩ := h.lists
    refine upd_all (by simp [DrnOK, dq]) (fun c _ => ?_)
    refine (h.drn c).frame (fun hq => Or.inl ?_)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    have hroot : droot (s.cpu c) = (s.cpu c).l "cur" := by
      have : (34 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 43) ∨ dq (s.cpu c) = 46 := Or.inl (by omega)
      simp [droot, this]
    have hon := hL.root_on c (by rw [hroot]; exact (h.drn c).cur0 (by omega))
    rw [hroot] at hon
    have hx := hnon L hL _ _ hon
    simp only [mb] at hx
    simp [Store.set_def, hx]

/-- The link (pc 23): the successor that was read through the linker
is now read from the word; a drain spinning on this link still holds
the pending value it read. -/
theorem Inv.linkStore {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 23) :
    Inv { s with g := s.g.set "next" ((s.cpu k).l "r" * 4096 + (s.cpu k).l "t") ((s.cpu k).l "old"),
                 cpu := upd s.cpu k { s.cpu k with pc := 23 + 1 } } := by
  have hi := h.ini k
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := hi.self (by omega)
  have ht : (s.cpu k).l "t" < 4096 := by have := hi.onl (by omega); have := hi.tlt (by omega); omega
  have hpend := hi.pend (Or.inr hp)
  have hold1 := hi.oldne hp
  rw [hr]
  refine h.same k _ _ rfl (fun m => by simp [Store.set_def]) (fun L hL ρ m ho b => ?_)
    (by simp [droot, dq, hp]) (Or.inl rfl)
    (fun L hL ρ m _ hpr => by simp [prep] at hpr)
    (fun L hL ρ m ho => by simp [Store.set_def]; exact hL.memO ρ m ho) ?_ ?_
  · have hm := (hL.memB ρ m ho).2.2
    by_cases hx : ρ * 4096 + m = ((s.cpu k).id + 2) * 4096 + (s.cpu k).l "t"
    · have e1 : ρ = (s.cpu k).id + 2 := by omega
      have e2 : m = (s.cpu k).l "t" := by omega
      subst e1 e2
      constructor
      · rintro (⟨_, e⟩ | ⟨e, _⟩)
        · simp [Store.set_def] at e
          exact Or.inr ⟨hpend, k, hp, hr, rfl, e⟩
        · simp [Store.set_def] at e; exact absurd e hold1
      · rintro (⟨e, _⟩ | ⟨_, c, hc⟩)
        · exact absurd hpend e
        · have : c = k := h.link_unique hc ⟨hp, hr, rfl, rfl⟩
          subst this
          exact Or.inl ⟨by simp [Store.set_def]; exact hold1, by simp [Store.set_def]; exact hc.2.2.2⟩
    · refine Succ_congr m ρ (by simp [Store.set_def, hx]) (fun b => ?_) b
      simp only [linkTo, hp]
      constructor
      · intro hc; omega
      · rintro ⟨_, e1, e2, _⟩; exact absurd (by rw [← e1, ← e2, hr]) hx
  · rw [held_same]
    case hhold => intro ρ; simp [hold, dq, hp]
    refine upd_all ?_ (fun c hck => ?_)
    · simp [IniOK, hp, Store.set_def, hr] at hi ⊢
      simp_all
    · have hne' := ids_ne h hck
      refine (h.ini c).frame0 (by simp [Store.set_def]) (fun j hj => by simp [Store.set_def]) rfl
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun hq => ?_)
      have := (h.ini c).onl (by omega); have := (h.ini c).tlt (by omega)
      have hx : ¬ ((s.cpu c).id + 2) * 4096 + (s.cpu c).l "t" = ((s.cpu k).id + 2) * 4096 + (s.cpu k).l "t" := by
        omega
      simp [Store.set_def, hx]
  · refine upd_all (by simp [DrnOK, dq]) (fun c _ => ?_)
    refine (h.drn c).frame (fun hq => ?_)
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    by_cases hx : (s.cpu c).l "cur" * 4096 + (s.cpu c).l "m" = ((s.cpu k).id + 2) * 4096 + (s.cpu k).l "t"
    · rw [← hx] at hpend
      rcases hq with hq | hq | hq
      · rcases (h.drn c).nx1 (Or.inl hq) with e | e
        · exact Or.inr ⟨by omega, e⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · rcases (h.drn c).nx1 (Or.inr hq) with e | e
        · exact Or.inr ⟨by omega, e⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · have := (h.drn c).nx2 hq; omega
    · exact Or.inl (by simp [Store.set_def, hx])

/-- The acknowledgement (pcs 44 and 64): one more acknowledged, one
fewer agent about to. -/
theorem Inv.ack {s : Sys n} (h : Inv s) (k : Fin n) (p : Nat) (hp : (s.cpu k).pc = p)
    (hpp : p = 44 ∨ p = 64) (c' : Cpu) (g' : Store)
    (hc' : c' = { s.cpu k with pc := p + 1, l := upd (s.cpu k).l "_" (s.g "done" ((s.cpu k).l "cur")) })
    (hg' : g' = s.g.set "done" ((s.cpu k).l "cur") (s.g "done" ((s.cpu k).l "cur") + 1)) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  have hq : dq (s.cpu k) = 44 := by rcases hpp with e | e <;> simp [dq, hp, e]
  have hpc : c'.pc = p + 1 := by rw [hc']
  have hq' : dq c' = 45 := by rcases hpp with e | e <;> simp [dq, hpc, e]
  have hcur : c'.l "cur" = (s.cpu k).l "cur" := by rw [hc']; simp [upd_apply]
  have hH : ∀ ρ, held { s with g := g', cpu := upd s.cpu k c' } ρ
      + (if (s.cpu k).l "cur" = ρ then 1 else 0) = held s ρ := by
    intro ρ
    have := held_upd s k c' g' ρ
    simp only [hold, hq, hq', true_and] at this
    simp at this
    omega
  refine h.same k c' g' (by rw [hc']) (fun m => by rw [hg']; simp [Store.set_def])
    (fun L hL ρ m _ b => Succ_congr m ρ (by rw [hg']; simp [Store.set_def])
      (fun b => by rcases hpp with e | e <;> simp [linkTo, hpc, hp, e]) b)
    (by have e1 : droot c' = c'.l "nxt" := by simp [droot, hq']
        have e2 : droot (s.cpu k) = (s.cpu k).l "nxt" := by simp [droot, hq]
        rw [e1, e2, hc']; simp [upd_apply])
    (Or.inl (by rw [hc']; simp [mb, upd_apply]))
    (fun L hL ρ m _ hpr => by rcases hpp with e | e <;> simp [prep, hpc, e] at hpr)
    (fun L hL ρ m ho => by rw [hg']; simp [Store.set_def]; exact hL.memO ρ m ho) ?_ ?_
  · -- the count of every agent, the acknowledged one included
    have hall : ∀ c, IniOK g' (held { s with g := g', cpu := upd s.cpu k c' }) (s.cpu c) := by
      intro c
      have hHc := hH ((s.cpu c).id + 2)
      refine (h.ini c).frame ?_ ?_ ?_ (fun j _ hne => by rw [hg']; simp [Store.set_def]; exact hne)
        (fun hr => ?_) (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
        (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
      · rw [hg'] at hHc ⊢
        by_cases e : (s.cpu k).l "cur" = (s.cpu c).id + 2
        · simp [e, Store.set_def] at hHc ⊢; omega
        · have : ¬ (s.cpu c).id + 2 = (s.cpu k).l "cur" := fun e' => e e'.symm
          simp [e, this, Store.set_def] at hHc ⊢; omega
      · intro h1 h2
        rw [hg'] at hHc ⊢
        have e : ¬ (s.cpu k).l "cur" = (s.cpu c).id + 2 := by
          intro e; simp [e] at hHc; omega
        have : ¬ (s.cpu c).id + 2 = (s.cpu k).l "cur" := fun e' => e e'.symm
        simp [e] at hHc
        simp [Store.set_def, this]; omega
      · rw [hg']
        by_cases e : (s.cpu c).id + 2 = (s.cpu k).l "cur"
        · simp [Store.set_def, e]
        · simp [Store.set_def, e]
      · rw [hg']; simp [Store.set_def]; exact (h.ini c).owe1 hr
    refine upd_all ?_ (fun c _ => hall c)
    have hk := hall k
    subst hc'
    rcases hpp with e | e <;> subst e <;> simp [IniOK, hp, upd_apply] at hk ⊢ <;> exact hk
  · have hm := (h.drn k).mlt (by omega)
    refine upd_all (by simp [DrnOK, hq']; rw [hc']; simpa [upd_apply] using hm) (fun c _ => ?_)
    exact (h.drn c).frame (fun _ => Or.inl (by rw [hg']; simp [Store.set_def]))
      (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
      (fun _ => by rw [hg']; simp [Store.set_def])

/-! ## Preservation: the steps that move a request -/

/-- The drain's exchange (pcs 33 and 53): the mailbox's whole list
becomes the agent's private chain. -/
theorem Inv.take {s : Sys n} (h : Inv s) (k : Fin n) (p : Nat) (hp : (s.cpu k).pc = p)
    (hpp : p = 33 ∨ p = 53) (c' : Cpu) (g' : Store)
    (hc' : c' = { s.cpu k with pc := p + 1, l := upd (s.cpu k).l "cur" (s.g "head" ((s.cpu k).l "m")) })
    (hg' : g' = s.g.set "head" ((s.cpu k).l "m") 0) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨L, hL⟩ := h.lists
  have hq : dq (s.cpu k) = 33 := by rcases hpp with e | e <;> simp [dq, hp, e]
  have hpc : c'.pc = p + 1 := by rw [hc']
  have hq' : dq c' = 34 := by rcases hpp with e | e <;> simp [dq, hpc, e]
  have hm' : mb c' = mb (s.cpu k) := by rw [hc']; simp [mb, upd_apply]
  have hr0 : droot (s.cpu k) = 0 := by simp [droot, hq]
  have hr' : droot c' = s.g "head" ((s.cpu k).l "m") := by
    have : droot c' = c'.l "cur" := by simp [droot, hq']
    rw [this, hc']; simp [upd_apply]
  have hk0 : L.LD k = [] := by have := hL.chD k; rw [hr0] at this; exact this.zero
  have hmbs : ∀ c, mb (upd s.cpu k c' c) = mb (s.cpu c) := by
    intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same, hm']
    · rw [upd_ne _ _ _ _ hck]
  have hsucc : ∀ m a b, Succ { s with g := g', cpu := upd s.cpu k c' } m a b ↔ Succ s m a b :=
    fun m a b => Succ_congr m a (by rw [hg']; simp [Store.set_def])
      (fun b => by rcases hpp with e | e <;> simp [linkTo, hpc, hp, e]) b
  let L' : Lists n :=
    { LH := fun x => if x = (s.cpu k).l "m" then [] else L.LH x,
      LD := fun c => if c = k then L.LH ((s.cpu k).l "m") else L.LD c }
  have hon : ∀ ρ x, L'.on { s with g := g', cpu := upd s.cpu k c' } ρ x → L.on s ρ x := by
    rintro ρ x (h1 | ⟨c, hc, h1⟩)
    · by_cases hx : x = (s.cpu k).l "m"
      · simp [L', hx] at h1
      · simp only [L', hx, ite_false] at h1; exact Or.inl h1
    · have hc2 : mb (s.cpu c) = x := by rw [← hmbs c]; exact hc
      by_cases hck : c = k
      · subst hck; simp only [L', ite_true] at h1
        have : x = (s.cpu c).l "m" := hc2.symm
        rw [this]; exact Or.inl h1
      · simp only [L', hck, ite_false] at h1; exact Or.inr ⟨c, hc2, h1⟩
  have hH : held { s with g := g', cpu := upd s.cpu k c' } = held s :=
    held_same g' (fun ρ => by simp [hold, hq, hq'])
  refine ⟨ids_upd k c' h.ids (by rw [hc']), ?_, ?_, L', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH]
    have hfr : ∀ c, IniOK g' (held s) (s.cpu c) := fun c =>
      (h.ini c).frame0 (by rw [hg']; simp [Store.set_def]) (fun j _ => by rw [hg']; simp [Store.set_def]) rfl
        (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
        (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
    refine upd_all ?_ (fun c _ => hfr c)
    have hk := hfr k
    subst hc'
    rcases hpp with e | e <;> subst e <;> simp [IniOK, hp, upd_apply] at hk ⊢ <;> exact hk
  · have hm := (h.drn k).mlt (by omega)
    refine upd_all (by simp [DrnOK, hq']; rw [hc']; simpa [upd_apply] using hm) (fun c _ => ?_)
    exact (h.drn c).frame (fun _ => Or.inl (by rw [hg']; simp [Store.set_def]))
      (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
      (fun _ => by rw [hg']; simp [Store.set_def])
  · intro x
    show Chain (Succ _ x) (g' "head" x) (L'.LH x)
    by_cases hx : x = (s.cpu k).l "m"
    · subst hx; simp only [L', ite_true, hg', Store.set_def, and_self]; exact .nil
    · have : g' "head" x = s.g "head" x := by rw [hg']; simp [Store.set_def, hx]
      simp only [L', hx, ite_false, this]
      exact (hL.chH x).congr_on fun a _ b => (hsucc x a b).symm
  · intro c
    show Chain (Succ _ (mb (upd s.cpu k c' c))) (droot (upd s.cpu k c' c)) (L'.LD c)
    rw [hmbs c]
    by_cases hck : c = k
    · subst hck; simp only [L', ite_true, upd_same, hr']
      exact (hL.chH _).congr_on fun a _ b => (hsucc _ a b).symm
    · simp only [L', hck, ite_false, upd_ne _ _ _ _ hck]
      exact (hL.chD c).congr_on fun a _ b => (hsucc _ a b).symm
  · intro x; by_cases hx : x = (s.cpu k).l "m"
    · simp [L', hx]
    · simp only [L', hx, ite_false]; exact hL.nodH x
  · intro c; by_cases hck : c = k
    · simp only [L', hck, ite_true]; exact hL.nodH _
    · simp only [L', hck, ite_false]; exact hL.nodD c
  · intro x c ρ h1 h2 h3
    have h2' : mb (s.cpu c) = x := by rw [← hmbs c]; exact h2
    by_cases hx : x = (s.cpu k).l "m"
    · simp [L', hx] at h1
    · simp only [L', hx, ite_false] at h1
      by_cases hck : c = k
      · subst hck; exact hx h2'.symm
      · simp only [L', hck, ite_false] at h3; exact hL.HD x c ρ h1 h2' h3
  · intro c c2 ρ hne h2 h3 h4
    have h2' : mb (s.cpu c) = mb (s.cpu c2) := by rw [← hmbs c, ← hmbs c2]; exact h2
    by_cases hck : c = k
    · subst hck
      have hck2 : c2 ≠ c := fun e => hne e.symm
      simp only [L', ite_true] at h3
      simp only [L', hck2, ite_false] at h4
      exact hL.HD _ c2 ρ h3 h2'.symm h4
    · simp only [L', hck, ite_false] at h3
      by_cases hck2 : c2 = k
      · subst hck2; simp only [L', ite_true] at h4
        exact hL.HD _ c ρ h4 h2' h3
      · simp only [L', hck2, ite_false] at h4; exact hL.DD c c2 ρ hne h2' h3 h4
  · intro ρ x ho; rw [hg']; simp [Store.set_def]; exact hL.memO ρ x (hon ρ x ho)
  · intro ρ x ho; exact hL.memB ρ x (hon ρ x ho)
  · intro ρ x c ho
    show ¬ prep (upd s.cpu k c' c) ρ x
    by_cases hck : c = k
    · subst hck; simp only [upd_same]
      intro hpr; rcases hpp with e | e <;> simp [prep, hpc, e] at hpr
    · rw [upd_ne _ _ _ _ hck]; exact hL.memP ρ x c (hon ρ x ho)

/-- The handler's run (pcs 43 and 63, the store that stands for it):
the request leaves the private chain, the mailbox owes it nothing
more, and the agent holds it until the acknowledgement. -/
theorem Inv.run {s : Sys n} (h : Inv s) (k : Fin n) (p : Nat) (hp : (s.cpu k).pc = p)
    (hpp : p = 43 ∨ p = 63) (c' : Cpu) (g' : Store)
    (hc' : c' = { s.cpu k with pc := p + 1 })
    (hg' : g' = s.g.set "owe" ((s.cpu k).l "cur" * 4096 + (s.cpu k).l "m") 0) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨L, hL⟩ := h.lists
  have hq : dq (s.cpu k) = 43 := by rcases hpp with e | e <;> simp [dq, hp, e]
  have hpc : c'.pc = p + 1 := by rw [hc']
  have hl : c'.l = (s.cpu k).l := by rw [hc']
  have hq' : dq c' = 44 := by rcases hpp with e | e <;> simp [dq, hpc, e]
  have hm' : mb c' = mb (s.cpu k) := by simp [mb, hl]
  have hd := h.drn k
  have hmlt := hd.mlt (by omega)
  have hcur0 := hd.cur0 (by omega)
  obtain ⟨hnx1, hnx⟩ := hd.nx2 (by omega)
  have hr0 : droot (s.cpu k) = (s.cpu k).l "cur" := by simp [droot, hq]
  have hr' : droot c' = (s.cpu k).l "nxt" := by simp [droot, hq', hl]
  have hch := hL.chD k
  rw [hr0] at hch
  obtain ⟨h', T, hT, hs', hcT⟩ := hch.uncons hcur0
  have hsn : Succ s (mb (s.cpu k)) ((s.cpu k).l "cur") ((s.cpu k).l "nxt") := Or.inl ⟨by rw [mb, hnx]; exact hnx1, hnx⟩
  have he : h' = (s.cpu k).l "nxt" := Succ_functional h hs' hsn
  subst he
  have hnod := hL.nodD k
  rw [hT] at hnod
  have hcurT : (s.cpu k).l "cur" ∉ T := (List.nodup_cons.1 hnod).1
  have honk : L.on s ((s.cpu k).l "cur") ((s.cpu k).l "m") := Or.inr ⟨k, rfl, by rw [hT]; exact List.mem_cons_self⟩
  have howe1 := hL.memO _ _ honk
  obtain ⟨hv2, hvn, _⟩ := hL.memB _ _ honk
  have hmbs : ∀ c, mb (upd s.cpu k c' c) = mb (s.cpu c) := by
    intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same, hm']
    · rw [upd_ne _ _ _ _ hck]
  have hsucc : ∀ m a b, Succ { s with g := g', cpu := upd s.cpu k c' } m a b ↔ Succ s m a b :=
    fun m a b => Succ_congr m a (by rw [hg']; simp [Store.set_def])
      (fun b => by rcases hpp with e | e <;> simp [linkTo, hpc, hp, e]) b
  let L' : Lists n := { LH := L.LH, LD := fun c => if c = k then T else L.LD c }
  have hsub : ∀ c ρ, ρ ∈ L'.LD c → ρ ∈ L.LD c := by
    intro c ρ h1; by_cases hck : c = k
    · subst hck; simp only [L', ite_true] at h1; rw [hT]; exact List.mem_cons_of_mem _ h1
    · simp only [L', hck, ite_false] at h1; exact h1
  have hon : ∀ ρ x, L'.on { s with g := g', cpu := upd s.cpu k c' } ρ x →
      L.on s ρ x ∧ ¬ ρ * 4096 + x = (s.cpu k).l "cur" * 4096 + (s.cpu k).l "m" := by
    intro ρ x ho
    have ho' : L.on s ρ x := by
      rcases ho with h1 | ⟨c, hc, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨c, by rw [← hmbs c]; exact hc, hsub c ρ h1⟩
    refine ⟨ho', fun e => ?_⟩
    have hx := (hL.memB ρ x ho').2.2
    have e1 : ρ = (s.cpu k).l "cur" := by omega
    have e2 : x = (s.cpu k).l "m" := by omega
    subst e1 e2
    rcases ho with h1 | ⟨c, hc, h1⟩
    · exact hL.HD _ k _ h1 rfl (by rw [hT]; exact List.mem_cons_self)
    · have hc2 : mb (s.cpu c) = (s.cpu k).l "m" := by rw [← hmbs c]; exact hc
      by_cases hck : c = k
      · subst hck; simp only [L', ite_true] at h1; exact hcurT h1
      · simp only [L', hck, ite_false] at h1
        exact hL.DD c k _ hck hc2 h1 (by rw [hT]; exact List.mem_cons_self)
  have hH : ∀ ρ, held { s with g := g', cpu := upd s.cpu k c' } ρ
      = held s ρ + (if (s.cpu k).l "cur" = ρ then 1 else 0) := by
    intro ρ
    have := held_upd s k c' g' ρ
    simp only [hold, hq, hq', hl, true_and] at this
    simp at this
    omega
  have hos := owed_set (g := s.g) (ρ := (s.cpu k).l "cur") (j := (s.cpu k).l "m") (x := 0) 4096 hmlt
  simp [howe1] at hos
  rw [← hg'] at hos
  refine ⟨ids_upd k c' h.ids (by rw [hc']), ?_, ?_, L', ?_, ?_, hL.nodH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hall : ∀ c, IniOK g' (held { s with g := g', cpu := upd s.cpu k c' }) (s.cpu c) := by
      intro c
      have hHc := hH ((s.cpu c).id + 2)
      by_cases e : (s.cpu k).l "cur" = (s.cpu c).id + 2
      · rw [e] at hos howe1 hg'
        have hpos := owed_pos (g := s.g) (ρ := (s.cpu c).id + 2) 4096 _ hmlt howe1
        refine (h.ini c).frame ?_ (fun h1 _ => by omega) ?_ (fun j _ hne => ?_) (fun hr => ?_)
          (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
          (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
        · have : g' "done" ((s.cpu c).id + 2) = s.g "done" ((s.cpu c).id + 2) := by rw [hg']; simp [Store.set_def]
          simp [e] at hHc; omega
        · rw [hg']; simp [Store.set_def]
        · rw [hg', Store.set_def]; split
          · omega
          · exact hne
        · have hic := h.ini c
          have := hic.onl (by omega); have := hic.tlt (by omega)
          have hrc := hic.self (by omega)
          have hx : ¬ (s.cpu c).l "t" = (s.cpu k).l "m" := fun ex =>
            hL.memP _ _ c honk ⟨by omega, by omega, by omega, ex⟩
          have := hic.owe1 hr
          rw [hg']; simp [Store.set_def, hx]; exact this
      · have hx : ∀ j, j < 4096 →
            ¬ ((s.cpu c).id + 2) * 4096 + j = (s.cpu k).l "cur" * 4096 + (s.cpu k).l "m" := fun j hj => by omega
        simp [e] at hHc
        exact (h.ini c).frame0 (by rw [hg']; simp [Store.set_def])
          (fun j hj => by rw [hg']; simp [Store.set_def, hx j hj]) hHc
          (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
          (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
    refine upd_all ?_ (fun c _ => hall c)
    have hk := hall k
    subst hc'
    rcases hpp with e | e <;> subst e <;> simp [IniOK, hp] at hk ⊢ <;> exact hk
  · refine upd_all ?_ (fun c _ => ?_)
    · simp [DrnOK, hq', hl]; exact ⟨hmlt, hv2, hvn⟩
    · exact (h.drn c).frame (fun _ => Or.inl (by rw [hg']; simp [Store.set_def]))
        (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
        (fun _ => by rw [hg']; simp [Store.set_def])
  · intro x
    show Chain (Succ _ x) (g' "head" x) (L.LH x)
    have : g' "head" x = s.g "head" x := by rw [hg']; simp [Store.set_def]
    rw [this]
    exact (hL.chH x).congr_on fun a _ b => (hsucc x a b).symm
  · intro c
    show Chain (Succ _ (mb (upd s.cpu k c' c))) (droot (upd s.cpu k c' c)) (L'.LD c)
    rw [hmbs c]
    by_cases hck : c = k
    · subst hck; simp only [L', ite_true, upd_same, hr']
      exact hcT.congr_on fun a _ b => (hsucc _ a b).symm
    · simp only [L', hck, ite_false, upd_ne _ _ _ _ hck]
      exact (hL.chD c).congr_on fun a _ b => (hsucc _ a b).symm
  · intro c; by_cases hck : c = k
    · simp only [L', hck, ite_true]; exact (List.nodup_cons.1 hnod).2
    · simp only [L', hck, ite_false]; exact hL.nodD c
  · intro x c ρ h1 h2 h3
    exact hL.HD x c ρ h1 (by rw [← hmbs c]; exact h2) (hsub c ρ h3)
  · intro c c2 ρ hne h2 h3 h4
    exact hL.DD c c2 ρ hne (by rw [← hmbs c, ← hmbs c2]; exact h2) (hsub c ρ h3) (hsub c2 ρ h4)
  · intro ρ x ho
    obtain ⟨ho', hx⟩ := hon ρ x ho
    rw [hg']; simp [Store.set_def, hx]; exact hL.memO ρ x ho'
  · intro ρ x ho; exact hL.memB ρ x (hon ρ x ho).1
  · intro ρ x c ho
    show ¬ prep (upd s.cpu k c' c) ρ x
    by_cases hck : c = k
    · subst hck; simp only [upd_same]
      intro hpr; rcases hpp with e | e <;> simp [prep, hpc, e] at hpr
    · rw [upd_ne _ _ _ _ hck]; exact hL.memP ρ x c (hon ρ x ho).1

/-- The push's exchange (pc 22): the request goes on the mailbox's
list, in front, its successor read through the linker until the link
is written. -/
theorem Inv.push {s : Sys n} (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 22) (c' : Cpu) (g' : Store)
    (hc' : c' = { s.cpu k with pc := 22 + 1, l := upd (s.cpu k).l "old" (s.g "head" ((s.cpu k).l "t")) })
    (hg' : g' = s.g.set "head" ((s.cpu k).l "t") ((s.cpu k).l "r")) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  obtain ⟨L, hL⟩ := h.lists
  have hi := h.ini k
  have hr : (s.cpu k).l "r" = (s.cpu k).id + 2 := hi.self (by omega)
  have ht : (s.cpu k).l "t" < 4096 := by have := hi.onl (by omega); have := hi.tlt (by omega); omega
  have hpend := hi.pend (Or.inl hp)
  have howe1 := hi.owe1 (by omega)
  have hidk := h.ids k
  have hpc : c'.pc = 23 := by rw [hc']
  have hq : dq (s.cpu k) = 0 := by simp [dq, hp]
  have hq' : dq c' = 0 := by simp [dq, hpc]
  have hlr : c'.l "r" = (s.cpu k).id + 2 := by rw [hc']; simp [upd_apply, hr]
  have hlt : c'.l "t" = (s.cpu k).l "t" := by rw [hc']; simp [upd_apply]
  have hlo : c'.l "old" = s.g "head" ((s.cpu k).l "t") := by rw [hc']; simp [upd_apply]
  have hm' : mb c' = mb (s.cpu k) := by rw [hc']; simp [mb, upd_apply]
  have hnon : ¬ L.on s ((s.cpu k).id + 2) ((s.cpu k).l "t") := fun ho =>
    hL.memP _ _ k ho ⟨by omega, by omega, hr, rfl⟩
  have hmbs : ∀ c, mb (upd s.cpu k c' c) = mb (s.cpu c) := by
    intro c; by_cases hck : c = k
    · subst hck; simp only [upd_same, hm']
    · rw [upd_ne _ _ _ _ hck]
  have hroots : ∀ c, droot (upd s.cpu k c' c) = droot (s.cpu c) := by
    intro c; by_cases hck : c = k
    · subst hck; simp [droot, hq, hq']
    · rw [upd_ne _ _ _ _ hck]
  -- the successor of everything already on a mailbox is as it was
  have hsucc : ∀ m a, L.on s a m → ∀ b,
      Succ { s with g := g', cpu := upd s.cpu k c' } m a b ↔ Succ s m a b := by
    intro m a ho b
    refine Succ_congr m a (by rw [hg']; simp [Store.set_def]) (fun b => ?_) b
    simp only [linkTo, hpc, hp, hlr, hlt]
    constructor
    · rintro ⟨_, e1, e2, _⟩; exact absurd (e1 ▸ e2 ▸ ho) hnon
    · intro hc; omega
  -- and the new one's is the old head, through the linker
  have hnew : Succ { s with g := g', cpu := upd s.cpu k c' } ((s.cpu k).l "t") ((s.cpu k).id + 2)
      (s.g "head" ((s.cpu k).l "t")) := by
    refine Or.inr ⟨by show g' "next" _ = 1; rw [hg']; simp [Store.set_def]; exact hpend, k, ?_⟩
    show linkTo (upd s.cpu k c' k) _ _ _
    rw [upd_same]; exact ⟨hpc, hlr, hlt, hlo⟩
  have hold1 : s.g "head" ((s.cpu k).l "t") ≠ 1 := by
    rcases (hL.chH ((s.cpu k).l "t")).head_cases with e | e
    · omega
    · have := (hL.memB _ _ (Or.inl e)).1; omega
  let L' : Lists n :=
    { LH := fun x => if x = (s.cpu k).l "t" then ((s.cpu k).id + 2) :: L.LH x else L.LH x, LD := L.LD }
  have hon : ∀ ρ x, L'.on { s with g := g', cpu := upd s.cpu k c' } ρ x →
      (ρ = (s.cpu k).id + 2 ∧ x = (s.cpu k).l "t") ∨ L.on s ρ x := by
    rintro ρ x (h1 | ⟨c, hc, h1⟩)
    · by_cases hx : x = (s.cpu k).l "t"
      · simp only [L', hx, ite_true, List.mem_cons] at h1
        rcases h1 with h1 | h1
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr (Or.inl (hx ▸ h1))
      · simp only [L', hx, ite_false] at h1; exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨c, by rw [← hmbs c]; exact hc, h1⟩)
  have hH : held { s with g := g', cpu := upd s.cpu k c' } = held s :=
    held_same g' (fun ρ => by simp [hold, hq, hq'])
  refine ⟨ids_upd k c' h.ids (by rw [hc']), ?_, ?_, L', ?_, ?_, ?_, hL.nodD, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH]
    have hfr : ∀ c, IniOK g' (held s) (s.cpu c) := fun c =>
      (h.ini c).frame0 (by rw [hg']; simp [Store.set_def]) (fun j _ => by rw [hg']; simp [Store.set_def]) rfl
        (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
        (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
    refine upd_all ?_ (fun c _ => hfr c)
    have hk := hfr k
    subst hc'
    simp [IniOK, hp, upd_apply] at hk ⊢
    simp_all
  · refine upd_all (by simp [DrnOK, hq']) (fun c _ => ?_)
    exact (h.drn c).frame (fun _ => Or.inl (by rw [hg']; simp [Store.set_def]))
      (fun _ => by rw [hg']; simp [Store.set_def]) (fun _ => by rw [hg']; simp [Store.set_def])
      (fun _ => by rw [hg']; simp [Store.set_def])
  · intro x
    show Chain (Succ _ x) (g' "head" x) (L'.LH x)
    by_cases hx : x = (s.cpu k).l "t"
    · subst hx
      have : g' "head" ((s.cpu k).l "t") = (s.cpu k).id + 2 := by rw [hg']; simp [Store.set_def, hr]
      simp only [L', ite_true, this]
      refine Chain.cons (by omega) hnew ?_
      exact (hL.chH _).congr_on fun a ha b => (hsucc _ a (Or.inl ha) b).symm
    · have : g' "head" x = s.g "head" x := by rw [hg']; simp [Store.set_def, hx]
      simp only [L', hx, ite_false, this]
      exact (hL.chH x).congr_on fun a ha b => (hsucc x a (Or.inl ha) b).symm
  · intro c
    show Chain (Succ _ (mb (upd s.cpu k c' c))) (droot (upd s.cpu k c' c)) (L.LD c)
    rw [hmbs c, hroots c]
    exact (hL.chD c).congr_on fun a ha b => (hsucc _ a (Or.inr ⟨c, rfl, ha⟩) b).symm
  · intro x; by_cases hx : x = (s.cpu k).l "t"
    · simp only [L', hx, ite_true]
      exact List.nodup_cons.2 ⟨fun hm => hnon (Or.inl hm), hL.nodH _⟩
    · simp only [L', hx, ite_false]; exact hL.nodH x
  · intro x c ρ h1 h2 h3
    have h2' : mb (s.cpu c) = x := by rw [← hmbs c]; exact h2
    by_cases hx : x = (s.cpu k).l "t"
    · simp only [L', hx, ite_true, List.mem_cons] at h1
      rcases h1 with h1 | h1
      · exact hnon (Or.inr ⟨c, by rw [h2', hx], h1 ▸ h3⟩)
      · exact hL.HD _ c ρ h1 (by rw [h2', hx]) h3
    · simp only [L', hx, ite_false] at h1; exact hL.HD x c ρ h1 h2' h3
  · intro c c2 ρ hne h2 h3 h4
    exact hL.DD c c2 ρ hne (by rw [← hmbs c, ← hmbs c2]; exact h2) h3 h4
  · intro ρ x ho
    rcases hon ρ x ho with ⟨e1, e2⟩ | ho'
    · rw [e1, e2, hg']; simp [Store.set_def]; exact howe1
    · rw [hg']; simp [Store.set_def]; exact hL.memO ρ x ho'
  · intro ρ x ho
    rcases hon ρ x ho with ⟨e1, e2⟩ | ho'
    · exact ⟨by omega, by have := k.isLt; omega, by omega⟩
    · exact hL.memB ρ x ho'
  · intro ρ x c ho
    show ¬ prep (upd s.cpu k c' c) ρ x
    by_cases hck : c = k
    · subst hck; simp only [upd_same]
      intro hpr; simp [prep, hpc] at hpr
    · rw [upd_ne _ _ _ _ hck]
      rcases hon ρ x ho with ⟨e1, e2⟩ | ho'
      · intro hpr
        have := (h.ini c).self (by have := hpr.1; have := hpr.2.1; omega)
        have := hpr.2.2.1
        exact ids_ne h hck (by omega)
      · exact hL.memP ρ x c ho'

/-! ## The step theorem -/

set_option hygiene false in
macro "xclose" : tactic => `(tactic|
  first | done | omega | (simp_all; done) | (intros; simp_all; done) | (intros; omega)
        | (simp_all; omega)
        | ((repeat' apply And.intro) <;>
            first | assumption | omega | (simp_all; done) | (intro j hj hj'; exact hfr j (by omega) hj')
                  | (intros; omega) | (intros; simp_all; done) | (exact of_decide_eq_true hc)))

set_option hygiene false in
/-- The rest of a step that writes no shared word, after `step_simp`. -/
macro "xfin " hp:ident : tactic => `(tactic| (
  refine Inv.local h k _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ρ m; first | (simp [prep, $hp:ident, upd_apply]; done) | (simp [prep, $hp:ident, upd_apply, *]; done)
  · intro ρ m b; first | (simp [linkTo, $hp:ident, upd_apply]; done) | (simp [linkTo, $hp:ident, upd_apply, *]; done)
  · first | (simp [droot, dq, $hp:ident, upd_apply]; done) | (simp [droot, dq, $hp:ident, upd_apply, *]; done)
          | (simp [droot, dq, $hp:ident, upd_apply]; omega)
  · first | (simp [mb, droot, dq, $hp:ident, upd_apply]; done) | (simp [mb, droot, dq, $hp:ident, upd_apply, *]; done)
  · intro ρ; first | (simp [hold, dq, $hp:ident, upd_apply]; done) | (simp [hold, dq, $hp:ident, upd_apply, *]; done)
  · have hi := h.ini k
    have hfr := hi.fresh
    try simp [$hp:ident] at hfr
    simp [IniOK, $hp:ident, upd_apply] at hi ⊢ <;> xclose
  · have hd := h.drn k
    simp [DrnOK, dq, $hp:ident, upd_apply] at hd ⊢ <;> xclose))

set_option hygiene false in
macro "xlocal " hp:ident : tactic => `(tactic| (step_simp $hp prog_eq; xfin $hp))

set_option hygiene false in
/-- A branch: both ways. -/
macro "xbranch " hp:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  split <;> rename_i hc <;> (try simp at hc) <;> xfin $hp))

set_option maxHeartbeats 4000000 in
theorem Inv.step (hn : n ≤ 4096) (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) :
    Inv (Model.step prog s k v) := by
  pc_cases (s.cpu k).pc : 68 with hp
  · xlocal hp   -- 0
  · xlocal hp   -- 1
  · xbranch hp   -- 2
  · xlocal hp   -- 3
  · xlocal hp   -- 4
  · xlocal hp   -- 5
  · xlocal hp   -- 6
  · xlocal hp   -- 7
  · step_simp hp prog_eq; exact h.argStore k "op" 8 hp (by simp)   -- 8
  · step_simp hp prog_eq; exact h.argStore k "arg" 9 hp (by simp)   -- 9
  · step_simp hp prog_eq; exact h.argStore k "arg2" 10 hp (by simp)   -- 10
  · step_simp hp prog_eq; exact h.doneInit k hp   -- 11
  · have hfr : ∀ j, 0 ≤ j → j < 4096 → ¬ s.g "owe" (((s.cpu k).id + 2) * 4096 + j) = 1 :=
      fun j _ hj => owed_zero ((h.ini k).clean (by omega)).1 j hj
    xlocal hp   -- 12
  · have hv : (if v < 4097 then v else 0) ≤ 4096 := by split <;> omega
    xlocal hp   -- 13
  · xlocal hp   -- 14
  · xbranch hp   -- 15
  · xlocal hp   -- 16
  · xbranch hp   -- 17
  · step_simp hp prog_eq; exact h.oweSet k hp   -- 18
  · xlocal hp   -- 19
  · xlocal hp   -- 20
  · step_simp hp prog_eq; exact h.pendStore k hp   -- 21
  · step_simp hp prog_eq; exact h.push k hp _ _ rfl rfl   -- 22
  · step_simp hp prog_eq; exact h.linkStore k hp   -- 23
  · xlocal hp   -- 24
  · xlocal hp   -- 25
  · xlocal hp   -- 26
  · xlocal hp   -- 27
  · xlocal hp   -- 28
  · xlocal hp   -- 29
  · xlocal hp   -- 30
  · xbranch hp   -- 31
  · have hidk := h.ids k
    have hlt := k.isLt
    xlocal hp   -- 32
  · step_simp hp prog_eq; exact h.take k 33 hp (Or.inl rfl) _ _ rfl rfl   -- 33
  · xbranch hp   -- 34
  · xlocal hp   -- 35
  · xbranch hp   -- 36
  · xlocal hp   -- 37
  · xlocal hp   -- 38
  · xlocal hp   -- 39
  · xlocal hp   -- 40
  · xlocal hp   -- 41
  · xlocal hp   -- 42
  · step_simp hp prog_eq; exact h.run k 43 hp (Or.inl rfl) _ _ rfl rfl   -- 43
  · step_simp hp prog_eq; exact h.ack k 44 hp (Or.inl rfl) _ _ rfl rfl   -- 44
  · xlocal hp   -- 45
  · xlocal hp   -- 46
  · xlocal hp   -- 47
  · xlocal hp   -- 48
  · xlocal hp   -- 49
  · xlocal hp   -- 50
  · xlocal hp   -- 51
  · have hv : (if v < 4096 then v else 0) < 4096 := by split <;> omega
    xlocal hp   -- 52
  · step_simp hp prog_eq; exact h.take k 53 hp (Or.inr rfl) _ _ rfl rfl   -- 53
  · xbranch hp   -- 54
  · xlocal hp   -- 55
  · xbranch hp   -- 56
  · xlocal hp   -- 57
  · xlocal hp   -- 58
  · xlocal hp   -- 59
  · xlocal hp   -- 60
  · xlocal hp   -- 61
  · xlocal hp   -- 62
  · step_simp hp prog_eq; exact h.run k 63 hp (Or.inr rfl) _ _ rfl rfl   -- 63
  · step_simp hp prog_eq; exact h.ack k 64 hp (Or.inr rfl) _ _ rfl rfl   -- 64
  · xlocal hp   -- 65
  · xlocal hp   -- 66
  · xlocal hp   -- 67
  · step_halted prog prog_eq h (s.cpu k).pc

theorem held_init (n : Nat) (ρ : Nat) : held (init n) ρ = 0 :=
  cpuSum_eq_zero (fun c => by simp [hold, dq, Model.init])

theorem Inv.init (n : Nat) : Inv (init n) := by
  refine ⟨fun c => rfl, fun c => ?_, fun c => ?_, ⟨fun _ => [], fun _ => []⟩, ?_⟩
  · simp [IniOK, held_init]; simp [Model.init, owed_init]
  · simp [DrnOK, dq, Model.init]
  · have hno : ∀ ρ m, ¬ (⟨fun _ => [], fun _ => []⟩ : Lists n).on (Model.init n) ρ m := by
      rintro ρ m (h | ⟨_, _, h⟩) <;> simp at h
    refine ⟨fun m => .nil, fun c => ?_, fun _ => List.nodup_nil, fun _ => List.nodup_nil,
      fun m c ρ h => by simp at h, fun c c' ρ _ _ h => by simp at h,
      fun ρ m h => absurd h (hno ρ m), fun ρ m h => absurd h (hno ρ m), fun ρ m c h => absurd h (hno ρ m)⟩
    have : droot ((Model.init n).cpu c) = 0 := by simp [droot, dq, Model.init]
    rw [this]; exact .nil

/-- The invariant holds in every reachable state, for any number of
agents up to the stride. -/
theorem reach_inv (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (Inv.init n) (fun s i v hs => Inv.step hn s i v hs) h

/-! ## The theorems -/

/-- **A handler runs where a run is owed, and with the request's
arguments.** At the handler's call (pcs 43 and 63) the mailbox owes
this request a run, which the call takes away; the request's initiator
is inside its call, and the three values the drain read are the ones
the initiator was called with. With `push_fresh` and `wait_covers`:
every mailbox counted runs the handler exactly once, before the call
returns. -/
theorem run_owed (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hq : dq (s.cpu c) = 43) :
    s.g "owe" ((s.cpu c).l "cur" * 4096 + (s.cpu c).l "m") = 1 ∧
    ∃ i : Fin n, i.val + 2 = (s.cpu c).l "cur" ∧ 13 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 49 ∧
      (s.cpu c).l "o" = (s.cpu i).l "op" ∧ (s.cpu c).l "a1" = (s.cpu i).l "arg" ∧
      (s.cpu c).l "a2" = (s.cpu i).l "arg2" := by
  have hI := reach_inv hn h
  obtain ⟨L, hL⟩ := hI.lists
  have hd := hI.drn c
  have hr : droot (s.cpu c) = (s.cpu c).l "cur" := by simp [droot, hq]
  have hon := hL.root_on c (by rw [hr]; exact hd.cur0 (by omega))
  rw [hr] at hon
  refine ⟨hL.memO _ _ hon, ?_⟩
  obtain ⟨i, hi, h1, h2, _⟩ := hI.on_live hL hon
  have hii := hI.ini i
  have hid := hI.ids i
  have e : (s.cpu i).id + 2 = (s.cpu c).l "cur" := by omega
  refine ⟨i, hi, h1, h2, ?_, ?_, ?_⟩
  · rw [hd.o (by omega), ← e]; exact hii.op (by omega)
  · rw [hd.a1 (by omega), ← e]; exact hii.arg (by omega)
  · rw [hd.a2 hq, ← e]; exact hii.arg2 (by omega)

/-- **A mailbox is counted once.** Where the initiator counts a
mailbox (pc 18), that mailbox does not owe this request a run. -/
theorem push_fresh (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 18) :
    s.g "owe" ((c.val + 2) * 4096 + (s.cpu c).l "t") ≠ 1 := by
  have hI := reach_inv hn h
  have hi := hI.ini c
  have hfr := hi.fresh (by omega)
  simp only [hp] at hfr
  have := hi.onl (by omega); have := hi.tlt (by omega)
  have := hfr ((s.cpu c).l "t") (by simp) (by omega)
  rw [hI.ids c] at this; exact this

/-- **The request is touched only while its frame is live.** An agent
whose drain holds a request (from the read of its link to the
acknowledgement, pcs 35 to 44 and the stub's 55 to 64) holds the
request of an initiator that is inside its call, between its first
count and the end of its wait. Nothing reads a request after that:
the acknowledgement is the last access. -/
theorem no_use_after_return (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hq : 35 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 44) :
    ∃ i : Fin n, i.val + 2 = (s.cpu c).l "cur" ∧ 13 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 49 := by
  have hI := reach_inv hn h
  by_cases h44 : dq (s.cpu c) = 44
  · obtain ⟨i, hi, h1, h2, _⟩ := hI.hold_live c h44; exact ⟨i, hi, h1, h2⟩
  · obtain ⟨i, hi, h1, h2, _⟩ := hI.cur_live c (by omega); exact ⟨i, hi, h1, h2⟩

/-- **The wait returns after the last run.** An agent outside its call
(at the return, pc 50, in particular) has a request that no mailbox
owes a run and that no drain holds: every handler it asked for has
run and been acknowledged, and no agent will read the request again. -/
theorem wait_covers (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : ¬ (13 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 49)) :
    (∀ m, m < 4096 → s.g "owe" ((c.val + 2) * 4096 + m) ≠ 1) ∧
    (∀ d : Fin n, 35 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 44 → (s.cpu d).l "cur" ≠ c.val + 2) := by
  have hI := reach_inv hn h
  have hcl := (hI.ini c).clean hp
  rw [hI.ids c] at hcl
  refine ⟨fun m hm => owed_zero hcl.1 m hm, fun d hq e => ?_⟩
  obtain ⟨i, hi, h1, h2⟩ := no_use_after_return hn h d hq
  have : i = c := Fin.ext (by omega)
  subst this; exact hp ⟨h1, h2⟩

/-- **The count.** Inside the call, the acknowledgements made, the
mailboxes that owe a run and the agents between a run and its
acknowledgement add up to the pushes counted. -/
theorem count_eq (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : 13 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 49) :
    s.g "done" (c.val + 2) + owed s.g (c.val + 2) 4096 + held s (c.val + 2)
      = (s.cpu c).l "k" + (if (s.cpu c).pc = 19 then 1 else 0) := by
  have hI := reach_inv hn h
  have := (hI.ini c).eqn hp
  rw [hI.ids c] at this; exact this

/-- **A pending link has its linker.** A drain that holds a request
whose link on its mailbox reads pending is waiting for one store: the
request's initiator is at that store (pc 23), inside the window it
masked at pc 20. -/
theorem pending_has_linker (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hq : 35 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 43)
    (hpend : s.g "next" ((s.cpu c).l "cur" * 4096 + (s.cpu c).l "m") = 1) :
    ∃ i : Fin n, i.val + 2 = (s.cpu c).l "cur" ∧ (s.cpu i).pc = 23 ∧
      (s.cpu i).l "r" = (s.cpu c).l "cur" ∧ (s.cpu i).l "t" = (s.cpu c).l "m" ∧ (s.cpu i).l "old" ≠ 1 := by
  have hI := reach_inv hn h
  obtain ⟨L, hL⟩ := hI.lists
  have hr : droot (s.cpu c) = (s.cpu c).l "cur" := by
    have : (34 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 43) ∨ dq (s.cpu c) = 46 := Or.inl (by omega)
    simp [droot, this]
  have hch := hL.chD c
  rw [hr] at hch
  obtain ⟨b, hb⟩ := hch.succ_of_mem (hch.head_mem ((hI.drn c).cur0 hq))
  rcases hb with ⟨hne, _⟩ | ⟨_, i, hi⟩
  · exact absurd hpend hne
  · have hs := (hI.ini i).self (by have := hi.1; omega)
    have hid := hI.ids i
    exact ⟨i, by have := hi.2.1; omega, hi.1, hi.2.1, hi.2.2.1, (hI.ini i).oldne hi.1⟩

/-- info: 'Concurrency.XCall.run_owed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_owed
/-- info: 'Concurrency.XCall.wait_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_covers
/-- info: 'Concurrency.XCall.pending_has_linker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_has_linker

end Concurrency.XCall
