-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Count
import model.Refine
import concurrency.xcall

/-!
# concurrency/xcall2.lean

The cross-call with its wait's poll masked: the second family of the
cross-call (PLAN.md, "Cross-calls, realised", the owner's decision of
2026-11-12; "In flight", row C2, grain C2.2). concurrency/xcall.lean is
the first family and is untouched; nothing is emitted from this one
until grain C2.6.

The program is xcall.lean's with two instructions more, both in the
drain an initiator runs while it waits for its acknowledgements:
`.prim "intr_off"` after the assignment of `m`, before the exchange
that takes the chain off the mailbox, and `.prim "intr_on"` where the
drain's loop leaves with `cur` empty, before the wait's pause. So the
whole chain the exchange took is walked with interrupts masked, and a
request off a mailbox is always in the hands of code that moves (a
stub, which runs to its end, or a masked thread level). The stub's
drain (the test's other arm) is unchanged. The masking is a `prim`
here and a set of pcs in the interrupt discipline (grain C2.3,
concurrency/xcall2_irq.lean); the two agree: pcs 34 to 48 here, from
the exchange to the `intr_on`.

The wait's drain is now its own body, `poll`, under the call text
`xcall_poll()`: the C function whose body it is will be printed by
grain C2.6 (`intr_off` and `intr_on` print as `was = intr_disable()`
and `intr_set(was)`). The stub's body, `xcall_drain()`, is xcall.lean's
`drain` and does not change.

## The table of pcs, xcall.lean's to this program's

    xcall.lean      here        what
    0 .. 32         same        to the assignment of `m`
    —               33          `intr_off`                (new)
    33 .. 46        + 1         the masked drain: 34 .. 47
    —               48          `intr_on`                 (new)
    47 .. 67        + 2         the wait's pause on, and the stub's
                                drain 54 .. 69

`old2new` is the map and `fresh` the two new pcs (`fresh_is`,
`old2new_mono`). The pcs the theorems name, here: the call 13 to 51
(was 13 to 49), the count's pc 19 and the count 18, the link's store
23, the return 52 (was 50); a drain's pcs read through `dq`, the
wait's copy 34 to 47 and the stub's 55 to 68 read as 34 to 47 (were
33 to 46 and 53 to 66): the walk 36 to 45 (was 35 to 44), the
handler's call 44 (was 43), the acknowledgement 45 (was 44).

## How the theorems are proved

The two new instructions write nothing, so a clause that held between
two old pcs holds at the new one between them. That is a stutter
refinement (model/Refine.lean, HACKING.md's recipe 9): with every word
and every local kept and `new2old` the pc map, `simOK` checks by
`decide` that each instruction of this program is xcall.lean's at its
mapped pc or one of the two primitives, which stutter. `Reach_refines`
then maps every state this program reaches to one xcall.lean's
reaches with the same store and locals and the pc mapped (`reach_old`),
and each theorem of xcall.lean is read back here under its name with
its pcs moved by the table: `run_owed`, `push_fresh`,
`no_use_after_return`, `wait_covers`, `count_eq`,
`pending_has_linker`. Their statements are xcall.lean's; nothing was
weakened. What the masking adds (that a held request's holder moves)
is not a safety fact and is grain C2.3's.

Assumptions beyond the model: xcall.lean's, unchanged (one request
per agent, no handler issues a cross-call, `smp_online()` and the set
as `choose`s, no wrap, SC here; the TSO form is grain C2.5's).
-/

set_option warningAsError true

namespace Concurrency.XCall2
open Model
open Concurrency.XCall (seqs v drainOn headOf nextOf oweOf doneOf opOf argOf arg2Of cNONE cPEND STRIDE owed)

/-! ## The program -/

/-- `xcall_poll()`: the drain a waiting initiator runs, masked from
before its exchange to the end of the chain it took. -/
def poll : Stmt := seqs [.assign "m" .cpu, .prim "intr_off", drainOn, .prim "intr_on"]

/-- `xcall_issue(r, op, arg, arg2, cpus)`: xcall.lean's, with the
wait's drain `poll`. -/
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
      .call "xcall_poll()" poll,
      .prim "pause",
      .load "d" (doneOf (v "r"))]),
    .prim "preempt_enable"]

/-- What every agent runs: xcall.lean's test with this `issue`. -/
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

/-- The program as a literal, so pcs can be named. -/
def progL : List Instr :=
    [
      .br .tt 70,   -- 0
      .choose "do" (.lit 2),   -- 1
      .br (.eq (.var "do") (.lit 0)) 54,   -- 2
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
      .br (.ne (.var "d") (.var "k")) 52,   -- 31
      .assign "m" .cpu,   -- 32
      .prim "intr_off",   -- 33
      .xchg "cur" (Ref.at "head" (.var "m")) (.sym "XCALL_NONE" 0),   -- 34
      .br (.ne (.var "cur") (.sym "XCALL_NONE" 0)) 48,   -- 35
      .load "nxt" (Ref.at "next" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))),   -- 36
      .br (.eq (.var "nxt") (.sym "XCALL_LINK_PENDING" 1)) 41,   -- 37
      .prim "pause",   -- 38
      .load "nxt" (Ref.at "next" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))),   -- 39
      .jmp 37,   -- 40
      .load "o" (Ref.at "op" (.var "cur")),   -- 41
      .load "a1" (Ref.at "arg" (.var "cur")),   -- 42
      .load "a2" (Ref.at "arg2" (.var "cur")),   -- 43
      .store (Ref.at "owe" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))) (.lit 0),   -- 44
      .fetchAdd "_" (Ref.at "done" (.var "cur")) (.lit 1),   -- 45
      .assign "cur" (.var "nxt"),   -- 46
      .jmp 35,   -- 47
      .prim "intr_on",   -- 48
      .prim "pause",   -- 49
      .load "d" (Ref.at "done" (.var "r")),   -- 50
      .jmp 31,   -- 51
      .prim "preempt_enable",   -- 52
      .jmp 69,   -- 53
      .choose "m" (.lit 4096),   -- 54
      .xchg "cur" (Ref.at "head" (.var "m")) (.sym "XCALL_NONE" 0),   -- 55
      .br (.ne (.var "cur") (.sym "XCALL_NONE" 0)) 69,   -- 56
      .load "nxt" (Ref.at "next" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))),   -- 57
      .br (.eq (.var "nxt") (.sym "XCALL_LINK_PENDING" 1)) 62,   -- 58
      .prim "pause",   -- 59
      .load "nxt" (Ref.at "next" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))),   -- 60
      .jmp 58,   -- 61
      .load "o" (Ref.at "op" (.var "cur")),   -- 62
      .load "a1" (Ref.at "arg" (.var "cur")),   -- 63
      .load "a2" (Ref.at "arg2" (.var "cur")),   -- 64
      .store (Ref.at "owe" (.add (.mul (.var "cur") (.sym "XCALL_STRIDE" 4096)) (.var "m"))) (.lit 0),   -- 65
      .fetchAdd "_" (Ref.at "done" (.var "cur")) (.lit 1),   -- 66
      .assign "cur" (.var "nxt"),   -- 67
      .jmp 56,   -- 68
      .jmp 0   -- 69
    ]

set_option maxRecDepth 8000 in
/-- The flat form (70 instructions). -/
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 8000 in
theorem prog_length : prog.length = 70 := by decide

/-! ## The table of pcs -/

/-- Where xcall.lean's pc `p` is in this program. -/
def old2new (p : Nat) : Nat := if p ≤ 32 then p else if p ≤ 46 then p + 1 else p + 2

/-- The two instructions this program has and xcall.lean's has not:
`intr_off` and `intr_on` of the wait's poll. -/
def fresh : List Nat := [33, 48]

/-- Where this program's pc `p` is in xcall.lean's: an instruction of
xcall.lean's at its own pc; `intr_off` at the exchange it precedes,
`intr_on` at the pause it precedes. -/
def new2old (p : Nat) : Nat := if p ≤ 33 then p else if p ≤ 47 then p - 1 else if p = 48 then 47 else p - 2

/-- The rest of this program is `fresh`: a pc is `old2new` of one of
xcall.lean's, or new, and not both. -/
theorem fresh_is : ∀ p, p < 70 → (p ∈ fresh ↔ ∀ o, o < 68 → old2new o ≠ p) := by decide +kernel

/-- The map keeps order, so a range of xcall.lean's pcs is a range
here. -/
theorem old2new_mono : ∀ p, p < 67 → old2new p < old2new (p + 1) := by decide +kernel

theorem new2old_old2new : ∀ p, new2old (old2new p) = p := by
  intro p; simp only [old2new, new2old]; (repeat' split) <;> omega

set_option maxRecDepth 8000 in
/-- Every instruction of xcall.lean's is here at `old2new`, its jump
targets moved by the map. -/
theorem table : ∀ p, p < 68 →
    (prog[old2new p]?).map (fun i => match i with
      | .br c t => Instr.br c (new2old t) | .jmp t => .jmp (new2old t) | i => i) = XCall.prog[p]? := by
  rw [prog_eq, XCall.prog_eq]; decide +kernel

set_option maxRecDepth 8000 in
/-- The fresh instructions are the two primitives. -/
theorem fresh_are : prog[33]? = some (.prim "intr_off") ∧ prog[48]? = some (.prim "intr_on") := by
  rw [prog_eq]; decide

/-! ## The refinement -/

/-- Everything kept; the pc map is `new2old`. -/
def rmap : RMap := { keepW := fun _ => true, keepL := fun _ => true, φ := new2old }

set_option maxRecDepth 8000 in
theorem sim : simOK rmap prog XCall.prog = true := by
  rw [prog_eq, XCall.prog_eq]; decide +kernel

set_option maxRecDepth 8000 in
theorem resp : respects rmap XCall.prog = true := by
  rw [XCall.prog_eq]; decide +kernel

/-- An agent of this program seen as one of xcall.lean's. -/
def absC (c : Cpu) : Cpu := { c with pc := new2old c.pc }

/-- **Every state this program reaches is one xcall.lean's reaches**,
with the same store and the same locals, each pc mapped by `new2old`. -/
theorem reach_old {s : Sys n} (h : Reach prog (init n) s) :
    ∃ s', Reach XCall.prog (init n) s' ∧ s'.g = s.g ∧ ∀ c, s'.cpu c = absC (s.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap resp sim rfl h
  refine ⟨s', hr, ?_, fun c => ?_⟩
  · funext w i; exact (refines_word rmap he (w := w) rfl i).symm
  · have e := congrArg (fun t => t.cpu c) he
    simp only [RMap.absS, RMap.projS, RMap.abs, RMap.proj, rmap] at e
    cases e' : s'.cpu c
    rw [e'] at e
    simp only [Cpu.mk.injEq] at e
    simp only [absC]
    obtain ⟨e1, e2, e3⟩ := e
    rw [Cpu.mk.injEq]
    refine ⟨e1.symm, e2.symm, funext fun x => ?_⟩
    have := congrFun e3 x
    simp only [RMap.locals, ite_true] at this
    exact this.symm

/-! ## Roles, read here -/

/-- A drain's pc, the stub's copy (55..68) read as the waiting
initiator's (34..47); 0 outside both. -/
def dq (c : Cpu) : Nat :=
  if 34 ≤ c.pc ∧ c.pc ≤ 47 then c.pc else if 55 ≤ c.pc ∧ c.pc ≤ 68 then c.pc - 21 else 0

theorem dq_abs (c : Cpu) (h : 34 ≤ dq c) : XCall.dq (absC c) + 1 = dq c := by
  revert h; simp only [dq, XCall.dq, absC, new2old]; (repeat' split) <;> omega

theorem dq_abs' (c : Cpu) : XCall.dq (absC c) = 44 ↔ dq c = 45 := by
  simp only [dq, XCall.dq, absC, new2old]; (repeat' split) <;> omega

/-- 1 when the agent has run `ρ`'s handler and not yet acknowledged. -/
def hold (ρ : Nat) (c : Cpu) : Nat := if dq c = 45 ∧ c.l "cur" = ρ then 1 else 0
/-- How many agents are between `ρ`'s handler and its acknowledgement. -/
def held (s : Sys n) (ρ : Nat) : Nat := cpuSum s.cpu (hold ρ)

theorem inside_iff (p : Nat) : (13 ≤ new2old p ∧ new2old p ≤ 49) ↔ (13 ≤ p ∧ p ≤ 51) := by
  simp only [new2old]; (repeat' split) <;> omega

theorem new2old_eq (p q : Nat) (hq : q ≤ 32) : new2old p = q ↔ p = q := by
  simp only [new2old]; (repeat' split) <;> omega

theorem held_old {s : Sys n} {s' : Sys n} (hc : ∀ c, s'.cpu c = absC (s.cpu c)) (ρ : Nat) :
    XCall.held s' ρ = held s ρ := by
  unfold XCall.held held cpuSum; congr 1
  refine List.map_congr_left (fun c _ => ?_)
  simp only [XCall.hold, hold, hc, dq_abs']; rfl

/-! ## The theorems, xcall.lean's under their names -/

/-- **A handler runs where a run is owed, and with the request's
arguments** (xcall.lean, `run_owed`). At the handler's call (pcs 44
and 65) the mailbox owes this request a run; the request's initiator
is inside its call, and the three values the drain read are the ones
the initiator was called with. -/
theorem run_owed (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hq : dq (s.cpu c) = 44) :
    s.g "owe" ((s.cpu c).l "cur" * 4096 + (s.cpu c).l "m") = 1 ∧
    ∃ i : Fin n, i.val + 2 = (s.cpu c).l "cur" ∧ 13 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 51 ∧
      (s.cpu c).l "o" = (s.cpu i).l "op" ∧ (s.cpu c).l "a1" = (s.cpu i).l "arg" ∧
      (s.cpu c).l "a2" = (s.cpu i).l "arg2" := by
  obtain ⟨s', hr, hg, hc⟩ := reach_old h
  have hq' : XCall.dq (s'.cpu c) = 43 := by
    have := dq_abs (s.cpu c) (by omega); rw [hc]; omega
  obtain ⟨ho, i, e, h1, h2, a, b, d⟩ := XCall.run_owed hn hr c hq'
  simp only [hc, hg, absC] at ho e h1 h2 a b d
  have hin := (inside_iff (s.cpu i).pc).1 ⟨h1, h2⟩
  exact ⟨ho, i, e, hin.1, hin.2, a, b, d⟩

/-- **A mailbox is counted once** (xcall.lean, `push_fresh`). Where the
initiator counts a mailbox (pc 18), that mailbox does not owe this
request a run. -/
theorem push_fresh (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 18) :
    s.g "owe" ((c.val + 2) * 4096 + (s.cpu c).l "t") ≠ 1 := by
  obtain ⟨s', hr, hg, hc⟩ := reach_old h
  have := XCall.push_fresh hn hr c (by rw [hc]; simp only [absC]; exact (new2old_eq _ 18 (by omega)).2 hp)
  simpa only [hc, hg, absC] using this

/-- **The request is touched only while its frame is live**
(xcall.lean, `no_use_after_return`). An agent whose drain holds a
request (from the read of its link to the acknowledgement, pcs 36 to
45 and the stub's 57 to 66) holds the request of an initiator that is
inside its call, between its first count and the end of its wait. -/
theorem no_use_after_return (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hq : 36 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 45) :
    ∃ i : Fin n, i.val + 2 = (s.cpu c).l "cur" ∧ 13 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 51 := by
  obtain ⟨s', hr, _, hc⟩ := reach_old h
  have hq' : 35 ≤ XCall.dq (s'.cpu c) ∧ XCall.dq (s'.cpu c) ≤ 44 := by
    have := dq_abs (s.cpu c) (by omega); rw [hc]; omega
  obtain ⟨i, e, h1, h2⟩ := XCall.no_use_after_return hn hr c hq'
  simp only [hc, absC] at e h1 h2
  have hin := (inside_iff (s.cpu i).pc).1 ⟨h1, h2⟩
  exact ⟨i, e, hin.1, hin.2⟩

/-- **The wait returns after the last run** (xcall.lean,
`wait_covers`). An agent outside its call (at the return, pc 52, in
particular) has a request that no mailbox owes a run and that no drain
holds. -/
theorem wait_covers (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : ¬ (13 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 51)) :
    (∀ m, m < 4096 → s.g "owe" ((c.val + 2) * 4096 + m) ≠ 1) ∧
    (∀ d : Fin n, 36 ≤ dq (s.cpu d) ∧ dq (s.cpu d) ≤ 45 → (s.cpu d).l "cur" ≠ c.val + 2) := by
  obtain ⟨s', hr, hg, hc⟩ := reach_old h
  have hp' : ¬ (13 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 49) := by
    rw [hc]; simp only [absC]; rw [inside_iff]; exact hp
  obtain ⟨h1, h2⟩ := XCall.wait_covers hn hr c hp'
  refine ⟨fun m hm => by rw [← hg]; exact h1 m hm, fun d hq => ?_⟩
  have hq' : 35 ≤ XCall.dq (s'.cpu d) ∧ XCall.dq (s'.cpu d) ≤ 44 := by
    have := dq_abs (s.cpu d) (by omega); rw [hc]; omega
  have := h2 d hq'
  simpa only [hc, absC] using this

/-- **The count** (xcall.lean, `count_eq`). Inside the call, the
acknowledgements made, the mailboxes that owe a run and the agents
between a run and its acknowledgement add up to the pushes counted. -/
theorem count_eq (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hp : 13 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 51) :
    s.g "done" (c.val + 2) + owed s.g (c.val + 2) 4096 + held s (c.val + 2)
      = (s.cpu c).l "k" + (if (s.cpu c).pc = 19 then 1 else 0) := by
  obtain ⟨s', hr, hg, hc⟩ := reach_old h
  have hp' : 13 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 49 := by
    rw [hc]; simp only [absC]; rw [inside_iff]; exact hp
  have := XCall.count_eq hn hr c hp'
  rw [held_old hc, hg, hc] at this
  simp only [absC, new2old_eq _ 19 (by omega)] at this
  exact this

/-- **A pending link has its linker** (xcall.lean,
`pending_has_linker`). A drain that holds a request whose link on its
mailbox reads pending is waiting for one store: the request's
initiator is at that store (pc 23), inside the window it masked at pc
20. -/
theorem pending_has_linker (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hq : 36 ≤ dq (s.cpu c) ∧ dq (s.cpu c) ≤ 44)
    (hpend : s.g "next" ((s.cpu c).l "cur" * 4096 + (s.cpu c).l "m") = 1) :
    ∃ i : Fin n, i.val + 2 = (s.cpu c).l "cur" ∧ (s.cpu i).pc = 23 ∧
      (s.cpu i).l "r" = (s.cpu c).l "cur" ∧ (s.cpu i).l "t" = (s.cpu c).l "m" ∧ (s.cpu i).l "old" ≠ 1 := by
  obtain ⟨s', hr, hg, hc⟩ := reach_old h
  have hq' : 35 ≤ XCall.dq (s'.cpu c) ∧ XCall.dq (s'.cpu c) ≤ 43 := by
    have := dq_abs (s.cpu c) (by omega); rw [hc]; omega
  obtain ⟨i, e, h1, h2, h3, h4⟩ := XCall.pending_has_linker hn hr c hq'
    (by rw [hg, hc]; simpa only [absC] using hpend)
  simp only [hc, absC] at e h1 h2 h3 h4
  exact ⟨i, e, (new2old_eq _ 23 (by omega)).1 h1, h2, h3, h4⟩

/-- info: 'Concurrency.XCall2.run_owed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_owed
/-- info: 'Concurrency.XCall2.wait_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_covers
/-- info: 'Concurrency.XCall2.pending_has_linker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_has_linker

end Concurrency.XCall2
