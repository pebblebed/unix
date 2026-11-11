-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall
import model.Wait

/-!
# concurrency/xcall_tso.lean

The cross-call under x86-TSO (PLAN.md, "Memory model", the third
kind of module: a word whose reader waits out one named stale value).
concurrency/xcall.lean proves its theorems under the sequentially
consistent semantics. Its push is the wake list's, per mailbox,

    next[r, t] = PENDING;  old = xchg(head[t], r);  next[r, t] = old;

and model/Wait.lean's theorem covers it as it covers the wake list
(scheduler/wakelist_tso.lean), with the two things the wake list
does not have, which xcall.lean's docstring names.

The stores before the exchange. The arguments, the count's reset,
the ghost `owe` and the pending mark are stored plainly and then
drained by the exchange, a locked instruction, before any agent can
find the request. They lag, as in model/Lag.lean. One load is made
with them pending: with no target in the set the initiator reaches
its wait's first read of the count (30) with the four argument
stores still in its buffer, and may go round into its next call so.
The count is then stable, for no mailbox was counted and no drain
acknowledges; but only then. So the windows are sets of CPU states
(`Wp`, `Kp`): at the pcs between the loop of targets and the wait's
test a lagging store is pending only if `k` is zero, and the stable
set (`Stab`) is the agent's own count while `k` is zero.

The store after the exchange. The link's store (23) is the one
store of the call that no instruction of the call drains: the
initiator sends, goes round to the next target or on to its wait,
and reads the count, with the link in its buffer. That read must not
lag, for the count is not stable once a mailbox is counted. So the
link's store is made early (`Tol`, `tolerant`): the SC state writes
the link when the store is executed, and until its flush memory
reads pending under it, so a drain that loads it has read nothing
(`spin`). `Late` is what holds of a slot while its link is so
pending: its mailbox still owes the run, its initiator is between
the store and the wait's first exchange, and no drain has read the
link (`NoRead`). Every step keeps this but a drain's load of the
slot, the step the simulation does not take while memory reads
pending. And an initiator cannot leave its wait meanwhile: the count
is short of `k` by the run still owed (`tolerant`, `own`, at 31).

One clause more (`owe23`): at the link's store the mailbox owes the
run. xcall.lean's invariant has the `owe` word at the count (19 to
22) but not at 23; it is proved here over that invariant, by the
argument that keeps `Late`.

What is proved, for every TSO-reachable state `T` of up to 4096
agents:

* `xcall_view`: there is an SC-reachable state with `T`'s memory as
  it is when every buffer has drained and with `T`'s agents, but
  that a drain in its spin holding the pending value is there at the
  load. xcall.lean's theorems do not tell the two apart and hold of
  `T.view`: `run_owed_tso`, `push_fresh_tso`,
  `no_use_after_return_tso` (the spin on a link included: the frame
  whose link a drain waits for is live), `wait_covers_tso`,
  `count_eq_tso`, `pending_has_linker_tso`.
* `return_drained`: an initiator at its return that counted a mailbox
  has an empty store buffer. The request is its caller's frame; no
  store to it is pending when the frame goes. This is a theorem of
  TSO alone (under SC there is no buffer), and the reason is the
  protocol's: the acknowledgement that ends the wait is made by a
  drain that has read the link written, in memory.
* `spin_waits_tso`: a link that reads pending in memory has its
  initiator at the store, or is in a store buffer.

What it does not cover: the C11 orders the emitted code uses and the
weaker architectures (PLAN.md, "Memory model"); that a buffer is
flushed in bounded time; the handlers, trusted C; and a stub's
buffer. An agent here has a store buffer of its own, and an
interrupt's stub shares its CPU's with the code under it. That
machine, one buffer a CPU under xcall_irq.lean's discipline, is
concurrency/xcall_tso_irq.lean's, which carries these theorems to it
by model/TSOIrq.lean and assumes nothing of the hardware at an
interrupt (this paragraph once took it from the hardware that an
interrupt's delivery and return drain the buffer; that is retired).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall
open Model Model.Wait

variable {n : Nat}

/-! ## The shape -/

/-- The pcs at which a lagging store may be pending: from the
argument stores to the first exchange, round the loop of targets
while none is counted, through the wait's first test and out, into
the next call; and from a handler's ghost store to its
acknowledgement. -/
def Wp (pc : Nat) : Bool :=
  decide (pc ≤ 22 ∨ (27 ≤ pc ∧ pc ≤ 33) ∨ pc = 43 ∨ pc = 44 ∨ (50 ≤ pc ∧ pc ≤ 53) ∨
    pc = 63 ∨ pc = 64 ∨ pc = 67 ∨ pc = 68)

/-- Of those, the pcs at which a lagging store is pending only if no
mailbox has been counted: `k` is zero. -/
def Kp (pc : Nat) : Bool :=
  decide ((13 ≤ pc ∧ pc ≤ 17) ∨ (27 ≤ pc ∧ pc ≤ 33) ∨ pc = 50)

/-- The early store: the link's. -/
def Tol (pc : Nat) : Bool := decide (pc = 23)

theorem shape : Shape prog (fun pc => Tol pc = true) (Win Wp Kp "k") :=
  Shape.of_check (by decide) (by decide) (by decide)

theorem win_def (c : Cpu) : Win Wp Kp "k" c ↔
    (c.pc ≤ 22 ∨ (27 ≤ c.pc ∧ c.pc ≤ 33) ∨ c.pc = 43 ∨ c.pc = 44 ∨ (50 ≤ c.pc ∧ c.pc ≤ 53) ∨
      c.pc = 63 ∨ c.pc = 64 ∨ c.pc = 67 ∨ c.pc = 68) ∧
    (((13 ≤ c.pc ∧ c.pc ≤ 17) ∨ (27 ≤ c.pc ∧ c.pc ≤ 33) ∨ c.pc = 50) → c.l "k" = 0) := by
  simp only [Win, Wp, Kp, decide_eq_true_eq]

/-! ## The program text -/

/-- The link of the request an agent walks, on the mailbox it drains. -/
def linkRef : Ref := nextOf (.var "cur") (.var "m")

/-- The loads of a link are the drain's four, of `linkRef` into
`nxt`. -/
theorem linkLoads : allPcs prog (fun pc ins => match ins with
    | .load x r => r.name != "next" ||
        ((pc == 35 || pc == 38 || pc == 55 || pc == 58) && x == "nxt" && decide (r = linkRef))
    | _ => true) = true := by decide

/-- The one load inside a window is the wait's first read of the
count. -/
theorem winLoads : allPcs prog (fun pc ins => match ins with
    | .load _ r => !Wp pc || (pc == 30 && decide (r = Ref.at "done" (.var "r")))
    | _ => true) = true := by decide

/-- The writes of a count: its reset and the two acknowledgements. -/
theorem doneWrites : allPcs prog (fun pc ins => match ins.wref? with
    | some r => r.name != "done" || (pc == 11 && decide (r = Ref.at "done" (.var "r"))) ||
        ((pc == 44 || pc == 64) && decide (r = Ref.at "done" (.var "cur")))
    | none => true) = true := by decide

/-- The writes of a link: the push's two stores. -/
theorem nextWrites : allPcs prog (fun pc ins => match ins.wref? with
    | some r => r.name != "next" ||
        ((pc == 21 || pc == 23) && decide (r = nextOf (.var "r") (.var "t")))
    | none => true) = true := by decide

/-- The writes of an `owe` word: the count's ghost store of 1 and the
two handlers' of 0. -/
theorem oweWrites : allPcs prog (fun pc ins => match ins.wref? with
    | some r => r.name != "owe" ||
        (pc == 18 && decide (ins = .store (oweOf (.var "r") (.var "t")) (.lit 1))) ||
        ((pc == 43 || pc == 63) && decide (r = oweOf (.var "cur") (.var "m")))
    | none => true) = true := by decide

/-- The link's store is entered only from the exchange. -/
theorem linkEntry : allPcs prog (fun pc ins =>
    pc == 22 || (ins.nextPcs pc).all fun p => p != 23) = true := by decide

/-- From the link's store to the wait's first exchange a local
instruction stays there, but for the wait's exit. -/
theorem lateRange : allPcs prog (fun pc ins =>
    !(decide (15 ≤ pc) && decide (pc ≤ 33) && pc != 23) || !ins.isLocal ||
      (ins.nextPcs pc).all fun p =>
        (decide (15 ≤ p) && decide (p ≤ 33) && p != 23) || (pc == 31 && p == 50)) = true := by
  decide

/-- A drain's pc, on pcs. -/
def dqp (pc : Nat) : Nat :=
  if 33 ≤ pc ∧ pc ≤ 46 then pc else if 53 ≤ pc ∧ pc ≤ 66 then pc - 20 else 0

theorem dq_dqp (c : Cpu) : dq c = dqp c.pc := rfl

/-- The pcs from a link's read to the handler are entered only from
the pc before, by an instruction that assigns neither `cur` nor `m`. -/
theorem holdEntry : allPcs prog (fun pc ins =>
    ((ins.nextPcs pc).all fun p => !(decide (36 ≤ dqp p) && decide (dqp p ≤ 43))) ||
      (decide (35 ≤ dqp pc) && decide (dqp pc ≤ 42) && ins.def? != some "cur" &&
        ins.def? != some "m")) = true := by decide

/-- A drain's pc, three ways. -/
theorem dq_spec (c : Cpu) :
    (33 ≤ c.pc ∧ c.pc ≤ 46 ∧ dq c = c.pc) ∨ (53 ≤ c.pc ∧ c.pc ≤ 66 ∧ dq c + 20 = c.pc) ∨
    (¬ (33 ≤ c.pc ∧ c.pc ≤ 46) ∧ ¬ (53 ≤ c.pc ∧ c.pc ≤ 66) ∧ dq c = 0) := by
  unfold dq
  split
  · omega
  · split <;> omega

/-- The spin's five instructions, in either copy of the drain. -/
theorem spin_at {b : Nat} (hb : b = 35 ∨ b = 55) :
    prog[b]? = some (.load "nxt" linkRef) ∧
    prog[b + 1]? = some (.br (.eq (.var "nxt") cPEND) (b + 5)) ∧
    prog[b + 2]? = some (.prim "pause") ∧
    prog[b + 3]? = some (.load "nxt" linkRef) ∧
    prog[b + 4]? = some (.jmp (b + 1)) := by
  rcases hb with rfl | rfl <;> (rw [prog_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

@[simp] theorem linkRef_name : linkRef.name = "next" := rfl
@[simp] theorem linkRef_eval (c : Cpu) : linkRef.eval c = c.l "cur" * 4096 + c.l "m" := rfl

theorem cpu_ext {c c' : Cpu} (h1 : c.pc = c'.pc) (h2 : c.id = c'.id) (h3 : ∀ y, c.l y = c'.l y) :
    c = c' := by
  cases c; cases c'
  simp only [Cpu.mk.injEq] at *
  exact ⟨h1, h2, funext h3⟩

/-! ## The spin -/

/-- The loads that wait. -/
def Site (pc : Nat) : Prop := pc = 35 ∨ pc = 38 ∨ pc = 55 ∨ pc = 58

/-- The SC drain `c` against the TSO drain `c'`, `b` the first load of
their copy: `c` at a load of the link and `c'` in the spin with the
pending value, or `c` just past the load and `c'` one jump behind with
the same link. -/
def Sp (c c' : Cpu) : Prop :=
  c'.id = c.id ∧ (∀ y, y ≠ "nxt" → c'.l y = c.l y) ∧
  ∃ b, (b = 35 ∨ b = 55) ∧
    (((c.pc = b ∨ c.pc = b + 3) ∧
        (c'.pc = b + 2 ∨ c'.pc = b + 3 ∨ ((c'.pc = b + 1 ∨ c'.pc = b + 4) ∧ c'.l "nxt" = 1))) ∨
     (c.pc = b + 1 ∧ c'.pc = b + 4 ∧ c'.l "nxt" = c.l "nxt"))

theorem Sp.pc {c c' : Cpu} (h : Sp c c') :
    ∃ b, (b = 35 ∨ b = 55) ∧ b ≤ c.pc ∧ c.pc ≤ b + 3 ∧ b + 1 ≤ c'.pc ∧ c'.pc ≤ b + 4 := by
  obtain ⟨-, -, b, hb, h⟩ := h
  exact ⟨b, hb, by omega⟩

theorem spin : Spin prog PENDING Site Sp where
  stale := by
    intro c x r hins hsite
    have hb : ∃ b, (b = 35 ∨ b = 55) ∧ (c.pc = b ∨ c.pc = b + 3) := by
      unfold Site at hsite
      rcases hsite with h | h | h | h
      · exact ⟨35, Or.inl rfl, Or.inl h⟩
      · exact ⟨35, Or.inl rfl, Or.inr h⟩
      · exact ⟨55, Or.inr rfl, Or.inl h⟩
      · exact ⟨55, Or.inr rfl, Or.inr h⟩
    obtain ⟨b, hb, hc⟩ := hb
    obtain ⟨h0, -, -, h3, -⟩ := spin_at hb
    have hx : x = "nxt" := by
      rcases hc with e | e <;> rw [e] at hins
      · rw [h0] at hins; cases hins; rfl
      · rw [h3] at hins; cases hins; rfl
    subst hx
    refine ⟨rfl, fun y hy => by simp [upd_apply, hy], b, hb, Or.inl ⟨hc, ?_⟩⟩
    rcases hc with e | e
    · exact Or.inr (Or.inr ⟨Or.inl (by simp [e]), by simp [upd_apply, PENDING]⟩)
    · exact Or.inr (Or.inr ⟨Or.inr (by simp [e]), by simp [upd_apply, PENDING]⟩)
  step := by
    intro c c' ins' g u hsp hins
    obtain ⟨hid, hl, b, hb, hpc⟩ := hsp
    obtain ⟨h0, h1, h2, h3, h4⟩ := spin_at hb
    have hcur : c'.l "cur" = c.l "cur" := hl "cur" (by decide)
    have hmm : c'.l "m" = c.l "m" := hl "m" (by decide)
    rcases hpc with ⟨hc, hc'⟩ | ⟨hc, hc', hn⟩
    · rcases hc' with e2 | e3 | ⟨e14, hn⟩
      · -- the pause
        rw [e2, h2] at hins; cases hins
        exact ⟨rfl, Or.inl (Or.inr ⟨hid, fun y hy => by simp [execInstr, hl y hy], b, hb,
          Or.inl ⟨hc, Or.inr (Or.inl (by simp [execInstr, e2]))⟩⟩)⟩
      · -- the second load
        rw [e3, h3] at hins; cases hins
        refine ⟨rfl, ?_⟩
        by_cases hP : g "next" (c.l "cur" * 4096 + c.l "m") = 1
        · refine Or.inl (Or.inr ⟨hid, fun y hy => by simp [execInstr, upd_apply, hy, hl y hy],
            b, hb, Or.inl ⟨hc, Or.inr (Or.inr ⟨Or.inr (by simp [execInstr, e3]), ?_⟩)⟩⟩)
          simp [execInstr, upd_apply, hcur, hmm, hP]
        · refine Or.inr ⟨"nxt", linkRef, "nxt", linkRef, ?_, rfl, rfl,
            by simp [hcur, hmm], by simpa [PENDING] using hP, ?_⟩
          · rcases hc with e | e
            · rw [e]; exact h0
            · rw [e]; exact h3
          · rcases hc with e | e
            · refine Or.inr ⟨hid, fun y hy => by simp [execInstr, upd_apply, hy, hl y hy], b, hb,
                Or.inr ⟨by simp [execInstr, e], by simp [execInstr, e3], ?_⟩⟩
              simp [execInstr, upd_apply, hcur, hmm]
            · refine Or.inl (cpu_ext (by simp [execInstr, e, e3]) (by simp [execInstr, hid])
                (fun y => ?_))
              by_cases hy : y = "nxt"
              · simp [execInstr, upd_apply, hy, hcur, hmm]
              · simp [execInstr, upd_apply, hy, hl y hy]
      · rcases e14 with e1 | e4
        · -- the test, on the pending value: round again
          rw [e1, h1] at hins; cases hins
          refine ⟨rfl, Or.inl (Or.inr ⟨hid, fun y hy => by simp [execInstr, hl y hy], b, hb,
            Or.inl ⟨hc, Or.inl ?_⟩⟩)⟩
          simp [execInstr, Cond.eval, Expr.eval, cPEND, PENDING, hn, e1]
        · -- the jump back
          rw [e4, h4] at hins; cases hins
          exact ⟨rfl, Or.inl (Or.inr ⟨hid, fun y hy => by simp [execInstr, hl y hy], b, hb,
            Or.inl ⟨hc, Or.inr (Or.inr ⟨Or.inl (by simp [execInstr]), by simp [execInstr, hn]⟩)⟩⟩)⟩
    · -- the SC side has read the link: the jump brings the two together
      rw [hc', h4] at hins; cases hins
      refine ⟨rfl, Or.inl (Or.inl (cpu_ext (by simp [execInstr, hc]) (by simp [execInstr, hid])
        (fun y => ?_)))⟩
      by_cases hy : y = "nxt"
      · simp [execInstr, hy, hn]
      · simp [execInstr, hl y hy]

/-! ## One clause more

At the link's store the mailbox owes the request a run: the ghost
store counted it four instructions before, and the only store that
clears the word is a handler's, made by a drain that has read the
link, which here still reads pending. xcall.lean's invariant has the
word at the count (19 to 22) and not at the store; the clause is
proved over that invariant, not added to it. -/

theorem i22 : prog[22]? = some (.xchg "old" (Ref.at "head" (.var "t")) (.var "r")) := by
  rw [prog_eq]; rfl
theorem i23 : prog[23]? = some (.store (nextOf (.var "r") (.var "t")) (.var "old")) := by
  rw [prog_eq]; rfl
theorem i31 : prog[31]? = some (.br (.ne (.var "d") (.var "k")) 50) := by rw [prog_eq]; rfl

@[simp] theorem nextOf_rt_name : (nextOf (.var "r") (.var "t")).name = "next" := rfl
@[simp] theorem nextOf_rt_eval (c : Cpu) :
    (nextOf (.var "r") (.var "t")).eval c = c.l "r" * 4096 + c.l "t" := rfl
@[simp] theorem oweOf_cm_eval (c : Cpu) :
    (oweOf (.var "cur") (.var "m")).eval c = c.l "cur" * 4096 + c.l "m" := rfl
@[simp] theorem oweOf_rt_eval (c : Cpu) :
    (oweOf (.var "r") (.var "t")).eval c = c.l "r" * 4096 + c.l "t" := rfl

/-- What a write of an `owe` word is. -/
theorem owe_write {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hwr : ins.wref? = some r) (hname : r.name = "owe") :
    (pc = 18 ∧ ins = .store (oweOf (.var "r") (.var "t")) (.lit 1)) ∨
    ((pc = 43 ∨ pc = 63) ∧ r = oweOf (.var "cur") (.var "m")) := by
  have := allPcs_at oweWrites hins
  rw [hwr] at this
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact absurd hname h
  · exact Or.inl h
  · exact Or.inr h

theorem owe23 (hn : n ≤ 4096) {s : Sys n} (h : Reach prog (init n) s) :
    ∀ c, (s.cpu c).pc = 23 → s.g "owe" (((s.cpu c).id + 2) * 4096 + (s.cpu c).l "t") = 1 := by
  induction h with
  | refl => intro c hp; simp [init] at hp
  | @next s k u hr ih =>
    intro c hp
    have hI := reach_inv hn hr
    rcases hins : prog[(s.cpu k).pc]? with _ | ins
    · have e : step prog s k u = s := by unfold step; rw [hins]
      rw [e] at hp ⊢; exact ih c hp
    · have hnc := shape.noCtx _ _ hins
      by_cases hck : c = k
      · -- entered from the exchange, where the count's clause has it
        subst hck
        have hpc' := step_pc_mem (prog := prog) s c u hins hnc.1
        have hent := allPcs_at linkEntry hins
        simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at hent
        rcases hent with h22 | hno
        · have hins' := hins
          rw [h22, i22] at hins'; cases hins'
          have hstep := step_exec prog s c u hins hnc.1 hnc.2
          rw [hstep]
          simp [execInstr, Store.set_def, upd_apply]
          exact (hI.ini c).owe1 (by omega)
        · exact absurd hp (hno _ hpc')
      · have hcc : (step prog s k u).cpu c = s.cpu c := step_cpu_ne s k c u hck
        rw [hcc] at hp ⊢
        have h1 := ih c hp
        by_cases hw : ∃ r, ins.wref? = some r ∧ r.name = "owe" ∧
            r.eval (s.cpu k) = ((s.cpu c).id + 2) * 4096 + (s.cpu c).l "t"
        · obtain ⟨r, hwr, hname, hev⟩ := hw
          rcases owe_write hins hwr hname with ⟨-, rfl⟩ | ⟨h4363, rfl⟩
          · rw [step_store s k u hins]
            simp only [Store.set_def, Expr.eval]
            split
            · rfl
            · exact h1
          · -- a handler's clear: it has read its link; ours reads pending
            exfalso
            have hq : dq (s.cpu k) = 43 := by have := dq_spec (s.cpu k); omega
            have h2 := (hI.drn k).nx2 (by omega)
            have h3 := (hI.ini c).pend (Or.inr hp)
            simp only [oweOf_cm_eval] at hev
            rw [hev] at h2; omega
        · rw [step_g_frame prog s k u hins (fun r hwr hh => hw ⟨r, hwr, hh.1.symm, hh.2.symm⟩)]
          exact h1

/-! ## The stable set -/

/-- What an initiator may load with a lagging store pending: its own
request's count, while no mailbox has been counted. -/
def Stab (s : Sys n) (k : Fin n) (w : String) (x : Nat) : Prop :=
  w = "done" ∧ x = (s.cpu k).id + 2 ∧
  ((13 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 49) → (s.cpu k).pc ≤ 31 ∧ (s.cpu k).l "k" = 0)

/-- Name the instruction at a known pc. -/
macro "ins_at " hp:ident hins:ident : tactic =>
  `(tactic| (rw [$hp:ident, prog_eq] at $hins:ident
             simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
               Option.some.injEq] at $hins:ident
             subst $hins:ident))

theorem stable (hn : n ≤ 4096) : Stable (n := n) prog PENDING Site (Win Wp Kp "k") Stab where
  load := by
    intro s hr k x r hins hW
    have hI := reach_inv hn hr
    rw [win_def] at hW
    have := allPcs_at winLoads hins
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, Wp, decide_eq_false_iff_not] at this
    rcases this with h | ⟨h30, rfl⟩
    · exact absurd hW.1 h
    · refine Or.inl ⟨rfl, ?_, fun _ => ⟨by omega, hW.2 (by omega)⟩⟩
      simp only [Ref.eval_at, Expr.eval]
      exact (hI.ini k).self (by omega)
  own := by
    intro s hr k u ins hins hW hdr w x hst
    obtain ⟨rfl, hx, hc⟩ := hst
    have hI := reach_inv hn hr
    have hI' := reach_inv hn (Reach.next k u hr)
    have hid : ((step prog s k u).cpu k).id = (s.cpu k).id := by rw [hI'.ids k, hI.ids k]
    rw [hid] at hx
    refine ⟨rfl, hx, fun hr49 => ?_⟩
    rw [win_def] at hW
    by_cases hK : (13 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 17) ∨ (27 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 31)
    · exact ⟨by omega, hW.2 (by omega)⟩
    · have hnc := shape.noCtx _ _ hins
      have hstep := step_exec prog s k u hins hnc.1 hnc.2
      rw [hstep] at hc
      simp only [upd_same] at hc
      rcases (by omega : (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨ (s.cpu k).pc = 20 ∨
          (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 32 ∨ (s.cpu k).pc = 33 ∨
          (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 44) with hp|hp|hp|hp|hp|hp|hp|hp|hp
      all_goals ins_at hp hins
      all_goals first
        | (simp [Instr.drains] at hdr; done)
        | (simp [execInstr, upd_apply, hp, Expr.eval] at hc; done)
        | (simp [execInstr, upd_apply, hp, Expr.eval] at hc; exact ⟨by omega, hc⟩)
  other := by
    intro s hr k j u hjk w x hst
    unfold Stab at hst ⊢
    rw [step_cpu_ne s k j u hjk]
    exact hst
  apart := by
    intro s hr i j hij ins r hins hwr hst
    obtain ⟨hname, hx, hc⟩ := hst
    have hI := reach_inv hn hr
    have := allPcs_at doneWrites hins
    rw [hwr] at this
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at this
    rcases this with (h | ⟨h11, rfl⟩) | ⟨h44, rfl⟩
    · exact h hname
    · -- another agent's reset is of its own request
      simp only [Ref.eval_at, Expr.eval] at hx
      have := (hI.ini i).self (by omega)
      have := hI.ids i
      have := hI.ids j
      exact hij (Fin.ext (by omega))
    · -- an acknowledgement is of a request with a mailbox counted
      simp only [Ref.eval_at, Expr.eval] at hx
      have hq : dq (s.cpu i) = 44 := by have := dq_spec (s.cpu i); omega
      obtain ⟨i0, hi0, h1, h2, -⟩ := hI.hold_live i hq
      have hij0 : i0 = j := Fin.ext (by have := hI.ids j; omega)
      subst hij0
      obtain ⟨h31, hk0⟩ := hc ⟨h1, h2⟩
      have heq := (hI.ini i0).eqn ⟨h1, h2⟩
      have hge := cpuSum_ge s.cpu (hold ((s.cpu i).l "cur")) i
      have hh : hold ((s.cpu i).l "cur") (s.cpu i) = 1 := by simp [hold, hq]
      have hheld : 1 ≤ held s ((s.cpu i0).id + 2) := by unfold held; rw [← hx]; omega
      by_cases h19 : (s.cpu i0).pc = 19
      · have ho := (hI.ini i0).owe1 (by omega)
        have := (hI.ini i0).onl (by omega)
        have := (hI.ini i0).tlt (by omega)
        have := owed_pos (g := s.g) (ρ := (s.cpu i0).id + 2) 4096 _ (by omega) ho
        simp only [h19, ite_true] at heq; omega
      · simp only [h19, ite_false] at heq; omega

/-! ## The early store -/

/-- No drain has read the link in slot `x`: an agent that holds the
slot's request on the slot's mailbox, past the first load, is in the
spin with the pending value. -/
def NoRead (s : Sys n) (x : Nat) : Prop :=
  ∀ j, 36 ≤ dq (s.cpu j) → dq (s.cpu j) ≤ 43 →
    (s.cpu j).l "cur" * 4096 + (s.cpu j).l "m" = x →
    dq (s.cpu j) ≤ 39 ∧ ((dq (s.cpu j) = 36 ∨ dq (s.cpu j) = 39) → (s.cpu j).l "nxt" = 1)

/-- Agent `i`'s link in slot `x` may be written and not yet in
memory: the slot is one of its request's, its mailbox still owes the
run, the agent is between the link's store and the wait's first
exchange, and no drain has read the link. -/
def Late (s : Sys n) (i : Fin n) (w : String) (x : Nat) : Prop :=
  w = "next" ∧ (∃ t, t < 4096 ∧ x = ((s.cpu i).id + 2) * 4096 + t) ∧ s.g "owe" x = 1 ∧
  (15 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 33 ∧ (s.cpu i).pc ≠ 23) ∧ NoRead s x

theorem tolerant (hn : n ≤ 4096) :
    Tolerant (n := n) prog PENDING Site (fun pc => Tol pc = true) Stab Late where
  pend := by
    intro s hr i r e hins htol
    have hI := reach_inv hn hr
    have h23 : (s.cpu i).pc = 23 := by simpa [Tol] using htol
    rw [h23, i23] at hins; cases hins
    have := (hI.ini i).pend (Or.inr h23)
    rw [← (hI.ini i).self (by omega)] at this
    simpa [PENDING] using this
  enter := by
    intro s hr i r e hins htol u
    have hI := reach_inv hn hr
    have h23 : (s.cpu i).pc = 23 := by simpa [Tol] using htol
    have hins' := hins
    rw [h23, i23] at hins'; cases hins'
    have hr' := (hI.ini i).self (by omega)
    have ht : (s.cpu i).l "t" < 4096 := by
      have := (hI.ini i).onl (by omega); have := (hI.ini i).tlt (by omega); omega
    have hpend := (hI.ini i).pend (Or.inr h23)
    rw [step_store s i u hins]
    refine ⟨rfl, ⟨(s.cpu i).l "t", ht, by simp [upd_same, hr']⟩, ?_, by simp [upd_same, h23], ?_⟩
    · simp only [nextOf_rt_name, nextOf_rt_eval, Store.set_def]
      rw [hr']
      simpa using owe23 hn hr i h23
    · intro j hq1 hq2 hslot
      by_cases hj : j = i
      · subst hj
        simp only [upd_same] at hq1
        have := dq_spec { s.cpu j with pc := (s.cpu j).pc + 1 }
        simp only at this
        omega
      · simp only [upd_ne _ _ _ _ hj, nextOf_rt_eval] at hq1 hq2 hslot ⊢
        rw [hr'] at hslot
        have hd := hI.drn j
        refine ⟨?_, fun h3639 => ?_⟩
        · refine Classical.byContradiction fun hgt => ?_
          have := hd.nx2 (by omega)
          rw [hslot, hpend] at this
          omega
        · rcases hd.nx1 h3639 with h1 | h1
          · exact h1
          · rw [hslot, hpend] at h1; exact h1.symm
  own := by
    intro s hr i u ins hins hl w x hlate
    obtain ⟨rfl, ⟨t, ht, hx⟩, howe, hrange, hnr⟩ := hlate
    have hI := reach_inv hn hr
    have hstep := step_local (prog := prog) s i u hins hl
    have hpc' := exec_pc_mem s.g (s.cpu i) u ins
    have hid' := exec_id s.g (s.cpu i) u ins
    have htab := allPcs_at lateRange hins
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, bne_iff_ne, ne_eq, beq_iff_eq,
      List.all_eq_true, bne_eq_false_iff_eq] at htab
    have hr' : 15 ≤ (execInstr s.g (s.cpu i) u ins).2.pc ∧
        (execInstr s.g (s.cpu i) u ins).2.pc ≤ 33 ∧ (execInstr s.g (s.cpu i) u ins).2.pc ≠ 23 := by
      rcases htab with (h | h) | h
      · omega
      · rw [hl] at h; cases h
      · rcases h _ hpc' with h | ⟨h31, h50⟩
        · exact ⟨h.1.1, h.1.2, h.2⟩
        · -- the wait's exit: not while a mailbox owes a run
          exfalso
          have hins' := hins
          rw [h31, i31] at hins'; cases hins'
          have hd := (hI.ini i).dle (Or.inl h31)
          have heq := (hI.ini i).eqn (by omega)
          simp [h31] at heq
          have hpos := owed_pos (g := s.g) (ρ := (s.cpu i).id + 2) 4096 t ht
            (by rw [← hx]; exact howe)
          by_cases hdk : (s.cpu i).l "d" = (s.cpu i).l "k"
          · omega
          · simp [execInstr, Cond.eval, Expr.eval, h31, hdk] at h50
    rw [hstep]
    refine ⟨rfl, ⟨t, ht, by simp only [upd_same]; rw [hid']; exact hx⟩, howe,
      by simpa only [upd_same] using hr', ?_⟩
    intro j hq1 hq2 hslot
    by_cases hj : j = i
    · subst hj
      simp only [upd_same] at hq1
      have := dq_spec (execInstr s.g (s.cpu j) u ins).2
      omega
    · simp only [upd_ne _ _ _ _ hj] at hq1 hq2 hslot ⊢
      exact hnr j hq1 hq2 hslot
  other := by
    intro s hr i j u hji w x hlate hnl
    obtain ⟨rfl, ⟨t, ht, hx⟩, howe, hrange, hnr⟩ := hlate
    have hci : (step prog s j u).cpu i = s.cpu i := step_cpu_ne s j i u (Ne.symm hji)
    rcases hins : prog[(s.cpu j).pc]? with _ | ins
    · have e : step prog s j u = s := by unfold step; rw [hins]
      rw [e]; exact ⟨rfl, ⟨t, ht, hx⟩, howe, hrange, hnr⟩
    · have hnc := shape.noCtx _ _ hins
      have hstep := step_exec prog s j u hins hnc.1 hnc.2
      refine ⟨rfl, ⟨t, ht, by rw [hci]; exact hx⟩, ?_, by rw [hci]; exact hrange, ?_⟩
      · -- the mailbox still owes the run
        by_cases hw : ∃ r, ins.wref? = some r ∧ r.name = "owe" ∧ r.eval (s.cpu j) = x
        · obtain ⟨r, hwr, hname, hev⟩ := hw
          rcases owe_write hins hwr hname with ⟨-, rfl⟩ | ⟨h4363, rfl⟩
          · rw [step_store s j u hins]
            simp only [Store.set_def, Expr.eval]
            split
            · rfl
            · exact howe
          · exfalso
            have hq : dq (s.cpu j) = 43 := by have := dq_spec (s.cpu j); omega
            have := (hnr j (by omega) (by omega) (by simpa using hev)).1
            omega
        · rw [step_g_frame prog s j u hins (fun r hwr hh => hw ⟨r, hwr, hh.1.symm, hh.2.symm⟩)]
          exact howe
      · -- no drain has read the link
        intro j' hq1 hq2 hslot
        by_cases hj' : j' = j
        · subst hj'
          have hpc' := exec_pc_mem s.g (s.cpu j') u ins
          rw [hstep] at hq1 hq2 hslot ⊢
          simp only [upd_same] at hq1 hq2 hslot ⊢
          have htab := allPcs_at holdEntry hins
          simp only [Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
            ne_eq] at htab
          rcases htab with h | ⟨⟨⟨h35, h42⟩, hdc⟩, hdm⟩
          · have := h _ hpc'
            rw [dq_dqp] at hq1 hq2
            omega
          · rw [← dq_dqp] at h35 h42
            have hcur := exec_keeps s.g (s.cpu j') u hdc
            have hm := exec_keeps s.g (s.cpu j') u hdm
            rw [hcur, hm] at hslot
            have hb : ∃ b, (b = 35 ∨ b = 55) ∧ (s.cpu j').pc + 35 = b + dq (s.cpu j') := by
              rcases dq_spec (s.cpu j') with h | h | h
              · exact ⟨35, Or.inl rfl, by omega⟩
              · exact ⟨55, Or.inr rfl, by omega⟩
              · omega
            obtain ⟨b, hb, hpcb⟩ := hb
            obtain ⟨h0, h1, h2, h3, h4⟩ := spin_at hb
            have hold := hnr j'
            rcases (by omega : dq (s.cpu j') = 35 ∨ dq (s.cpu j') = 36 ∨ dq (s.cpu j') = 37 ∨
                dq (s.cpu j') = 38 ∨ dq (s.cpu j') = 39 ∨
                (40 ≤ dq (s.cpu j') ∧ dq (s.cpu j') ≤ 42)) with hd|hd|hd|hd|hd|hd
            · -- the first load: of the late word, which this step is not
              exfalso
              have hpb : (s.cpu j').pc = b := by omega
              exact hnl "nxt" linkRef (by rw [hpb]; exact h0) ⟨rfl, hslot⟩
            · -- the test: on the pending value
              have hpb : (s.cpu j').pc = b + 1 := by omega
              have hn1 := (hold (by omega) (by omega) hslot).2 (Or.inl hd)
              have hins' := hins
              rw [hpb, h1] at hins'; cases hins'
              have hp' : (execInstr s.g (s.cpu j') u (.br (.eq (.var "nxt") cPEND) (b + 5))).2.pc
                  = b + 2 := by
                simp [execInstr, Cond.eval, Expr.eval, cPEND, PENDING, hn1, hpb]
              have := dq_spec (execInstr s.g (s.cpu j') u (.br (.eq (.var "nxt") cPEND) (b + 5))).2
              rw [hp'] at this
              exact ⟨by omega, fun h => by omega⟩
            · -- the pause
              have hpb : (s.cpu j').pc = b + 2 := by omega
              have hins' := hins
              rw [hpb, h2] at hins'; cases hins'
              have hp' : (execInstr s.g (s.cpu j') u (.prim "pause")).2.pc = b + 3 := by
                simp [execInstr, hpb]
              have := dq_spec (execInstr s.g (s.cpu j') u (.prim "pause")).2
              rw [hp'] at this
              exact ⟨by omega, fun h => by omega⟩
            · -- the second load: the same
              exfalso
              have hpb : (s.cpu j').pc = b + 3 := by omega
              exact hnl "nxt" linkRef (by rw [hpb]; exact h3) ⟨rfl, hslot⟩
            · -- the jump back, still with the pending value
              have hpb : (s.cpu j').pc = b + 4 := by omega
              have hn1 := (hold (by omega) (by omega) hslot).2 (Or.inr hd)
              have hins' := hins
              rw [hpb, h4] at hins'; cases hins'
              have hp' : (execInstr s.g (s.cpu j') u (.jmp (b + 1))).2.pc = b + 1 := by
                simp [execInstr]
              have := dq_spec (execInstr s.g (s.cpu j') u (.jmp (b + 1))).2
              rw [hp'] at this
              exact ⟨by omega, fun _ => by simpa [execInstr] using hn1⟩
            · -- past the spin: it had read the link
              have := (hold (by omega) (by omega) hslot).1
              omega
        · have hcj : (step prog s j u).cpu j' = s.cpu j' := step_cpu_ne s j j' u hj'
          rw [hcj] at hq1 hq2 hslot ⊢
          exact hnr j' hq1 hq2 hslot
  apart := by
    intro s hr i j hij ins r hins hwr hlate
    obtain ⟨hname, ⟨t, ht, hx⟩, -⟩ := hlate
    have hI := reach_inv hn hr
    have := allPcs_at nextWrites hins
    rw [hwr] at this
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at this
    rcases this with h | ⟨hp, rfl⟩
    · exact h hname
    · -- another agent's link is in a slot of its own request
      simp only [nextOf_rt_eval] at hx
      have hs := (hI.ini j).self (by omega)
      have := (hI.ini j).onl (by omega)
      have := (hI.ini j).tlt (by omega)
      have := hI.ids i
      have := hI.ids j
      exact hij (Fin.ext (by omega))
  site := by
    intro s hr i j hij y r hins hlate
    have := allPcs_at linkLoads hins
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at this
    rcases this with h | h
    · exact absurd hlate.1 h
    · have := h.1.1
      unfold Site
      omega
  stab := by
    intro s hr i j hij w x hlate hst
    have h1 := hlate.1
    have h2 := hst.1
    rw [h1] at h2
    exact absurd h2 (by decide)

/-! ## The theorems -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable state with its
memory as drained and its agents, up to the spin. -/
theorem xcall_view (hn : n ≤ 4096) (h : ReachT prog (initT n) T) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = T.view.g ∧ ∀ c, Rel Sp (s.cpu c) (T.cpu c) := by
  obtain ⟨s, hr, hg, -, hc⟩ := wait_view shape spin (stable hn) (tolerant hn) h
  exact ⟨s, hr, hg, hc⟩

/-- The spin keeps every local but `nxt`. -/
theorem rel_l {c c' : Cpu} (h : Rel Sp c c') {y : String} (hy : y ≠ "nxt") : c'.l y = c.l y := by
  rcases h with rfl | h
  · rfl
  · exact h.2.1 y hy

/-- And moves the pc only inside one copy of the spin. -/
theorem rel_pc {c c' : Cpu} (h : Rel Sp c c') :
    c = c' ∨ ∃ b, (b = 35 ∨ b = 55) ∧ b ≤ c.pc ∧ c.pc ≤ b + 3 ∧ b + 1 ≤ c'.pc ∧ c'.pc ≤ b + 4 := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr h.pc

/-- Outside the spin the two are one. -/
theorem rel_eq {c c' : Cpu} (h : Rel Sp c c') (hd : ¬ (36 ≤ dq c' ∧ dq c' ≤ 39)) : c = c' := by
  rcases rel_pc h with e | ⟨b, hb, h1⟩
  · exact e
  · have := dq_spec c'; omega

/-- A drain that holds a request does so on both sides. -/
theorem rel_dq {c c' : Cpu} (h : Rel Sp c c') :
    dq c = dq c' ∨ (35 ≤ dq c ∧ dq c ≤ 38 ∧ 36 ≤ dq c' ∧ dq c' ≤ 39) := by
  rcases rel_pc h with rfl | ⟨b, hb, h1⟩
  · exact Or.inl rfl
  · have := dq_spec c; have := dq_spec c'; omega

/-- An initiator is inside its call on both sides. -/
theorem rel_call {c c' : Cpu} (h : Rel Sp c c') :
    (13 ≤ c'.pc ∧ c'.pc ≤ 49) ↔ (13 ≤ c.pc ∧ c.pc ≤ 49) := by
  rcases rel_pc h with rfl | ⟨b, hb, h1⟩
  · exact Iff.rfl
  · omega

/-- A handler runs where a run is owed, and with the request's
arguments, under TSO. -/
theorem run_owed_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hq : dq (T.cpu c) = 43) :
    T.view.g "owe" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1 ∧
    ∃ i : Fin n, i.val + 2 = (T.cpu c).l "cur" ∧ 13 ≤ (T.cpu i).pc ∧ (T.cpu i).pc ≤ 49 ∧
      (T.cpu c).l "o" = (T.cpu i).l "op" ∧ (T.cpu c).l "a1" = (T.cpu i).l "arg" ∧
      (T.cpu c).l "a2" = (T.cpu i).l "arg2" := by
  obtain ⟨s, hr, hg, hc⟩ := xcall_view hn h
  have hsc : s.cpu c = T.cpu c := rel_eq (hc c) (by omega)
  obtain ⟨h1, i, hi, h2, h3, h4, h5, h6⟩ := run_owed hn hr c (by rw [hsc]; exact hq)
  rw [hsc, hg] at h1
  rw [hsc] at hi h4 h5 h6
  have hcall := (rel_call (hc i)).2 ⟨h2, h3⟩
  exact ⟨h1, i, hi, hcall.1, hcall.2, by rw [rel_l (hc i) (by decide)]; exact h4,
    by rw [rel_l (hc i) (by decide)]; exact h5, by rw [rel_l (hc i) (by decide)]; exact h6⟩

/-- A mailbox is counted once, under TSO. -/
theorem push_fresh_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 18) :
    T.view.g "owe" ((c.val + 2) * 4096 + (T.cpu c).l "t") ≠ 1 := by
  obtain ⟨s, hr, hg, hc⟩ := xcall_view hn h
  have hsc : s.cpu c = T.cpu c := rel_eq (hc c) (by have := dq_spec (T.cpu c); omega)
  have := push_fresh hn hr c (by rw [hsc]; exact hp)
  rw [hsc, hg] at this
  exact this

/-- The request is touched only while its frame is live, under TSO:
an agent whose drain holds a request, the spin on its link included,
holds the request of an initiator that is inside its call. -/
theorem no_use_after_return_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hq : 35 ≤ dq (T.cpu c) ∧ dq (T.cpu c) ≤ 44) :
    ∃ i : Fin n, i.val + 2 = (T.cpu c).l "cur" ∧ 13 ≤ (T.cpu i).pc ∧ (T.cpu i).pc ≤ 49 := by
  obtain ⟨s, hr, hg, hc⟩ := xcall_view hn h
  obtain ⟨i, hi, h1, h2⟩ := no_use_after_return hn hr c (by
    have := rel_dq (hc c); omega)
  have hcall := (rel_call (hc i)).2 ⟨h1, h2⟩
  exact ⟨i, by rw [rel_l (hc c) (by decide)]; exact hi, hcall.1, hcall.2⟩

/-- The wait returns after the last run, under TSO. -/
theorem wait_covers_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : ¬ (13 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 49)) :
    (∀ m, m < 4096 → T.view.g "owe" ((c.val + 2) * 4096 + m) ≠ 1) ∧
    (∀ d : Fin n, 35 ≤ dq (T.cpu d) ∧ dq (T.cpu d) ≤ 44 → (T.cpu d).l "cur" ≠ c.val + 2) := by
  obtain ⟨s, hr, hg, hc⟩ := xcall_view hn h
  obtain ⟨h1, h2⟩ := wait_covers hn hr c (fun hh => hp ((rel_call (hc c)).2 hh))
  rw [hg] at h1
  refine ⟨h1, fun d hq => ?_⟩
  rw [rel_l (hc d) (by decide)]
  exact h2 d (by have := rel_dq (hc d); omega)

/-- The spin holds no request between its handler and its
acknowledgement. -/
theorem rel_hold {c c' : Cpu} (h : Rel Sp c c') (ρ : Nat) : hold ρ c' = hold ρ c := by
  rcases rel_pc h with rfl | ⟨b, hb, h1⟩
  · rfl
  · have h1 : dq c ≠ 44 := by have := dq_spec c; omega
    have h2 : dq c' ≠ 44 := by have := dq_spec c'; omega
    simp [hold, h1, h2]

/-- The count, under TSO. -/
theorem count_eq_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : 13 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 49) :
    T.view.g "done" (c.val + 2) + owed T.view.g (c.val + 2) 4096 + held T.view (c.val + 2)
      = (T.cpu c).l "k" + (if (T.cpu c).pc = 19 then 1 else 0) := by
  obtain ⟨s, hr, hg, hc⟩ := xcall_view hn h
  have h1 := count_eq hn hr c ((rel_call (hc c)).1 hp)
  have hh : held T.view (c.val + 2) = held s (c.val + 2) :=
    cpuSum_congr (fun d => rel_hold (hc d) _)
  rw [hh, ← hg, h1, rel_l (hc c) (by decide)]
  rcases rel_pc (hc c) with e | ⟨b, hb, h2⟩
  · rw [e]
  · have e1 : (s.cpu c).pc ≠ 19 := by omega
    have e2 : (T.cpu c).pc ≠ 19 := by omega
    simp [e1, e2]

/-- A link that reads pending once the buffers have drained has its
linker, under TSO. -/
theorem pending_has_linker_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hq : 35 ≤ dq (T.cpu c) ∧ dq (T.cpu c) ≤ 43)
    (hpend : T.view.g "next" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1) :
    ∃ i : Fin n, i.val + 2 = (T.cpu c).l "cur" ∧ (T.cpu i).pc = 23 ∧
      (T.cpu i).l "r" = (T.cpu c).l "cur" ∧ (T.cpu i).l "t" = (T.cpu c).l "m" ∧
      (T.cpu i).l "old" ≠ 1 := by
  obtain ⟨s, hr, hg, hc⟩ := xcall_view hn h
  have hcur := rel_l (hc c) (y := "cur") (by decide)
  have hm := rel_l (hc c) (y := "m") (by decide)
  obtain ⟨i, hi, h23, h2, h3, h4⟩ := pending_has_linker hn hr c
    (by have := rel_dq (hc c); omega) (by rw [hg, ← hcur, ← hm]; exact hpend)
  have hsi : s.cpu i = T.cpu i := by
    rcases rel_pc (hc i) with e | ⟨b, hb, h5⟩
    · exact e
    · omega
  rw [hsi] at h23 h2 h3 h4
  exact ⟨i, by rw [hcur]; exact hi, h23, by rw [hcur]; exact h2, by rw [hm]; exact h3, h4⟩

/-- What a drain's spin waits for under TSO: a link that reads
pending in memory has its initiator at the store, or the store is in
a buffer. -/
theorem spin_waits_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hq : 35 ≤ dq (T.cpu c) ∧ dq (T.cpu c) ≤ 43)
    (hpend : T.g "next" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1) :
    (∃ i : Fin n, i.val + 2 = (T.cpu c).l "cur" ∧ (T.cpu i).pc = 23 ∧
      (T.cpu i).l "r" = (T.cpu c).l "cur" ∧ (T.cpu i).l "t" = (T.cpu c).l "m") ∨
    (∃ d, ∃ e ∈ T.buf d, e.1 = "next" ∧ e.2.1 = (T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") := by
  by_cases hv : T.view.g "next" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1
  · obtain ⟨i, h1, h2, h3, h4, -⟩ := pending_has_linker_tso hn h c hq hv
    exact Or.inl ⟨i, h1, h2, h3, h4⟩
  · refine Or.inr (Classical.byContradiction fun hno => hv ?_)
    rw [SysT.view_g, drainAll_at _ _ _ _ (fun j e he hh => hno ⟨j, e, he, hh⟩)]
    exact hpend

/-- **The frame holds no buffered store at the return.** An initiator
at its return (pc 50) that counted a mailbox has an empty buffer: the
link's store, the one store of the call after its last exchange, is
in memory. The wait ends on the last acknowledgement, and that was
made by a drain that had read the link written. (With no mailbox
counted the request was never published, and its four argument words
may be pending still: no agent reads them, `wait_covers_tso`.) -/
theorem return_drained (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 50) (hk : (T.cpu c).l "k" ≠ 0) : T.buf c = [] := by
  obtain ⟨s, ah, lag, hs⟩ := wait_tso shape spin (stable hn) (tolerant hn) h
  have hnsp : ∀ m, Rel Sp m (T.cpu c) → m = T.cpu c :=
    fun m hm => rel_eq hm (by have := dq_spec (T.cpu c); omega)
  have hlag : lag c = [] := by
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨m, hrel, hW, -⟩ := hs.lag_W shape c hne
    rw [hnsp m hrel, win_def] at hW
    exact hk (hW.2 (by omega))
  have hah : ah c = none := by
    rcases hah : ah c with _ | e
    · rfl
    · exfalso
      have hl := hs.late c e hah
      obtain ⟨m, hrel, hlg⟩ := hs.cpu c
      rcases hlg with ⟨-, hc⟩ | ⟨hne, -⟩
      · have := hl.2.2.2.1
        rw [hc, hnsp m hrel] at this
        omega
      · exact hne hlag
  rw [hs.buf c, hah, hlag]
  rfl

end tso

/-- info: 'Concurrency.XCall.xcall_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xcall_view

/-- info: 'Concurrency.XCall.run_owed_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_owed_tso

/-- info: 'Concurrency.XCall.wait_covers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_covers_tso

/-- info: 'Concurrency.XCall.pending_has_linker_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_has_linker_tso

/-- info: 'Concurrency.XCall.return_drained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms return_drained

end Concurrency.XCall
