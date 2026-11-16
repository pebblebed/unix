-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_view

/-!
# concurrency/lendlock_view_step.lean

Every state concurrency/lendlock.lean's listing reaches, on at most
four CPUs, is seen as a state concurrency/turnstile2.lean's program
reaches with two agents to a CPU (`vinv_reach`; PLAN.md, "G8b",
(i)). The relation is concurrency/lendlock_view.lean's; this module
is its step theorem. concurrency/lendlock_lists.lean has what
follows of the listing.

By the kernel, of 298 of the 351 instructions (HACKING.md, "Slow
step theorems"):

* `tblS`, 197: no step of that program (`sOK`, `Rel.stut`). The
  lock's words, the record's, the counts, the walk's reads.
* `tblA`, 67: the thread's agent executes turnstile2.lean's
  instruction at `phiA` of the pc, and that instruction is this
  one with `ts` for `tq` and `w` for `wk`, its targets mapped
  (`aTab`, `Rel.matchA`). The enqueue, the pop, the swap, the count.
* `tblM`, 34: the same of the second agent, with `t` for `o` and
  `l` for `l2` (`mTab`, `Rel.matchM`). The move.

By name, 53 (`hPcs`, `hand_step`), a dozen lines each over
`CpuRel.stepA`, `stepM` or `restut`, which ask of a case only the
locals it brings into the relation:

* the chain locks' instructions, whose words are at another index
  (that program's chain of lock `l` is `l + 1`: `chain_succ`);
* `state` and `current`, `ts` read at a thread (the relation is of
  the real threads: `popped_real`, `agent_real`), `blk`;
* where the agent takes several steps for one, each a lemma of
  turnstile2.lean's program alone: `t2_enter` (the test chooses
  its lock and names its chain where this listing draws a ticket),
  `t2_toBlock`, `t2_toWake`, `t2_toMove`, `t2_bail` (from the
  section's top; the last where this listing lets a chain go
  having queued nobody: the second compare-and-swap won, a hop's
  count or level refused), `t2_level`, `t2_awake`, `t2_out`,
  `t2_prologue` (the second agent's, at this listing's pc 3);
* RUNNABLE (348, 349), which that program does not have;
* five steps of the walk at which the second agent's pc turns on
  whether the walk stands at the walker's own lock.

One fact is kept beside the relation (`OnK`, `onK_step`): what the
walk read of where its thread sleeps, under the hop's chain, is
still so when the move begins (184). The move is turnstile2.lean's
only for a thread asleep on the lock, and that program reads the
word when it chooses the thread; here the choice is three
instructions after the read. It is the one place where the two
programs' orders differ, and the proof is the chain's: the thread's
own block would have found the word 0 (`Inv.on_zero`), a waker
holds the chain the walker holds.

The first invariant gained twelve clauses for this
(concurrency/lendlock_inv.lean: the levels below NPRIO, an `on`
word a lock or none, the lock the walk stands at a lock), which
bound the choices the agents are given.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model

variable {n : Nat}

/-- turnstile2.lean's listing, as a term the kernel reads. -/
def t2L : { L : List Instr // Concurrency.Turnstile2.prog = L } :=
  ⟨_, Concurrency.Turnstile2.prog_eq⟩

/-- The instruction is one the thread's agent makes its own, and
turnstile2.lean's instruction at the agent's pc is its renaming. -/
def aTab (p : Nat) (ins : Instr) : Bool :=
  aOK p ins && (t2L.1[phiA p]? == some (rnI ρa phiA ins))

def mTab (p : Nat) (ins : Instr) : Bool :=
  mOK p ins && (t2L.1[phiM0 p]? == some (rnI ρm phiM0 ins))

def aPcs : List Nat :=
  [26, 27, 29, 34, 35, 38, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
   221, 223, 244, 245, 247, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272,
   273, 274, 275, 276, 277, 278, 280, 281, 282, 283, 284, 285, 286, 288, 289, 290, 291, 292, 293,
   294, 296, 297, 298, 299, 300]

def mPcs : List Nat :=
  [91, 92, 163, 164, 172, 173, 175, 180, 181, 187, 188, 189, 190, 191, 192, 194, 195, 196, 197,
   198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212]

def hPcs : List Nat :=
  [0, 1, 2, 3, 23, 24, 25, 28, 32, 33, 37, 62, 65, 81, 82, 88, 89, 90, 94, 160, 161, 162, 169,
   170, 171, 174, 178, 179, 182, 184, 186, 213, 216, 217, 218, 219, 220, 222, 224, 241, 242, 243,
   246, 248, 279, 287, 295, 335, 336, 343, 344, 348, 349]

set_option maxRecDepth 100000 in
theorem tblS : allPcs progL.1 351
    (fun p => aPcs.contains p || mPcs.contains p || hPcs.contains p) sOK = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tblA : allPcs progL.1 351 (fun p => !aPcs.contains p) aTab = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tblM : allPcs progL.1 351 (fun p => !mPcs.contains p) mTab = true := by
  decide +kernel

/-! ## One CPU's step, of the two systems -/

theorem upd_aI {s2 : Sys (n + n)} (k : Fin n) (a' : Cpu) :
    upd s2.cpu (aI k) a' (aI k) = a' ∧ upd s2.cpu (aI k) a' (mI k) = s2.cpu (mI k) ∧
    ∀ j, j ≠ k → upd s2.cpu (aI k) a' (aI j) = s2.cpu (aI j) ∧
      upd s2.cpu (aI k) a' (mI j) = s2.cpu (mI j) :=
  ⟨upd_same _ _ _, upd_ne _ _ _ _ (Ne.symm (aI_ne_mI k k)), fun j hj =>
    ⟨upd_ne _ _ _ _ (fun e => hj (aI_inj e)), upd_ne _ _ _ _ (Ne.symm (aI_ne_mI k j))⟩⟩

theorem upd_mI {s2 : Sys (n + n)} (k : Fin n) (m' : Cpu) :
    upd s2.cpu (mI k) m' (mI k) = m' ∧ upd s2.cpu (mI k) m' (aI k) = s2.cpu (aI k) ∧
    ∀ j, j ≠ k → upd s2.cpu (mI k) m' (aI j) = s2.cpu (aI j) ∧
      upd s2.cpu (mI k) m' (mI j) = s2.cpu (mI j) :=
  ⟨upd_same _ _ _, upd_ne _ _ _ _ (aI_ne_mI k k), fun j hj =>
    ⟨upd_ne _ _ _ _ (aI_ne_mI j k), upd_ne _ _ _ _ (fun e => hj (mI_inj e))⟩⟩

/-- The relation after a step of CPU `k` alone, from its parts. -/
theorem Rel.mk' {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) {g' g2' : Store}
    {c' : Cpu} {cpu2' : Fin (n + n) → Cpu} {ctx ctx2 : Nat → Ctxt}
    (hm : MemRel n g' g2') (hc : CpuRel n c' (cpu2' (aI k)) (cpu2' (mI k)))
    (ho : ∀ j, j ≠ k → cpu2' (aI j) = s2.cpu (aI j) ∧ cpu2' (mI j) = s2.cpu (mI j)) :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      { g := g2', cpu := cpu2', ctx := ctx2 } where
  mem := hm
  cpu j := by
    show CpuRel n (upd s.cpu k c' j) (cpu2' (aI j)) (cpu2' (mI j))
    by_cases e : j = k
    · subst e; rw [upd_same]; exact hc
    · rw [upd_ne _ _ _ _ e, (ho j e).1, (ho j e).2]; exact h.cpu j

theorem rnI_plain {ρ : String → String} {φ : Nat → Nat} {ins : Instr} (h : ins.plain = true) :
    (rnI ρ φ ins).plain = true := by
  cases ins <;> first | rfl | exact h

theorem ρa_fix {y z : String} (h1 : z ≠ "ts") (h2 : z ≠ "w") (e : ρa y = z) : y = z := by
  unfold ρa at e
  split at e
  · exact absurd e.symm h1
  · split at e
    · exact absurd e.symm h2
    · exact e

theorem ρm_fix {y z : String} (h1 : z ≠ "ts") (h2 : z ≠ "t") (h3 : z ≠ "l") (e : ρm y = z) :
    y = z := by
  unfold ρm at e
  split at e
  · exact absurd e.symm h1
  · split at e
    · exact absurd e.symm h2
    · split at e
      · exact absurd e.symm h3
      · exact e

theorem phiM_eq {c : Cpu} (h : ¬ hopOldP c.pc) : phiM c = phiM0 c.pc := by
  unfold phiM; simp only [eq_false h, false_and, ↓reduceIte]

/-- A step of the listing that is no step of turnstile2.lean's
program. -/
theorem Rel.stut {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) {k : Fin n} {v : Nat}
    {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins) (hk : sOK (s.cpu k).pc ins = true) :
    Rel (step prog s k v) s2 := by
  have hpl : ins.plain = true := by
    simp only [sOK, Bool.and_eq_true] at hk; exact hk.1.1
  rw [step_plain hi hpl]
  obtain ⟨hm, hc⟩ := exec_stut (v := v) h.mem (h.cpu k) hk
  exact h.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hm hc (fun j _ => ⟨rfl, rfl⟩)

/-- A step of the listing that is a step of the thread's agent. -/
theorem Rel.matchA {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) {k : Fin n} {v v2 : Nat}
    {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (hk : aTab (s.cpu k).pc ins = true) :
    Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (aI k) v2) := by
  simp only [aTab, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hk, h2⟩ := hk
  have hC := h.cpu k
  have h2' : Concurrency.Turnstile2.prog[(s2.cpu (aI k)).pc]? = some (rnI ρa phiA ins) := by
    rw [hC.apc, t2L.2]; exact h2
  rw [step_plain hi hpl, step_plain h2' (rnI_plain hpl)]
  simp only [aOK, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨ho, hp⟩, hq⟩ := hk
  have E := exec_match (v := v) (v2 := v2) h.mem hC.la (fun _ => hC.aid) hC.apc ho hp
    (fun q hq' => (hq q hq').1.1.1.1.1)
  obtain ⟨⟨⟨⟨⟨_, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  obtain ⟨u1, u2, u3⟩ := upd_aI (s2 := s2) k (execInstr s2.g (s2.cpu (aI k)) v2 (rnI ρa phiA ins)).2
  refine h.mk' k E.mem ?_ u3
  rw [u1, u2]
  have hfr : ∀ z, z ≠ "ts" → z ≠ "w" → ins.def? ≠ some z →
      (execInstr s2.g (s2.cpu (aI k)) v2 (rnI ρa phiA ins)).2.l z = (s2.cpu (aI k)).l z :=
    fun z h1 h2 hz => E.fr z (fun e => by
      cases hd : ins.def? with
      | none => rw [hd] at e; simp at e
      | some y =>
        rw [hd] at e hz
        simp only [Option.map_some, Option.some.injEq] at e
        exact hz (by rw [ρa_fix h1 h2 e]))
  exact {
    aid := E.id.trans (hC.aid.trans hid.symm)
    mid := by rw [hC.mid, hid]
    apc := E.pc
    mpc := by rw [hC.mpc, phiM_stable q2 hl]
    la := E.lrel
    lm := hC.lm.frame q3 hl
    ab := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound q4 hh
      rw [hfr "b" (by decide) (by decide) (a2 "b" (by simp)), hC.ab a1,
        hl "l" (a2 "l" (by simp))]
    mb := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound q5 hh
      rw [hC.mb a1, hl "l2" (a2 "l2" (by simp))]
    mx := fun hh hne => by
      obtain ⟨a1, a2, a3⟩ := hopOld_stable q2 hl hh
      rw [a2, a3] at hne
      rw [hC.mx a1 hne, a2]
    st2 := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound (R := rg 220 223) q6 (by simpa [rg] using hh)
      rw [hfr "st2" (by decide) (by decide) (a2 "st2" (by simp)),
        hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))] }

/-- A step of the listing that is a step of the second agent. -/
theorem Rel.matchM {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) {k : Fin n} {v v2 : Nat}
    {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (hk : mTab (s.cpu k).pc ins = true) :
    Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (mI k) v2) := by
  simp only [mTab, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hk, h2⟩ := hk
  have hC := h.cpu k
  simp only [mOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hk
  obtain ⟨⟨⟨ho, hp⟩, hno⟩, hq⟩ := hk
  have hnp : ¬ hopOldP (s.cpu k).pc := fun e => by
    rw [hopOldB_true.2 e] at hno; exact absurd hno (by simp)
  have hmpc : (s2.cpu (mI k)).pc = phiM0 (s.cpu k).pc := by rw [hC.mpc, phiM_eq hnp]
  have h2' : Concurrency.Turnstile2.prog[(s2.cpu (mI k)).pc]? = some (rnI ρm phiM0 ins) := by
    rw [hmpc, t2L.2]; exact h2
  rw [step_plain hi hpl, step_plain h2' (rnI_plain hpl)]
  have E := exec_match (cpu := false) (v := v) (v2 := v2) h.mem hC.lm (fun e => by cases e) hmpc
    ho hp (fun q hq' => (hq q hq').1.1.1.1.1.2)
  obtain ⟨⟨⟨⟨⟨⟨q0, _⟩, q1⟩, q3⟩, q4⟩, q5⟩, q6⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hnq : ¬ hopOldP (execInstr s.g (s.cpu k) v ins).2.pc := fun e => by
    rw [hopOldB_true.2 e] at q0; exact absurd q0 (by simp)
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  obtain ⟨u1, u2, u3⟩ := upd_mI (s2 := s2) k (execInstr s2.g (s2.cpu (mI k)) v2
      (rnI ρm phiM0 ins)).2
  refine h.mk' k E.mem ?_ u3
  rw [u1, u2]
  rw [beq_iff_eq] at q1
  have hfr : ∀ z, z ≠ "ts" → z ≠ "t" → z ≠ "l" → ins.def? ≠ some z →
      (execInstr s2.g (s2.cpu (mI k)) v2 (rnI ρm phiM0 ins)).2.l z = (s2.cpu (mI k)).l z :=
    fun z h1 h2 h3 hz => E.fr z (fun e => by
      cases hd : ins.def? with
      | none => rw [hd] at e; simp at e
      | some y =>
        rw [hd] at e hz
        simp only [Option.map_some, Option.some.injEq] at e
        exact hz (by rw [ρm_fix h1 h2 h3 e]))
  exact {
    aid := hC.aid.trans hid.symm
    mid := by rw [E.id, hC.mid, hid]
    apc := by rw [hC.apc, q1]
    mpc := by rw [E.pc, phiM_eq hnq]
    la := hC.la.frame q3 hl
    lm := E.lrel
    ab := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound q4 hh
      rw [hC.ab a1, hl "l" (a2 "l" (by simp))]
    mb := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound q5 hh
      rw [hfr "b" (by decide) (by decide) (by decide) (a2 "b" (by simp)), hC.mb a1,
        hl "l2" (a2 "l2" (by simp))]
    mx := fun hh _ => absurd hh hnq
    st2 := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound (R := rg 220 223) q6 (by simpa [rg] using hh)
      rw [hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))] }

/-! ## Several steps of an agent at once

Where this listing takes one step and the agent several: the way
into a chain section (turnstile2.lean's test chooses its lock and
names its chain, 3 to 8), the three ways on from the section's top
(14: to the block, to the wake, to the move, or past all three to
the release), the level chosen (18 to 20) and the ways back to the
loop's top. Each is a fact of turnstile2.lean's program alone. -/

section agent

variable {N : Nat} {t : Sys N} {j : Fin N}

/-- Runs the agent's steps to an explicit state. -/
macro "t2run " hp:ident " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [stepsK, step, Concurrency.Turnstile2.prog_eq, $hp:ident, execInstr, Expr.eval,
      Cond.eval, Ref.eval, Ref.at, upd_apply, $ls,*])

theorem chain_succ {l : Nat} (h : l ≤ NLOCKS) : Concurrency.Turnstile2.chain l = l + 1 := by
  simp only [Concurrency.Turnstile2.chain, Concurrency.Turnstile2.NCHAIN, NLOCKS] at *
  omega

theorem chain_inj {l : Nat} (h : l ≤ NLOCKS) : ∀ l', 1 ≤ l' → l' ≤ NLOCKS →
    Concurrency.Turnstile2.chain l' = Concurrency.Turnstile2.chain l → l' = l := by
  intro l' _ h2 e
  rw [chain_succ h, chain_succ h2] at e; omega

/-- The prologue: an agent names its thread, its state and its
turnstile. -/
theorem t2_prologue (hp : (t.cpu j).pc = 0) :
    (∀ w, w ≠ "ts" → w ≠ "state" → w ≠ "current" →
      (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g w = t.g w) ∧
    (∀ τ, τ ≠ (t.cpu j).id + 1 →
      (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g "ts" τ = t.g "ts" τ ∧
      (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g "state" τ = t.g "state" τ) ∧
    (∀ i, i ≠ (t.cpu j).id →
      (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g "current" i = t.g "current" i) ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).pc = 3 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["_"] → ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).l z =
      (t.cpu j).l z := by
  refine ⟨fun w h1 h2 h3 => ?_, fun τ hτ => ⟨?_, ?_⟩, fun i hi => ?_, ?_, ?_, fun z hz => ?_⟩
  · funext i; t2run hp [Store.set_def, h1, h2, h3]
  · t2run hp [Store.set_def, hτ]
  · t2run hp [Store.set_def, hτ]
  · t2run hp [Store.set_def, hi]
  · t2run hp []
  · t2run hp []
  · simp only [List.mem_singleton] at hz; t2run hp [hz]

/-- Into a chain section: the lock chosen is `l`, its chain named. -/
theorem t2_enter (hp : (t.cpu j).pc = 3) (l : Nat) (h1 : 1 ≤ l) (h2 : l ≤ NLOCKS) :
    (stepsK Concurrency.Turnstile2.prog j t [0, l - 1, 0, 0, 0]).g = t.g ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, l - 1, 0, 0, 0]).cpu j).pc = 8 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, l - 1, 0, 0, 0]).cpu j).id = (t.cpu j).id ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, l - 1, 0, 0, 0]).cpu j).l "l" = l ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, l - 1, 0, 0, 0]).cpu j).l "b" =
      Concurrency.Turnstile2.chain l ∧
    ∀ z, z ∉ ["l", "b"] → ((stepsK Concurrency.Turnstile2.prog j t [0, l - 1, 0, 0, 0]).cpu j).l z =
      (t.cpu j).l z := by
  have hv : l - 1 < 3 := by simp only [NLOCKS] at h2; omega
  have hl : l - 1 + 1 = l := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [hv]
  · t2run hp [hv]
  · t2run hp [hv]
  · t2run hp [hv, hl]
  · t2run hp [hv, hl, Concurrency.Turnstile2.chain, Concurrency.Turnstile2.NCHAIN]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    t2run hp [hv, hz.1, hz.2]

/-- From the section's top past the block, the wake and the move to
the release: the move's thread chosen is none, which sleeps nowhere. -/
theorem t2_bail (hp : (t.cpu j).pc = 14) (h0 : t.g "on" 0 = 0) (hl : (t.cpu j).l "l" ≠ 0) :
    (stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, 0, 0, 0, 0]).g = t.g ∧
    ((stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, 0, 0, 0, 0]).cpu j).pc = 123 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, 0, 0, 0, 0]).cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["op", "p", "t", "m"] →
      ((stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, 0, 0, 0, 0]).cpu j).l z = (t.cpu j).l z :=
          by
  have hl' : ¬ (0 = (t.cpu j).l "l") := fun e => hl e.symm
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [h0, hl, hl']
  · t2run hp [h0, hl, hl']
  · t2run hp [h0, hl, hl']
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    t2run hp [h0, hl, hl', hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]

/-- From the section's top to the block. -/
theorem t2_toBlock (hp : (t.cpu j).pc = 14) :
    (stepsK Concurrency.Turnstile2.prog j t [0, 0]).g = t.g ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0]).cpu j).pc = 16 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0]).cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["op"] → ((stepsK Concurrency.Turnstile2.prog j t [0, 0]).cpu j).l z =
      (t.cpu j).l z := by
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp []
  · t2run hp []
  · t2run hp []
  · simp only [List.mem_singleton] at hz; t2run hp [hz]

/-- From the section's top to the wake. -/
theorem t2_toWake (hp : (t.cpu j).pc = 14) :
    (stepsK Concurrency.Turnstile2.prog j t [1, 0, 0]).g = t.g ∧
    ((stepsK Concurrency.Turnstile2.prog j t [1, 0, 0]).cpu j).pc = 49 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [1, 0, 0]).cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["op"] → ((stepsK Concurrency.Turnstile2.prog j t [1, 0, 0]).cpu j).l z =
      (t.cpu j).l z := by
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp []
  · t2run hp []
  · t2run hp []
  · simp only [List.mem_singleton] at hz; t2run hp [hz]

/-- From the section's top into the move of thread `o` to level `p`:
the thread sleeps on the agent's lock. -/
theorem t2_toMove (hp : (t.cpu j).pc = 14) (p o : Nat) (hpp : p < 4) (ho : o < 9)
    (hon : t.g "on" o = (t.cpu j).l "l") :
    (stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, p, o, 0, 0]).g = t.g ∧
    ((stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, p, o, 0, 0]).cpu j).pc = 98 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, p, o, 0, 0]).cpu j).id = (t.cpu j).id ∧
    ((stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, p, o, 0, 0]).cpu j).l "p" = p ∧
    ((stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, p, o, 0, 0]).cpu j).l "t" = o ∧
    ∀ z, z ∉ ["op", "p", "t", "m"] →
      ((stepsK Concurrency.Turnstile2.prog j t [2, 0, 0, p, o, 0, 0]).cpu j).l z = (t.cpu j).l z :=
          by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [hpp, ho, hon]
  · t2run hp [hpp, ho, hon]
  · t2run hp [hpp, ho, hon]
  · t2run hp [hpp, ho, hon]
  · t2run hp [hpp, ho, hon]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    t2run hp [hpp, ho, hon, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]

/-- The level a blocker queues at, chosen. -/
theorem t2_level (hp : (t.cpu j).pc = 18) (r : Nat) (hr : r < 4) :
    (stepsK Concurrency.Turnstile2.prog j t [0, r]).g = t.g ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, r]).cpu j).pc = 20 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, r]).cpu j).id = (t.cpu j).id ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, r]).cpu j).l "p" = r ∧
    ∀ z, z ∉ ["p"] → ((stepsK Concurrency.Turnstile2.prog j t [0, r]).cpu j).l z =
      (t.cpu j).l z := by
  refine ⟨?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [hr]
  · t2run hp [hr]
  · t2run hp [hr]
  · t2run hp [hr]
  · simp only [List.mem_singleton] at hz; t2run hp [hr, hz]

/-- A woken thread's store of RUNNING, and back to the loop's top. -/
theorem t2_awake (hp : (t.cpu j).pc = 46) :
    (stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).g =
      t.g.set "state" ((t.cpu j).l "self") 1 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).pc = 3 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).id = (t.cpu j).id ∧
    ∀ z, z ∉ ["_"] → ((stepsK Concurrency.Turnstile2.prog j t [0, 0, 0]).cpu j).l z =
      (t.cpu j).l z := by
  refine ⟨?_, ?_, ?_, fun z hz => ?_⟩
  · t2run hp [Concurrency.Turnstile2.RUNNING]
  · t2run hp []
  · t2run hp []
  · simp only [List.mem_singleton] at hz; t2run hp [hz]

/-- Out of the chain section's end to the loop's top. -/
theorem t2_out (hp : (t.cpu j).pc = 124) :
    (stepsK Concurrency.Turnstile2.prog j t [0, 0]).g = t.g ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0]).cpu j).pc = 3 ∧
    ((stepsK Concurrency.Turnstile2.prog j t [0, 0]).cpu j).id = (t.cpu j).id ∧
    ∀ z, ((stepsK Concurrency.Turnstile2.prog j t [0, 0]).cpu j).l z = (t.cpu j).l z := by
  refine ⟨?_, ?_, ?_, fun z => ?_⟩
  · t2run hp []
  · t2run hp []
  · t2run hp []
  · t2run hp []

end agent

/-! ## The cases by name -/

/-- A reachable state of turnstile2.lean's program that `s` is seen
as. -/
def View (s : Sys n) : Prop :=
  ∃ s2 : Sys (n + n), Reach Concurrency.Turnstile2.prog (init (n + n)) s2 ∧ Rel s s2

theorem Rel.nextA {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) {g' g2' : Store}
    {c' a' : Cpu} {ctx ctx2 : Nat → Ctxt} (hm : MemRel n g' g2')
    (hc : CpuRel n c' a' (s2.cpu (mI k))) :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      { g := g2', cpu := upd s2.cpu (aI k) a', ctx := ctx2 } := by
  obtain ⟨u1, u2, u3⟩ := upd_aI (s2 := s2) k a'
  exact h.mk' k hm (by rw [u1, u2]; exact hc) u3

theorem Rel.nextM {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) {g' g2' : Store}
    {c' m' : Cpu} {ctx ctx2 : Nat → Ctxt} (hm : MemRel n g' g2')
    (hc : CpuRel n c' (s2.cpu (aI k)) m') :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      { g := g2', cpu := upd s2.cpu (mI k) m', ctx := ctx2 } := by
  obtain ⟨u1, u2, u3⟩ := upd_mI (s2 := s2) k m'
  exact h.mk' k hm (by rw [u1, u2]; exact hc) u3

theorem Rel.stepsA {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) (vs : List Nat)
    {g' : Store} {c' : Cpu} {ctx : Nat → Ctxt}
    (hm : MemRel n g' (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).g)
    (hc : CpuRel n c' ((stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu (aI k))
      (s2.cpu (mI k))) :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs) :=
  h.mk' k (cpu2' := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).cpu)
    (ctx2 := (stepsK Concurrency.Turnstile2.prog (aI k) s2 vs).ctx) hm
    (by rw [stepsK_cpu_other _ _ _ (Ne.symm (aI_ne_mI k k)) _ _]; exact hc)
    (fun j hj => ⟨stepsK_cpu_other _ _ _ (fun e => hj (aI_inj e)) _ _,
      stepsK_cpu_other _ _ _ (Ne.symm (aI_ne_mI k j)) _ _⟩)

theorem Rel.stepsM {s : Sys n} {s2 : Sys (n + n)} (h : Rel s s2) (k : Fin n) (vs : List Nat)
    {g' : Store} {c' : Cpu} {ctx : Nat → Ctxt}
    (hm : MemRel n g' (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).g)
    (hc : CpuRel n c' (s2.cpu (aI k))
      ((stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu (mI k))) :
    Rel { g := g', cpu := upd s.cpu k c', ctx := ctx }
      (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs) :=
  h.mk' k (cpu2' := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).cpu)
    (ctx2 := (stepsK Concurrency.Turnstile2.prog (mI k) s2 vs).ctx) hm
    (by rw [stepsK_cpu_other _ _ _ (aI_ne_mI k k) _ _]; exact hc)
    (fun j hj => ⟨stepsK_cpu_other _ _ _ (aI_ne_mI j k) _ _,
      stepsK_cpu_other _ _ _ (fun e => hj (mI_inj e)) _ _⟩)

theorem upd1 {l : String → Nat} {x z : String} {v : Nat} (h : z ∉ [x]) : upd l x v z = l z := by
  simp only [List.mem_singleton] at h
  simp only [upd_apply, h, ↓reduceIte]

theorem phiM_at {c : Cpu} {p : Nat} (hp : c.pc = p) (hh : hopOldB p = false) :
    phiM c = phiM0 p := by
  subst hp
  exact phiM_eq (fun e => by rw [hopOldB_true.2 e] at hh; exact absurd hh (by simp))

theorem mask_zero : mask 0 = 0 := by decide

theorem mask_eq_zero {x : Nat} : mask x = 0 ↔ x = 0 := by
  simp only [mask, RUNNABLE, RUNNING]
  by_cases h : x = 2 <;> simp [h]

theorem set_other {g : Store} {w0 : String} (h0 : w0 ∉ relW) (i v : Nat) :
    ∀ w, w ∈ relW → g.set w0 i v w = g w := fun w hw => by
  have : w ≠ w0 := fun e => h0 (e ▸ hw)
  funext x; simp only [Store.set_def, this, false_and, ↓reduceIte]

theorem MemRel.rightO {g g2 : Store} (h : MemRel n g g2) {w0 : String} (h0 : w0 ∉ relW)
    (i v : Nat) : MemRel n g (g2.set w0 i v) :=
  h.right (fun w _ _ _ hw => set_other h0 i v w hw)
    (fun τ _ => by rw [set_other h0 i v "ts" (by simp [relW])])
    (fun τ _ => by rw [set_other h0 i v "state" (by simp [relW])])
    (fun i' _ => by rw [set_other h0 i v "current" (by simp [relW])])

theorem phiM0_small : ∀ p, p < 351 → phiM0 p ≤ 14 ∨ 98 ≤ phiM0 p := by decide +kernel

theorem ifn {α : Type} (c : Prop) [Decidable c] (a b : α) (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem phiM0_big {p : Nat} (h : 351 ≤ p) : phiM0 p = 3 := by
  unfold phiM0
  repeat rw [ifn _ _ _ (by omega)]

/-- No second agent is ever linked or asleep: its pc is at the loop's
top, in the chain lock's wait or in the move. -/
theorem phiM_range (c : Cpu) : phiM c ≤ 14 ∨ 98 ≤ phiM c := by
  unfold phiM
  split
  · split <;> omega
  · by_cases h : c.pc < 351
    · exact phiM0_small _ h
    · left; rw [phiM0_big (by omega)]; omega

/-- An agent that is linked or asleep is a thread's. -/
theorem agent_real {s : Sys n} {s2 : Sys (n + n)} (hR : Rel s s2) {i : Fin (n + n)}
    (h : 31 ≤ (s2.cpu i).pc ∧ (s2.cpu i).pc ≤ 46) : i.val < n := by
  rcases agent_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact j.isLt
  · have := phiM_range (s.cpu j)
    rw [(hR.cpu j).mpc] at h; omega

/-- The thread a waker has unlinked is a real one. -/
theorem popped_real {s : Sys n} {s2 : Sys (n + n)} (hR : Rel s s2) {W : Nat → List Nat}
    (hL : Concurrency.Turnstile2.ListsOK s2 W) (i : Fin (n + n))
    (hpop : Concurrency.Turnstile2.popping (s2.cpu i)) :
    Concurrency.Turnstile2.poppedT (s2.cpu i) ≤ n := by
  obtain ⟨c', e, hs⟩ := hL.popSpin i hpop
  have := agent_real hR (i := c') (by unfold Concurrency.Turnstile2.sleeping at hs; omega)
  omega

/-- The pcs of the walk's second read of where its thread sleeps,
and what it stands for: read as the hop's lock under that lock's
chain, the thread sleeps there until the chain is let go. Kept
beside the relation, which needs it where the second agent's move
begins (184). -/
def OnK (g : Store) (c : Cpu) : Prop :=
  ((c.pc = 177 ∨ c.pc = 178) → c.l "ml" = c.l "l2" → g "on" (c.l "o") = c.l "l2") ∧
  ((183 ≤ c.pc ∧ c.pc ≤ 185) → g "on" (c.l "o") = c.l "l2")

/-- A CPU and its agents across a step neither agent takes, the
second agent's pc asked of the step. -/
theorem CpuRel.restut {c c' a m : Cpu} (hC : CpuRel n c a m) {p q : Nat} {d : Option String}
    (hp : c.pc = p) (hq : c'.pc = q) (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (hid : c'.id = c.id)
    (hk : (phiA q == phiA p && frameOK trA p q d && frameOK trM p q d &&
      stayOK lA ["l"] p q d && stayOK bM ["l2"] p q d &&
      stayOK (rg 220 223) ["st2"] p q d) = true)
    (hmpc : phiM c' = phiM c)
    (hmx : hopOldP q → c'.l "x" ≠ c'.l "l" →
      m.l "b" = Concurrency.Turnstile2.chain (c'.l "x")) : CpuRel n c' a m := by
  subst hp; subst hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hk
  exact {
    aid := hC.aid.trans hid.symm
    mid := by rw [hC.mid, hid]
    apc := by rw [hC.apc, k1]
    mpc := by rw [hC.mpc, hmpc]
    la := hC.la.frame k2 hl
    lm := hC.lm.frame k3 hl
    ab := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound k4 hh
      rw [hC.ab a1, hl "l" (a2 "l" (by simp))]
    mb := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound k5 hh
      rw [hC.mb a1, hl "l2" (a2 "l2" (by simp))]
    mx := hmx
    st2 := fun hh => by
      obtain ⟨a1, a2⟩ := stay_sound (R := rg 220 223) k6 (by simpa [rg] using hh)
      rw [hC.st2 (by simpa [rg] using a1), hl "st2" (a2 "st2" (by simp))] }

-- `step_simp` crosses the listing to the pc.
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
-- The cases share one signature; each uses what it needs of it.
set_option linter.unusedVariables false

variable {s : Sys n} {s2 : Sys (n + n)}

set_option hygiene false in
/-- One step of the thread's agent, at turnstile2.lean's pc `hp2`
names: the goal becomes the relation of the two post-states. -/
macro "a_one " hp:ident hp2:ident : tactic => `(tactic| (
  refine ⟨step Concurrency.Turnstile2.prog s2 (aI k) 0, hr.next _ _, ?_⟩
  step_simp $hp prog_eq
  step_simp $hp2 Concurrency.Turnstile2.prog_eq))

set_option hygiene false in
macro "m_one " hp:ident hp2:ident : tactic => `(tactic| (
  refine ⟨step Concurrency.Turnstile2.prog s2 (mI k) 0, hr.next _ _, ?_⟩
  step_simp $hp prog_eq
  step_simp $hp2 Concurrency.Turnstile2.prog_eq))

/-- The second agent's pc where the walk does not stand at another
lock: `phiM0`, evaluated. -/
macro "pm " hp:ident : tactic =>
  `(tactic| exact (phiM_at $hp (by decide)).trans (by decide))

/-! ### The prologue -/

theorem v_0 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 0) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 0 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA k ?_ ?_
  · rw [hC.aid]; exact hR.mem.setCur _ _
  · exact hC.stepA (p := 0) (q := 1) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_1 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 1) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 1 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA k ?_ ?_
  · rw [hC.aid]; exact hR.mem.setSt _ _ _ (by decide)
  · exact hC.stepA (p := 1) (q := 2) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_2 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 2) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 2 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA k ?_ ?_
  · rw [hC.aid]; exact hR.mem.set (Or.inr rfl) _ _
  · exact hC.stepA (p := 2) (q := 3) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
      (Or.inl (by decide)) (Or.inl (by decide))

theorem v_3 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 3) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 0 := by rw [hC.mpc]; pm hp
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_prologue hp2
  refine ⟨_, hr.stepsK (mI k) [0, 0, 0], ?_⟩
  step_simp hp prog_eq
  refine hR.stepsM k _ ?_ ?_
  · refine hR.mem.right (fun w a b c _ => e1 w a b c) (fun τ hτ => (e2 τ ?_).1)
      (fun τ hτ => (e2 τ ?_).2) (fun i hi => e3 i ?_)
    · rw [hC.mid]; omega
    · rw [hC.mid]; omega
    · rw [hC.mid]; omega
  · exact hC.stepM (p := 3) (q := 4) (d := some "p") (zs := ["_"]) (nw := []) hp rfl
      (upd_frame _ _ _) e6 rfl e5 (by rw [e4]; simp [phiM, phiM0, hopOldP])
      (by decide) (fun _ hx => nomatch hx) (fun hh => by simp [bM, rg] at hh) (fun hh =>
          by simp [hopOldP] at hh)

/-! ### Into a chain section -/

theorem v_23 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 23) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 3 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_enter hp2 ((s.cpu k).l "l") f_lRange.1 f_lRange.2
  refine ⟨_, hr.stepsK (aI k) [0, ((s.cpu k).l "l") - 1, 0, 0, 0], ?_⟩
  step_simp hp prog_eq
  refine hR.stepsA k [0, ((s.cpu k).l "l") - 1, 0, 0, 0] (by rw [e1]; exact hR.mem) ?_
  refine hC.stepA (p := 23) (q := 24) (d := none) (zs := ["l", "b"]) (nw := ["l"]) hp rfl
    (fun _ _ => rfl) e6 rfl e3 e2 (by decide) (fun x hx => ?_) (Or.inr (fun _ => e5))
    (Or.inl (by decide))
  simp only [List.mem_singleton] at hx; subst hx; simpa [ρa] using e4

theorem v_241 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 241) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 3 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_enter hp2 ((s.cpu k).l "l") (by have := f_relL; omega)
      (by have := f_relL; have := f_topB; omega)
  refine ⟨_, hr.stepsK (aI k) [0, ((s.cpu k).l "l") - 1, 0, 0, 0], ?_⟩
  step_simp hp prog_eq
  refine hR.stepsA k [0, ((s.cpu k).l "l") - 1, 0, 0, 0] (by rw [e1]; exact hR.mem) ?_
  refine hC.stepA (p := 241) (q := 242) (d := none) (zs := ["l", "b"]) (nw := ["l"]) hp rfl
    (fun _ _ => rfl) e6 rfl e3 e2 (by decide) (fun x hx => ?_) (Or.inr (fun _ => e5))
    (Or.inl (by decide))
  simp only [List.mem_singleton] at hx; subst hx; simpa [ρa] using e4

theorem v_169 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 169) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 3 := by rw [hC.mpc]; pm hp
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_enter hp2 ((s.cpu k).l "l2") (by omega) f_l2B
  refine ⟨_, hr.stepsK (mI k) [0, ((s.cpu k).l "l2") - 1, 0, 0, 0], ?_⟩
  step_simp hp prog_eq
  refine hR.stepsM k [0, ((s.cpu k).l "l2") - 1, 0, 0, 0] (by rw [e1]; exact hR.mem) ?_
  refine hC.stepM (p := 169) (q := 170) (d := none) (zs := ["l", "b"]) (nw := ["l2"]) hp rfl
    (fun _ _ => rfl) e6 rfl e3
    (by rw [e2]; simp [phiM, phiM0, hopOldP]) (by decide)
    (fun x hx => ?_) (fun _ => e5) (fun hh => by simp [hopOldP] at hh)
  simp only [List.mem_singleton] at hx; subst hx; simpa [ρm] using e4

/-! ### The chain locks' words -/

theorem v_24 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 24) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 8 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one hp hp2
  rw [hb, f_chB, hR.mem.lkn _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLkn hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 24) (q := 25) (d := some "tk") (zs := ["tk"]) (nw := ["tk"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_242 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 242) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 8 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := (by have := f_relL; omega)
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := (by have := f_relL; have := f_topB; omega)
  a_one hp hp2
  rw [hb, f_chB, hR.mem.lkn _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLkn hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 242) (q := 243) (d := some "tk") (zs := ["tk"]) (nw := ["tk"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_25 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 9 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 25) (q := 26) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_28 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 28) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 12 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 28) (q := 29) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_243 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 243) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 9 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := (by have := f_relL; omega)
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := (by have := f_relL; have := f_topB; omega)
  a_one hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 243) (q := 244) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_246 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 246) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 12 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := (by have := f_relL; omega)
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := (by have := f_relL; have := f_topB; omega)
  a_one hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 246) (q := 247) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_33 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 33) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 123 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 33) (q := 34) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_343 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 343) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 123 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := (by have := f_relL; omega)
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := (by have := f_relL; have := f_topB; omega)
  a_one hp hp2
  rw [hb, f_chB, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 343) (q := 344) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_218 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 218) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 40 := by rw [hC.apc, hp]; rfl
  have hb := hC.ab (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l" := f_lRange.1
  have hl2 : (s.cpu k).l "l" ≤ NLOCKS := f_lRange.2
  a_one hp hp2
  rw [hb, f_chOwn, hR.mem.lko _ hl1 hl2]
  refine hR.nextA k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepA (p := 218) (q := 219) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_170 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 170) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 8 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one hp hp2
  rw [hb, f_chHop, hR.mem.lkn _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLkn hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 170) (q := 171) (d := some "tk") (zs := ["tk"]) (nw := ["tk"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρm, upd_apply])
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem v_171 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 171) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 9 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one hp hp2
  rw [hb, f_chHop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k hR.mem ?_
  exact hC.stepM (p := 171) (q := 172) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρm, upd_apply])
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem v_174 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 174) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 12 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one hp hp2
  rw [hb, f_chHop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k hR.mem ?_
  exact hC.stepM (p := 174) (q := 175) (d := some "sv") (zs := ["sv"]) (nw := ["sv"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun x hx =>
        by simp only [List.mem_singleton] at hx; subst hx; simp [ρm, upd_apply])
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem v_179 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 179) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 123 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one hp hp2
  rw [hb, f_chHop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 179) (q := 180) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun _ hx => nomatch hx)
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem v_186 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 186) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 123 := by rw [hC.mpc]; pm hp
  have hb := hC.mb (by rw [hp]; decide)
  have hl1 : 1 ≤ (s.cpu k).l "l2" := (by omega)
  have hl2 : (s.cpu k).l "l2" ≤ NLOCKS := f_l2B
  m_one hp hp2
  rw [hb, f_chHop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 186) (q := 187) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun _ hx => nomatch hx)
    (fun _ => by simpa [upd_apply] using hb) (fun hh => by simp [hopOldP] at hh)

theorem v_90 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 90) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 123 := by rw [hC.mpc]; simp [phiM, hp, hopOldP, f_xNe]
  have hb := hC.mx (by rw [hp]; decide) f_xNe
  have hl1 : 1 ≤ (s.cpu k).l "x" := f_xB.1
  have hl2 : (s.cpu k).l "x" ≤ NLOCKS := f_xB.2
  m_one hp hp2
  rw [hb, f_chDrop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 90) (q := 91) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh) (fun hh => by simp [hopOldP] at hh)

theorem v_162 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 162) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 123 := by rw [hC.mpc]; simp [phiM, hp, hopOldP, f_xNe]
  have hb := hC.mx (by rw [hp]; decide) f_xNe
  have hl1 : 1 ≤ (s.cpu k).l "x" := f_xB.1
  have hl2 : (s.cpu k).l "x" ≤ NLOCKS := f_xB.2
  m_one hp hp2
  rw [hb, f_chDrop, hR.mem.lko _ hl1 hl2]
  refine hR.nextM k (hR.mem.setLko hl1 hl2 (chain_inj hl2) _) ?_
  exact hC.stepM (p := 162) (q := 163) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl
    (by simp [phiM, phiM0, hopOldP]) (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh) (fun hh => by simp [hopOldP] at hh)

theorem v_89 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 89) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 122 := by rw [hC.mpc]; simp [phiM, hp, hopOldP, f_xNe]
  have hb := hC.mx (by rw [hp]; decide) f_xNe
  m_one hp hp2
  refine hR.nextM k hR.mem ?_
  refine hC.stepM (p := 89) (q := 90) (d := some "ch") (zs := []) (nw := []) hp rfl
    (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl ?_ (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh) (fun _ _ => by simpa [upd_apply] using hb)
  simp [phiM, hopOldP, upd_apply, f_xNe]

theorem v_161 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 161) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 122 := by rw [hC.mpc]; simp [phiM, hp, hopOldP, f_xNe]
  have hb := hC.mx (by rw [hp]; decide) f_xNe
  m_one hp hp2
  refine hR.nextM k hR.mem ?_
  refine hC.stepM (p := 161) (q := 162) (d := some "ch") (zs := []) (nw := []) hp rfl
    (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl ?_ (by decide) (fun _ hx => nomatch hx)
    (fun hh => by simp [bM, rg] at hh) (fun _ _ => by simpa [upd_apply] using hb)
  simp [phiM, hopOldP, upd_apply, f_xNe]

/-! ### The block -/

theorem v_32 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 32) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 14 := by rw [hC.apc, hp]; rfl
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hal : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  step_simp hp prog_eq
  split
  · obtain ⟨e1, e2, e3, e4⟩ := t2_bail hp2 hL.dead.2.2 (by rw [hal]; omega)
    refine ⟨_, hr.stepsK (aI k) [2, 0, 0, 0, 0, 0, 0], hR.stepsA k [2, 0, 0, 0, 0, 0, 0]
        (by rw [e1]; exact hR.mem) ?_⟩
    exact hC.stepA (p := 32) (q := 33) (d := none) (zs := ["op", "p", "t", "m"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide))
          (Or.inl (by decide))
  · obtain ⟨e1, e2, e3, e4⟩ := t2_toBlock hp2
    refine ⟨_, hr.stepsK (aI k) [0, 0], hR.stepsA k [0, 0] (by rw [e1]; exact hR.mem) ?_⟩
    exact hC.stepA (p := 32) (q := 37) (d := none) (zs := ["op"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide))
          (Or.inl (by decide))

theorem v_37 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 37) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 16 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA k hR.mem ?_
  refine hC.stepA (p := 37) (q := 38) (d := some "self") (zs := ["self"]) (nw := ["self"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun x hx => ?_)
    (Or.inl (by decide)) (Or.inl (by decide))
  simp only [List.mem_singleton] at hx
  subst hx
  have hlt : (s.cpu k).id < n := by rw [h.ids k]; exact k.isLt
  simp only [ρa, upd_same, hC.aid, hR.mem.cur _ hlt]
  rfl

theorem v_62 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 62) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 18 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4, e5⟩ := t2_level hp2 ((s.cpu k).l "r")
    (by simpa [NPRIO, Concurrency.Lend.NPRIO] using f_rB)
  refine ⟨_, hr.stepsK (aI k) [0, ((s.cpu k).l "r")], ?_⟩
  step_simp hp prog_eq
  refine hR.stepsA k [0, ((s.cpu k).l "r")] (by rw [e1]; exact hR.mem) ?_
  refine hC.stepA (p := 62) (q := 63) (d := some "p") (zs := ["p"]) (nw := ["p"]) hp rfl
    (upd_frame _ _ _) e5 rfl e3 e2 (by decide) (fun x hx => ?_) (Or.inl (by decide)) (Or.inl
        (by decide))
  simp only [List.mem_singleton] at hx; subst hx; simpa [ρa, upd_apply] using e4

theorem v_65 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 65) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 22 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  a_one hp hp2
  rw [hs, hR.mem.ts _ hle]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 65) (q := 66) (d := some "tq") (zs := ["ts"]) (nw := ["tq"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_216 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 216) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 38 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA k ((hR.mem.left (set_other (by decide) _ _)).rightO (by decide) _ _) ?_
  exact hC.stepA (p := 216) (q := 217) (d := none) (zs := []) (nw := []) hp rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx) (Or.inl
        (by decide)) (Or.inl (by decide))

theorem v_217 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 217) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 39 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  a_one hp hp2
  rw [hs]
  refine hR.nextA k (hR.mem.setSt _ _ _ (by decide)) ?_
  exact hC.stepA (p := 217) (q := 218) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
        (Or.inl (by decide)) (Or.inl (by decide))

theorem v_219 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 219) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 41 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  a_one hp hp2
  rw [hs]
  refine hR.nextA k hR.mem ?_
  refine hC.stepA (p := 219) (q := 220) (d := some "st2") (zs := ["st2"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inr (fun _ => ?_))
  simp only [upd_same]; exact hR.mem.st _ hle

theorem v_222 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 222) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 44 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  a_one hp hp2
  rw [hs]
  refine hR.nextA k hR.mem ?_
  refine hC.stepA (p := 222) (q := 223) (d := some "st2") (zs := ["st2"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
    (Or.inl (by decide)) (Or.inr (fun _ => ?_))
  simp only [upd_same]; exact hR.mem.st _ hle

theorem v_220 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 220) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 42 := by rw [hC.apc, hp]; rfl
  have hst := hC.st2 (by omega)
  a_one hp hp2
  rw [hst]
  by_cases hc : (s.cpu k).l "st2" = 0
  · simp only [hc, mask_zero, beq_self_eq_true, ↓reduceIte]
    refine hR.nextA k hR.mem ?_
    exact hC.stepA (p := 220) (q := 221) (d := none) (zs := []) (nw := []) hp rfl
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx) (Or.inl
          (by decide)) (Or.inl (by decide))
  · have hm : ¬ mask ((s.cpu k).l "st2") = 0 := fun e => hc (mask_eq_zero.1 e)
    simp only [beq_iff_eq, hc, hm, ↓reduceIte]
    refine hR.nextA k hR.mem ?_
    exact hC.stepA (p := 220) (q := 224) (d := none) (zs := []) (nw := []) hp rfl
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx) (Or.inl
          (by decide)) (Or.inl (by decide))

theorem v_224 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 224) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 46 := by rw [hC.apc, hp]; rfl
  have hs : (s2.cpu (aI k)).l "self" = (s.cpu k).l "self" := by
    simpa [ρa] using hC.la "self" (by rw [hp]; decide)
  have hle : (s.cpu k).l "self" ≤ n := by rw [f_selfId, h.ids k]; exact k.isLt
  obtain ⟨e1, e2, e3, e4⟩ := t2_awake hp2
  refine ⟨_, hr.stepsK (aI k) [0, 0, 0], ?_⟩
  step_simp hp prog_eq
  refine hR.stepsA k [0, 0, 0] (by rw [e1, hs]; exact hR.mem.setSt _ _ _ (by decide)) ?_
  exact hC.stepA (p := 224) (q := 225) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) e4 rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide))
        (Or.inl (by decide))

/-! ### The wake -/

theorem v_248 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 248) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 14 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4⟩ := t2_toWake hp2
  refine ⟨_, hr.stepsK (aI k) [1, 0, 0], ?_⟩
  step_simp hp prog_eq
  refine hR.stepsA k [1, 0, 0] (by rw [e1]; exact hR.mem) ?_
  exact hC.stepA (p := 248) (q := 249) (d := some "self") (zs := ["op"]) (nw := []) hp rfl
    (upd_frame _ _ _) e4 rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide))
        (Or.inl (by decide))

theorem v_279 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 279) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 70 := by rw [hC.apc, hp]; rfl
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  a_one hp hp2
  rw [ht]
  refine hR.nextA k (hR.mem.set (Or.inl (by decide)) _ _) ?_
  exact hC.stepA (p := 279) (q := 280) (d := some "_") (zs := ["_"]) (nw := []) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
        (Or.inl (by decide)) (Or.inl (by decide))

theorem v_287 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 287) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 78 := by rw [hC.apc, hp]; rfl
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hle : (s.cpu k).l "t" ≤ n := by
    have := popped_real hR hL (aI k) (by unfold Concurrency.Turnstile2.popping; omega)
    simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
  a_one hp hp2
  rw [ht, hR.mem.ts _ hle]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 287) (q := 288) (d := some "m") (zs := ["m"]) (nw := ["m"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_295 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 295) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 86 := by rw [hC.apc, hp]; rfl
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hle : (s.cpu k).l "t" ≤ n := by
    obtain ⟨_, j, hj, hm⟩ := (hC2 (aI k)).partner (by omega)
    obtain ⟨hts, ht0⟩ := (hC2 (aI k)).tsActive (by omega)
    obtain ⟨c', e, _, hc', _⟩ := hL.mem _ _ (by rw [hts]; exact ht0) ⟨j, hj, by rw [hts]; exact hm⟩
    have := agent_real hR (i := c') (by
      unfold Concurrency.Turnstile2.appended Concurrency.Turnstile2.sleeping at hc'; omega)
    rw [← ht]; omega
  a_one hp hp2
  rw [ht, hR.mem.ts _ hle]
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 295) (q := 296) (d := some "m") (zs := ["m"]) (nw := ["m"]) hp rfl
    (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp [ρa, upd_apply])
    (Or.inl (by decide)) (Or.inl (by decide))

theorem v_335 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 335) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 92 := by rw [hC.apc, hp]; rfl
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  have hle : (s.cpu k).l "t" ≤ n := by
    have := popped_real hR hL (aI k) (by unfold Concurrency.Turnstile2.popping; omega)
    simpa [Concurrency.Turnstile2.poppedT, hp2, ht] using this
  a_one hp hp2
  simp only [ht, hR.mem.st _ hle]
  by_cases hc : s.g "state" ((s.cpu k).l "t") = 0
  · simp only [hc, mask_zero, ↓reduceIte]
    refine hR.nextA k (hR.mem.setSt _ _ _ (by decide)) ?_
    exact hC.stepA (p := 335) (q := 336) (d := some "wo") (zs := ["wo"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
          (Or.inl (by decide)) (Or.inl (by decide))
  · have hm : ¬ mask (s.g "state" ((s.cpu k).l "t")) = 0 := fun e => hc (mask_eq_zero.1 e)
    simp only [hc, hm, ↓reduceIte]
    refine hR.nextA k hR.mem ?_
    exact hC.stepA (p := 335) (q := 336) (d := some "wo") (zs := ["wo"]) (nw := []) hp rfl
      (upd_frame _ _ _) (fun z hz => upd1 hz) rfl rfl rfl (by decide) (fun _ hx => nomatch hx)
          (Or.inl (by decide)) (Or.inl (by decide))

theorem v_336 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 336) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 93 := by rw [hC.apc, hp]; rfl
  a_one hp hp2
  refine hR.nextA k hR.mem ?_
  exact hC.stepA (p := 336) (q := 337) (d := some "i") (zs := []) (nw := []) hp rfl
    (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl rfl (by decide) (fun _ hx => nomatch hx) (Or.inl
        (by decide)) (Or.inl (by decide))

theorem v_344 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 344) :
    View (step prog s k v) := by
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 124 := by rw [hC.apc, hp]; rfl
  obtain ⟨e1, e2, e3, e4⟩ := t2_out hp2
  refine ⟨_, hr.stepsK (aI k) [0, 0], ?_⟩
  step_simp hp prog_eq
  refine hR.stepsA k [0, 0] (by rw [e1]; exact hR.mem) ?_
  exact hC.stepA (p := 344) (q := 345) (d := none) (zs := []) (nw := []) hp rfl
    (fun _ _ => rfl) (fun z _ => e4 z) rfl e3 e2 (by decide) (fun _ hx => nomatch hx) (Or.inl
        (by decide)) (Or.inl (by decide))

/-! ### Off the CPU and back: RUNNABLE is RUNNING to the agent -/

theorem v_348 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 348) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hrun := (hC2 (aI k)).running (Or.inl (by rw [hC.apc, hp]; decide))
  rw [hC.aid] at hrun
  refine ⟨s2, hr, ?_⟩
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) (hR.mem.setStL _ _ (fun _ => ?_)) ?_
    (fun j _ => ⟨rfl, rfl⟩)
  · rw [f_selfOff, hrun]; decide
  · exact hC.stepA (a' := s2.cpu (aI k)) (p := 348) (q := 349) (d := some "_") (zs := [])
      (nw := []) hp rfl (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl (by rw [hC.apc, hp]; rfl)
      (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide)) (Or.inl (by decide))

theorem v_349 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 349) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hrun := (hC2 (aI k)).running (Or.inl (by rw [hC.apc, hp]; decide))
  rw [hC.aid] at hrun
  refine ⟨s2, hr, ?_⟩
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) (hR.mem.setStL _ _ (fun _ => ?_)) ?_
    (fun j _ => ⟨rfl, rfl⟩)
  · rw [f_selfOff, hrun]; decide
  · exact hC.stepA (a' := s2.cpu (aI k)) (p := 349) (q := 350) (d := some "_") (zs := [])
      (nw := []) hp rfl (upd_frame _ _ _) (fun _ _ => rfl) rfl rfl (by rw [hC.apc, hp]; rfl)
      (by decide) (fun _ hx => nomatch hx) (Or.inl (by decide)) (Or.inl (by decide))

/-! ### The walk: where the second agent's pc turns on the lock stood at -/

theorem v_81 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81) :
    View (step prog s k v) := by
  refine ⟨s2, hr, ?_⟩
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
  refine (hR.cpu k).restut (p := 81) (q := 82) (d := some "x") hp rfl (upd_frame _ _ _) rfl
      (by decide) ?_
    (fun _ hne => absurd (by simp [upd_apply]) hne)
  simp [phiM, phiM0, hopOldP, hp, upd_apply]

theorem v_82 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 82) :
    View (step prog s k v) := by
  refine ⟨s2, hr, ?_⟩
  step_simp hp prog_eq
  simp only [↓reduceIte]
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
  refine (hR.cpu k).restut (p := 82) (q := 83) (d := none) hp rfl (fun _ _ => rfl) rfl
      (by decide) ?_
    (fun _ hne => (hR.cpu k).mx (by rw [hp]; decide) hne)
  simp [phiM, phiM0, hopOldP, hp]

theorem v_88 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 88) :
    View (step prog s k v) := by
  refine ⟨s2, hr, ?_⟩
  step_simp hp prog_eq
  split <;> rename_i hc
  · have hx : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using hc
    refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
    refine (hR.cpu k).restut (p := 88) (q := 89) (d := none) hp rfl (fun _ _ => rfl) rfl
        (by decide) ?_
      (fun _ hne => (hR.cpu k).mx (by rw [hp]; decide) hne)
    simp [phiM, phiM0, hopOldP, hp]
  · have hx : (s.cpu k).l "x" = (s.cpu k).l "l" := by simpa using hc
    refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
    refine (hR.cpu k).restut (p := 88) (q := 93) (d := none) hp rfl (fun _ _ => rfl) rfl
        (by decide) ?_
      (fun hh => by simp [hopOldP] at hh)
    simp [phiM, phiM0, hopOldP, hp, hx]

theorem v_160 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 160) :
    View (step prog s k v) := by
  refine ⟨s2, hr, ?_⟩
  step_simp hp prog_eq
  split <;> rename_i hc
  · have hx : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using hc
    refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
    refine (hR.cpu k).restut (p := 160) (q := 161) (d := none) hp rfl (fun _ _ => rfl) rfl
        (by decide) ?_
      (fun _ hne => (hR.cpu k).mx (by rw [hp]; decide) hne)
    simp [phiM, phiM0, hopOldP, hp]
  · have hx : (s.cpu k).l "x" = (s.cpu k).l "l" := by simpa using hc
    refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
    refine (hR.cpu k).restut (p := 160) (q := 165) (d := none) hp rfl (fun _ _ => rfl) rfl
        (by decide) ?_
      (fun hh => by simp [hopOldP] at hh)
    simp [phiM, phiM0, hopOldP, hp, hx]

theorem v_213 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 213) :
    View (step prog s k v) := by
  kf hp
  refine ⟨s2, hr, ?_⟩
  step_simp hp prog_eq
  refine hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)
  refine (hR.cpu k).restut (p := 213) (q := 214) (d := some "x") hp rfl (upd_frame _ _ _) rfl
      (by decide) ?_
    (fun _ _ => by simpa [upd_apply] using (hR.cpu k).mb (by rw [hp]; decide))
  simp [phiM, phiM0, hopOldP, hp, upd_apply, f_hopNe]

theorem v_94 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 94) :
    View (step prog s k v) :=
  ((h.cpu k).dead (Or.inl hp)).elim

theorem v_182 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 182) :
    View (step prog s k v) :=
  ((h.cpu k).dead (Or.inr hp)).elim

theorem v_178 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 178) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 14 := by rw [hC.mpc]; pm hp
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hml : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by rw [hp]; decide)
  step_simp hp prog_eq
  split
  ·
    obtain ⟨e1, e2, e3, e4⟩ := t2_bail hp2 hL.dead.2.2 (by rw [hml]; exact f_l2Pos)
    refine ⟨_, hr.stepsK (mI k) [2, 0, 0, 0, 0, 0, 0], hR.stepsM k [2, 0, 0, 0, 0, 0, 0]
        (by rw [e1]; exact hR.mem) ?_⟩
    exact hC.stepM (p := 178) (q := 179) (d := none) (zs := ["op", "p", "t", "m"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3
      (by rw [e2]; simp [phiM, phiM0, hopOldP]) (by decide)
      (fun _ hx => nomatch hx)
      (fun _ => by rw [e4 "b" (by decide)]; exact hC.mb (by rw [hp]; decide))
      (fun hh => by simp [hopOldP] at hh)
  · refine ⟨s2, hr, hR.mk' k (cpu2' := s2.cpu) (ctx2 := s2.ctx) hR.mem ?_ (fun j _ => ⟨rfl, rfl⟩)⟩
    refine hC.restut (p := 178) (q := 183) (d := none) hp rfl (fun _ _ => rfl) rfl (by decide) ?_
      (fun hh => by simp [hopOldP] at hh)
    simp [phiM, phiM0, hopOldP, hp]

theorem v_184 (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 184) :
    View (step prog s k v) := by
  kf hp
  have hC := hR.cpu k
  have hp2 : (s2.cpu (mI k)).pc = 14 := by rw [hC.mpc]; pm hp
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hml : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by rw [hp]; decide)
  have hon : s2.g "on" ((s.cpu k).l "o") = (s2.cpu (mI k)).l "l" := by
    rw [hml, hR.mem.lw "on" (by decide)]; exact (hK k).2 (by omega)
  have ho : (s.cpu k).l "o" < 9 := by
    have hlive : Concurrency.Turnstile2.live s2 ((s.cpu k).l "o") :=
      Classical.byContradiction fun hnl => f_l2Pos (by
        rw [← hml, ← hon]; exact (hL.ownDead _ hnl).2)
    obtain ⟨c', e, _⟩ := hlive
    have := hT.small
    have := c'.isLt
    simp only [Concurrency.Turnstile2.NTHREADS] at *
    omega
  step_simp hp prog_eq
  split
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := t2_toMove hp2 ((s.cpu k).l "p") ((s.cpu k).l "o")
      (by simpa [NPRIO, Concurrency.Lend.NPRIO] using f_pB) ho hon
    refine ⟨_, hr.stepsK (mI k) [2, 0, 0, ((s.cpu k).l "p"), ((s.cpu k).l "o"), 0, 0],
        hR.stepsM k [2, 0, 0, ((s.cpu k).l "p"), ((s.cpu k).l "o"), 0, 0]
        (by rw [e1]; exact hR.mem) ?_⟩
    refine hC.stepM (p := 184) (q := 185) (d := none) (zs := ["op", "p", "t", "m"])
      (nw := ["p", "o"]) hp rfl (fun _ _ => rfl) e6 rfl e3
      (by rw [e2]; simp [phiM, phiM0, hopOldP]) (by decide)
      (fun x hx => ?_)
      (fun _ => by rw [e6 "b" (by decide)]; exact hC.mb (by rw [hp]; decide))
      (fun hh => by simp [hopOldP] at hh)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simpa [ρm] using e4
    · simpa [ρm] using e5
  ·
    obtain ⟨e1, e2, e3, e4⟩ := t2_bail hp2 hL.dead.2.2 (by rw [hml]; exact f_l2Pos)
    refine ⟨_, hr.stepsK (mI k) [2, 0, 0, 0, 0, 0, 0], hR.stepsM k [2, 0, 0, 0, 0, 0, 0]
        (by rw [e1]; exact hR.mem) ?_⟩
    exact hC.stepM (p := 184) (q := 186) (d := none) (zs := ["op", "p", "t", "m"]) (nw := []) hp rfl
      (fun _ _ => rfl) e4 rfl e3
      (by rw [e2]; simp [phiM, phiM0, hopOldP]) (by decide)
      (fun _ hx => nomatch hx)
      (fun _ => by rw [e4 "b" (by decide)]; exact hC.mb (by rw [hp]; decide))
      (fun hh => by simp [hopOldP] at hh)


/-! ## The walk's second read -/

/-- The instruction writes no `on` word and brings its CPU into
neither range of `OnK`, nor assigns a local those read. -/
def kOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "on" && (ins.nextPcs p).all fun q =>
    stayOK (fun p => p == 177 || p == 178) ["ml", "l2", "o"] p q ins.def? &&
    stayOK (rg 183 185) ["l2", "o"] p q ins.def?

def kPcs : List Nat := [38, 176, 178, 182, 279]

set_option maxRecDepth 100000 in
theorem tblK : allPcs progL.1 351 (fun p => kPcs.contains p) kOK = true := by
  decide +kernel

theorem OnK.congr {g g' : Store} {c : Cpu} (h : OnK g c) (hg : g' "on" = g "on") : OnK g' c := by
  unfold OnK; rw [hg]; exact h

theorem OnK.keep {g : Store} {c c' : Cpu} {d : Option String} (h : OnK g c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (h1 : stayOK (fun p => p == 177 || p == 178) ["ml", "l2", "o"] c.pc c'.pc d = true)
    (h2 : stayOK (rg 183 185) ["l2", "o"] c.pc c'.pc d = true) : OnK g c' := by
  refine ⟨fun hq hml => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound h1 (by simpa using hq)
    rw [hl "ml" (a2 _ (by simp)), hl "l2" (a2 _ (by simp))] at hml
    rw [hl "o" (a2 _ (by simp)), hl "l2" (a2 _ (by simp))]
    exact h.1 (by simpa using a1) hml
  · obtain ⟨a1, a2⟩ := stay_sound (R := rg 183 185) h2 (by simpa [rg] using hq)
    rw [hl "o" (a2 _ (by simp)), hl "l2" (a2 _ (by simp))]
    exact h.2 (by simpa [rg] using a1)

/-- `OnK` across a step. The two exchanges on `on` are the cases: a
blocker's own, of a thread that named no lock (turnstile2_w3.lean,
`Inv.on_zero`), and a waker's, which holds the chain of the lock the
thread named, as the walker does of the lock it read. -/
theorem onK_step (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) :
    ∀ c, OnK (step prog s k v).g ((step prog s k v).cpu c) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hK
  have hN : (s.cpu k).pc < 351 := by omega
  cases hx : kPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblK hN hx
    rw [← progL.2] at hi
    simp only [kOK, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨hpl, hw⟩, hq⟩ := ho
    obtain ⟨q1, q2⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    rw [step_plain hi hpl]
    intro c
    show OnK _ (upd s.cpu k _ c)
    by_cases e : c = k
    · subst e; rw [upd_same]
      exact ((hK c).congr (exec_keepsW hw _ _ _)).keep (exec_frame _ _ _ _) q1 q2
    · rw [upd_ne _ _ _ _ e]; exact (hK c).congr (exec_keepsW hw _ _ _)
  | true =>
    simp only [kPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    obtain ⟨W, hL, hC2⟩ := hT.lists
    have hC := hR.cpu k
    rcases hx with hp | hp | hp | hp | hp
    · -- 38: the blocker's exchange
      kf hp
      have hp2 : (s2.cpu (aI k)).pc = 17 := by rw [hC.apc, hp]; rfl
      have h0 : s.g "on" ((s.cpu k).l "self") = 0 := by
        rw [f_selfId, h.ids k, ← hR.mem.lw "on" (by decide)]
        exact Concurrency.Turnstile2.Inv.on_zero hT hL hC2 (aI k) hp2
      step_simp hp prog_eq
      intro c
      show OnK _ (upd s.cpu k _ c)
      by_cases e : c = k
      · subst e; rw [upd_same]; constructor <;> intro hq <;> simp at hq
      · rw [upd_ne _ _ _ _ e]
        have hpos := (h.cpu c).l2Pos
        have key : s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" → 167 ≤ (s.cpu c).pc →
            (s.cpu c).pc ≤ 214 →
            (s.g.set "on" ((s.cpu k).l "self") ((s.cpu k).l "l")) "on" ((s.cpu c).l "o") =
              (s.cpu c).l "l2" := fun e1 a b => by
          have hne : (s.cpu c).l "o" ≠ (s.cpu k).l "self" := fun e2 => by
            rw [e2, h0] at e1; exact hpos ⟨a, b⟩ e1.symm
          simp only [Store.set_def, hne, and_false, ↓reduceIte]; exact e1
        exact ⟨fun hq hml => key ((hK c).1 hq hml) (by omega) (by omega),
          fun hq => key ((hK c).2 hq) (by omega) (by omega)⟩
    · -- 176: the read
      step_simp hp prog_eq
      intro c
      show OnK _ (upd s.cpu k _ c)
      by_cases e : c = k
      · subst e; rw [upd_same]
        refine ⟨fun _ hml => ?_, fun hq => by simp at hq⟩
        simpa [upd_apply] using hml
      · rw [upd_ne _ _ _ _ e]; exact hK c
    · -- 178: the test
      have h1 := (hK k).1 (Or.inr hp)
      step_simp hp prog_eq
      intro c
      show OnK _ (upd s.cpu k _ c)
      by_cases e : c = k
      · subst e; rw [upd_same]
        split <;> rename_i hc
        · constructor <;> intro hq <;> simp at hq
        · refine ⟨fun hq => by simp at hq, fun _ => h1 ?_⟩
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
          exact hc.2
      · rw [upd_ne _ _ _ _ e]; exact hK c
    · exact ((h.cpu k).dead (Or.inr hp)).elim
    · -- 279: the waker's exchange
      have hp2 : (s2.cpu (aI k)).pc = 70 := by rw [hC.apc, hp]; rfl
      have ht : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
        simpa [ρa] using hC.la "t" (by rw [hp]; decide)
      have hl : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
        simpa [ρa] using hC.la "l" (by rw [hp]; decide)
      have hon : s.g "on" ((s.cpu k).l "t") = (s.cpu k).l "l" := by
        have := (hC2 (aI k)).onPop (Or.inr (by omega))
        rw [ht, hl, hR.mem.lw "on" (by decide)] at this; exact this
      have hrel : Holds (s.cpu k) ((s.cpu k).l "l") :=
        Or.inl ⟨Or.inr (by rw [hp]; decide), rfl⟩
      step_simp hp prog_eq
      intro c
      show OnK _ (upd s.cpu k _ c)
      by_cases e : c = k
      · subst e; rw [upd_same]; constructor <;> intro hq <;> simp at hq
      · rw [upd_ne _ _ _ _ e]
        have key : s.g "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" → hopNewP (s.cpu c).pc →
            (s.g.set "on" ((s.cpu k).l "t") 0) "on" ((s.cpu c).l "o") = (s.cpu c).l "l2" :=
          fun e1 hh => by
            have hne : (s.cpu c).l "o" ≠ (s.cpu k).l "t" := fun e2 => by
              rw [e2, hon] at e1
              exact e (h.chains.one c k _ (Or.inr (Or.inl ⟨hh, e1⟩)) hrel)
            simp only [Store.set_def, hne, and_false, ↓reduceIte]; exact e1
        exact ⟨fun hq hml => key ((hK c).1 hq hml) (by unfold hopNewP; omega),
          fun hq => key ((hK c).2 hq) (by unfold hopNewP; omega)⟩

/-! ## Every step -/

theorem plain_of_ops {tr : List Ent} {p : Nat} {cpu : Bool} {ins : Instr}
    (h : opsOK tr p cpu ins = true) : ins.plain = true := by
  cases ins <;> first | rfl | simp [opsOK] at h

theorem hand_step (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat)
    (hx : hPcs.contains (s.cpu k).pc = true) : View (step prog s k v) := by
  simp only [hPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hx
  rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp
  · exact v_0 h hT hr hR hK k v hp
  · exact v_1 h hT hr hR hK k v hp
  · exact v_2 h hT hr hR hK k v hp
  · exact v_3 h hT hr hR hK k v hp
  · exact v_23 h hT hr hR hK k v hp
  · exact v_24 h hT hr hR hK k v hp
  · exact v_25 h hT hr hR hK k v hp
  · exact v_28 h hT hr hR hK k v hp
  · exact v_32 h hT hr hR hK k v hp
  · exact v_33 h hT hr hR hK k v hp
  · exact v_37 h hT hr hR hK k v hp
  · exact v_62 h hT hr hR hK k v hp
  · exact v_65 h hT hr hR hK k v hp
  · exact v_81 h hT hr hR hK k v hp
  · exact v_82 h hT hr hR hK k v hp
  · exact v_88 h hT hr hR hK k v hp
  · exact v_89 h hT hr hR hK k v hp
  · exact v_90 h hT hr hR hK k v hp
  · exact v_94 h hT hr hR hK k v hp
  · exact v_160 h hT hr hR hK k v hp
  · exact v_161 h hT hr hR hK k v hp
  · exact v_162 h hT hr hR hK k v hp
  · exact v_169 h hT hr hR hK k v hp
  · exact v_170 h hT hr hR hK k v hp
  · exact v_171 h hT hr hR hK k v hp
  · exact v_174 h hT hr hR hK k v hp
  · exact v_178 h hT hr hR hK k v hp
  · exact v_179 h hT hr hR hK k v hp
  · exact v_182 h hT hr hR hK k v hp
  · exact v_184 h hT hr hR hK k v hp
  · exact v_186 h hT hr hR hK k v hp
  · exact v_213 h hT hr hR hK k v hp
  · exact v_216 h hT hr hR hK k v hp
  · exact v_217 h hT hr hR hK k v hp
  · exact v_218 h hT hr hR hK k v hp
  · exact v_219 h hT hr hR hK k v hp
  · exact v_220 h hT hr hR hK k v hp
  · exact v_222 h hT hr hR hK k v hp
  · exact v_224 h hT hr hR hK k v hp
  · exact v_241 h hT hr hR hK k v hp
  · exact v_242 h hT hr hR hK k v hp
  · exact v_243 h hT hr hR hK k v hp
  · exact v_246 h hT hr hR hK k v hp
  · exact v_248 h hT hr hR hK k v hp
  · exact v_279 h hT hr hR hK k v hp
  · exact v_287 h hT hr hR hK k v hp
  · exact v_295 h hT hr hR hK k v hp
  · exact v_335 h hT hr hR hK k v hp
  · exact v_336 h hT hr hR hK k v hp
  · exact v_343 h hT hr hR hK k v hp
  · exact v_344 h hT hr hR hK k v hp
  · exact v_348 h hT hr hR hK k v hp
  · exact v_349 h hT hr hR hK k v hp

/-- **The view across a step**: a state seen as a reachable state of
turnstile2.lean's program steps to one that is. -/
theorem view_step (h : Inv s) (hT : Concurrency.Turnstile2.Inv s2)
    (hr : Reach Concurrency.Turnstile2.prog (init (n + n)) s2) (hR : Rel s s2)
    (hK : ∀ c, OnK s.g (s.cpu c)) (k : Fin n) (v : Nat) : View (step prog s k v) := by
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ⟨s2, hr, hR⟩
  have hN : (s.cpu k).pc < 351 := by omega
  cases hh : hPcs.contains (s.cpu k).pc with
  | true => exact hand_step h hT hr hR hK k v hh
  | false =>
    cases ha : aPcs.contains (s.cpu k).pc with
    | true =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get tblA hN (by rw [ha]; rfl)
      rw [← progL.2] at hi
      have hpl : ins.plain = true := by
        simp only [aTab, aOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1
      exact ⟨_, hr.next (aI k) 0, hR.matchA hi hpl ho⟩
    | false =>
      cases hm : mPcs.contains (s.cpu k).pc with
      | true =>
        obtain ⟨ins, hi, ho⟩ := allPcs_get tblM hN (by rw [hm]; rfl)
        rw [← progL.2] at hi
        have hpl : ins.plain = true := by
          simp only [mTab, mOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1.1
        exact ⟨_, hr.next (mI k) 0, hR.matchM hi hpl ho⟩
      | false =>
        obtain ⟨ins, hi, ho⟩ := allPcs_get tblS hN (by rw [ha, hm, hh]; rfl)
        rw [← progL.2] at hi
        exact ⟨s2, hr, hR.stut hi ho⟩

/-! ## Every reachable state -/

theorem rel_init : Rel (init n) (init (n + n)) where
  mem := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => mask_zero.symm, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  cpu k := {
    aid := rfl
    mid := rfl
    apc := rfl
    mpc := by simp [phiM, phiM0, hopOldP, init]
    la := fun x hx => by simp [tracked, trA, lA, rg, init] at hx
    lm := fun x hx => by simp [tracked, trM, bM, rg, init] at hx
    ab := fun hh => by simp [lA, rg, init] at hh
    mb := fun hh => by simp [bM, rg, init] at hh
    mx := fun hh => by simp [hopOldP, init] at hh
    st2 := fun hh => by simp [init] at hh }

/-- The first invariant, the walk's second read, and the view. -/
structure VInv (s : Sys n) : Prop where
  inv : Inv s
  onK : ∀ c, OnK s.g (s.cpu c)
  view : View s

/-- **Every reachable state of the listing is seen as a reachable
state of turnstile2.lean's program**, on at most four CPUs (two
agents each, of that program's eight threads). -/
theorem vinv_reach (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (h : Reach prog (init n) s) :
    VInv s := by
  induction h with
  | refl => exact ⟨inv_init, fun c => by constructor <;> intro hq <;> simp [init] at hq,
      _, Reach.refl, rel_init⟩
  | next i v _ ih =>
    obtain ⟨hI, hK, s2, hr, hR⟩ := ih
    have hT := Concurrency.Turnstile2.inv_reach hn hr
    exact ⟨inv_step hI i v, onK_step hI hT hR hK i v, view_step hI hT hr hR hK i v⟩

/-- info: 'Concurrency.LendLock.vinv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vinv_reach

end Concurrency.LendLock
