-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile_step
import model.DRF

/-!
# concurrency/turnstile_tso.lean

The turnstile under x86-TSO (PLAN.md, "Memory model"; model/DRF.lean).
turnstile.lean and turnstile_step.lean prove the FIFO, ownership and
no-lost-wakeup theorems under SC. The structure's words (`lts`, `sobj`,
`head`, `tail`, `cnt`, `tnext`, `ts`) and the per-CPU `blk` are stored
plainly, under the chain lock, so the all-RMW reduction does not apply;
this module applies the footprint form of the data-race-freedom theorem
(`drf_tso_foot`), which lifts the one-lock restriction: the program has
a chain lock per chain, named by the local `b`, so several CPUs are in
sections at once, each holding its own.

The footprint. `Pend s j` is what CPU `j`'s buffer may hold: in the
block path's store window (pcs 21 to 35, the last the exchange that
publishes BLOCKED, which drains) the lock's word `lts[l]`, the words of
its turnstile (`sobj`, `head`, `tail`, `cnt` at `ts`), its own link
`tnext[self]`, its `blk` word and, after the link store, `tnext` of
every member of the lock's FIFO (the old tail is one; the local `tl` is
not tracked past the store, so the footprint is the FIFO, read off
memory); in the wake path's window (pcs 52 to 64, the last the CAS that
wakes) the lock's word, its turnstile's four, and `ts[t]` and `ts[n]`
of the popped thread and the next head. The disciplines are proved
(`footprint`): a plain store's word is in the footprint after it, the
footprint only grows until a draining instruction, a step by another
CPU does not shrink it, and, from the SC invariant, the footprints of
two CPUs, and a CPU's access to a protected word against another's
footprint, are apart (`norm_apart`, through the normal form `Nf`: lock
words differ because two CPUs in sections hold different locks; two
turnstiles differ because active ones are one to one with locks and a
handed-back one is its popped thread's; a thread is on one FIFO or
popped, and not both).

Two facts the invariant of turnstile.lean did not state are proved
here with it (`Inv2`, `Inv3`, one induction with `Inv`, `inv_all`): at
the wake CAS, whose turnstile `ts` names (the lock's, or the one handed
back with the last waiter), and that the next head is on the FIFO.

What is proved, for every TSO-reachable state `T` of `n <= NTHREADS`
CPUs (`turnstile_tso`): `T.view`, memory with every buffer drained, is
SC-reachable, so each theorem of turnstile_step.lean holds of it
(`fifos_tso`, `ownership_tso`, `active_named_tso`, with the CPUs' pcs and
locals `T`'s own); the chain lock's mutual exclusion and the no lost
wakeup at the CAS hold of `T` itself (`chain_exclusive_tso`,
`wake_finds_blocked_tso`; `state` is not a protected word, so memory
and the view agree on it, `state_agree`); and a CPU outside both store
windows has nothing buffered (`buffers_tso`).

What it does not cover. The FIFO theorems are of the drained memory:
the pending stores of the CPUs in a window are in it, not in `T.g`; a
reader outside the window sees `T.g` only at words that are not in any
footprint, and no program instruction reads a protected word outside its
section but the one initialising `ts[cpu + 1]`, which the footprint
keeps apart. Code outside the model that reads these words is outside the theorem. Preemption
inside a section is outside the model, as in model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Turnstile
open Model

variable {n : Nat}

/-- The words the module stores plainly. -/
def protW (x : String) : Prop :=
  x = "lts" ∨ x = "sobj" ∨ x = "tnext" ∨ x = "head" ∨ x = "tail" ∨ x = "cnt" ∨ x = "blk" ∨ x = "ts"

/-- The FIFO of lock `l`, read off memory: the chain of links from the
head of the lock's turnstile. -/
def InFifo (g : Store) (l x : Nat) : Prop :=
  ∃ L, Chain (Nxt g) (g "head" (g "lts" l)) L ∧ x ∈ L

/-- Inside the block path's stores and the instruction that drains them. -/
def inB (c : Cpu) : Prop := 21 ≤ c.pc ∧ c.pc ≤ 35
/-- Inside the wake path's stores and the compare-and-swap that drains them. -/
def inW (c : Cpu) : Prop := 52 ≤ c.pc ∧ c.pc ≤ 64

/-- The words CPU `j`'s buffer may hold in state `s`. -/
def Pend (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  ((inB (s.cpu j) ∨ inW (s.cpu j)) ∧
    ((w = "lts" ∧ x = (s.cpu j).l "l") ∨
     ((w = "sobj" ∨ w = "head" ∨ w = "tail" ∨ w = "cnt") ∧ x = (s.cpu j).l "ts"))) ∨
  (inB (s.cpu j) ∧
    ((w = "tnext" ∧ x = (s.cpu j).l "self") ∨ (w = "blk" ∧ x = (s.cpu j).id))) ∨
  (inB (s.cpu j) ∧ 30 ≤ (s.cpu j).pc ∧ w = "tnext" ∧ InFifo s.g ((s.cpu j).l "l") x) ∨
  (inW (s.cpu j) ∧ w = "ts" ∧
    (x = (s.cpu j).l "t" ∨ (x = (s.cpu j).l "n" ∧ (s.cpu j).l "n" ≠ 0)))

theorem set_ne' {g : Store} {a : String} {i v : Nat} {w : String} {y : Nat}
    (h : ¬ (w = a ∧ y = i)) : g.set a i v w y = g w y := by
  simp [Store.set_def, h]

/-- The instructions that write a shared word. -/
def _root_.Model.Instr.writer : Instr → Bool
  | .store .. | .fetchAdd .. | .cas .. | .xchg .. => true
  | _ => false

/-- A step writes at most the word its instruction names. -/
theorem step_writes (s : Sys n) (k : Fin n) (v : Nat) (w : String) (y : Nat)
    (h : (step prog s k v).g w y ≠ s.g w y) :
    ∃ ins r, prog[(s.cpu k).pc]? = some ins ∧ ins.ref? = some r ∧ ins.writer = true ∧
      w = r.name ∧ y = r.eval (s.cpu k) := by
  unfold step at h
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rw [hins] at h; exact absurd rfl h
  · rw [hins] at h
    cases ins with
    | switch a b => exact absurd rfl h
    | ctxinit t p => exact absurd rfl h
    | assign x e => exact absurd rfl h
    | choose x b => exact absurd rfl h
    | br c t => exact absurd rfl h
    | jmp t => exact absurd rfl h
    | label x => exact absurd rfl h
    | prim x => exact absurd rfl h
    | fence => exact absurd rfl h
    | load x r => exact absurd rfl h
    | store r e =>
      refine ⟨_, r, rfl, rfl, rfl, Classical.byContradiction fun hne => ?_⟩
      apply h
      simp only [execInstr]
      exact set_ne' (fun ⟨h1, h2⟩ => hne ⟨h1, h2⟩)
    | fetchAdd x r e =>
      refine ⟨_, r, rfl, rfl, rfl, Classical.byContradiction fun hne => ?_⟩
      apply h
      simp only [execInstr]
      exact set_ne' (fun ⟨h1, h2⟩ => hne ⟨h1, h2⟩)
    | xchg x r e =>
      refine ⟨_, r, rfl, rfl, rfl, Classical.byContradiction fun hne => ?_⟩
      apply h
      simp only [execInstr]
      exact set_ne' (fun ⟨h1, h2⟩ => hne ⟨h1, h2⟩)
    | cas x r a b =>
      refine ⟨_, r, rfl, rfl, rfl, Classical.byContradiction fun hne => ?_⟩
      apply h
      simp only [execInstr]
      split <;> first | rfl | exact set_ne' (fun ⟨h1, h2⟩ => hne ⟨h1, h2⟩)


/-! ## The program's own part of the discipline -/

theorem plain_ok (pc : Nat) (r : Ref) (e : Expr) (h : prog[pc]? = some (Instr.store r e)) :
    protW r.name := by
  have hlt : pc < 68 := by
    have := (List.getElem?_eq_some_iff.1 h).1; rw [prog_length] at this; exact this
  pc_cases pc : 68 with hp
  all_goals first | omega | (subst hp; simp [prog_eq] at h; try (obtain ⟨rfl, rfl⟩ := h; simp [protW]))

theorem no_switch (pc : Nat) (a b : Expr) (h : prog[pc]? = some (Instr.switch a b)) : False := by
  have hlt : pc < 68 := by
    have := (List.getElem?_eq_some_iff.1 h).1; rw [prog_length] at this; exact this
  pc_cases pc : 68 with hp
  all_goals first | omega | (subst hp; simp [prog_eq] at h)


/-! ## Who writes `lts` and `ts` -/

variable {s : Sys n}

theorem step_lts (s : Sys n) (k : Fin n) (v y : Nat) :
    (step prog s k v).g "lts" y = s.g "lts" y ∨
    ((s.cpu k).pc = 20 ∧ y = (s.cpu k).l "l" ∧ (step prog s k v).g "lts" y = (s.cpu k).l "ts") ∨
    ((s.cpu k).pc = 56 ∧ y = (s.cpu k).l "l" ∧ (step prog s k v).g "lts" y = 0) := by
  by_cases h68 : 68 ≤ (s.cpu k).pc
  · left; have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]
  pc_cases (s.cpu k).pc : 68 with hp
  all_goals first
    | omega
    | (step_simp hp prog_eq; by_cases hy : y = (s.cpu k).l "l" <;> simp [Store.set_def, upd_apply, hp, hy] <;> done)
    | (left; refine Classical.byContradiction fun hne => ?_
       obtain ⟨ins, r, hins, hr, hwr, hw, -⟩ := step_writes s k v "lts" y hne
       rw [hp, prog_eq] at hins; simp at hins; subst hins; simp [Instr.ref?] at hr; subst hr; simp at hw)


theorem step_ts (s : Sys n) (k : Fin n) (v y : Nat) :
    (step prog s k v).g "ts" y = s.g "ts" y ∨
    ((s.cpu k).pc = 2 ∧ y = (s.cpu k).id + 1 ∧ (step prog s k v).g "ts" y = (s.cpu k).id + 1) ∨
    ((s.cpu k).pc = 61 ∧ y = (s.cpu k).l "t" ∧ (step prog s k v).g "ts" y = (s.cpu k).l "m") ∨
    ((s.cpu k).pc = 62 ∧ y = (s.cpu k).l "n" ∧ (step prog s k v).g "ts" y = (s.cpu k).l "ts") := by
  by_cases hne : (step prog s k v).g "ts" y = s.g "ts" y
  · exact Or.inl hne
  right
  obtain ⟨ins, r, hins, hr, hwr, hw, hy⟩ := step_writes s k v "ts" y hne
  have hlt : (s.cpu k).pc < 68 := by
    have := (List.getElem?_eq_some_iff.1 hins).1; rw [prog_length] at this; exact this
  pc_cases (s.cpu k).pc : 68 with hp
  all_goals first
    | omega
    | (exfalso; rw [hp, prog_eq] at hins; simp at hins; subst hins
       simp [Instr.writer] at hwr <;> simp [Instr.ref?] at hr <;> subst hr <;> simp at hw <;> done)
    | (rw [hp, prog_eq] at hins; simp at hins; subst hins; simp [Instr.ref?] at hr; subst hr
       simp [Ref.eval_at, Expr.eval] at hy
       step_simp hp prog_eq; simp [Store.set_def, hp, hy])


/-! ## Facts from the invariant -/

section facts
variable {L : Nat → List Nat}

/-- A running (not asleep) thread's turnstile is not a popped thread's. -/
theorem Inv.ts_self_ne_popped (h : Inv s) (hL : ListsOK s L) {k j : Fin n}
    (hk3 : 3 ≤ (s.cpu k).pc) (hks : ¬ spinning (s.cpu k)) (hj : popping (s.cpu j))
    (hj62 : (s.cpu j).pc ≠ 62) :
    s.g "ts" ((s.cpu k).id + 1) ≠ s.g "ts" ((s.cpu j).l "t") := by
  obtain ⟨c', e, hsp⟩ := hL.popSpin j hj
  have hlive : live s ((s.cpu j).l "t") := ⟨c', e, by unfold spinning at hsp; omega⟩
  apply hL.ownInj _ _ (live_of h k hk3) hlive
  · intro e'
    have : c' = k := by
      apply h.thread_eq (c := c') (c' := k)
      rw [e, e']
    subst this; exact hks hsp
  · intro c3 ⟨hpc, hc⟩
    have hc3 : popping (s.cpu c3) := by unfold popping; omega
    rcases hc with ⟨ht, _⟩ | ⟨ht, _⟩
    · obtain ⟨c'', e'', hsp''⟩ := hL.popSpin c3 hc3
      have : c'' = k := by
        apply h.thread_eq (c := c'') (c' := k)
        rw [e'', ht]
      subst this; exact hks hsp''
    · have := hL.popU c3 j hc3 hj ht
      subst this; exact hj62 hpc

/-- The next head of a waker's lock is a member of its FIFO. -/
theorem Inv.n_mem (h : Inv s) (hL : ListsOK s L) {k : Fin n}
    (hp : 60 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 63) : (s.cpu k).l "n" ∈ L ((s.cpu k).l "l") := by
  have hk := h.cpu k
  have hact := hk.wActive (Or.inr hp)
  have hpop := hk.popped (by omega)
  have hn0 := hk.nSome hp
  have hc := hL.chain ((s.cpu k).l "l")
  rw [hact.1, hpop.2.1] at hc
  exact hc.head_mem hn0

end facts


/-! ## What the invariant leaves at pc 64

At the wake CAS the CPU has stored the pop's words, and the invariant
of turnstile.lean has stopped saying whose the turnstile in `ts` is:
after a last-waiter pop it is nobody's active one, after a pop that
leaves waiters it is the lock's. The footprint of the wake path needs
which. `Inv2` says, and is proved with `Inv`. -/

def Inv2 (s : Sys n) : Prop := ∀ j : Fin n, (s.cpu j).pc = 64 →
  ((s.cpu j).l "more" ≠ 0 →
    s.g "lts" ((s.cpu j).l "l") = (s.cpu j).l "ts" ∧ (s.cpu j).l "ts" ≠ 0) ∧
  ((s.cpu j).l "more" = 0 →
    (∀ l', s.g "lts" l' ≠ (s.cpu j).l "ts") ∧ (s.cpu j).l "ts" ≠ 0 ∧
    s.g "ts" ((s.cpu j).l "t") = (s.cpu j).l "ts")

theorem inv2_init : Inv2 (init n) := fun j hj => by simp [init] at hj

theorem inv2_step (h : Inv s) (h2 : Inv2 s) (k : Fin n) (v : Nat) : Inv2 (step prog s k v) := by
  obtain ⟨L, hL⟩ := h.lists
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    have hk := h.cpu j
    by_cases h68 : 68 ≤ (s.cpu j).pc
    · have hnone : prog[(s.cpu j).pc]? = none := by
        rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
      simp only [step, hnone] at hj ⊢
      exact h2 j hj
    by_cases e59 : (s.cpu j).pc = 59
    · have hp := e59
      revert hj
      step_simp hp prog_eq
      intro _
      have hz := hk.more59 hp
      have hd := hk.deact57 (by omega)
      have ho := hk.ownT (by omega)
      have hl := hk.lts57 (by omega)
      simp only [upd_apply, ite_true]
      refine ⟨fun hm => absurd hz hm, fun _ => ⟨hd, ?_, ho⟩⟩
      intro h0; have := hd ((s.cpu j).l "l"); rw [h0] at this; exact this hl
    by_cases e63 : (s.cpu j).pc = 63
    · have hp := e63
      revert hj
      step_simp hp prog_eq
      intro _
      have hw := hk.wActive (Or.inr ⟨by omega, by omega⟩)
      simp only [upd_apply, ite_true]
      refine ⟨fun _ => hw, fun hm => ?_⟩
      simp at hm
    revert hj
    pc_cases (s.cpu j).pc : 68 with hp
    all_goals first
      | omega
      | (step_simp hp prog_eq; intro hj; simp only [upd_same] at hj; (try split at hj) <;> omega)
  · have hcpu := step_cpu_ne (prog := prog) s k j v hjk
    rw [hcpu] at hj ⊢
    obtain ⟨ha, hb⟩ := h2 j hj
    have hjp : popping (s.cpu j) := by unfold popping; omega
    have hjc : inCrit (s.cpu j) := by unfold inCrit; omega
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨hl, hnz⟩ := ha hm
      refine ⟨?_, hnz⟩
      rcases step_lts s k v ((s.cpu j).l "l") with hh | ⟨hp, hy, _⟩ | ⟨hp, hy, _⟩
      · rw [hh]; exact hl
      · exfalso
        have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
        exact hjk (h.sameLock j k hjc hkc hy)
      · exfalso
        have hkc : inCrit (s.cpu k) := by unfold inCrit; omega
        exact hjk (h.sameLock j k hjc hkc hy)
    · obtain ⟨hl, hnz, hts⟩ := hb hm
      refine ⟨fun l' => ?_, hnz, ?_⟩
      · rcases step_lts s k v l' with hh | ⟨hp, hy, hv'⟩ | ⟨hp, hy, hv'⟩
        · rw [hh]; exact hl l'
        · rw [hv']
          have hk3 : 3 ≤ (s.cpu k).pc := by omega
          have hks : ¬ spinning (s.cpu k) := by unfold spinning; omega
          have := h.ts_self_ne_popped hL hk3 hks hjp (by omega)
          have hto := (h.cpu k).tsOwn20 hp
          rw [hto.1, ← hts]; exact this
        · rw [hv']; exact fun e => hnz e.symm
      · rcases step_ts s k v ((s.cpu j).l "t") with hh | ⟨hp, hy, _⟩ | ⟨hp, hy, _⟩ | ⟨hp, hy, _⟩
        · rw [hh]; exact hts
        · exfalso
          obtain ⟨c', e, hsp⟩ := hL.popSpin j hjp
          have : c' = k := by
            apply h.thread_eq (c := c') (c' := k)
            rw [e, hy]
          subst this; unfold spinning at hsp; omega
        · exfalso
          have hkp : popping (s.cpu k) := by unfold popping; omega
          have := hL.popU k j hkp hjp hy.symm
          exact hjk this.symm
        · exfalso
          have hmem := h.n_mem hL (k := k) ⟨by omega, by omega⟩
          have hnot := hL.popNot j hjp ((s.cpu k).l "l")
          exact hnot (hy ▸ hmem)


theorem inv_both (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Inv s ∧ Inv2 s :=
  Reach.inv (P := fun s => Inv s ∧ Inv2 s) ⟨inv_init hn, inv2_init⟩
    (fun s i v hs => ⟨inv_step s i v hs.1, inv2_step hs.1 hs.2 i v⟩) h

/-! ## Whose turnstile -/

/-- The pcs at which `ts` names the turnstile of the CPU's lock or the
one it has just handed back. -/
def tsValid (c : Cpu) : Prop :=
  (21 ≤ c.pc ∧ c.pc ≤ 36) ∨ (49 ≤ c.pc ∧ c.pc ≤ 64)

/-- A CPU with a valid `ts`: either it is the active turnstile of the
CPU's lock, or the CPU's popped thread's, and active for no lock. -/
theorem ts_class (h : Inv s) (h2 : Inv2 s) (c : Fin n) (hv : tsValid (s.cpu c)) :
    (s.g "lts" ((s.cpu c).l "l") = (s.cpu c).l "ts" ∧ (s.cpu c).l "ts" ≠ 0) ∨
    ((∀ l', s.g "lts" l' ≠ (s.cpu c).l "ts") ∧ (s.cpu c).l "ts" ≠ 0 ∧
      s.g "ts" ((s.cpu c).l "t") = (s.cpu c).l "ts" ∧ popping (s.cpu c) ∧
      ((s.cpu c).pc = 57 ∨ (s.cpu c).pc = 58 ∨ (s.cpu c).pc = 59 ∨ (s.cpu c).pc = 64)) := by
  have hk := h.cpu c
  unfold tsValid at hv
  by_cases e64 : (s.cpu c).pc = 64
  · obtain ⟨ha, hb⟩ := h2 c e64
    by_cases hm : (s.cpu c).l "more" = 0
    · right
      obtain ⟨x1, x2, x3⟩ := hb hm
      exact ⟨x1, x2, x3, by unfold popping; omega, Or.inr (Or.inr (Or.inr e64))⟩
    · exact Or.inl (ha hm)
  by_cases hd : 57 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 59
  · right
    have hd1 := hk.deact57 hd
    have hl := hk.lts57 hd
    refine ⟨hd1, ?_, hk.ownT (by omega), by unfold popping; omega, by omega⟩
    intro h0; have := hd1 ((s.cpu c).l "l"); rw [h0] at this; exact this hl
  · left
    by_cases hb : 21 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 36
    · exact hk.tsActive hb
    · exact hk.wActive (by omega)

/-- Two CPUs in sections have different turnstiles in `ts`. -/
theorem ts_apart (h : Inv s) (h2 : Inv2 s) {L : Nat → List Nat} (hL : ListsOK s L) {i j : Fin n}
    (hij : i ≠ j) (hi : tsValid (s.cpu i)) (hj : tsValid (s.cpu j)) :
    (s.cpu i).l "ts" ≠ (s.cpu j).l "ts" := by
  have hic : inCrit (s.cpu i) := by unfold tsValid at hi; unfold inCrit; omega
  have hjc : inCrit (s.cpu j) := by unfold tsValid at hj; unfold inCrit; omega
  have hlne : (s.cpu i).l "l" ≠ (s.cpu j).l "l" := fun e => hij (h.sameLock i j hic hjc e)
  intro heq
  rcases ts_class h h2 i hi with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases ts_class h h2 j hj with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4, b5⟩
  · apply hlne
    exact hL.ltsInj _ _ (by rw [a1]; exact a2) (by rw [a1, b1, heq])
  · exact b1 _ (by rw [a1, heq])
  · exact a1 _ (by rw [b1, ← heq])
  · -- both handed back: the popped threads are two, and own one turnstile each
    obtain ⟨ci, ei, hsi⟩ := hL.popSpin i a4
    obtain ⟨cj, ej, hsj⟩ := hL.popSpin j b4
    have htne : (s.cpu i).l "t" ≠ (s.cpu j).l "t" := fun e => hij (hL.popU i j a4 b4 e)
    have hneq := hL.ownInj ((s.cpu i).l "t") ((s.cpu j).l "t")
      ⟨ci, ei, by unfold spinning at hsi; omega⟩ ⟨cj, ej, by unfold spinning at hsj; omega⟩ htne
      (by
        intro c3 ⟨hpc, hc⟩
        have hc3 : popping (s.cpu c3) := by unfold popping; omega
        rcases hc with ⟨ht, _⟩ | ⟨ht, _⟩
        · have := hL.popU c3 i hc3 a4 ht
          subst this; omega
        · have := hL.popU c3 j hc3 b4 ht
          subst this; omega)
    exact hneq (by rw [a3, b3, heq])


/-! ## The words an instruction accesses -/

/-- The protected word CPU `i`'s next instruction reads or writes. -/
def AccW (s : Sys n) (i : Fin n) (w : String) (x : Nat) : Prop :=
  ∃ ins r, prog[(s.cpu i).pc]? = some ins ∧ ins.ref? = some r ∧ protW r.name ∧ w = r.name ∧
    x = r.eval (s.cpu i)

theorem acc_cases {s : Sys n} {i : Fin n} {w : String} {x : Nat} (h : AccW s i w x) :
    ((s.cpu i).pc = 2 ∧ w = "ts" ∧ x = (s.cpu i).id + 1) ∨
    ((s.cpu i).pc = 17 ∧ w = "lts" ∧ x = (s.cpu i).l "l") ∨
    ((s.cpu i).pc = 19 ∧ w = "ts" ∧ x = (s.cpu i).l "self") ∨
    ((s.cpu i).pc = 20 ∧ w = "lts" ∧ x = (s.cpu i).l "l") ∨
    ((s.cpu i).pc = 21 ∧ w = "sobj" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 23 ∧ w = "tnext" ∧ x = (s.cpu i).l "self") ∨
    ((s.cpu i).pc = 24 ∧ w = "head" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 26 ∧ w = "head" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 28 ∧ w = "tail" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 29 ∧ w = "tnext" ∧ x = (s.cpu i).l "tl") ∨
    ((s.cpu i).pc = 30 ∧ w = "tail" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 31 ∧ w = "cnt" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 32 ∧ w = "cnt" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 34 ∧ w = "blk" ∧ x = (s.cpu i).id) ∨
    ((s.cpu i).pc = 44 ∧ w = "lts" ∧ x = (s.cpu i).l "l") ∨
    ((s.cpu i).pc = 49 ∧ w = "head" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 50 ∧ w = "tnext" ∧ x = (s.cpu i).l "t") ∨
    ((s.cpu i).pc = 51 ∧ w = "head" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 52 ∧ w = "cnt" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 53 ∧ w = "cnt" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 55 ∧ w = "tail" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 56 ∧ w = "lts" ∧ x = (s.cpu i).l "l") ∨
    ((s.cpu i).pc = 57 ∧ w = "sobj" ∧ x = (s.cpu i).l "ts") ∨
    ((s.cpu i).pc = 60 ∧ w = "ts" ∧ x = (s.cpu i).l "n") ∨
    ((s.cpu i).pc = 61 ∧ w = "ts" ∧ x = (s.cpu i).l "t") ∨
    ((s.cpu i).pc = 62 ∧ w = "ts" ∧ x = (s.cpu i).l "n") := by
  obtain ⟨ins, r, hins, hr, hprot, hw, hx⟩ := h
  have hlt : (s.cpu i).pc < 68 := by
    have := (List.getElem?_eq_some_iff.1 hins).1; rw [prog_length] at this; exact this
  pc_cases (s.cpu i).pc : 68 with hp
  all_goals first
    | omega
    | (rw [hp, prog_eq] at hins; simp at hins; subst hins; simp [Instr.ref?] at hr <;> subst hr <;>
         simp [protW] at hprot <;> done)
    | (rw [hp, prog_eq] at hins; simp at hins; subst hins; simp [Instr.ref?] at hr; subst hr
       simp [Ref.eval_at, Expr.eval] at hw hx; simp [hp, hw, hx])


theorem step_head (s : Sys n) (k : Fin n) (v y : Nat) :
    (step prog s k v).g "head" y = s.g "head" y ∨
    (((s.cpu k).pc = 26 ∨ (s.cpu k).pc = 51) ∧ y = (s.cpu k).l "ts") := by
  by_cases hne : (step prog s k v).g "head" y = s.g "head" y
  · exact Or.inl hne
  right
  obtain ⟨ins, r, hins, hr, hwr, hw, hy⟩ := step_writes s k v "head" y hne
  have hlt : (s.cpu k).pc < 68 := by
    have := (List.getElem?_eq_some_iff.1 hins).1; rw [prog_length] at this; exact this
  pc_cases (s.cpu k).pc : 68 with hp
  all_goals first
    | omega
    | (exfalso; rw [hp, prog_eq] at hins; simp at hins; subst hins
       simp [Instr.writer] at hwr <;> simp [Instr.ref?] at hr <;> subst hr <;> simp at hw <;> done)
    | (rw [hp, prog_eq] at hins; simp at hins; subst hins; simp [Instr.ref?] at hr; subst hr
       simp [Ref.eval_at, Expr.eval] at hy; simp [hp, hy])

theorem step_tnext (s : Sys n) (k : Fin n) (v y : Nat) :
    (step prog s k v).g "tnext" y = s.g "tnext" y ∨
    ((s.cpu k).pc = 23 ∧ y = (s.cpu k).l "self") ∨ ((s.cpu k).pc = 29 ∧ y = (s.cpu k).l "tl") := by
  by_cases hne : (step prog s k v).g "tnext" y = s.g "tnext" y
  · exact Or.inl hne
  right
  obtain ⟨ins, r, hins, hr, hwr, hw, hy⟩ := step_writes s k v "tnext" y hne
  have hlt : (s.cpu k).pc < 68 := by
    have := (List.getElem?_eq_some_iff.1 hins).1; rw [prog_length] at this; exact this
  pc_cases (s.cpu k).pc : 68 with hp
  all_goals first
    | omega
    | (exfalso; rw [hp, prog_eq] at hins; simp at hins; subst hins
       simp [Instr.writer] at hwr <;> simp [Instr.ref?] at hr <;> subst hr <;> simp at hw <;> done)
    | (rw [hp, prog_eq] at hins; simp at hins; subst hins; simp [Instr.ref?] at hr; subst hr
       simp [Ref.eval_at, Expr.eval] at hy; simp [hp, hy])


/-! ## FIFO members -/

section fifo
variable {L : Nat → List Nat}

theorem fifo_mem (hL : ListsOK s L) {l x : Nat} (hx : InFifo s.g l x) : x ∈ L l := by
  obtain ⟨L1, hc, hm⟩ := hx
  have := Chain.unique (R := Nxt s.g) (fun a b b' h1 h2 => Nxt_functional h1 h2) hc (hL.chain l)
  rw [this] at hm; exact hm

theorem of_mem_fifo (hL : ListsOK s L) {l x : Nat} (hx : x ∈ L l) : InFifo s.g l x :=
  ⟨L l, hL.chain l, hx⟩

/-- A thread is on a FIFO only for the lock its CPU is on. -/
theorem self_notin (h : Inv s) (hL : ListsOK s L) {i j : Fin n} (hij : i ≠ j)
    (hic : inCrit (s.cpu i)) (hjc : inCrit (s.cpu j)) :
    (s.cpu i).id + 1 ∉ L ((s.cpu j).l "l") := by
  intro hm
  obtain ⟨c, e, hl, _⟩ := hL.mem _ _ hm
  have : c = i := h.thread_eq (c := c) (c' := i) e
  subst this
  exact hij (h.sameLock c j hic hjc hl)

theorem fifo_ne (h : Inv s) (hL : ListsOK s L) {i j : Fin n} (hij : i ≠ j)
    (hic : inCrit (s.cpu i)) (hjc : inCrit (s.cpu j)) {x : Nat}
    (hx : x ∈ L ((s.cpu i).l "l")) (hy : x ∈ L ((s.cpu j).l "l")) : False :=
  hij (h.sameLock i j hic hjc (hL.mem_unique hx hy))

/-- The tail a block path is about to link behind is on its FIFO. -/
theorem tl_mem (h : Inv s) (hL : ListsOK s L) {i : Fin n} (hp : (s.cpu i).pc = 29) :
    (s.cpu i).l "tl" ∈ L ((s.cpu i).l "l") := by
  have hk := h.cpu i
  have hic : inCrit (s.cpu i) := by unfold inCrit; omega
  have hact := hk.tsActive (by omega)
  have hno : ∀ c, ¬ tailStale (s.cpu c) ((s.cpu i).l "l") := by
    intro c ⟨hl, hc⟩
    have hcc : inCrit (s.cpu c) := by unfold inCrit; omega
    have := h.sameLock c i hcc hic hl
    subst this; omega
  have htail := hL.tailOK _ hno
  have hhd := hk.hLoaded (Or.inr (by omega))
  have hh0 := hk.hSome28 (by omega)
  have hc := hL.chain ((s.cpu i).l "l")
  rw [hact.1] at hc htail
  have hmem := hc.head_mem (by rw [← hhd]; exact hh0)
  have hltl := hk.tlLoaded hp
  cases hlast : (L ((s.cpu i).l "l")).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hlast; rw [hlast] at hmem; simp at hmem
  | some a =>
    rw [hlast] at htail
    simp at htail
    rw [hltl, htail]; exact mem_of_getLast? hlast

/-- The head a waker has just read is on its FIFO. -/
theorem t_mem (h : Inv s) (hL : ListsOK s L) {i : Fin n} (hp : 50 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 51) :
    (s.cpu i).l "t" ∈ L ((s.cpu i).l "l") := by
  have hk := h.cpu i
  have hact := hk.wActive (Or.inl ⟨by omega, by omega⟩)
  have hth := hk.tHead hp
  have hc := hL.chain ((s.cpu i).l "l")
  rw [hact.1, ← hth.1] at hc
  exact hc.head_mem hth.2

/-- A waker's next head, if there is one, is on its FIFO. -/
theorem n_mem' (h : Inv s) (hL : ListsOK s L) {i : Fin n}
    (hp : (52 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 56) ∨ (60 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 63))
    (hn : (s.cpu i).l "n" ≠ 0) : (s.cpu i).l "n" ∈ L ((s.cpu i).l "l") := by
  rcases hp with hp | hp
  · have hk := h.cpu i
    have hact := hk.wActive (Or.inl ⟨by omega, by omega⟩)
    have hpop := hk.popped (by omega)
    have hc := hL.chain ((s.cpu i).l "l")
    rw [hact.1, hpop.2.1] at hc
    exact hc.head_mem hn
  · exact Inv.n_mem h hL hp

end fifo


/-! ## Apartness -/

section apart
variable {L : Nat → List Nat}

theorem inCrit_of_pend {c : Cpu} (h : inB c ∨ inW c) : inCrit c := by
  unfold inB inW at h; unfold inCrit; omega

theorem tsValid_of_pend {c : Cpu} (h : inB c ∨ inW c) : tsValid c := by
  unfold inB inW at h; unfold tsValid; omega

/-- Footprint of CPU `i` against CPU `j`'s pending words, the `lts`,
`sobj`, `head`, `tail`, `cnt` and `blk` names. -/
theorem apart_lts (h : Inv s) {i j : Fin n} (hij : i ≠ j) (hic : inCrit (s.cpu i)) (hjc : inCrit (s.cpu j)) :
    (s.cpu i).l "l" ≠ (s.cpu j).l "l" := fun e => hij (h.sameLock i j hic hjc e)

theorem ids_ne (h : Inv s) {i j : Fin n} (hij : i ≠ j) : (s.cpu i).id ≠ (s.cpu j).id := fun e => hij (Fin.ext (by rw [h.ids i, h.ids j] at e; exact e))


/-- A footprint word in normal form. -/
def Nf (L : Nat → List Nat) (s : Sys n) (i : Fin n) (w : String) (x : Nat) : Prop :=
  (inCrit (s.cpu i) ∧ w = "lts" ∧ x = (s.cpu i).l "l") ∨
  (tsValid (s.cpu i) ∧ (w = "sobj" ∨ w = "head" ∨ w = "tail" ∨ w = "cnt") ∧ x = (s.cpu i).l "ts") ∨
  (w = "blk" ∧ x = (s.cpu i).id) ∨
  (inCrit (s.cpu i) ∧ w = "tnext" ∧ x = (s.cpu i).id + 1) ∨
  (inCrit (s.cpu i) ∧ w = "tnext" ∧ x ∈ L ((s.cpu i).l "l")) ∨
  (¬ spinning (s.cpu i) ∧ ¬ appended (s.cpu i) ∧ w = "ts" ∧ x = (s.cpu i).id + 1) ∨
  (popping (s.cpu i) ∧ w = "ts" ∧ x = (s.cpu i).l "t") ∨
  (inCrit (s.cpu i) ∧ w = "ts" ∧ x ∈ L ((s.cpu i).l "l"))

theorem norm_apart (h : Inv s) (h2 : Inv2 s) (hL : ListsOK s L) {i j : Fin n} (hij : i ≠ j)
    {w : String} {x : Nat} (hi : Nf L s i w x) (hj : Nf L s j w x) : False := by
  have hid : (s.cpu i).id + 1 ≠ (s.cpu j).id + 1 := fun e => hij (Fin.ext (by
    have := h.ids i; have := h.ids j; omega))
  unfold Nf at hj
  rcases hj with ⟨hjc, rfl, hx⟩ | ⟨hjv, rfl | rfl | rfl | rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨hjc, rfl, hx⟩ |
    ⟨hjc, rfl, hx⟩ | ⟨hjs, hja, rfl, hx⟩ | ⟨hjp, rfl, hx⟩ | ⟨hjc, rfl, hx⟩ <;>
  unfold Nf at hi <;> simp at hi
  · exact apart_lts h hij hi.1 hjc (hi.2.symm.trans hx)
  all_goals first
    | exact ts_apart h h2 hL hij hi.1 hjv (hi.2.symm.trans hx)
    | skip
  · exact hij (Fin.ext (by have := h.ids i; have := h.ids j; have := hi.symm.trans hx; omega))
  · rcases hi with hi | hi
    · exact hid (hi.2.symm.trans hx)
    · exact self_notin h hL (i := j) (j := i) hij.symm hjc hi.1 (hx ▸ hi.2)
  · rcases hi with hi | hi
    · exact self_notin h hL hij hi.1 hjc (hi.2 ▸ hx)
    · exact fifo_ne h hL hij hi.1 hjc hi.2 hx
  · rcases hi with hi | hi | hi
    · exact hid (hi.2.2.symm.trans hx)
    · obtain ⟨c', e, hsp⟩ := hL.popSpin i hi.1
      have : c' = j := h.thread_eq (c := c') (c' := j) (by rw [e, ← hi.2, hx])
      subst this; exact hjs hsp
    · obtain ⟨c, e, hl, hr⟩ := hL.mem _ _ (hx ▸ hi.2)
      have : c = j := h.thread_eq (c := c) (c' := j) e
      subst this; rcases hr with hr | hr
      · exact hja hr
      · exact hjs hr
  · rcases hi with hi | hi | hi
    · obtain ⟨c', e, hsp⟩ := hL.popSpin j hjp
      have : c' = i := h.thread_eq (c := c') (c' := i) (by rw [e, ← hx, hi.2.2])
      subst this; exact hi.1 hsp
    · exact hij (hL.popU i j hi.1 hjp (hi.2.symm.trans hx))
    · exact hL.popNot j hjp _ (hx ▸ hi.2)
  · rcases hi with hi | hi | hi
    · obtain ⟨c, e, hl, hr⟩ := hL.mem _ _ hx
      have : c = i := h.thread_eq (c := c) (c' := i) (by rw [e, hi.2.2])
      subst this; rcases hr with hr | hr
      · exact hi.2.1 hr
      · exact hi.1 hr
    · exact hL.popNot i hi.1 _ (hi.2 ▸ hx)
    · exact fifo_ne h hL hij hi.1 hjc hi.2 hx


/-- The next head at the wake CAS: gone with the last waiter, else on
the lock's FIFO. -/
def Inv3 (s : Sys n) : Prop := ∀ j : Fin n, (s.cpu j).pc = 64 →
  ((s.cpu j).l "more" = 0 → (s.cpu j).l "n" = 0) ∧
  ((s.cpu j).l "more" ≠ 0 → (s.cpu j).l "n" ≠ 0 ∧ InFifo s.g ((s.cpu j).l "l") ((s.cpu j).l "n"))

/-- The next head of a CPU whose pending `ts[n]` counts is on its FIFO. -/
theorem n_mem3 (h : Inv s) (hL : ListsOK s L) (h3 : Inv3 s) {i : Fin n}
    (hp : 52 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 64) (hn : (s.cpu i).l "n" ≠ 0) :
    (s.cpu i).l "n" ∈ L ((s.cpu i).l "l") := by
  by_cases e64 : (s.cpu i).pc = 64
  · obtain ⟨a, b⟩ := h3 i e64
    by_cases hm : (s.cpu i).l "more" = 0
    · exact absurd (a hm) hn
    · exact fifo_mem hL (b hm).2
  by_cases hz : 55 ≤ (s.cpu i).pc ∧ (s.cpu i).pc ≤ 59
  · exact absurd ((h.cpu i).nZero hz) hn
  · exact n_mem' h hL (by omega) hn

theorem fpI (h : Inv s) (hL : ListsOK s L) (h3 : Inv3 s) {i : Fin n} {w : String} {x : Nat}
    (hf : Pend s i w x ∨ AccW s i w x) : Nf L s i w x := by
  have hk := h.cpu i
  rcases hf with hp | ha
  · unfold Pend at hp
    rcases hp with ⟨hs, ⟨hw, hx⟩ | ⟨hw, hx⟩⟩ | ⟨hb, ⟨hw, hx⟩ | ⟨hw, hx⟩⟩ | ⟨hb, h30, hw, hf⟩ |
      ⟨hW, hw, hx | ⟨hx, hn⟩⟩
    · exact Or.inl ⟨inCrit_of_pend hs, hw, hx⟩
    · exact Or.inr (Or.inl ⟨tsValid_of_pend hs, hw, hx⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨inCrit_of_pend (Or.inl hb), hw,
        hx.trans (hk.self (by unfold inB at hb; omega))⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hw, hx⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨inCrit_of_pend (Or.inl hb), hw, fifo_mem hL hf⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold inW at hW; unfold popping; omega, hw, hx⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨inCrit_of_pend (Or.inr hW), hw,
        hx ▸ n_mem3 h hL h3 (by unfold inW at hW; omega) hn⟩))))))
  · have hnc : ∀ P, (s.cpu i).pc = P → 14 ≤ P → P ≤ 65 → (P ≤ 36 ∨ 44 ≤ P) → inCrit (s.cpu i) := by
      intro P hp h1 h2 h3; unfold inCrit; omega
    have hsv : ∀ P, (s.cpu i).pc = P → ((21 ≤ P ∧ P ≤ 36) ∨ (49 ≤ P ∧ P ≤ 64)) → tsValid (s.cpu i) := by
      intro P hp h1; unfold tsValid; omega
    rcases acc_cases ha with ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ |
      ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ |
      ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ |
      ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ |
      ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩ | ⟨hp, hw, hx⟩
    · -- pc 2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold spinning; omega,
        by unfold appended; omega, hw, hx⟩)))))
    · exact Or.inl ⟨hnc 17 hp (by omega) (by omega) (by omega), hw, hx⟩
    · -- pc 19
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold spinning; omega,
        by unfold appended; omega, hw, hx.trans (hk.self (by omega))⟩)))))
    · exact Or.inl ⟨hnc 20 hp (by omega) (by omega) (by omega), hw, hx⟩
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 21
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hnc 23 hp (by omega) (by omega) (by omega), hw,
        hx.trans (hk.self (by omega))⟩)))   -- 23
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 24
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 26
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 28
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnc 29 hp (by omega) (by omega) (by omega), hw,
        hx ▸ tl_mem h hL hp⟩))))   -- 29
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 30
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 31
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 32
    · exact Or.inr (Or.inr (Or.inl ⟨hw, hx⟩))   -- 34
    · exact Or.inl ⟨hnc 44 hp (by omega) (by omega) (by omega), hw, hx⟩   -- 44
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 49
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnc 50 hp (by omega) (by omega) (by omega), hw,
        hx ▸ t_mem h hL (by omega)⟩))))   -- 50
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 51
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 52
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 53
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 55
    · exact Or.inl ⟨hnc 56 hp (by omega) (by omega) (by omega), hw, hx⟩   -- 56
    · exact Or.inr (Or.inl ⟨hsv _ hp (by omega), by simp [hw], hx⟩)   -- 57
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnc 60 hp (by omega) (by omega) (by omega),
        hw, hx ▸ n_mem' h hL (Or.inr ⟨by omega, by omega⟩) (hk.nSome ⟨by omega, by omega⟩)⟩))))))   -- 60
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold popping; omega, hw, hx⟩))))))   -- 61
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnc 62 hp (by omega) (by omega) (by omega),
        hw, hx ▸ n_mem' h hL (Or.inr ⟨by omega, by omega⟩) (hk.nSome ⟨by omega, by omega⟩)⟩))))))   -- 62


/-- A step by another CPU leaves a lock's FIFO alone, for a lock whose
chain section a CPU is in. -/
theorem fifo_frame (h : Inv s) (hL : ListsOK s L) {k j : Fin n} (hkj : k ≠ j)
    (hjc : inCrit (s.cpu j)) (v : Nat) {x : Nat} (hx : InFifo s.g ((s.cpu j).l "l") x) :
    InFifo (step prog s k v).g ((s.cpu j).l "l") x := by
  have hxL := fifo_mem hL hx
  refine ⟨L ((s.cpu j).l "l"), ?_, hxL⟩
  have hkk := h.cpu k
  have hlts : (step prog s k v).g "lts" ((s.cpu j).l "l") = s.g "lts" ((s.cpu j).l "l") := by
    rcases step_lts s k v ((s.cpu j).l "l") with hh | ⟨hp, hy, _⟩ | ⟨hp, hy, _⟩
    · exact hh
    · exact absurd (h.sameLock k j (by unfold inCrit; omega) hjc hy.symm) hkj
    · exact absurd (h.sameLock k j (by unfold inCrit; omega) hjc hy.symm) hkj
  have hhead : (step prog s k v).g "head" (s.g "lts" ((s.cpu j).l "l")) =
      s.g "head" (s.g "lts" ((s.cpu j).l "l")) := by
    rcases step_head s k v (s.g "lts" ((s.cpu j).l "l")) with hh | ⟨hp, hy⟩
    · exact hh
    · exfalso
      have hact : s.g "lts" ((s.cpu k).l "l") = (s.cpu k).l "ts" ∧ (s.cpu k).l "ts" ≠ 0 := by
        rcases hp with hp | hp
        · exact hkk.tsActive (by omega)
        · exact hkk.wActive (Or.inl ⟨by omega, by omega⟩)
      have := hL.ltsInj _ _ (by rw [hact.1]; exact hact.2) (hact.1.trans hy.symm)
      exact hkj (h.sameLock k j (by unfold inCrit; omega) hjc this)
  rw [hlts, hhead]
  refine Chain.congr_on (hL.chain _) (fun a ha b => ?_)
  have hun : (step prog s k v).g "tnext" a = s.g "tnext" a := by
    rcases step_tnext s k v a with hh | ⟨hp, hy⟩ | ⟨hp, hy⟩
    · exact hh
    · exfalso
      obtain ⟨c, e, _, hr⟩ := hL.mem _ _ ha
      have : c = k := h.thread_eq (c := c) (c' := k) (by rw [e, hy, hkk.self (by omega)])
      subst this
      rcases hr with hr | hr
      · unfold appended at hr; omega
      · unfold spinning at hr; omega
    · exfalso
      exact fifo_ne h hL hkj (by unfold inCrit; omega) hjc (hy ▸ tl_mem h hL hp) ha
  simp only [Nxt, hun]


theorem inv3_init : Inv3 (init n) := fun j hj => by simp [init] at hj

theorem inv3_step (h : Inv s) (h3 : Inv3 s) (k : Fin n) (v : Nat) : Inv3 (step prog s k v) := by
  obtain ⟨L, hL⟩ := h.lists
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    have hk := h.cpu j
    by_cases h68 : 68 ≤ (s.cpu j).pc
    · have hnone : prog[(s.cpu j).pc]? = none := by
        rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
      simp only [step, hnone] at hj ⊢
      exact h3 j hj
    by_cases e59 : (s.cpu j).pc = 59
    · have hp := e59
      revert hj
      step_simp hp prog_eq
      intro _
      have hz := hk.more59 hp
      have hn0 := hk.nZero (by omega)
      simp only [upd_apply, ite_true]
      exact ⟨fun _ => hn0, fun hm => absurd hz hm⟩
    by_cases e63 : (s.cpu j).pc = 63
    · have hp := e63
      revert hj
      step_simp hp prog_eq
      intro _
      have hn0 := hk.nSome ⟨by omega, by omega⟩
      have hm := n_mem' h hL (i := j) (Or.inr ⟨by omega, by omega⟩) hn0
      simp only [upd_apply, ite_true]
      refine ⟨fun hm' => by simp at hm', fun _ => ⟨hn0, of_mem_fifo hL hm⟩⟩
    revert hj
    pc_cases (s.cpu j).pc : 68 with hp
    all_goals first
      | omega
      | (step_simp hp prog_eq; intro hj; simp only [upd_same] at hj; (try split at hj) <;> omega)
  · have hcpu := step_cpu_ne (prog := prog) s k j v hjk
    rw [hcpu] at hj ⊢
    obtain ⟨ha, hb⟩ := h3 j hj
    refine ⟨ha, fun hm => ?_⟩
    obtain ⟨hn0, hf⟩ := hb hm
    exact ⟨hn0, fifo_frame h hL (Ne.symm hjk) (by unfold inCrit; omega) v hf⟩


/-- Inside a store window an instruction that does not drain keeps the
locals the footprint is read from, and stays in its window. -/
theorem own_step (s : Sys n) (k : Fin n) (v : Nat)
    (hp : (21 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 34) ∨ (52 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 63)) :
    ((step prog s k v).cpu k).id = (s.cpu k).id ∧
    ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" ∧
    ((step prog s k v).cpu k).l "ts" = (s.cpu k).l "ts" ∧
    ((step prog s k v).cpu k).l "self" = (s.cpu k).l "self" ∧
    ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t" ∧
    ((step prog s k v).cpu k).l "n" = (s.cpu k).l "n" ∧
    ((21 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 34) →
      21 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 35 ∧
      (30 ≤ (s.cpu k).pc → 30 ≤ ((step prog s k v).cpu k).pc)) ∧
    ((52 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 63) →
      52 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 64) := by
  pc_cases (s.cpu k).pc : 68 with hq
  all_goals first
    | omega
    | (step_simp hq prog_eq; simp [upd_apply] <;> (try split) <;> omega)


theorem stored_ok (s : Sys n) (k : Fin n) (v : Nat) (r : Ref) (e : Expr)
    (hins : prog[(s.cpu k).pc]? = some (Instr.store r e)) (hno29 : (s.cpu k).pc ≠ 29)
    (hn62 : (s.cpu k).pc = 62 → (s.cpu k).l "n" ≠ 0) :
    Pend (step prog s k v) k r.name (r.eval (s.cpu k)) := by
  have hlt : (s.cpu k).pc < 68 := by
    have := (List.getElem?_eq_some_iff.1 hins).1; rw [prog_length] at this; exact this
  pc_cases (s.cpu k).pc : 68 with hp
  all_goals first
    | omega
    | (exfalso; rw [hp, prog_eq] at hins; simp at hins; done)
    | (rw [hp, prog_eq] at hins; simp at hins; obtain ⟨rfl, rfl⟩ := hins
       step_simp hp prog_eq
       simp [Pend, inB, inW, upd_apply, Ref.eval_at, Expr.eval]; done)
    | (rw [hp, prog_eq] at hins; simp at hins; obtain ⟨rfl, rfl⟩ := hins
       have h62 := hn62 hp
       step_simp hp prog_eq
       simp [Pend, inB, inW, upd_apply, Ref.eval_at, Expr.eval, h62])


theorem stored_29 (h : Inv s) (k : Fin n) (v : Nat) (r : Ref) (e : Expr)
    (hins : prog[(s.cpu k).pc]? = some (Instr.store r e)) (hp : (s.cpu k).pc = 29) :
    Pend (step prog s k v) k r.name (r.eval (s.cpu k)) := by
  obtain ⟨L, hL⟩ := h.lists
  have hk := h.cpu k
  have hmem := tl_mem h hL hp
  have hnz := (hL.chain ((s.cpu k).l "l")).mem_ne_zero (by
    have := hL.chain ((s.cpu k).l "l"); exact hmem)
  have hact := hk.tsActive (by omega)
  have hltl := hk.tlLoaded hp
  obtain ⟨L', hL'⟩ := (inv_step s k v h).lists
  revert hL'
  rw [hp, prog_eq] at hins; simp at hins; obtain ⟨rfl, rfl⟩ := hins
  step_simp hp prog_eq
  intro hL'
  simp only [Pend, inB, inW, upd_apply, ite_true, Ref.eval_at, Expr.eval, Ref.at_name]
  right; right; left
  refine ⟨⟨by omega, by omega⟩, by omega, trivial, ?_⟩
  have h30 := hL'.tail30 k (by simp [upd_apply])
  simp [upd_apply, Store.set_def] at h30 ⊢
  apply of_mem_fifo hL'
  rw [hltl] at hnz ⊢
  exact h30 hnz


theorem inv_all (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Inv s ∧ Inv2 s ∧ Inv3 s :=
  Reach.inv (P := fun s => Inv s ∧ Inv2 s ∧ Inv3 s) ⟨inv_init hn, inv2_init, inv3_init⟩
    (fun s i v hs => ⟨inv_step s i v hs.1, inv2_step hs.1 hs.2.1 i v, inv3_step hs.1 hs.2.2 i v⟩) h

theorem pend_win {s : Sys n} {j : Fin n} {w : String} {x : Nat} (hp : Pend s j w x) :
    inB (s.cpu j) ∨ inW (s.cpu j) := by
  unfold Pend at hp
  rcases hp with ⟨hs, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hW, _⟩
  · exact hs
  · exact Or.inl hb
  · exact Or.inl hb
  · exact Or.inr hW

/-- The FIFO survives the block path's stores after the link. -/
theorem fifo_own (s : Sys n) (k : Fin n) (v : Nat) (hp : 30 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 34)
    {x : Nat}
    (hx : InFifo s.g ((s.cpu k).l "l") x) : InFifo (step prog s k v).g ((s.cpu k).l "l") x := by
  obtain ⟨L1, hc, hm⟩ := hx
  have h1 : ∀ y, (step prog s k v).g "lts" y = s.g "lts" y := fun y => by
    rcases step_lts s k v y with hh | ⟨h2, _⟩ | ⟨h2, _⟩ <;> first | exact hh | omega
  have h2 : ∀ y, (step prog s k v).g "head" y = s.g "head" y := fun y => by
    rcases step_head s k v y with hh | ⟨h2, _⟩ <;> first | exact hh | omega
  have h3 : ∀ y, (step prog s k v).g "tnext" y = s.g "tnext" y := fun y => by
    rcases step_tnext s k v y with hh | ⟨h2, _⟩ | ⟨h2, _⟩ <;> first | exact hh | omega
  refine ⟨L1, ?_, hm⟩
  rw [h1, h2]
  exact Chain.congr_on hc (fun a _ b => by simp only [Nxt, h3])

theorem footprint (hn : n ≤ NTHREADS) :
    Footprint (n := n) prog protW (Pend : Sys n → Fin n → String → Nat → Prop) where
  plain := fun pc r e h => plain_ok pc r e h
  pendProt := fun s j w k hp => by
    unfold Pend at hp; unfold protW
    rcases hp with ⟨-, ⟨hw, -⟩ | ⟨hw, -⟩⟩ | ⟨-, ⟨hw, -⟩ | ⟨hw, -⟩⟩ | ⟨-, -, hw, -⟩ | ⟨-, hw, -⟩ <;>
      first | (subst hw; simp) | (rcases hw with rfl | rfl | rfl | rfl <;> simp)
  noSwitch := fun s _ k a b h w x _ => no_switch _ a b h
  keepOwn := by
    intro s hr k v ins hins hdr w x hp
    have hwn := pend_win hp
    have hwin : (21 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 34) ∨ (52 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 63) := by
      unfold inB inW at hwn
      by_cases e35 : (s.cpu k).pc = 35
      · exfalso; rw [e35, prog_eq] at hins; simp at hins; subst hins; simp [Instr.drains] at hdr
      by_cases e64 : (s.cpu k).pc = 64
      · exfalso; rw [e64, prog_eq] at hins; simp at hins; subst hins; simp [Instr.drains] at hdr
      omega
    obtain ⟨e_id, e_l, e_ts, e_self, e_t, e_n, win1, win2⟩ := own_step s k v hwin
    unfold Pend at hp ⊢
    unfold inB inW at hp ⊢
    rw [e_id, e_l, e_ts, e_self, e_t, e_n]
    rcases hp with ⟨hs, hc⟩ | ⟨hb, hc⟩ | ⟨hb, h30, hw', hf⟩ | ⟨hW, hc⟩
    · refine Or.inl ⟨?_, hc⟩
      rcases hs with hs | hs
      · exact Or.inl ⟨(win1 (by omega)).1, (win1 (by omega)).2.1⟩
      · exact Or.inr ⟨(win2 (by omega)).1, (win2 (by omega)).2⟩
    · exact Or.inr (Or.inl ⟨⟨(win1 (by omega)).1, (win1 (by omega)).2.1⟩, hc⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨⟨(win1 (by omega)).1, (win1 (by omega)).2.1⟩,
        (win1 (by omega)).2.2 h30, hw', fifo_own s k v ⟨h30, by omega⟩ hf⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨(win2 (by omega)).1, (win2 (by omega)).2⟩, hc⟩))
  keepOther := by
    intro s hr k j v hjk w x hp
    obtain ⟨h, h2, h3⟩ := inv_all hn hr
    obtain ⟨L, hL⟩ := h.lists
    have hcpu := step_cpu_ne (prog := prog) s k j v hjk
    have hw := pend_win hp
    unfold Pend at hp ⊢
    rw [hcpu]
    rcases hp with h1 | h1 | ⟨hb, h30, hw', hf⟩ | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨hb, h30, hw', fifo_frame h hL (Ne.symm hjk)
        (inCrit_of_pend (Or.inl hb)) v hf⟩))
    · exact Or.inr (Or.inr (Or.inr h1))
  stored := by
    intro s hr k v r e hins
    obtain ⟨h, h2, h3⟩ := inv_all hn hr
    by_cases h29 : (s.cpu k).pc = 29
    · exact stored_29 h k v r e hins h29
    · exact stored_ok s k v r e hins h29 (fun hp => (h.cpu k).nSome ⟨by omega, by omega⟩)
  apartPend := by
    intro s hr i j hij w x hi hj
    obtain ⟨h, h2, h3⟩ := inv_all hn hr
    obtain ⟨L, hL⟩ := h.lists
    exact norm_apart h h2 hL hij (fpI h hL h3 (Or.inl hi)) (fpI h hL h3 (Or.inl hj))
  apartAcc := by
    intro s hr i j hij ins r hins hrf hp hj
    obtain ⟨h, h2, h3⟩ := inv_all hn hr
    obtain ⟨L, hL⟩ := h.lists
    exact norm_apart h h2 hL hij (fpI h hL h3 (Or.inr ⟨ins, r, hins, hrf, hp, rfl, rfl⟩))
      (fpI h hL h3 (Or.inl hj))

end apart

/-! ## The theorems under TSO -/

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable view, and every
buffered store is in its CPU's footprint. -/
theorem turnstile_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.view ∧ BufIn Pend T :=
  drf_tso_foot (footprint hn) h

/-- A CPU outside the two store windows has nothing pending: after the
chain lock's release, and before the stores of the next section. -/
theorem buffers_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : (T.cpu j).pc < 21 ∨ (35 < (T.cpu j).pc ∧ (T.cpu j).pc < 52) ∨ 64 < (T.cpu j).pc) :
    T.buf j = [] := by
  cases hb : T.buf j with
  | nil => rfl
  | cons e rest =>
    exfalso
    have := pend_win ((turnstile_tso hn h).2 j e (by rw [hb]; exact List.mem_cons_self))
    unfold inB inW at this
    simp only [SysT.view_cpu] at this
    omega

/-- The chain lock's mutual exclusion under TSO. -/
theorem chain_exclusive_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (c c' : Fin n)
    (hc : inCrit (T.cpu c)) (hc' : inCrit (T.cpu c')) (hb : (T.cpu c).l "b" = (T.cpu c').l "b") :
    c = c' :=
  chain_exclusive hn (turnstile_tso hn h).1 c c' hc hc' hb

/-- A waker at the wake CAS finds the thread it popped BLOCKED and
asleep on its CPU: no lost wakeup, under TSO. The state word is not
among the protected ones, so `T.g` and the drained memory agree on it. -/
theorem wake_finds_blocked_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 64) :
    T.view.g "state" ((T.cpu c).l "t") = BLOCKED ∧
    ∃ c', c'.val + 1 = (T.cpu c).l "t" ∧ spinning (T.cpu c') :=
  wake_finds_blocked hn (turnstile_tso hn h).1 c hp

/-- `state` is read the same from memory and from the drained view. -/
theorem state_agree (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) (τ : Nat) :
    T.view.g "state" τ = T.g "state" τ := by
  obtain ⟨hr, hb⟩ := turnstile_tso hn h
  simp only [SysT.view_g]
  apply drainAll_at
  intro j e he ⟨h1, _⟩
  have := (footprint hn).pendProt _ _ _ _ (hb j e he)
  rw [h1] at this
  simp [protW] at this

/-- The FIFO, ownership and no-lost-wakeup theorems of turnstile_step.lean,
of the drained state of every TSO-reachable state: the same words, with
the pending stores of the CPU inside a store window in. -/
theorem fifos_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    ∃ L : Nat → List Nat,
      (∀ l, Chain (Nxt T.view.g) (T.view.g "head" (T.view.g "lts" l)) (L l) ∧ (L l).Nodup) ∧
      (∀ l τ, τ ∈ L l → ∃ c : Fin n, c.val + 1 = τ ∧ (T.cpu c).l "l" = l ∧
          (appended (T.cpu c) ∨ (spinning (T.cpu c) ∧ T.view.g "state" τ = BLOCKED))) ∧
      (∀ l l' τ, τ ∈ L l → τ ∈ L l' → l = l') ∧
      (∀ l, (∀ c, ¬ cntLow (T.cpu c) l) → (∀ c, ¬ cntHigh (T.cpu c) l) →
          T.view.g "cnt" (T.view.g "lts" l) = (L l).length) ∧
      (∀ l, (∀ c, ¬ tailStale (T.cpu c) l) →
          T.view.g "tail" (T.view.g "lts" l) = (L l).getLast?.getD 0) :=
  fifos hn (turnstile_tso hn h).1

theorem ownership_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    (∀ τ τ', live T.view τ → live T.view τ' → τ ≠ τ' → (∀ c, ¬ swapWin (T.cpu c) τ τ') →
        T.view.g "ts" τ ≠ T.view.g "ts" τ') ∧
    (∀ τ, live T.view τ → live T.view (T.view.g "ts" τ)) :=
  ownership hn (turnstile_tso hn h).1

theorem active_named_tso (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    (∀ l, T.view.g "lts" l ≠ 0 → (∀ c, ¬ sobjWin (T.cpu c) (T.view.g "lts" l)) →
        T.view.g "sobj" (T.view.g "lts" l) = l) ∧
    (∀ u, 1 ≤ u → u ≤ NTHREADS → (∀ l, T.view.g "lts" l ≠ u) → (∀ c, ¬ sobjWin (T.cpu c) u) →
        T.view.g "head" u = 0 ∧ T.view.g "tail" u = 0 ∧ T.view.g "cnt" u = 0 ∧ T.view.g "sobj" u = 0) :=
  active_named hn (turnstile_tso hn h).1

end tso

/-- info: 'Concurrency.Turnstile.turnstile_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms turnstile_tso

/-- info: 'Concurrency.Turnstile.fifos_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fifos_tso

end Concurrency.Turnstile
