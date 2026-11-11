-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile_step
import model.Progress

/-!
# concurrency/turnstile_fifo.lean

The turnstile's queue discipline: the thread a wake takes is the
oldest on the lock, and a sleeper at position `p` is taken within `p`
wakes of the threads ahead of it (PLAN.md, proof backlog, "that the
thread woken is the oldest"; concurrency/INVARIANTS.md, "Release wakes
one"). Proof-only, over concurrency/turnstile.lean's program and
invariant; nothing here is printed.

turnstile_step.lean's `fifos` says what a lock's FIFO is in a state:
the `tnext` chain from its turnstile's head, without repeats, of
threads blocked on that lock. It does not say how the FIFO moves.
Here it is followed across every step. The link is a function, so a
state has one FIFO per lock (`ListsOK.unique`), and the FIFO after a
step is computed from the FIFO before (`fifoAfter`, `fifo_step`): the
blocker's head store (pc 26) and link store (pc 29) append its thread
at the tail, the waker's head store (pc 51) drops the head, and none
of the other sixty-five instructions changes any lock's FIFO.

What is proved, for any number of CPUs up to the model's four threads
under every interleaving of turnstile.lean's test, in which a CPU
that holds a chain lock blocks on a lock or wakes one of its waiters
as it chooses:

* `pop_head`: at the waker's head store the thread it holds is the
  FIFO's first.
* `enrol_last`: a blocker's store puts its thread behind every thread
  that was on the FIFO.
* `queued_step`: a step leaves a queued thread's position alone
  unless it is a pop of its lock, which moves it up one place or,
  from the head, takes it.
* `wake_order`: while a thread at position `p` of lock `l`'s FIFO is
  still on it, at most `p + 1` pops of `l` are made (model/
  Progress.lean's form: the steps counted are the pops of `l`, the
  ranking is the position).
* `leaves_by_pop`: a queued thread leaves its FIFO only from the head,
  by a pop of that lock that takes it; `wake_finds_blocked` then has
  the waker's compare-and-swap find it BLOCKED.

So the wakes of a lock take its sleepers in the order they enrolled:
none overtakes, and the `p`-th in line is taken by the `p`-th wake.

What this is and is not, for the adaptive lock. The adaptive lock's
enrolment is `turnstile_block` and its pop is `turnstile_wakeone`,
both called with the chain lock held, which is how this program's
test calls them; so of the emitted C the order of wakes is this
FIFO's. It is not yet a theorem of concurrency/adaptive.lean's
program, whose turnstile is a membership word and a count with no
order in it and whose pop is a `choose`: no theorem relates that
abstraction to these bodies (the calls name them, HACKING.md). The
relation is a forward simulation in model/Sim.lean's form, as
scheduler/whole_r.lean is for the loop's calls: adaptive.lean's
program with `block` and `wakeone` in its two calls, related to
adaptive.lean's own by "enrolled on `l`" being "on `l`'s FIFO" and
the count being its length. It would make the good pick that
adaptive_bound.lean assumes a theorem (`pop_head`: the head is on the
FIFO) and carry `wake_order` to the lock's own steps. It is owed.

And it is an order among wakes, not a promise of the lock: the
adaptive lock barges, so the thread woken contends again and, losing,
enrols again at the tail (`enrol_last`).

Assumptions beyond the model: turnstile.lean's; sequential
consistency (the FIFO's words are plain stores under the chain lock;
turnstile_tso.lean carries the state theorems to x86-TSO, and the
count over a trace is stated of this semantics only).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Turnstile
open Model

variable {n : Nat} {s : Sys n}

/-! ## The FIFO is the state's -/

/-- Two witnesses of the same state are the same lists: a FIFO is the
chain from its turnstile's head, and the link is a function. -/
theorem ListsOK.unique {L L' : Nat → List Nat} (h : ListsOK s L) (h' : ListsOK s L') (l : Nat) :
    L l = L' l :=
  Chain.unique (R := Nxt s.g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) (h.chain l) (h'.chain l)

/-- Lock `l`'s FIFO after a step of CPU `k`: the blocker's head store
(26) and link store (29) append its thread, the waker's head store
(51) drops the head, and no other instruction changes it. -/
def fifoAfter (s : Sys n) (k : Fin n) (L : Nat → List Nat) (l : Nat) : List Nat :=
  if (s.cpu k).l "l" = l ∧ ((s.cpu k).pc = 26 ∨ (s.cpu k).pc = 29) then L l ++ [k.val + 1]
  else if (s.cpu k).l "l" = l ∧ (s.cpu k).pc = 51 then (L l).tail
  else L l

theorem chain_keep {L : Nat → List Nat} (hL : ListsOK s L) {g' : Store} (l : Nat)
    (hhead : g' "head" (g' "lts" l) = s.g "head" (s.g "lts" l))
    (hnext : ∀ a, a ∈ L l → g' "tnext" a = s.g "tnext" a) :
    Chain (Nxt g') (g' "head" (g' "lts" l)) (L l) := by
  rw [hhead]
  exact (hL.chain l).congr_on (fun a ha b => by unfold Nxt; rw [hnext a ha])

set_option hygiene false in
/-- One pc of `fifo_chain` that writes no word of a FIFO. -/
macro "ff_k " hp:ident : tactic => `(tactic| (
  have e : fifoAfter s k L l = L l := by simp [fifoAfter, $hp:ident]
  rw [e]
  step_simp $hp prog_eq
  first
  | exact hL.chain l
  | exact chain_keep hL l (by simp [Store.set_def]) (fun a _ => by simp [Store.set_def])))

set_option maxHeartbeats 4000000 in
/-- After any step, the chain from each lock's head is `fifoAfter`. -/
theorem fifo_chain {L : Nat → List Nat} (h : Inv s) (hL : ListsOK s L) (k : Fin n) (v : Nat)
    (l : Nat) :
    Chain (Nxt (step prog s k v).g)
      ((step prog s k v).g "head" ((step prog s k v).g "lts" l)) (fifoAfter s k L l) := by
  have hk := h.cpu k
  have hidk := h.ids k
  pc_cases (s.cpu k).pc : 68 with hp
  · ff_k hp   -- 0
  · ff_k hp   -- 1
  · ff_k hp   -- 2
  · ff_k hp   -- 3
  · ff_k hp   -- 4
  · ff_k hp   -- 5
  · ff_k hp   -- 6
  · ff_k hp   -- 7
  · ff_k hp   -- 8
  · ff_k hp   -- 9
  · ff_k hp   -- 10
  · ff_k hp   -- 11
  · ff_k hp   -- 12
  · ff_k hp   -- 13
  · ff_k hp   -- 14
  · ff_k hp   -- 15
  · ff_k hp   -- 16
  · ff_k hp   -- 17
  · ff_k hp   -- 18
  · ff_k hp   -- 19
  · -- 20: the donation; the lock's FIFO was empty and is
    have e : fifoAfter s k L l = L l := by simp [fifoAfter, hp]
    have hd := ((inv_step s k v h).cpu k).donatePath
    rw [e]
    simp only [step, prog_eq, hp, List.getElem?_cons_succ, List.getElem?_cons_zero, execInstr,
      Expr.eval, Ref.eval, Ref.at, upd_same] at hd
    step_simp hp prog_eq
    by_cases hl : l = (s.cpu k).l "l"
    · have h0 := (hk.tsOwn20 hp).2
      have hnil : L l = [] := by
        have := hL.chain l
        rw [hl, h0, hL.dead.1] at this
        rw [hl]; exact this.zero
      have hh := (hd (by omega)).1
      rw [hnil, hl]
      simp only [Store.set_def, and_self, ↓reduceIte, String.reduceEq, false_and] at hh ⊢
      rw [hh]; exact .nil
    · exact chain_keep hL l (by simp [Store.set_def, hl]) (fun a _ => by simp [Store.set_def])
  · ff_k hp   -- 21
  · ff_k hp   -- 22
  · -- 23: the blocker clears its own link; it is on no FIFO
    have e : fifoAfter s k L l = L l := by simp [fifoAfter, hp]
    have hself := hk.self (by omega)
    have hnm := h.not_member hL k ⟨by unfold appended; omega, by unfold spinning; omega⟩ l
    rw [e]
    step_simp hp prog_eq
    refine chain_keep hL l (by simp [Store.set_def]) (fun a ha => ?_)
    have : a ≠ (s.cpu k).l "self" := fun e => hnm (by rw [← hself, ← e]; exact ha)
    simp [Store.set_def, this]
  · ff_k hp   -- 24
  · ff_k hp   -- 25
  · -- 26: the first waiter: the head store
    have hself := hk.self (by omega)
    obtain ⟨hact, hne0⟩ := hk.tsActive (by omega)
    have hh0 : s.g "head" ((s.cpu k).l "ts") = 0 := by
      rw [← hk.hLoaded (by omega)]; exact hk.hNone26 hp
    have htn0 := hk.tnextSelf (by omega)
    step_simp hp prog_eq
    by_cases hl : l = (s.cpu k).l "l"
    · have hnil : L l = [] := by
        have := hL.chain l
        rw [hl, hact, hh0] at this
        rw [hl]; exact this.zero
      have e : fifoAfter s k L l = [k.val + 1] := by simp [fifoAfter, hp, hl, hl ▸ hnil]
      rw [e, hl]
      simp only [Store.set_def, String.reduceEq, false_and, ↓reduceIte, hact, and_self, hself, hidk]
      refine .cons (by omega) ?_ .nil
      show (s.g.set "head" ((s.cpu k).l "ts") (k.val + 1)) "tnext" (k.val + 1) = 0
      simp only [Store.set_def, String.reduceEq, false_and, ↓reduceIte]
      rw [← hidk]; exact htn0
    · have hl' : ¬ (s.cpu k).l "l" = l := fun e' => hl e'.symm
      have e : fifoAfter s k L l = L l := by simp [fifoAfter, hp, hl']
      rw [e]
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e' =>
        hl (hL.ltsInj _ _ (by rw [hact]; exact hne0) (by rw [hact, e'])).symm
      exact chain_keep hL l (by simp [Store.set_def, hne]) (fun a _ => by simp [Store.set_def])
  · ff_k hp   -- 27
  · ff_k hp   -- 28
  · -- 29: a later waiter: the link store at the tail
    have hself := hk.self (by omega)
    have hroles : ¬ appended (s.cpu k) ∧ ¬ spinning (s.cpu k) :=
      ⟨by unfold appended; omega, by unfold spinning; omega⟩
    have hin : inCrit (s.cpu k) := by unfold inCrit; omega
    obtain ⟨hact, hne0⟩ := hk.tsActive (by omega)
    have htl := hk.tlLoaded hp
    have hhd : s.g "head" ((s.cpu k).l "ts") ≠ 0 := by
      rw [← hk.hLoaded (by omega)]; exact hk.hSome28 (by omega)
    have htn0 := hk.tnextSelf (by omega)
    obtain ⟨htail, -⟩ := h.clean_fifo hL k hin (by simp [tailStale, hp]) (by simp [cntLow, hp])
      (by simp [cntHigh, hp])
    rw [hact] at htail
    have hch0 := hL.chain ((s.cpu k).l "l")
    rw [hact] at hch0
    have hLne : L ((s.cpu k).l "l") ≠ [] := fun e => by
      have := hch0.head_cases; rw [e] at this
      rcases this with e' | e'
      · exact hhd e'
      · simp at e'
    have hlast : (L ((s.cpu k).l "l")).getLast? = some ((s.cpu k).l "tl") := by
      rw [htl, htail]
      cases hL' : (L ((s.cpu k).l "l")).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hL') hLne
      | some a => rfl
    have htlm : (s.cpu k).l "tl" ∈ L ((s.cpu k).l "l") := mem_of_getLast? hlast
    have hnomem := h.not_member hL k hroles
    have hselftl : (s.cpu k).id + 1 ≠ (s.cpu k).l "tl" := fun e => hnomem _ (e ▸ htlm)
    step_simp hp prog_eq
    by_cases hl : l = (s.cpu k).l "l"
    · have e : fifoAfter s k L l = L l ++ [k.val + 1] := by simp [fifoAfter, hp, hl]
      rw [e, hl]
      show Chain (Nxt _) (s.g "head" (s.g "lts" ((s.cpu k).l "l"))) _
      refine Chain.append_last (hL.chain _) (hL.nodup _) hlast
        (fun x _ hx b => by simp [Nxt, Store.set_def, hx])
        (by simp [Nxt, Store.set_def, hself, hidk]) (by omega) ?_
      have : k.val + 1 ≠ (s.cpu k).l "tl" := by rw [← hidk]; exact hselftl
      simp only [Nxt, Store.set_def, this, and_false, ↓reduceIte]
      rw [← hidk]; exact htn0
    · have hl' : ¬ (s.cpu k).l "l" = l := fun e' => hl e'.symm
      have e : fifoAfter s k L l = L l := by simp [fifoAfter, hp, hl']
      rw [e]
      refine chain_keep hL l (by simp [Store.set_def]) (fun a ha => ?_)
      have : a ≠ (s.cpu k).l "tl" := fun e' => hl (hL.mem_unique ha (e' ▸ htlm))
      simp [Store.set_def, this]
  · ff_k hp   -- 30
  · ff_k hp   -- 31
  · ff_k hp   -- 32
  · ff_k hp   -- 33
  · ff_k hp   -- 34
  · ff_k hp   -- 35
  · ff_k hp   -- 36
  · ff_k hp   -- 37
  · ff_k hp   -- 38
  · ff_k hp   -- 39
  · ff_k hp   -- 40
  · ff_k hp   -- 41
  · ff_k hp   -- 42
  · ff_k hp   -- 43
  · ff_k hp   -- 44
  · ff_k hp   -- 45
  · ff_k hp   -- 46
  · ff_k hp   -- 47
  · ff_k hp   -- 48
  · ff_k hp   -- 49
  · ff_k hp   -- 50
  · -- 51: the pop: the head store
    obtain ⟨hact, hne0⟩ := hk.wActive (by omega)
    obtain ⟨hth, ht0⟩ := hk.tHead (by omega)
    have hnn := hk.nNext hp
    step_simp hp prog_eq
    by_cases hl : l = (s.cpu k).l "l"
    · have hch := hL.chain ((s.cpu k).l "l")
      rw [hact, ← hth] at hch
      obtain ⟨h', L', eL, hr, hc'⟩ := hch.uncons ht0
      have e : fifoAfter s k L l = L' := by simp [fifoAfter, hp, hl, eL]
      have hh' : h' = (s.cpu k).l "n" := by rw [hnn]; exact hr.symm
      rw [e, hl]
      simp only [Store.set_def, String.reduceEq, false_and, ↓reduceIte, hact, and_self]
      rw [← hh']
      exact hc'.congr_on (fun a _ b => by simp [Nxt, Store.set_def])
    · have hl' : ¬ (s.cpu k).l "l" = l := fun e' => hl e'.symm
      have e : fifoAfter s k L l = L l := by simp [fifoAfter, hp, hl']
      rw [e]
      have hne : s.g "lts" l ≠ (s.cpu k).l "ts" := fun e' =>
        hl (hL.ltsInj _ _ (by rw [hact]; exact hne0) (by rw [hact, e'])).symm
      exact chain_keep hL l (by simp [Store.set_def, hne]) (fun a _ => by simp [Store.set_def])
  · ff_k hp   -- 52
  · ff_k hp   -- 53
  · ff_k hp   -- 54
  · ff_k hp   -- 55
  · -- 56: the last waiter is gone; the lock gives the turnstile back
    have e : fifoAfter s k L l = L l := by simp [fifoAfter, hp]
    obtain ⟨hact, -⟩ := hk.wActive (by omega)
    have hh0 := (hk.tail56 (by omega)).2.2
    rw [e]
    step_simp hp prog_eq
    by_cases hl : l = (s.cpu k).l "l"
    · have hnil : L l = [] := by
        have := hL.chain l
        rw [hl, hact, hh0] at this
        rw [hl]; exact this.zero
      rw [hnil, hl]
      simp only [Store.set_def, and_self, ↓reduceIte, String.reduceEq, false_and]
      rw [hL.dead.1]; exact .nil
    · exact chain_keep hL l (by simp [Store.set_def, hl]) (fun a _ => by simp [Store.set_def])
  · ff_k hp   -- 57
  · ff_k hp   -- 58
  · ff_k hp   -- 59
  · ff_k hp   -- 60
  · ff_k hp   -- 61
  · ff_k hp   -- 62
  · ff_k hp   -- 63
  · have e : fifoAfter s k L l = L l := by simp [fifoAfter, hp]   -- 64
    rw [e]
    by_cases h0 : s.g "state" ((s.cpu k).l "t") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      exact chain_keep hL l (by simp [Store.set_def]) (fun a _ => by simp [Store.set_def])
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      exact hL.chain l
  · ff_k hp   -- 65
  · ff_k hp   -- 66
  · ff_k hp   -- 67
  · have e : fifoAfter s k L l = L l := by
      have h1 : ¬ (s.cpu k).pc = 26 := by omega
      have h2 : ¬ (s.cpu k).pc = 29 := by omega
      have h3 : ¬ (s.cpu k).pc = 51 := by omega
      simp [fifoAfter, h1, h2, h3]
    have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have e2 : step prog s k v = s := by simp only [step, hnone]
    rw [e, e2]; exact hL.chain l

/-- **What a step does to a FIFO.** The FIFOs of the state after a
step are `fifoAfter` of those before: an append at the tail by the
blocker's store, the head dropped by the waker's, otherwise the
same. -/
theorem fifo_step {L L' : Nat → List Nat} (h : Inv s) (hL : ListsOK s L) (k : Fin n) (v : Nat)
    (hL' : ListsOK (step prog s k v) L') (l : Nat) : L' l = fifoAfter s k L l :=
  Chain.unique (R := Nxt (step prog s k v).g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2)
    (hL'.chain l) (fifo_chain h hL k v l)

/-- **The pop takes the head.** At the waker's head store the thread
it holds is the first of the lock's FIFO. -/
theorem pop_head {L : Nat → List Nat} (h : Inv s) (hL : ListsOK s L) (k : Fin n)
    (hp : (s.cpu k).pc = 51) :
    L ((s.cpu k).l "l") = (s.cpu k).l "t" :: (L ((s.cpu k).l "l")).tail := by
  obtain ⟨hact, -⟩ := (h.cpu k).wActive (by omega)
  obtain ⟨hth, ht0⟩ := (h.cpu k).tHead (by omega)
  have hch := hL.chain ((s.cpu k).l "l")
  rw [hact, ← hth] at hch
  obtain ⟨h', L', eL, -, -⟩ := hch.uncons ht0
  rw [eL]; rfl

/-! ## A sleeper's position -/

/-- Thread `τ` is at position `p` of lock `l`'s FIFO, the head at 0. -/
def Queued (s : Sys n) (l τ p : Nat) : Prop :=
  ∃ L, ListsOK s L ∧ ∃ pre post, L l = pre ++ τ :: post ∧ pre.length = p

/-- CPU `k`'s next step is a pop of lock `l`: the waker's head store. -/
def popsOf (l : Nat) (s : Sys n) (k : Fin n) : Prop := (s.cpu k).pc = 51 ∧ (s.cpu k).l "l" = l

/-- A step leaves a queued thread where it is, unless it is a pop of
its lock; a pop moves it one place up, or, from the head, takes it. -/
theorem queued_step (h : Inv s) (k : Fin n) (v : Nat) {l τ p : Nat} (hq : Queued s l τ p) :
    (¬ popsOf l s k ∧ Queued (step prog s k v) l τ p) ∨
    (popsOf l s k ∧ 0 < p ∧ Queued (step prog s k v) l τ (p - 1)) ∨
    (popsOf l s k ∧ p = 0 ∧ (s.cpu k).l "t" = τ ∧ ∀ p', ¬ Queued (step prog s k v) l τ p') := by
  obtain ⟨L, hL, pre, post, e, hlen⟩ := hq
  obtain ⟨L', hL'⟩ := (inv_step s k v h).lists
  have hf := fifo_step h hL k v hL' l
  unfold fifoAfter at hf
  by_cases ha : (s.cpu k).l "l" = l ∧ ((s.cpu k).pc = 26 ∨ (s.cpu k).pc = 29)
  · simp only [ha, true_and, ↓reduceIte] at hf
    refine Or.inl ⟨fun hpop => by unfold popsOf at hpop; omega,
      L', hL', pre, post ++ [k.val + 1], ?_, hlen⟩
    rw [hf, e]; simp
  · by_cases hb : (s.cpu k).l "l" = l ∧ (s.cpu k).pc = 51
    · simp only [ha, hb, and_self, ↓reduceIte] at hf
      have hpop : popsOf l s k := ⟨hb.2, hb.1⟩
      cases pre with
      | nil =>
        simp only [List.nil_append] at e
        simp only [List.length_nil] at hlen
        refine Or.inr (Or.inr ⟨hpop, hlen.symm, ?_, ?_⟩)
        · have := pop_head h hL k hb.2
          rw [hb.1, e] at this
          exact (List.cons.inj this).1.symm
        · rintro p' ⟨L'', hL'', pre', post', e', -⟩
          have hnd := hL.nodup l
          rw [e] at hnd
          have hmem : τ ∈ post := by
            have : L'' l = post := by rw [hL''.unique hL' l, hf, e]; rfl
            rw [← this, e']; simp
          exact (List.nodup_cons.1 hnd).1 hmem
      | cons a pre' =>
        refine Or.inr (Or.inl ⟨hpop, by simp at hlen; omega, L', hL', pre', post, ?_, ?_⟩)
        · rw [hf, e]; rfl
        · simp at hlen; omega
    · simp only [ha, hb, ↓reduceIte] at hf
      exact Or.inl ⟨fun hpop => hb ⟨hpop.2, hpop.1⟩, L', hL', pre, post, hf ▸ e, hlen⟩

/-- A blocker joins at the tail: after its head or link store its
thread is behind every thread that was on the FIFO. -/
theorem enrol_last {L : Nat → List Nat} (h : Inv s) (hL : ListsOK s L) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 29) :
    Queued (step prog s k v) ((s.cpu k).l "l") (k.val + 1) (L ((s.cpu k).l "l")).length := by
  obtain ⟨L', hL'⟩ := (inv_step s k v h).lists
  have hf := fifo_step h hL k v hL' ((s.cpu k).l "l")
  unfold fifoAfter at hf
  simp only [hp, and_self, ↓reduceIte] at hf
  exact ⟨L', hL', L ((s.cpu k).l "l"), [], hf, rfl⟩

/-- The ranking of a sleeper's wait: its place in the queue. -/
theorem ranked_fifo (hn : n ≤ NTHREADS) (l τ : Nat) :
    Ranked prog (init n) (fun s => ∃ p, Queued s l τ p) (popsOf l)
      (fun s m => ∃ p, Queued s l τ p ∧ m = p + 1) where
  pos := by
    intro s m _ _ hm
    obtain ⟨p, -, rfl⟩ := hm
    omega
  step := by
    intro s m k v hr _ hm hP'
    obtain ⟨p, hq, rfl⟩ := hm
    rcases queued_step (inv_reach hn hr) k v hq with ⟨hnp, hq'⟩ | ⟨-, hp0, hq'⟩ | ⟨-, -, -, hno⟩
    · exact ⟨p + 1, ⟨p, hq', rfl⟩, Nat.le_refl _, fun ha => absurd ha hnp⟩
    · exact ⟨p, ⟨p - 1, hq', by omega⟩, by omega, fun _ => by omega⟩
    · obtain ⟨p', hq'⟩ := hP'
      exact absurd hq' (hno p')

/-! ## The theorems -/

/-- **A sleeper at position p is woken within p wakes.** While a
thread at position `p` of lock `l`'s FIFO is still on it, at most
`p + 1` pops of `l` are made: one for each thread ahead of it and its
own. Positions never grow, since a blocker joins at the tail
(`enrol_last`). -/
theorem wake_order (hn : n ≤ NTHREADS) (l τ : Nat) {s : Sys n} {σ : Trace n} {c p : Nat}
    (hr : Reach prog (init n) s) (hq : Queued s l τ p)
    (ha : Awaited prog (fun s => ∃ p, Queued s l τ p) (popsOf l) s σ c) : c ≤ p + 1 :=
  (ranked_fifo hn l τ).bound hr ⟨p, hq, rfl⟩ ha

/-- **The thread woken is the oldest.** A queued thread leaves its
lock's FIFO only from the head, by a pop of that lock that takes it:
the waker then holds it as `t` to the wake's compare-and-swap, which
finds it BLOCKED (`wake_finds_blocked`). -/
theorem leaves_by_pop (hn : n ≤ NTHREADS) {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (v : Nat) {l τ p : Nat} (hq : Queued s l τ p)
    (hno : ¬ ∃ p', Queued (step prog s k v) l τ p') :
    popsOf l s k ∧ (s.cpu k).l "t" = τ ∧ p = 0 := by
  rcases queued_step (inv_reach hn hr) k v hq with ⟨-, hq'⟩ | ⟨-, -, hq'⟩ | ⟨hpop, hp0, ht, -⟩
  · exact absurd ⟨p, hq'⟩ hno
  · exact absurd ⟨p - 1, hq'⟩ hno
  · exact ⟨hpop, ht, hp0⟩

/-- A thread on a FIFO has a position. -/
theorem queued_of_mem {L : Nat → List Nat} (hL : ListsOK s L) {l τ : Nat} (hm : τ ∈ L l) :
    ∃ p, Queued s l τ p := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem hm
  exact ⟨pre.length, L, hL, pre, post, e, rfl⟩

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.Turnstile.fifo_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fifo_step
/-- info: 'Concurrency.Turnstile.pop_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_head
/-- info: 'Concurrency.Turnstile.enrol_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrol_last
/-- info: 'Concurrency.Turnstile.wake_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_order
/-- info: 'Concurrency.Turnstile.leaves_by_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_by_pop

end Concurrency.Turnstile
