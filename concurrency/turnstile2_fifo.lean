-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_named
import model.Progress

/-!
# concurrency/turnstile2_fifo.lean

The levelled turnstile's queue discipline (PLAN.md, B2's T.10): first
in first out within a level, a sleeper at position `m` of its level
taken within `m + 1` pops of that level, each of which finds the
better levels empty, and a lock's waiters and count as functions of
the state. Proof-only, over concurrency/turnstile2.lean's program and
concurrency/turnstile2_inv.lean's invariant; nothing here is printed.
Imitates concurrency/turnstile_fifo.lean, the first family's.

The witness `W` of `ListsOK` is the state's: each list is the `tnext`
chain from its head, and the link is a function, so a state has one
witness (`ListsOK.unique`). After a step it is computed from the one
before (`fifoAfter`, `fifo_step`): the block's link (pcs 30 and 32)
and the move's (117 and 119) append a thread at the tail of level `p`,
the wake's head store (63) and the move's unlink (106, 108) take
thread `t` out of level `q`, and no other instruction changes a list.
That no other one does is a frame (`step_word_keep`) over the
instructions that store no `head` and no `tnext` word, a decision on
the listing (`writes_ht`); the two that store a `tnext` off the lists
(26, the blocker's own; 113, the mover's thread's) are the blocker
on no list (`blk_not_listed`) and the move's thread on none
(`movNot`).

What is proved, for any number of CPUs up to the model's sixteen threads
under every interleaving of turnstile2.lean's test:

* `pop_first`: the wake's head store takes the first of the lock's
  waiters, read best level first and in order within a level
  (`waiters`): its levels above `q` are empty and `t` heads level `q`.
* `enrol_last`, `move_last`: a link (a block's, a move's) puts its
  thread behind every thread of the level.
* `queued_step`: a step leaves a queued thread's position alone, or
  moves it up one place when a thread ahead of it is taken out (a
  pop of its level, or a move of a thread ahead); it leaves its level
  only by a pop that takes it from the head or by its own move.
* `wake_order`: while a thread at position `m` of level `p` of lock
  `l` is still there, at most `m + 1` pops of that level are made
  (model/Progress.lean's form: the steps counted are the pops of the
  level, the ranking is the position). Each such pop finds every
  better level of the lock empty (`wake_takes_best`,
  turnstile2_named.lean); a pop of a better level does not move it.
* `leaves_by`: a queued thread leaves its level only from the head by
  a pop of the level that takes it, or by a move of it (its level
  changed, `turnstile_change_pri`, which appends it at the back of the
  new level: `enrol_last`).
* `waiters`, a function of the state: `mem_waiters` (a thread is one
  of lock `l`'s waiters iff it is a `member` of `l`), and
  `count_waiters` (outside the count's windows the lock's count is
  the number of its waiters, the sum of its levels' lengths).

What the order is not: a position counts pops of the thread's own
level. A pop of a better level does not advance it, and a better
level can fill again at any time, so no bound on the pops of the lock
holds without one on its blockers; that is the priority order, not a
defect of the queue. And a move resets a thread's place: it goes to
the back of its new level.

Assumptions beyond the model: turnstile2.lean's; sequential
consistency (the lists' words are plain stores under the chain lock;
turnstile2_tso.lean, owed, carries the state theorems to x86-TSO, and
the count over a trace is stated of this semantics only).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## A frame: the words an instruction writes -/

/-- The name of the shared word an instruction writes, if any. -/
def writes : Instr → Option String
  | .store r _ => some r.name
  | .fetchAdd _ r _ => some r.name
  | .cas _ r _ _ => some r.name
  | .xchg _ r _ => some r.name
  | _ => none

/-- A step whose instruction writes no word named `w` leaves `w`. -/
theorem step_word_keep (s : Sys n) (k : Fin n) (v : Nat) {w : String}
    (hw : prog[(s.cpu k).pc]?.bind writes ≠ some w) : (step prog s k v).g w = s.g w := by
  cases hpc : prog[(s.cpu k).pc]? with
  | none => simp [step, hpc]
  | some ins =>
    rw [hpc] at hw
    funext i
    cases ins <;> simp only [Option.bind_some, writes, ne_eq, Option.some.injEq] at hw <;>
      simp only [step, hpc, execInstr]
    all_goals first
      | rfl
      | (simp only [Store.set_def]; have := Ne.symm hw; simp [this])
      | (split <;> simp only [Store.set_def] <;> have := Ne.symm hw <;> simp [this])

/-- The pcs that store a `head` or a `tnext` word. -/
def htPcs : List Nat := [26, 30, 32, 63, 65, 106, 108, 113, 117, 119]

theorem writes_ht_lt : ∀ pc, pc < 126 → pc ∉ htPcs →
    prog[pc]?.bind writes ≠ some "head" ∧ prog[pc]?.bind writes ≠ some "tnext" := by
  rw [prog_eq]; decide +kernel

theorem writes_lts_lt : ∀ pc, pc < 126 → pc ≠ 23 → pc ≠ 74 →
    prog[pc]?.bind writes ≠ some "lts" := by
  rw [prog_eq]; decide +kernel

theorem prog_none {pc : Nat} (h : 126 ≤ pc) : prog[pc]? = none := by
  apply List.getElem?_eq_none; rw [prog_length]; omega

theorem writes_ht {pc : Nat} (h : pc ∉ htPcs) :
    prog[pc]?.bind writes ≠ some "head" ∧ prog[pc]?.bind writes ≠ some "tnext" := by
  by_cases hp : pc < 126
  · exact writes_ht_lt pc hp h
  · rw [prog_none (by omega)]; simp

theorem writes_lts {pc : Nat} (h23 : pc ≠ 23) (h74 : pc ≠ 74) :
    prog[pc]?.bind writes ≠ some "lts" := by
  by_cases hp : pc < 126
  · exact writes_lts_lt pc hp h23 h74
  · rw [prog_none (by omega)]; simp

/-! ## The witness is the state's -/

/-- Two witnesses of the same state are the same lists. -/
theorem ListsOK.unique {W W' : Nat → List Nat} (h : ListsOK s W) (h' : ListsOK s W') (i : Nat) :
    W i = W' i :=
  Chain.unique (R := Nxt s.g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) (h.chain i) (h'.chain i)

/-- List `i` after a step of CPU `k`: a link appends its thread at
level `p`, a wake's head store or a move's unlink takes `t` out of
level `q`, and no other instruction changes it. -/
def fifoAfter (s : Sys n) (k : Fin n) (W : Nat → List Nat) (i : Nat) : List Nat :=
  if iP (s.cpu k) = i ∧ ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) then W i ++ [(s.cpu k).l "self"]
  else if iP (s.cpu k) = i ∧ ((s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119) then W i ++ [(s.cpu k).l "t"]
  else if iQ (s.cpu k) = i ∧ ((s.cpu k).pc = 63 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108) then
    (W i).erase ((s.cpu k).l "t")
  else W i

theorem fifoAfter_same {k : Fin n} {W : Nat → List Nat} {i : Nat}
    (h : (s.cpu k).pc ≠ 30 ∧ (s.cpu k).pc ≠ 32 ∧ (s.cpu k).pc ≠ 117 ∧ (s.cpu k).pc ≠ 119 ∧
      (s.cpu k).pc ≠ 63 ∧ (s.cpu k).pc ≠ 106 ∧ (s.cpu k).pc ≠ 108) :
    fifoAfter s k W i = W i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp [fifoAfter, h1, h2, h3, h4, h5, h6, h7]

theorem chain_keep {W : Nat → List Nat} (hL : ListsOK s W) {g' : Store} (i : Nat)
    (hhead : g' "head" i = s.g "head" i)
    (hnext : ∀ a, a ∈ W i → g' "tnext" a = s.g "tnext" a) :
    Chain (Nxt g') (g' "head" i) (W i) := by
  rw [hhead]
  exact (hL.chain i).congr_on (fun a ha b => by unfold Nxt; rw [hnext a ha])

theorem erase_cut {l1 l2 : List Nat} {t : Nat} (h : (l1 ++ t :: l2).Nodup) :
    (l1 ++ t :: l2).erase t = l1 ++ l2 := by
  have ht : t ∉ l1 := fun hm => by
    rw [List.nodup_append] at h
    exact h.2.2 t hm t List.mem_cons_self rfl
  rw [List.erase_append_right _ ht, List.erase_cons_head]

theorem iP_ne {c : Cpu} {i : Nat} (h : ¬ iP c = i) : ¬ i = c.l "ts" * 4 + c.l "p" :=
  fun e => h (by rw [e]; rfl)

theorem iQ_ne {c : Cpu} {i : Nat} (h : ¬ iQ c = i) : ¬ i = c.l "ts" * 4 + c.l "q" :=
  fun e => h (by rw [e]; rfl)

section chain

variable {W : Nat → List Nat}

set_option maxHeartbeats 4000000 in
/-- The block's links (30, 32): the blocker's thread at the end of
level `p`. -/
theorem chain_link (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) (i : Nat) :
    Chain (Nxt (step prog s k v).g) ((step prog s k v).g "head" i) (fifoAfter s k W i) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have htnx : s.g "tnext" (k.val + 1) = 0 := by
    have := (hC k).tnextSelf (by omega); rw [h.ids k] at this; exact this
  have hna : ¬ appended (s.cpu k) := by unfold appended; omega
  have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
  by_cases hi : iP (s.cpu k) = i
  · have e : fifoAfter s k W i = W i ++ [k.val + 1] := by
      simp [fifoAfter, hi, hp, hself]
    rw [e, ← hi]
    rcases hp with hp | hp
    · have hW0 := ((hC k).tl0 hp).2
      step_simp hp prog_eq
      rw [hW0, hself]
      have e1 : s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") (k.val + 1) "head"
          (iP (s.cpu k)) = k.val + 1 := by simp [Store.set_def, iP, NPRIO]
      rw [e1]
      exact .cons (by omega) (by simp [Nxt, Store.set_def, htnx]) .nil
    · obtain ⟨htl0, htlast⟩ := (hC k).tlLast hp
      have htlm := mem_of_getLast? htlast
      have hxtl : k.val + 1 ≠ (s.cpu k).l "tl" := fun e =>
        blk_not_listed hL hC hna hns _ (by rw [e]; exact htlm)
      step_simp hp prog_eq
      rw [hself]
      have e1 : s.g.set "tnext" ((s.cpu k).l "tl") (k.val + 1) "head" (iP (s.cpu k)) =
          s.g "head" (iP (s.cpu k)) := by simp [Store.set_def]
      rw [e1]
      exact Chain.append_last (R' := Nxt (s.g.set "tnext" ((s.cpu k).l "tl") (k.val + 1)))
        (t := k.val + 1) (hL.chain (iP (s.cpu k))) (hL.nodup _) htlast
        (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Nxt, Store.set_def])
        (by omega) (by simp [Nxt, Store.set_def, hxtl, htnx])
  · have e : fifoAfter s k W i = W i := by
      have h1 : ¬ ((s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119) := by omega
      have h2 : ¬ ((s.cpu k).pc = 63 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108) := by omega
      simp [fifoAfter, hi, h1, h2]
    rw [e]
    rcases hp with hp | hp
    · step_simp hp prog_eq
      exact chain_keep hL i (by simp [Store.set_def, iP_ne hi]) (fun a _ => by simp [Store.set_def])
    · obtain ⟨-, htlast⟩ := (hC k).tlLast hp
      have htlm := mem_of_getLast? htlast
      step_simp hp prog_eq
      refine chain_keep hL i (by simp [Store.set_def]) (fun a ha => ?_)
      have : a ≠ (s.cpu k).l "tl" := fun e' => hi (hL.disj _ _ _ (e' ▸ htlm) ha)
      simp [Store.set_def, this]

set_option maxHeartbeats 4000000 in
/-- The move's links (117, 119): the move's thread at the end of
level `p`. -/
theorem chain_linkM (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119) (i : Nat) :
    Chain (Nxt (step prog s k v).g) ((step prog s k v).g "head" i) (fifoAfter s k W i) := by
  have hmv : moving (s.cpu k) := by unfold moving; omega
  have htnx := (hC k).tnextT (by omega)
  have ht0 := ((hC k).onT (by omega)).2
  by_cases hi : iP (s.cpu k) = i
  · have e : fifoAfter s k W i = W i ++ [(s.cpu k).l "t"] := by
      have h1 : ¬ ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) := by omega
      simp [fifoAfter, hi, hp, h1]
    rw [e, ← hi]
    rcases hp with hp | hp
    · have hW0 := ((hC k).tl0b hp).2
      step_simp hp prog_eq
      rw [hW0]
      have e1 : s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "p") ((s.cpu k).l "t") "head"
          (iP (s.cpu k)) = (s.cpu k).l "t" := by simp [Store.set_def, iP, NPRIO]
      rw [e1]
      exact .cons ht0 (by simp [Nxt, Store.set_def, htnx]) .nil
    · obtain ⟨htl0, htlast⟩ := (hC k).tlLastb hp
      have htlm := mem_of_getLast? htlast
      have hxtl : (s.cpu k).l "t" ≠ (s.cpu k).l "tl" := fun e =>
        hL.movNot k hmv _ (by rw [e]; exact htlm)
      step_simp hp prog_eq
      have e1 : s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).l "t") "head" (iP (s.cpu k)) =
          s.g "head" (iP (s.cpu k)) := by simp [Store.set_def]
      rw [e1]
      exact Chain.append_last (R' := Nxt (s.g.set "tnext" ((s.cpu k).l "tl") ((s.cpu k).l "t")))
        (t := (s.cpu k).l "t") (hL.chain (iP (s.cpu k))) (hL.nodup _) htlast
        (fun x _ hx b => by simp [Nxt, Store.set_def, hx]) (by simp [Nxt, Store.set_def])
        ht0 (by simp [Nxt, Store.set_def, hxtl, htnx])
  · have e : fifoAfter s k W i = W i := by
      have h1 : ¬ ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) := by omega
      have h2 : ¬ ((s.cpu k).pc = 63 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108) := by omega
      simp [fifoAfter, hi, h1, h2]
    rw [e]
    rcases hp with hp | hp
    · step_simp hp prog_eq
      exact chain_keep hL i (by simp [Store.set_def, iP_ne hi]) (fun a _ => by simp [Store.set_def])
    · obtain ⟨-, htlast⟩ := (hC k).tlLastb hp
      have htlm := mem_of_getLast? htlast
      step_simp hp prog_eq
      refine chain_keep hL i (by simp [Store.set_def]) (fun a ha => ?_)
      have : a ≠ (s.cpu k).l "tl" := fun e' => hi (hL.disj _ _ _ (e' ▸ htlm) ha)
      simp [Store.set_def, this]

set_option maxHeartbeats 4000000 in
/-- The wake's head store (63): its thread, the head of level `q`,
is off the level. -/
theorem chain_pop (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 63) (i : Nat) :
    Chain (Nxt (step prog s k v).g) ((step prog s k v).g "head" i) (fifoAfter s k W i) := by
  obtain ⟨ht0, -, hhdq⟩ := (hC k).found (by omega)
  have hnn := (hC k).nNext (by omega)
  by_cases hi : iQ (s.cpu k) = i
  · have hch := hL.chain (iQ (s.cpu k))
    rw [hhdq] at hch
    obtain ⟨h', L', eL, hr, hc'⟩ := hch.uncons ht0
    have e : fifoAfter s k W i = L' := by
      rw [← hi]; simp [fifoAfter, hp, eL]
    have hh' : h' = (s.cpu k).l "n" := by rw [← hnn]; exact hr.symm
    rw [e, ← hi]
    step_simp hp prog_eq
    have e1 : s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") "head"
        (iQ (s.cpu k)) = (s.cpu k).l "n" := by simp [Store.set_def, iQ, NPRIO]
    rw [e1, ← hh']
    exact hc'.congr_on (fun a _ b => by simp [Nxt, Store.set_def])
  · have e : fifoAfter s k W i = W i := by simp [fifoAfter, hi, hp]
    rw [e]
    step_simp hp prog_eq
    exact chain_keep hL i (by simp [Store.set_def, iQ_ne hi]) (fun a _ => by simp [Store.set_def])

set_option maxHeartbeats 4000000 in
/-- The move's unlink (106, 108): its thread is off level `q`. -/
theorem chain_cutM (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108) (i : Nat) :
    Chain (Nxt (step prog s k v).g) ((step prog s k v).g "head" i) (fifoAfter s k W i) := by
  obtain ⟨l1, l2, hW, hpv, hn⟩ := cut_facts h hL hC k hp
  have hnd : (l1 ++ (s.cpu k).l "t" :: l2).Nodup := by rw [← hW]; exact hL.nodup _
  have hch0 := hL.chain (iQ (s.cpu k))
  rw [hW] at hch0
  by_cases hi : iQ (s.cpu k) = i
  · have e : fifoAfter s k W i = l1 ++ l2 := by
      have h1 : ¬ ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) := by omega
      have h2 : ¬ ((s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119) := by omega
      have h3 : (s.cpu k).pc = 63 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108 := by omega
      rw [← hi]; simp only [fifoAfter, h1, h2, h3, and_false, and_true, ↓reduceIte, hW]
      exact erase_cut hnd
    rw [e, ← hi]
    rcases hp with hp | hp
    · have hpv0 := (hC k).pv104 hp
      have hl1 : l1 = [] := by
        rcases List.eq_nil_or_concat l1 with e | ⟨L, y, e⟩
        · exact e
        · exfalso
          subst e
          have hy : y ≠ 0 := hch0.mem_ne_zero (by simp)
          simp at hpv; omega
      step_simp hp prog_eq
      have e1 : s.g.set "head" ((s.cpu k).l "ts" * 4 + (s.cpu k).l "q") ((s.cpu k).l "n") "head"
          (iQ (s.cpu k)) = l2.head?.getD 0 := by simp [Store.set_def, iQ, NPRIO, hn]
      rw [e1, hl1, List.nil_append]
      subst hl1
      exact (chain_mid hch0).2.congr_on (fun a _ b => by simp [Nxt, Store.set_def])
    · have hpv0 := (hC k).pv106 hp
      have hl1 : l1 ≠ [] := by rintro rfl; simp at hpv; exact hpv0 hpv
      step_simp hp prog_eq
      have e1 : s.g.set "tnext" ((s.cpu k).l "pv") ((s.cpu k).l "n") "head" (iQ (s.cpu k)) =
          s.g "head" (iQ (s.cpu k)) := by simp [Store.set_def]
      rw [e1]
      refine chain_cut hch0 hnd hl1 (fun x _ hx b => ?_) ?_
      · rw [← hpv] at hx; simp [Nxt, Store.set_def, hx]
      · rw [← hpv, ← hn]; simp [Nxt, Store.set_def]
  · have e : fifoAfter s k W i = W i := by
      have h1 : ¬ ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) := by omega
      have h2 : ¬ ((s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119) := by omega
      simp [fifoAfter, hi, h1, h2]
    rw [e]
    rcases hp with hp | hp
    · step_simp hp prog_eq
      exact chain_keep hL i (by simp [Store.set_def, iQ_ne hi]) (fun a _ => by simp [Store.set_def])
    · have hpv0 := (hC k).pv106 hp
      have hl1 : l1 ≠ [] := by rintro rfl; simp at hpv; exact hpv0 hpv
      have hpvm : (s.cpu k).l "pv" ∈ W (iQ (s.cpu k)) := by
        rw [hW, hpv]
        rcases List.eq_nil_or_concat l1 with e | ⟨L, y, e⟩
        · exact absurd e hl1
        · subst e; simp
      step_simp hp prog_eq
      refine chain_keep hL i (by simp [Store.set_def]) (fun a ha => ?_)
      have : a ≠ (s.cpu k).l "pv" := fun e' => hi (hL.disj _ _ _ (e' ▸ hpvm) ha)
      simp [Store.set_def, this]

set_option maxHeartbeats 4000000 in
/-- A store of a `tnext` off the lists (26: the blocker's own; 113:
the move's thread's) changes no list. -/
theorem chain_off (h : Inv s) (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n)
    (v : Nat) (hp : (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 113) (i : Nat) :
    Chain (Nxt (step prog s k v).g) ((step prog s k v).g "head" i) (fifoAfter s k W i) := by
  rw [fifoAfter_same (by omega)]
  rcases hp with hp | hp
  · have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
    have hna : ¬ appended (s.cpu k) := by unfold appended; omega
    have hns : ¬ sleeping (s.cpu k) := by unfold sleeping; omega
    step_simp hp prog_eq
    refine chain_keep hL i (by simp [Store.set_def]) (fun a ha => ?_)
    have : a ≠ (s.cpu k).l "self" := fun e =>
      blk_not_listed hL hC hna hns i (by rw [← hself, ← e]; exact ha)
    simp [Store.set_def, this]
  · have hmv : moving (s.cpu k) := by unfold moving; omega
    step_simp hp prog_eq
    refine chain_keep hL i (by simp [Store.set_def]) (fun a ha => ?_)
    have : a ≠ (s.cpu k).l "t" := fun e => hL.movNot k hmv i (by rw [← e]; exact ha)
    simp [Store.set_def, this]

end chain

/-- After any step, each list is `fifoAfter` of the one before. -/
theorem fifo_chain (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (i : Nat) :
    Chain (Nxt (step prog s k v).g) ((step prog s k v).g "head" i) (fifoAfter s k W i) := by
  by_cases hw : (s.cpu k).pc ∈ htPcs
  · simp only [htPcs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact chain_off h hL hC k v (Or.inl hp) i
    · exact chain_link h hL hC k v (Or.inl hp) i
    · exact chain_link h hL hC k v (Or.inr hp) i
    · exact chain_pop hL hC k v hp i
    · exact absurd hp (hC k).dead.2.1
    · exact chain_cutM h hL hC k v (Or.inl hp) i
    · exact chain_cutM h hL hC k v (Or.inr hp) i
    · exact chain_off h hL hC k v (Or.inr hp) i
    · exact chain_linkM hL hC k v (Or.inl hp) i
    · exact chain_linkM hL hC k v (Or.inr hp) i
  · obtain ⟨hh, ht⟩ := writes_ht hw
    rw [fifoAfter_same (by simp only [htPcs, List.mem_cons, List.not_mem_nil, or_false] at hw; omega)]
    exact chain_keep hL i (by rw [step_word_keep s k v hh])
      (fun a _ => by rw [step_word_keep s k v ht])

/-- **What a step does to a level.** The lists of the state after a
step are `fifoAfter` of those before: an append at the tail by a
link, the thread `t` taken out by a wake's head store or a move's
unlink, otherwise the same. -/
theorem fifo_step (h : Inv s) {W W' : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hL' : ListsOK (step prog s k v) W') (i : Nat) : W' i = fifoAfter s k W i :=
  Chain.unique (R := Nxt (step prog s k v).g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2)
    (hL'.chain i) (fifo_chain h hL hC k v i)

/-! ## A lock's levels stay its own while they hold a sleeper -/

/-- The lock's turnstile word is written only by the donation (23),
when the lock named none, and by the hand-back (74), when its levels
are empty: a step leaves it while one of its levels holds a thread. -/
theorem lts_keep_level {W : Nat → List Nat} (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (v : Nat) {l p τ : Nat} (hp : p < NPRIO)
    (hm : τ ∈ W (s.g "lts" l * NPRIO + p)) : (step prog s k v).g "lts" l = s.g "lts" l := by
  by_cases h23 : (s.cpu k).pc = 23
  · have hown := ((hC k).tsOwn h23).2
    step_simp h23 prog_eq
    by_cases hl : (s.cpu k).l "l" = l
    · rw [← hl, hown, Nat.zero_mul, Nat.zero_add, hL.zero p hp] at hm
      simp at hm
    · have : ¬ l = (s.cpu k).l "l" := fun e => hl e.symm
      simp [Store.set_def, this]
  by_cases h74 : (s.cpu k).pc = 74
  · obtain ⟨hts, -⟩ := (hC k).tsActive (by omega)
    have hempty := ((hC k).lastOne (by omega)).2 p hp
    step_simp h74 prog_eq
    by_cases hl : (s.cpu k).l "l" = l
    · rw [← hl, hts, hempty] at hm
      simp at hm
    · have : ¬ l = (s.cpu k).l "l" := fun e => hl e.symm
      simp [Store.set_def, this]
  · rw [step_word_keep s k v (writes_lts h23 h74)]

/-- A thread on a level of lock `l` makes the lock name a turnstile. -/
theorem lts_ne_zero {W : Nat → List Nat} (hL : ListsOK s W) {l p τ : Nat} (hp : p < NPRIO)
    (hm : τ ∈ W (s.g "lts" l * NPRIO + p)) : s.g "lts" l ≠ 0 := by
  intro e
  rw [e, Nat.zero_mul, Nat.zero_add, hL.zero p hp] at hm
  simp at hm

/-- The level a CPU unlinks from, as an index, names its lock and
level: the lock's turnstile is the CPU's (`tsActive`), and two locks
name two turnstiles (`ltsInj`). -/
theorem iQ_lock {W : Nat → List Nat} (hL : ListsOK s W) (hC : ∀ c, CpuOK s.g W (s.cpu c))
    (k : Fin n) (hk : (s.cpu k).pc = 63 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108)
    {l p τ : Nat} (hp : p < NPRIO) (hm : τ ∈ W (s.g "lts" l * NPRIO + p))
    (hi : iQ (s.cpu k) = s.g "lts" l * NPRIO + p) :
    (s.cpu k).l "l" = l ∧ (s.cpu k).l "q" = p := by
  obtain ⟨hts, -⟩ := (hC k).tsActive (by omega)
  have hq : (s.cpu k).l "q" < NPRIO := by
    rcases hk with hk | hk
    · exact ((hC k).found (by omega)).2.1
    · exact (hC k).qLt (by omega)
  unfold iQ at hi
  rw [← hts] at hi
  simp only [NPRIO] at hi hq hp
  have e1 : s.g "lts" ((s.cpu k).l "l") = s.g "lts" l := by omega
  refine ⟨hL.ltsInj _ _ (by rw [e1]; exact lts_ne_zero hL (by simp only [NPRIO]; omega) hm) e1,
    by omega⟩

/-! ## A sleeper's position -/

/-- Thread `τ` is at position `m` of level `p` of lock `l`, the head
at 0. -/
def Queued (s : Sys n) (l p τ m : Nat) : Prop :=
  p < NPRIO ∧ ∃ W, ListsOK s W ∧
    ∃ pre post, W (s.g "lts" l * NPRIO + p) = pre ++ τ :: post ∧ pre.length = m

/-- CPU `k`'s next step is a pop of level `p` of lock `l`: the wake's
head store. -/
def popsOf (l p : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (s.cpu k).pc = 63 ∧ (s.cpu k).l "l" = l ∧ (s.cpu k).l "q" = p

/-- CPU `k`'s next step takes thread `τ` out of level `p` of lock `l`
by a move: `turnstile_change_pri`'s unlink. -/
def movesOf (l p τ : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ((s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108) ∧ (s.cpu k).l "l" = l ∧ (s.cpu k).l "q" = p ∧
    (s.cpu k).l "t" = τ

theorem popsOf_idx {W : Nat → List Nat} (hC : ∀ c, CpuOK s.g W (s.cpu c)) {l p : Nat} {k : Fin n}
    (h : popsOf l p s k) : iQ (s.cpu k) = s.g "lts" l * NPRIO + p := by
  obtain ⟨hp, hl, hq⟩ := h
  obtain ⟨hts, -⟩ := (hC k).tsActive (by omega)
  unfold iQ; rw [hq, ← hl, hts]

theorem not_queued {s' : Sys n} {W' : Nat → List Nat} (hL' : ListsOK s' W') {l p τ : Nat}
    (hno : τ ∉ W' (s'.g "lts" l * NPRIO + p)) (m : Nat) : ¬ Queued s' l p τ m := by
  rintro ⟨-, W'', hL'', pre, post, e, -⟩
  rw [hL'.unique hL'' _, e] at hno
  simp at hno

/-- A step leaves a queued thread where it is or moves it up; a pop
of its level moves it up one place, or, from the head, takes it; a
move takes it out only if it is the thread moved. -/
theorem queued_step (h : Inv s) (k : Fin n) (v : Nat) {l p τ m : Nat}
    (hq : Queued s l p τ m) :
    (¬ popsOf l p s k ∧
      ((∃ m', m' ≤ m ∧ Queued (step prog s k v) l p τ m') ∨
       (movesOf l p τ s k ∧ ∀ m', ¬ Queued (step prog s k v) l p τ m'))) ∨
    (popsOf l p s k ∧ 0 < m ∧ Queued (step prog s k v) l p τ (m - 1)) ∨
    (popsOf l p s k ∧ m = 0 ∧ (s.cpu k).l "t" = τ ∧
      ∀ m', ¬ Queued (step prog s k v) l p τ m') := by
  obtain ⟨hp, W0, hL0, pre, post, e0, hlen⟩ := hq
  obtain ⟨W, hL, hC⟩ := h.lists
  have e : W (s.g "lts" l * NPRIO + p) = pre ++ τ :: post := by rw [hL.unique hL0, e0]
  have hm : τ ∈ W (s.g "lts" l * NPRIO + p) := by rw [e]; simp
  have hnd : (pre ++ τ :: post).Nodup := by rw [← e]; exact hL.nodup _
  obtain ⟨W', hL', -⟩ := (inv_step s k v h).lists
  have hI : (step prog s k v).g "lts" l * NPRIO + p = s.g "lts" l * NPRIO + p := by
    rw [lts_keep_level hL hC k v hp hm]
  have hf := fifo_step h hL hC k v hL' (s.g "lts" l * NPRIO + p)
  have qd : ∀ L, W' (s.g "lts" l * NPRIO + p) = L → ∀ pre' post', L = pre' ++ τ :: post' →
      Queued (step prog s k v) l p τ pre'.length := fun L hL'' pre' post' eL =>
    ⟨hp, W', hL', pre', post', by rw [hI, hL'', eL], rfl⟩
  have gone : τ ∉ W' (s.g "lts" l * NPRIO + p) → ∀ m', ¬ Queued (step prog s k v) l p τ m' :=
    fun hno => not_queued hL' (by rw [hI]; exact hno)
  unfold fifoAfter at hf
  by_cases ha : iP (s.cpu k) = s.g "lts" l * NPRIO + p ∧
      ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32)
  · rw [ite_eq_left ha] at hf
    refine Or.inl ⟨fun hpop => by unfold popsOf at hpop; omega, Or.inl ⟨m, Nat.le_refl _, ?_⟩⟩
    rw [← hlen]; exact qd _ hf pre (post ++ [(s.cpu k).l "self"]) (by rw [e]; simp)
  by_cases hb : iP (s.cpu k) = s.g "lts" l * NPRIO + p ∧
      ((s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119)
  · rw [ite_eq_right ha, ite_eq_left hb] at hf
    refine Or.inl ⟨fun hpop => by unfold popsOf at hpop; omega, Or.inl ⟨m, Nat.le_refl _, ?_⟩⟩
    rw [← hlen]; exact qd _ hf pre (post ++ [(s.cpu k).l "t"]) (by rw [e]; simp)
  by_cases hc : iQ (s.cpu k) = s.g "lts" l * NPRIO + p ∧
      ((s.cpu k).pc = 63 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108)
  · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left hc, e] at hf
    obtain ⟨hkl, hkq⟩ := iQ_lock hL hC k hc.2 hp hm hc.1
    by_cases h63 : (s.cpu k).pc = 63
    · -- the pop: `t` heads the level
      have hpop : popsOf l p s k := ⟨h63, hkl, hkq⟩
      obtain ⟨ht0, -, hhdq⟩ := (hC k).found (by omega)
      have hch := hL.chain (iQ (s.cpu k))
      rw [hhdq] at hch
      obtain ⟨_, L', eL, -, -⟩ := hch.uncons ht0
      rw [hc.1, e] at eL
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eL
        obtain ⟨et, -⟩ := eL
        refine Or.inr (Or.inr ⟨hpop, by simpa using hlen.symm, et.symm, gone ?_⟩)
        rw [hf, ← et, List.nil_append, List.erase_cons_head]
        exact (List.nodup_cons.1 (by simpa using hnd)).1
      | cons a pre' =>
        simp only [List.cons_append, List.cons.injEq] at eL
        obtain ⟨ea, -⟩ := eL
        refine Or.inr (Or.inl ⟨hpop, by simp at hlen; omega, ?_⟩)
        have : pre'.length = m - 1 := by simp at hlen; omega
        rw [← this]
        exact qd _ hf pre' post (by rw [List.cons_append, ← ea, List.erase_cons_head])
    · -- the move's unlink: not a pop
      have hnp : ¬ popsOf l p s k := fun hpop => h63 hpop.1
      refine Or.inl ⟨hnp, ?_⟩
      by_cases ht : (s.cpu k).l "t" = τ
      · refine Or.inr ⟨⟨by omega, hkl, hkq, ht⟩, gone ?_⟩
        rw [hf, ht, erase_cut hnd]
        intro hm'
        exact (List.nodup_append.1 hnd |> fun hh => by
          rcases List.mem_append.1 hm' with hm' | hm'
          · exact hh.2.2 τ hm' τ List.mem_cons_self rfl
          · exact (List.nodup_cons.1 hh.2.1).1 hm')
      · refine Or.inl ?_
        by_cases htp : (s.cpu k).l "t" ∈ pre
        · refine ⟨(pre.erase ((s.cpu k).l "t")).length, ?_, qd _ hf _ post ?_⟩
          · rw [List.length_erase_of_mem htp]; omega
          · exact List.erase_append_left _ htp
        · refine ⟨pre.length, by omega, qd _ hf pre (post.erase ((s.cpu k).l "t")) ?_⟩
          rw [List.erase_append_right _ htp, List.erase_cons_tail (by simpa using fun e' => ht e'.symm)]
  · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc] at hf
    refine Or.inl ⟨fun hpop => hc ⟨popsOf_idx hC hpop, Or.inl hpop.1⟩, Or.inl ⟨m, Nat.le_refl _, ?_⟩⟩
    rw [← hlen]; exact qd _ hf pre post e

/-- A blocker joins at the tail: after its link its thread is behind
every thread that was on its level. -/
theorem enrol_last (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) :
    Queued (step prog s k v) ((s.cpu k).l "l") ((s.cpu k).l "p") (k.val + 1)
      (W (iP (s.cpu k))).length := by
  obtain ⟨W', hL', -⟩ := (inv_step s k v h).lists
  obtain ⟨hts, -⟩ := (hC k).tsActive (by omega)
  have hself : (s.cpu k).l "self" = k.val + 1 := by rw [(hC k).self (by omega), h.ids k]
  have hlts : (step prog s k v).g "lts" ((s.cpu k).l "l") = s.g "lts" ((s.cpu k).l "l") :=
    congrFun (step_word_keep s k v (writes_lts (by omega) (by omega))) _
  have hf := fifo_step h hL hC k v hL' (iP (s.cpu k))
  simp only [fifoAfter, hp, and_self, true_and, ↓reduceIte, hself] at hf
  refine ⟨(hC k).pRange (by omega), W', hL', W (iP (s.cpu k)), [], ?_, rfl⟩
  rw [hlts, hts]; exact hf

/-- A move joins its new level at the tail. -/
theorem move_last (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119) :
    Queued (step prog s k v) ((s.cpu k).l "l") ((s.cpu k).l "p") ((s.cpu k).l "t")
      (W (iP (s.cpu k))).length := by
  obtain ⟨W', hL', -⟩ := (inv_step s k v h).lists
  obtain ⟨hts, -⟩ := (hC k).tsActive (by omega)
  have hlts : (step prog s k v).g "lts" ((s.cpu k).l "l") = s.g "lts" ((s.cpu k).l "l") :=
    congrFun (step_word_keep s k v (writes_lts (by omega) (by omega))) _
  have hf := fifo_step h hL hC k v hL' (iP (s.cpu k))
  have h1 : ¬ ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) := by omega
  simp only [fifoAfter, hp, h1, and_self, and_false, true_and, ↓reduceIte] at hf
  refine ⟨(hC k).pRange (by omega), W', hL', W (iP (s.cpu k)), [], ?_, rfl⟩
  rw [hlts, hts]; exact hf

/-- The ranking of a sleeper's wait: its place in its level. -/
theorem ranked_fifo (hn : n ≤ NTHREADS) (l p τ : Nat) :
    Ranked prog (init n) (fun s => ∃ m, Queued s l p τ m) (popsOf l p)
      (fun s m => ∃ q, Queued s l p τ q ∧ m = q + 1) where
  pos := by
    intro s m _ _ hm
    obtain ⟨q, -, rfl⟩ := hm
    omega
  step := by
    intro s m k v hr _ hm hP'
    obtain ⟨q, hq, rfl⟩ := hm
    rcases queued_step (inv_reach hn hr) k v hq with
      ⟨hnp, ⟨q', hle, hq'⟩ | ⟨-, hno⟩⟩ | ⟨-, hp0, hq'⟩ | ⟨-, -, -, hno⟩
    · exact ⟨q' + 1, ⟨q', hq', rfl⟩, by omega, fun ha => absurd ha hnp⟩
    · obtain ⟨q', hq'⟩ := hP'; exact absurd hq' (hno q')
    · exact ⟨q, ⟨q - 1, hq', by omega⟩, by omega, fun _ => by omega⟩
    · obtain ⟨q', hq'⟩ := hP'; exact absurd hq' (hno q')

/-! ## The theorems -/

/-- **A sleeper at position m is taken within m + 1 pops of its
level.** While a thread at position `m` of level `p` of lock `l` is
still there, at most `m + 1` pops of that level are made: one for
each thread ahead of it and its own. Positions never grow (a link
appends at the tail, `enrol_last`, `move_last`; an unlink ahead moves
it up). Each pop counted finds the levels better than `p` empty
(`wake_takes_best`). -/
theorem wake_order (hn : n ≤ NTHREADS) (l p τ : Nat) {s : Sys n} {σ : Trace n} {c m : Nat}
    (hr : Reach prog (init n) s) (hq : Queued s l p τ m)
    (ha : Awaited prog (fun s => ∃ m, Queued s l p τ m) (popsOf l p) s σ c) : c ≤ m + 1 :=
  (ranked_fifo hn l p τ).bound hr ⟨m, hq, rfl⟩ ha

/-- **A sleeper leaves its level from the head by a pop, or by its
own move.** A queued thread is off its level after a step only if
the step was a pop of that level taking it at position 0 (the waker
then holds it to the compare-and-swap, which finds it BLOCKED,
`wake_finds_blocked`), or the move of that thread out of the level. -/
theorem leaves_by (hn : n ≤ NTHREADS) {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (v : Nat) {l p τ m : Nat} (hq : Queued s l p τ m)
    (hno : ¬ ∃ m', Queued (step prog s k v) l p τ m') :
    (popsOf l p s k ∧ (s.cpu k).l "t" = τ ∧ m = 0) ∨ movesOf l p τ s k := by
  rcases queued_step (inv_reach hn hr) k v hq with
    ⟨-, ⟨q', -, hq'⟩ | ⟨hmv, -⟩⟩ | ⟨-, -, hq'⟩ | ⟨hpop, hp0, ht, -⟩
  · exact absurd ⟨q', hq'⟩ hno
  · exact Or.inr hmv
  · exact absurd ⟨m - 1, hq'⟩ hno
  · exact Or.inl ⟨hpop, ht, hp0⟩

/-- Each pop finds the better levels of its lock empty: at the wake's
head store `t` heads level `q` of the lock's turnstile and every
level above it is empty. -/
theorem pop_better_empty (hn : n ≤ NTHREADS) {s : Sys n} (hr : Reach prog (init n) s)
    {l p : Nat} {k : Fin n} (hk : popsOf l p s k) :
    ∀ j, j < p → s.g "head" (s.g "lts" l * NPRIO + j) = 0 := by
  obtain ⟨-, hts, -, hb⟩ := wake_takes_best hn hr k hk.1
  rw [← hk.2.1, ← hts, ← hk.2.2]; exact hb

/-! ## A lock's waiters, a function of the state -/

open Classical in
/-- The list at index `i`: the chain from its head, the witness's. -/
noncomputable def level (s : Sys n) (i : Nat) : List Nat :=
  if h : ∃ L, Chain (Nxt s.g) (s.g "head" i) L then h.choose else []

theorem ListsOK.level_eq {W : Nat → List Nat} (hL : ListsOK s W) (i : Nat) : level s i = W i := by
  have hx : ∃ L, Chain (Nxt s.g) (s.g "head" i) L := ⟨_, hL.chain i⟩
  unfold level
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  exact hL.chain_eq hx.choose_spec

/-- The waiters of lock `l`, best level first and in order within a
level: the order in which wakes take them. -/
noncomputable def waiters (s : Sys n) (l : Nat) : List Nat :=
  ((List.range NPRIO).map fun p => level s (s.g "lts" l * NPRIO + p)).flatten

/-- A waiter of `l` is a sleeper of `l`. -/
theorem mem_waiters {W : Nat → List Nat} (hL : ListsOK s W) (l τ : Nat) :
    τ ∈ waiters s l ↔ member s W l τ := by
  simp only [waiters, List.mem_flatten, List.mem_map, List.mem_range, member, hL.level_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hm⟩; exact ⟨p, hp, hm⟩
  · rintro ⟨p, hp, hm⟩; exact ⟨_, ⟨p, hp, rfl⟩, hm⟩

/-- The number of waiters is the sum over the levels. -/
theorem length_waiters {W : Nat → List Nat} (hL : ListsOK s W) (l : Nat) :
    (waiters s l).length = total W (s.g "lts" l) := by
  simp only [waiters, List.length_flatten, List.map_map, total]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [hL.level_eq]

/-- **The count is the number of waiters.** Outside the count's
windows (`cntLow`, `cntHigh`) the count of a lock that names a
turnstile is the number of its waiters, the sum of its levels'
lengths. -/
theorem count_waiters (hn : n ≤ NTHREADS) {s : Sys n} (hr : Reach prog (init n) s) (l : Nat)
    (h0 : s.g "lts" l ≠ 0) (hlo : ∀ c, ¬ cntLow (s.cpu c) l) (hhi : ∀ c, ¬ cntHigh (s.cpu c) l) :
    s.g "cnt" (s.g "lts" l) = (waiters s l).length := by
  obtain ⟨W, hL, -⟩ := (inv_reach hn hr).lists
  rw [length_waiters hL, hL.cntOK l h0 hlo hhi]

/-- **The pop takes the first waiter.** At the wake's head store the
thread it holds is the first of the lock's waiters: every better
level is empty and it heads its own. -/
theorem pop_first (hn : n ≤ NTHREADS) {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 63) :
    ∃ rest, waiters s ((s.cpu k).l "l") = (s.cpu k).l "t" :: rest := by
  obtain ⟨W, hL, hC⟩ := (inv_reach hn hr).lists
  obtain ⟨hq, hts, ⟨L, hch⟩, hb⟩ := wake_takes_best hn hr k hp
  have hlq : level s (iQ (s.cpu k)) = (s.cpu k).l "t" :: L := by
    rw [hL.level_eq]; exact (hL.chain_eq hch).symm
  have hlj : ∀ j, j < (s.cpu k).l "q" → level s ((s.cpu k).l "ts" * NPRIO + j) = [] := by
    intro j hj
    rw [hL.level_eq]
    have := hL.chain ((s.cpu k).l "ts" * NPRIO + j)
    rw [hb j hj] at this
    exact this.zero
  unfold waiters
  rw [← hts]
  unfold iQ at hlq
  simp only [NPRIO] at hq hlq hlj ⊢
  have e4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [e4]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rcases (by omega : (s.cpu k).l "q" = 0 ∨ (s.cpu k).l "q" = 1 ∨ (s.cpu k).l "q" = 2 ∨
      (s.cpu k).l "q" = 3) with e | e | e | e <;> rw [e] at hlq hlj
  · rw [hlq]; exact ⟨_, rfl⟩
  · rw [hlj 0 (by omega), hlq]; exact ⟨_, rfl⟩
  · rw [hlj 0 (by omega), hlj 1 (by omega), hlq]; exact ⟨_, rfl⟩
  · rw [hlj 0 (by omega), hlj 1 (by omega), hlj 2 (by omega), hlq]; exact ⟨_, rfl⟩

/-- A thread on a level has a position. -/
theorem queued_of_mem {W : Nat → List Nat} (hL : ListsOK s W) {l p τ : Nat} (hp : p < NPRIO)
    (hm : τ ∈ W (s.g "lts" l * NPRIO + p)) : ∃ m, Queued s l p τ m := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem hm
  exact ⟨pre.length, hp, W, hL, pre, post, e, rfl⟩

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.Turnstile2.fifo_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fifo_step
/-- info: 'Concurrency.Turnstile2.queued_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queued_step
/-- info: 'Concurrency.Turnstile2.enrol_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrol_last
/-- info: 'Concurrency.Turnstile2.move_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_last
/-- info: 'Concurrency.Turnstile2.wake_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_order
/-- info: 'Concurrency.Turnstile2.leaves_by' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_by
/-- info: 'Concurrency.Turnstile2.pop_better_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_better_empty
/-- info: 'Concurrency.Turnstile2.mem_waiters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_waiters
/-- info: 'Concurrency.Turnstile2.count_waiters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_waiters
/-- info: 'Concurrency.Turnstile2.pop_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_first

end Concurrency.Turnstile2
