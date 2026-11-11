-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile

/-!
# concurrency/turnstile_step.lean

The turnstile's step theorem and the theorems that follow from it
(concurrency/INVARIANTS.md, "Turnstile"). The model, the invariant,
the special lemmas and the closers are concurrency/turnstile.lean;
this module is kept apart because the step theorem is the bulk of the
build (HACKING.md, "Lean heap"), so the definitions build and probe
alone.
-/

namespace Concurrency.Turnstile
open Model

variable {n : Nat} {s : Sys n}

/-! ## The step theorem

In four windows of the pc: separate theorems, so each window's proof
is released when it is done (HACKING.md, "Lean heap"). -/

set_option maxHeartbeats 4000000 in
theorem inv_step_0_20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 20) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 20 with hp
  · omega
  · ts_local hp   -- pc 0
  · exact Inv.init1 k v h hp   -- pc 1
  · exact Inv.init2 k v h hp   -- pc 2
  · ts_local hp   -- pc 3
  · ts_local_man hp   -- pc 4
    have hk := h.cpu k
    constructor
    cpuok_ranges
    case pcMax => simp
    case lChosen => intro _; simp; by_cases hv : v < 2 <;> simp [hv] <;> omega
    case cur => intro _; simpa [upd_apply] using hk.cur (by omega)
    case ownLive => intro _; simpa [upd_apply] using hk.ownLive (by omega)
    case running => intro _; simpa [upd_apply] using hk.running (Or.inl ⟨by omega, by omega⟩)
  · ts_local_man hp   -- pc 5
    have hk := h.cpu k
    have hl1 := hk.lChosen hp
    constructor
    cpuok_ranges
    case pcMax => simp
    case lRange => intro _; simp [NLOCKS]; omega
    case cur => intro _; simpa [upd_apply] using hk.cur (by omega)
    case ownLive => intro _; simpa [upd_apply] using hk.ownLive (by omega)
    case running => intro _; simpa [upd_apply] using hk.running (Or.inl ⟨by omega, by omega⟩)
  · ts_local hp   -- pc 6
  · ts_local hp   -- pc 7
  · exact Inv.lockTake k v h hp   -- pc 8
  · ts_local hp   -- pc 9
  · by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"   -- pc 10
    · ts_branch hp hc
    · ts_branch hp hc
  · ts_local hp   -- pc 11
  · ts_local hp   -- pc 12
  · ts_local hp   -- pc 13
  · ts_local hp   -- pc 14
  · by_cases hc : (s.cpu k).l "op" = 0   -- pc 15
    · ts_branch hp hc
    · ts_branch hp hc
  · ts_local hp   -- pc 16
  · ts_local hp   -- pc 17
  · by_cases hc : (s.cpu k).l "ts" = 0   -- pc 18
    · ts_branch_man hp hc
      have hk := h.cpu k
      constructor
      cpuok_ranges
      case pcMax => simp
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case self => intro _; exact hk.self (by omega)
      case cur => intro _; exact hk.cur (by omega)
      case ownLive => intro _; exact hk.ownLive (by omega)
      case running => intro _; exact hk.running (Or.inl ⟨by omega, by omega⟩)
      case tsLoaded => intro _; exact hk.tsLoaded (by omega)
      case tsNone19 => intro _; show s.g "lts" ((s.cpu k).l "l") = 0; rw [← hk.tsLoaded (by omega)]; exact hc
    · exact Inv.skipDonate k v h hp hc
  · ts_local_man hp   -- pc 19
    have hk := h.cpu k
    constructor
    cpuok_ranges
    case pcMax => simp
    case lRange => intro _; simpa [upd_apply] using hk.lRange (by omega)
    case bChain => intro _; simpa [upd_apply] using hk.bChain (by omega)
    case self => intro _; simpa [upd_apply] using hk.self (by omega)
    case cur => intro _; simpa [upd_apply] using hk.cur (by omega)
    case ownLive => intro _; simpa [upd_apply] using hk.ownLive (by omega)
    case running => intro _; simpa [upd_apply] using hk.running (Or.inl ⟨by omega, by omega⟩)
    case tsOwn20 => intro _; exact ⟨by simp; rw [hk.self (by omega)], by simpa [upd_apply] using hk.tsNone19 hp⟩
  · omega

set_option maxHeartbeats 4000000 in
theorem inv_step_20_40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 20 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 40) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 20 .. 40 with hp
  · omega
  · exact Inv.donate k v h hp   -- pc 20
  · exact Inv.markSobj k v h hp   -- pc 21
  · ts_local hp   -- pc 22
  · exact Inv.clearLink k v h hp   -- pc 23
  · ts_local hp   -- pc 24
  · by_cases hc : (s.cpu k).l "h" = 0   -- pc 25
    · ts_branch hp hc
    · exact Inv.notFirst k v h hp hc
  · exact Inv.headStore k v h hp   -- pc 26
  · ts_local hp   -- pc 27
  · ts_local hp   -- pc 28
  · exact Inv.linkTail k v h hp   -- pc 29
  · exact Inv.tailStore k v h hp   -- pc 30
  · ts_local hp   -- pc 31
  · exact Inv.cntStore k v h hp   -- pc 32
  · ts_local hp   -- pc 33
  · ts_local hp   -- pc 34
  · exact Inv.publishBlocked k v h hp   -- pc 35
  · exact Inv.lockServe k v h (Or.inl hp)   -- pc 36
  · ts_local hp   -- pc 37
  · by_cases hc : (s.cpu k).l "st2" = BLOCKED   -- pc 38
    · ts_branch hp hc
    · exact Inv.wakeExit k v h hp hc
  · ts_local hp   -- pc 39
  · omega

set_option maxHeartbeats 4000000 in
theorem inv_step_40_60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 40 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 60) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 40 .. 60 with hp
  · omega
  · ts_local hp   -- pc 40
  · ts_local hp   -- pc 41
  · exact Inv.resume k v h hp   -- pc 42
  · ts_local hp   -- pc 43
  · ts_local hp   -- pc 44
  · by_cases hc : (s.cpu k).l "ts" = 0   -- pc 45
    · ts_branch_man hp hc
      have hk := h.cpu k
      constructor
      cpuok_ranges
      case pcMax => simp
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case cur => intro _; exact hk.cur (by omega)
      case ownLive => intro _; exact hk.ownLive (by omega)
      case running => intro _; exact hk.running (Or.inr (by omega))
      case wNone => intro _; show s.g "lts" ((s.cpu k).l "l") = 0; rw [← hk.wTs hp]; exact hc
    · have hsobj := h.sobj_active k (by unfold inCrit; omega) ((h.cpu k).wTs hp).symm hc (by omega) (by omega)
      ts_branch_man hp hc
      have hk := h.cpu k
      constructor
      cpuok_ranges
      case pcMax => simp
      case lRange => intro _; exact hk.lRange (by omega)
      case bChain => intro _; exact hk.bChain (by omega)
      case cur => intro _; exact hk.cur (by omega)
      case ownLive => intro _; exact hk.ownLive (by omega)
      case running => intro _; exact hk.running (Or.inr (by omega))
      case wActive => intro _; exact ⟨(hk.wTs hp).symm, hc⟩
  · ts_local_man hp   -- pc 46
    have hk := h.cpu k
    constructor
    cpuok_ranges
    case pcMax => simp
    case lRange => intro _; simpa [upd_apply] using hk.lRange (by omega)
    case bChain => intro _; simpa [upd_apply] using hk.bChain (by omega)
    case cur => intro _; simpa [upd_apply] using hk.cur (by omega)
    case ownLive => intro _; simpa [upd_apply] using hk.ownLive (by omega)
    case running => intro _; simpa [upd_apply] using hk.running (Or.inr (by omega))
    case wNone => intro _; simpa [upd_apply] using hk.wNone (by omega)
    case more47 => intro _; simp
  · ts_local hp   -- pc 47
  · exact absurd hp (h.cpu k).dead   -- pc 48
  · have hh0 := h.head_ne k hp   -- pc 49
    ts_local hp
  · ts_local hp   -- pc 50
  · exact Inv.popHead k v h hp   -- pc 51
  · ts_local_man hp   -- pc 52
    have hk := h.cpu k
    constructor
    cpuok_ranges
    case pcMax => simp
    case lRange => intro _; simpa [upd_apply] using hk.lRange (by omega)
    case bChain => intro _; simpa [upd_apply] using hk.bChain (by omega)
    case cur => intro _; simpa [upd_apply] using hk.cur (by omega)
    case ownLive => intro _; simpa [upd_apply] using hk.ownLive (by omega)
    case running => intro _; simpa [upd_apply] using hk.running (Or.inr (by omega))
    case wActive => intro _; simpa [upd_apply] using hk.wActive (Or.inl ⟨by omega, by omega⟩)
    case wSobj => intro _; simpa [upd_apply] using hk.wSobj (Or.inl ⟨by omega, by omega⟩)
    case popped => intro _; simpa [upd_apply] using hk.popped (by omega)
    case p55 => intro _ hn; simp only [upd_apply, String.reduceEq, ite_false] at hn ⊢; exact hk.p55 (by omega) hn
    case ownT => intro _; simpa [upd_apply] using hk.ownT (by omega)
    case blockedT => intro _; simpa [upd_apply] using hk.blockedT (by unfold popping; omega)
    case cLoaded53 => intro _; simp
  · exact Inv.cntDown k v h hp   -- pc 53
  · by_cases hc : (s.cpu k).l "n" = 0   -- pc 54
    · ts_branch hp hc
    · have hon := h.n_not_owner k hp hc
      ts_branch hp hc
  · exact Inv.tailClear k v h hp   -- pc 55
  · exact Inv.ltsClear k v h hp   -- pc 56
  · exact Inv.sobjClear k v h hp   -- pc 57
  · ts_local hp   -- pc 58
  · have hn0 := (h.cpu k).nZero (by omega)   -- pc 59
    ts_local hp
  · omega

set_option maxHeartbeats 4000000 in
theorem inv_step_60_68 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s)
    (hlo : 60 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 68) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 68 with hp
  · omega
  · ts_local hp   -- pc 60
  · exact Inv.swapT k v h hp   -- pc 61
  · exact Inv.swapN k v h hp   -- pc 62
  · ts_local_man hp   -- pc 63
    have hk := h.cpu k
    have hact := hk.wActive (Or.inr ⟨by omega, by omega⟩)
    constructor
    cpuok_ranges
    case pcMax => simp
    case lRange => intro _; simpa [upd_apply] using hk.lRange (by omega)
    case bChain => intro _; simpa [upd_apply] using hk.bChain (by omega)
    case cur => intro _; simpa [upd_apply] using hk.cur (by omega)
    case ownLive => intro _; simpa [upd_apply] using hk.ownLive (by omega)
    case running => intro _; simpa [upd_apply] using hk.running (Or.inr (by omega))
    case t64 => intro _; simpa [upd_apply] using (hk.popped (by omega)).1
    case blockedT => intro _; simpa [upd_apply] using hk.blockedT (by unfold popping; omega)
    case more64 => intro _; simp; rw [hact.1]; exact hact.2
  · exact Inv.wakeCas k v h hp   -- pc 64
  · exact Inv.lockServe k v h (Or.inr hp)   -- pc 65
  · ts_local hp   -- pc 66
  · ts_local hp   -- pc 67
  · omega

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h68 : 68 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  by_cases h20 : (s.cpu k).pc < 20
  · exact inv_step_0_20 s k v h (by omega) h20
  by_cases h40 : (s.cpu k).pc < 40
  · exact inv_step_20_40 s k v h (by omega) h40
  by_cases h60 : (s.cpu k).pc < 60
  · exact inv_step_40_60 s k v h (by omega) h60
  exact inv_step_60_68 s k v h (by omega) (by omega)

/-! ## The theorems -/

theorem inv_reach {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init hn) (fun s k v hs => inv_step s k v hs) h

/-- No two CPUs are inside the same chain's lock section. -/
theorem chain_exclusive {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c')) (hb : (s.cpu c).l "b" = (s.cpu c').l "b") : c = c' :=
  (inv_reach hn h).chainMutex c c' hc hc' hb

/-- A waker at the wake CAS finds the thread it popped BLOCKED and
asleep on its CPU: no lost wakeup. -/
theorem wake_finds_blocked {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 64) :
    s.g "state" ((s.cpu c).l "t") = BLOCKED ∧
    ∃ c', c'.val + 1 = (s.cpu c).l "t" ∧ spinning (s.cpu c') := by
  have hi := inv_reach hn h
  obtain ⟨L, hL⟩ := hi.lists
  exact ⟨(hi.cpu c).blockedT (by unfold popping; omega), hL.popSpin c (by unfold popping; omega)⟩

/-- Every lock's turnstile holds a FIFO: a `tnext` chain from its head,
without repeats, whose members are threads blocked on that lock (or
appending themselves under the chain lock), on no other lock's FIFO.
Read with no window open on the lock, its count is the FIFO's length
and its tail word the FIFO's last member. -/
theorem fifos {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) :
    ∃ L : Nat → List Nat,
      (∀ l, Chain (Nxt s.g) (s.g "head" (s.g "lts" l)) (L l) ∧ (L l).Nodup) ∧
      (∀ l τ, τ ∈ L l → ∃ c : Fin n, c.val + 1 = τ ∧ (s.cpu c).l "l" = l ∧
          (appended (s.cpu c) ∨ (spinning (s.cpu c) ∧ s.g "state" τ = BLOCKED))) ∧
      (∀ l l' τ, τ ∈ L l → τ ∈ L l' → l = l') ∧
      (∀ l, (∀ c, ¬ cntLow (s.cpu c) l) → (∀ c, ¬ cntHigh (s.cpu c) l) →
          s.g "cnt" (s.g "lts" l) = (L l).length) ∧
      (∀ l, (∀ c, ¬ tailStale (s.cpu c) l) → s.g "tail" (s.g "lts" l) = (L l).getLast?.getD 0) := by
  obtain ⟨L, hL⟩ := (inv_reach hn h).lists
  refine ⟨L, fun l => ⟨hL.chain l, hL.nodup l⟩, fun l τ hm => ?_, fun l l' τ h1 h2 => hL.mem_unique h1 h2,
          hL.cntOK, hL.tailOK⟩
  obtain ⟨c, e, hl, hr⟩ := hL.mem l τ hm
  rcases hr with hr | hr
  · exact ⟨c, e, hl, Or.inl hr⟩
  · exact ⟨c, e, hl, Or.inr ⟨hr, hL.memB l τ hm c e hr⟩⟩

/-- A thread a waker has popped (pcs 52 to 64, `popping`) is on no
lock's FIFO, whatever list the reader walks from a lock's head. -/
theorem pop_unlisted {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hc : popping (s.cpu c)) (l : Nat) {X : List Nat}
    (hX : Chain (Nxt s.g) (s.g "head" (s.g "lts" l)) X) : (s.cpu c).l "t" ∉ X := by
  obtain ⟨L, hL⟩ := (inv_reach hn h).lists
  have e : X = L l :=
    Chain.unique (R := Nxt s.g) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hX (hL.chain l)
  rw [e]; exact hL.popNot c hc l

/-- Two wakers never hold the same popped thread. -/
theorem pop_exclusive {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : popping (s.cpu c)) (hc' : popping (s.cpu c'))
    (ht : (s.cpu c).l "t" = (s.cpu c').l "t") : c = c' := by
  obtain ⟨L, hL⟩ := (inv_reach hn h).lists
  exact hL.popU c c' hc hc' ht

/-- Turnstile ownership is one to one among live threads, except for
the one instruction of the swap; a thread's turnstile is always some
live thread's. -/
theorem ownership {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) :
    (∀ τ τ', live s τ → live s τ' → τ ≠ τ' → (∀ c, ¬ swapWin (s.cpu c) τ τ') →
        s.g "ts" τ ≠ s.g "ts" τ') ∧
    (∀ τ, live s τ → live s (s.g "ts" τ)) := by
  obtain ⟨L, hL⟩ := (inv_reach hn h).lists
  exact ⟨hL.ownInj, hL.ownLiveT⟩

/-- A lock's turnstile is marked with the lock, and a turnstile no lock
names is empty and unmarked (but for the instruction that marks or
unmarks it). -/
theorem active_named {s : Sys n} (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) :
    (∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ sobjWin (s.cpu c) (s.g "lts" l)) → s.g "sobj" (s.g "lts" l) = l) ∧
    (∀ u, 1 ≤ u → u ≤ NTHREADS → (∀ l, s.g "lts" l ≠ u) → (∀ c, ¬ sobjWin (s.cpu c) u) →
        s.g "head" u = 0 ∧ s.g "tail" u = 0 ∧ s.g "cnt" u = 0 ∧ s.g "sobj" u = 0) := by
  obtain ⟨L, hL⟩ := (inv_reach hn h).lists
  exact ⟨hL.sobjOK, hL.inactive⟩

/-- info: 'Concurrency.Turnstile.chain_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_exclusive

/-- info: 'Concurrency.Turnstile.wake_finds_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_finds_blocked

/-- info: 'Concurrency.Turnstile.fifos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fifos

/-- info: 'Concurrency.Turnstile.ownership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ownership

/-- info: 'Concurrency.Turnstile.active_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms active_named

/-- info: 'Concurrency.Turnstile.pop_unlisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_unlisted
/-- info: 'Concurrency.Turnstile.pop_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_exclusive

end Concurrency.Turnstile
