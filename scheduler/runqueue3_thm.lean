-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_loc
import scheduler.runqueue3_lock
import scheduler.runqueue3_w
import scheduler.runqueue3_st
import scheduler.runqueue3_qs

/-!
# scheduler/runqueue3_thm.lean

The invariant of scheduler/runqueue3_inv.lean holds of every state
scheduler/runqueue3.lean's program reaches, and what follows from it
under the first runqueue.lean's names: the lists are duplicate-free
and disjoint (`queues_separate`), RUNNABLE is on a list, popped or
being moved (`runnable_iff`), an active thread has one owner
(`active_owned`, `owned_off_fifo`, `blocked_nowhere`), the pop takes
the head of the best level (`take_is_best`), the claim wins
(`claim_wins`), a queue's lock section is one CPU's
(`lock_exclusive`); and the requeue's own: where it returns 1 the
thread stands on the list of the level asked (`requeue_moves`).

Every pc's step is a theorem of one of the modules imported
(`inv_pcN`); `inv_step` is their case split.
-/

set_option warningAsError true
set_option maxRecDepth 4000

namespace Scheduler.RunQueue3
open Model

variable {n : Nat}

theorem inv_init (n : Nat) : Inv (init n) where
  ids := fun _ => rfl
  lock := ⟨fun _ => Nat.le_refl _, fun c => by simp [init, LockCpu, holding, freshSv, inCrit],
           fun c c' _ hc => by simp [init, holding] at hc⟩
  roles := fun c => by simp [init, RoleOK, arr, popped, run, pre, enq, moving]
  actO := fun τ hs => by simp [init, WAKING, RUNNING] at hs
  ownU := fun c c' τ ho _ => by simp [init, own, arr, popped, run, pre, enq] at ho
  movO := fun c c' τ hm _ => by simp [init, moving] at hm
  movU := fun c c' τ hm _ => by simp [init, moving] at hm
  prio := fun τ => by simp [init, NPRIO]
  q := ⟨fun _ => [], {
    chain := fun i => by simp [init]; exact .nil
    nodup := fun _ => List.nodup_nil
    disj := fun _ _ _ h => by simp at h
    tail := fun _ _ h => by simp at h
    mirror := fun _ l1 b l2 e => by simp at e
    memOf := fun _ _ _ _ h => by simp at h
    ofMem := fun τ h0 => by simp [init] at h0
    memS := fun _ _ h => by simp at h
    runQ := fun τ h => by simp [init, RUNNABLE] at h
    ownNQ := fun _ _ _ _ _ h => by simp at h
    movNQ := fun _ _ _ _ h => by simp at h
    cpus := fun c => by simp [init, cpuOK_iff] }⟩

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  rcases (by omega :
      (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨ (s.cpu k).pc = 3 ∨
      (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨ (s.cpu k).pc = 7 ∨
      (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 10 ∨ (s.cpu k).pc = 11 ∨
      (s.cpu k).pc = 12 ∨ (s.cpu k).pc = 13 ∨ (s.cpu k).pc = 14 ∨ (s.cpu k).pc = 15 ∨
      (s.cpu k).pc = 16 ∨ (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨
      (s.cpu k).pc = 20 ∨ (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 23 ∨
      (s.cpu k).pc = 24 ∨ (s.cpu k).pc = 25 ∨ (s.cpu k).pc = 26 ∨ (s.cpu k).pc = 27 ∨
      (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 29 ∨ (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 31 ∨
      (s.cpu k).pc = 32 ∨ (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 34 ∨ (s.cpu k).pc = 35 ∨
      (s.cpu k).pc = 36 ∨ (s.cpu k).pc = 37 ∨ (s.cpu k).pc = 38 ∨ (s.cpu k).pc = 39 ∨
      (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 41 ∨ (s.cpu k).pc = 42 ∨ (s.cpu k).pc = 43 ∨
      (s.cpu k).pc = 44 ∨ (s.cpu k).pc = 45 ∨ (s.cpu k).pc = 46 ∨ (s.cpu k).pc = 47 ∨
      (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 49 ∨ (s.cpu k).pc = 50 ∨ (s.cpu k).pc = 51 ∨
      (s.cpu k).pc = 52 ∨ (s.cpu k).pc = 53 ∨ (s.cpu k).pc = 54 ∨ (s.cpu k).pc = 55 ∨
      (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 58 ∨ (s.cpu k).pc = 59 ∨
      (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 61 ∨ (s.cpu k).pc = 62 ∨ (s.cpu k).pc = 63 ∨
      (s.cpu k).pc = 64 ∨ (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 66 ∨ (s.cpu k).pc = 67 ∨
      (s.cpu k).pc = 68 ∨ (s.cpu k).pc = 69 ∨ (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 71 ∨
      (s.cpu k).pc = 72 ∨ (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 74 ∨ (s.cpu k).pc = 75 ∨
      (s.cpu k).pc = 76 ∨ (s.cpu k).pc = 77 ∨ (s.cpu k).pc = 78 ∨ (s.cpu k).pc = 79 ∨
      (s.cpu k).pc = 80 ∨ (s.cpu k).pc = 81 ∨ (s.cpu k).pc = 82 ∨ (s.cpu k).pc = 83 ∨
      (s.cpu k).pc = 84 ∨ (s.cpu k).pc = 85 ∨ (s.cpu k).pc = 86 ∨ (s.cpu k).pc = 87 ∨
      (s.cpu k).pc = 88 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 90 ∨ (s.cpu k).pc = 91 ∨
      (s.cpu k).pc = 92 ∨ (s.cpu k).pc = 93 ∨ (s.cpu k).pc = 94 ∨ (s.cpu k).pc = 95 ∨
      (s.cpu k).pc = 96 ∨ (s.cpu k).pc = 97 ∨ (s.cpu k).pc = 98 ∨ (s.cpu k).pc = 99 ∨
      (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 101 ∨ (s.cpu k).pc = 102 ∨ (s.cpu k).pc = 103 ∨
      (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 105 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 107 ∨
      (s.cpu k).pc = 108 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 110 ∨ (s.cpu k).pc = 111 ∨
      (s.cpu k).pc = 112 ∨ (s.cpu k).pc = 113 ∨ (s.cpu k).pc = 114 ∨ (s.cpu k).pc = 115 ∨
      (s.cpu k).pc = 116 ∨ (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 118 ∨ (s.cpu k).pc = 119 ∨
      (s.cpu k).pc = 120 ∨ (s.cpu k).pc = 121 ∨ (s.cpu k).pc = 122 ∨ (s.cpu k).pc = 123 ∨
      (s.cpu k).pc = 124 ∨ (s.cpu k).pc = 125 ∨ (s.cpu k).pc = 126 ∨ (s.cpu k).pc = 127 ∨
      (s.cpu k).pc = 128 ∨ (s.cpu k).pc = 129 ∨ (s.cpu k).pc = 130 ∨ (s.cpu k).pc = 131 ∨
      (s.cpu k).pc = 132 ∨ (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 134 ∨ (s.cpu k).pc = 135 ∨
      (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 137 ∨ (s.cpu k).pc = 138 ∨ (s.cpu k).pc = 139 ∨
      (s.cpu k).pc = 140 ∨ (s.cpu k).pc = 141 ∨ (s.cpu k).pc = 142 ∨ (s.cpu k).pc = 143 ∨
      (s.cpu k).pc = 144 ∨ (s.cpu k).pc = 145 ∨ (s.cpu k).pc = 146 ∨ (s.cpu k).pc = 147 ∨
      (s.cpu k).pc = 148 ∨ (s.cpu k).pc = 149 ∨ (s.cpu k).pc = 150 ∨ (s.cpu k).pc = 151 ∨
      (s.cpu k).pc = 152 ∨ (s.cpu k).pc = 153 ∨ (s.cpu k).pc = 154 ∨ (s.cpu k).pc = 155 ∨
      (s.cpu k).pc = 156 ∨ (s.cpu k).pc = 157 ∨ (s.cpu k).pc = 158 ∨ (s.cpu k).pc = 159 ∨
      (s.cpu k).pc = 160 ∨ (s.cpu k).pc = 161 ∨ (s.cpu k).pc = 162 ∨ (s.cpu k).pc = 163 ∨
      (s.cpu k).pc = 164 ∨ (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 166 ∨ (s.cpu k).pc = 167 ∨
      (s.cpu k).pc = 168 ∨ (s.cpu k).pc = 169 ∨ (s.cpu k).pc = 170 ∨ (s.cpu k).pc = 171 ∨
      (s.cpu k).pc = 172 ∨ (s.cpu k).pc = 173 ∨ (s.cpu k).pc = 174 ∨ (s.cpu k).pc = 175 ∨
      (s.cpu k).pc = 176 ∨ (s.cpu k).pc = 177 ∨ (s.cpu k).pc = 178 ∨ (s.cpu k).pc = 179 ∨
      (s.cpu k).pc = 180 ∨ (s.cpu k).pc = 181 ∨ (s.cpu k).pc = 182 ∨ (s.cpu k).pc = 183 ∨
      (s.cpu k).pc = 184 ∨ (s.cpu k).pc = 185 ∨ (s.cpu k).pc = 186 ∨ (s.cpu k).pc = 187 ∨
      (s.cpu k).pc = 188 ∨ (s.cpu k).pc = 189 ∨ (s.cpu k).pc = 190 ∨
      191 ≤ (s.cpu k).pc) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · exact inv_pc0 s k v h hp
  · exact inv_pc1 s k v h hp
  · exact inv_pc2 s k v h hp
  · exact inv_pc3 s k v h hp
  · exact inv_pc4 s k v h hp
  · exact inv_pc5 s k v h hp
  · exact inv_pc6 s k v h hp
  · exact inv_pc7 s k v h hp
  · exact inv_pc8 s k v h hp
  · exact inv_pc9 s k v h hp
  · exact inv_pc10 s k v h hp
  · exact inv_pc11 s k v h hp
  · exact inv_pc12 s k v h hp
  · exact inv_pc13 s k v h hp
  · exact inv_pc14 s k v h hp
  · exact inv_pc15 s k v h hp
  · exact inv_pc16 s k v h hp
  · exact inv_pc17 s k v h hp
  · exact inv_pc18 s k v h hp
  · exact inv_pc19 s k v h hp
  · exact inv_pc20 s k v h hp
  · exact inv_pc21 s k v h hp
  · exact inv_pc22 s k v h hp
  · exact inv_pc23 s k v h hp
  · exact inv_pc24 s k v h hp
  · exact inv_pc25 s k v h hp
  · exact inv_pc26 s k v h hp
  · exact inv_pc27 s k v h hp
  · exact inv_pc28 s k v h hp
  · exact inv_pc29 s k v h hp
  · exact inv_pc30 s k v h hp
  · exact inv_pc31 s k v h hp
  · exact inv_pc32 s k v h hp
  · exact inv_pc33 s k v h hp
  · exact inv_pc34 s k v h hp
  · exact inv_pc35 s k v h hp
  · exact inv_pc36 s k v h hp
  · exact inv_pc37 s k v h hp
  · exact inv_pc38 s k v h hp
  · exact inv_pc39 s k v h hp
  · exact inv_pc40 s k v h hp
  · exact inv_pc41 s k v h hp
  · exact inv_pc42 s k v h hp
  · exact inv_pc43 s k v h hp
  · exact inv_pc44 s k v h hp
  · exact inv_pc45 s k v h hp
  · exact inv_pc46 s k v h hp
  · exact inv_pc47 s k v h hp
  · exact inv_pc48 s k v h hp
  · exact inv_pc49 s k v h hp
  · exact inv_pc50 s k v h hp
  · exact inv_pc51 s k v h hp
  · exact inv_pc52 s k v h hp
  · exact inv_pc53 s k v h hp
  · exact inv_pc54 s k v h hp
  · exact inv_pc55 s k v h hp
  · exact inv_pc56 s k v h hp
  · exact inv_pc57 s k v h hp
  · exact inv_pc58 s k v h hp
  · exact inv_pc59 s k v h hp
  · exact inv_pc60 s k v h hp
  · exact inv_pc61 s k v h hp
  · exact inv_pc62 s k v h hp
  · exact inv_pc63 s k v h hp
  · exact inv_pc64 s k v h hp
  · exact inv_pc65 s k v h hp
  · exact inv_pc66 s k v h hp
  · exact inv_pc67 s k v h hp
  · exact inv_pc68 s k v h hp
  · exact inv_pc69 s k v h hp
  · exact inv_pc70 s k v h hp
  · exact inv_pc71 s k v h hp
  · exact inv_pc72 s k v h hp
  · exact inv_pc73 s k v h hp
  · exact inv_pc74 s k v h hp
  · exact inv_pc75 s k v h hp
  · exact inv_pc76 s k v h hp
  · exact inv_pc77 s k v h hp
  · exact inv_pc78 s k v h hp
  · exact inv_pc79 s k v h hp
  · exact inv_pc80 s k v h hp
  · exact inv_pc81 s k v h hp
  · exact inv_pc82 s k v h hp
  · exact inv_pc83 s k v h hp
  · exact inv_pc84 s k v h hp
  · exact inv_pc85 s k v h hp
  · exact inv_pc86 s k v h hp
  · exact inv_pc87 s k v h hp
  · exact inv_pc88 s k v h hp
  · exact inv_pc89 s k v h hp
  · exact inv_pc90 s k v h hp
  · exact inv_pc91 s k v h hp
  · exact inv_pc92 s k v h hp
  · exact inv_pc93 s k v h hp
  · exact inv_pc94 s k v h hp
  · exact inv_pc95 s k v h hp
  · exact inv_pc96 s k v h hp
  · exact inv_pc97 s k v h hp
  · exact inv_pc98 s k v h hp
  · exact inv_pc99 s k v h hp
  · exact inv_pc100 s k v h hp
  · exact inv_pc101 s k v h hp
  · exact inv_pc102 s k v h hp
  · exact inv_pc103 s k v h hp
  · exact inv_pc104 s k v h hp
  · exact inv_pc105 s k v h hp
  · exact inv_pc106 s k v h hp
  · exact inv_pc107 s k v h hp
  · exact inv_pc108 s k v h hp
  · exact inv_pc109 s k v h hp
  · exact inv_pc110 s k v h hp
  · exact inv_pc111 s k v h hp
  · exact inv_pc112 s k v h hp
  · exact inv_pc113 s k v h hp
  · exact inv_pc114 s k v h hp
  · exact inv_pc115 s k v h hp
  · exact inv_pc116 s k v h hp
  · exact inv_pc117 s k v h hp
  · exact inv_pc118 s k v h hp
  · exact inv_pc119 s k v h hp
  · exact inv_pc120 s k v h hp
  · exact inv_pc121 s k v h hp
  · exact inv_pc122 s k v h hp
  · exact inv_pc123 s k v h hp
  · exact inv_pc124 s k v h hp
  · exact inv_pc125 s k v h hp
  · exact inv_pc126 s k v h hp
  · exact inv_pc127 s k v h hp
  · exact inv_pc128 s k v h hp
  · exact inv_pc129 s k v h hp
  · exact inv_pc130 s k v h hp
  · exact inv_pc131 s k v h hp
  · exact inv_pc132 s k v h hp
  · exact inv_pc133 s k v h hp
  · exact inv_pc134 s k v h hp
  · exact inv_pc135 s k v h hp
  · exact inv_pc136 s k v h hp
  · exact inv_pc137 s k v h hp
  · exact inv_pc138 s k v h hp
  · exact inv_pc139 s k v h hp
  · exact inv_pc140 s k v h hp
  · exact inv_pc141 s k v h hp
  · exact inv_pc142 s k v h hp
  · exact inv_pc143 s k v h hp
  · exact inv_pc144 s k v h hp
  · exact inv_pc145 s k v h hp
  · exact inv_pc146 s k v h hp
  · exact inv_pc147 s k v h hp
  · exact inv_pc148 s k v h hp
  · exact inv_pc149 s k v h hp
  · exact inv_pc150 s k v h hp
  · exact inv_pc151 s k v h hp
  · exact inv_pc152 s k v h hp
  · exact inv_pc153 s k v h hp
  · exact inv_pc154 s k v h hp
  · exact inv_pc155 s k v h hp
  · exact inv_pc156 s k v h hp
  · exact inv_pc157 s k v h hp
  · exact inv_pc158 s k v h hp
  · exact inv_pc159 s k v h hp
  · exact inv_pc160 s k v h hp
  · exact inv_pc161 s k v h hp
  · exact inv_pc162 s k v h hp
  · exact inv_pc163 s k v h hp
  · exact inv_pc164 s k v h hp
  · exact inv_pc165 s k v h hp
  · exact inv_pc166 s k v h hp
  · exact inv_pc167 s k v h hp
  · exact inv_pc168 s k v h hp
  · exact inv_pc169 s k v h hp
  · exact inv_pc170 s k v h hp
  · exact inv_pc171 s k v h hp
  · exact inv_pc172 s k v h hp
  · exact inv_pc173 s k v h hp
  · exact inv_pc174 s k v h hp
  · exact inv_pc175 s k v h hp
  · exact inv_pc176 s k v h hp
  · exact inv_pc177 s k v h hp
  · exact inv_pc178 s k v h hp
  · exact inv_pc179 s k v h hp
  · exact inv_pc180 s k v h hp
  · exact inv_pc181 s k v h hp
  · exact inv_pc182 s k v h hp
  · exact inv_pc183 s k v h hp
  · exact inv_pc184 s k v h hp
  · exact inv_pc185 s k v h hp
  · exact inv_pc186 s k v h hp
  · exact inv_pc187 s k v h hp
  · exact inv_pc188 s k v h hp
  · exact inv_pc189 s k v h hp
  · exact inv_pc190 s k v h hp
  · -- off the end
    have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact h

/-! ## The theorems -/

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

theorem onFifo_mem {s : Sys n} {Q : Nat → List Nat} (hQ : QOK s Q) (i τ : Nat) :
    onFifo s i τ ↔ τ ∈ Q i := by
  constructor
  · rintro ⟨L, hc, hm⟩
    exact (Chain.unique (R := Nxt s) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hc
      (hQ.chain i)) ▸ hm
  · intro hm; exact ⟨_, hQ.chain i, hm⟩

/-- The lists of every queue and level are duplicate-free and pairwise
disjoint: a thread is on at most one, at most once. -/
theorem Inv.queues_separate {s : Sys n} (hi : Inv s) : Separate s := by
  obtain ⟨Q, hQ⟩ := hi.q
  refine ⟨fun i L hc => ?_, fun i i' τ h1 h2 => ?_⟩
  · rw [Chain.unique (R := Nxt s) (fun _ _ _ h1 h2 => Nxt_functional h1 h2) hc (hQ.chain i)]
    exact hQ.nodup i
  · exact hQ.disj i i' τ ((onFifo_mem hQ i τ).1 h1) ((onFifo_mem hQ i' τ).1 h2)

/-- RUNNABLE is exactly: on a list with no CPU in the middle of
enqueueing it, or just popped and not yet claimed, or being moved by a
requeue. -/
theorem Inv.runnable_iff {s : Sys n} (hi : Inv s) : RunnableIff s := by
  obtain ⟨Q, hQ⟩ := hi.q
  intro τ
  constructor
  · intro hs
    rcases hQ.runQ τ hs with ⟨i, hm⟩ | hp | hm
    · refine Or.inl ⟨⟨i, (onFifo_mem hQ i τ).2 hm⟩, fun c hin => ?_⟩
      have := (hi.roles c).2.2.2.1 τ (Or.inr ⟨hin.1, by unfold insDone at hin; omega,
        by unfold insDone at hin; omega⟩)
      rw [hs] at this; rcases this with e | e <;> exact absurd e (by decide)
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hm)
  · rintro (⟨⟨i, hf⟩, hni⟩ | ⟨c, hp⟩ | ⟨c, hm⟩)
    · exact (hQ.memS i τ ((onFifo_mem hQ i τ).1 hf) hni).1
    · exact (hi.roles c).2.1 τ hp
    · exact (hi.roles c).2.2.2.2 τ hm

/-- A WAKING or RUNNING thread is owned by exactly one CPU. -/
theorem Inv.active_owned {s : Sys n} (hi : Inv s) : ActiveOwned s := by
  intro τ hs
  obtain ⟨c, hc⟩ := hi.actO τ hs
  exact ⟨c, hc, fun c' hc' => hi.ownU c' c τ hc' hc⟩

/-- An owned thread is on no list, except inside the lock section that
is enqueueing it. -/
theorem Inv.owned_off_fifo {s : Sys n} (hi : Inv s) : OwnedOffFifo s := by
  obtain ⟨Q, hQ⟩ := hi.q
  intro c τ ho hni i hf
  exact hQ.ownNQ c τ i ho hni ((onFifo_mem hQ i τ).1 hf)

/-- A BLOCKED thread is owned by nobody, moved by nobody and on no
list. -/
theorem Inv.blocked_nowhere {s : Sys n} (hi : Inv s) : BlockedNowhere s := by
  obtain ⟨Q, hQ⟩ := hi.q
  intro τ hb
  have hno : ∀ c, ¬ own (s.cpu c) τ := fun c ho => (hi.roles c).own_ne_blocked (Or.inl ho) hb
  refine ⟨hno, fun c hm => (hi.roles c).own_ne_blocked (Or.inr hm) hb, fun i hf => ?_⟩
  have := (hQ.memS i τ ((onFifo_mem hQ i τ).1 hf) (fun c hc => hno c (insDone_own hc))).1
  rw [hb] at this; exact absurd this (by decide)

/-- At the pop (pc 39), `t` is the head of level `lvl` of queue `q`
and every level above it is empty: the head of the best list that
is not empty. Not "the oldest thread": this program's requeue moves
a thread to another level's tail. -/
theorem Inv.take_is_best {s : Sys n} (hi : Inv s) : TakeIsBest s := by
  obtain ⟨Q, hQ⟩ := hi.q
  intro c hp
  obtain ⟨⟨ht, _, hlvl, hidx, hhead, hemp⟩, _⟩ := (hQ.cpus c).s32 hp
  refine ⟨hlvl, hidx, ?_, hemp⟩
  have hc := hQ.chain ((s.cpu c).l "i")
  rw [hhead] at hc
  obtain ⟨_, L', hL, _, _⟩ := hc.uncons ht
  exact ⟨L', by rw [hhead, ← hL]; exact hc⟩

/-- The claim after a pop never fails: the popped thread is RUNNABLE
at the CAS, and the CAS has returned RUNNABLE afterwards. -/
theorem Inv.claim_wins {s : Sys n} (hi : Inv s) : ClaimWins s := by
  obtain ⟨Q, hQ⟩ := hi.q
  intro c
  refine ⟨fun hp => ?_, fun hp => (hQ.cpus c).old47 hp⟩
  exact (hi.roles c).2.1 _ ⟨rfl, (hQ.cpus c).tPop (Or.inr hp), by omega, by omega⟩

/-- No two CPUs are inside the same queue's lock section. -/
theorem Inv.lock_exclusive {s : Sys n} (hi : Inv s) : LockExclusive s :=
  fun c c' hc hc' hq => hi.lock.mutex c c' hc hc' hq

/-- A requeue about to release with 1 (pc 108: the thread stood at the
level already; pc 143: it was moved) has its thread RUNNABLE on the
list of the level asked, of the queue locked, with its membership
words saying so. -/
theorem Inv.requeue_moves {s : Sys n} (hi : Inv s) : Requeued s := by
  obtain ⟨Q, hQ⟩ := hi.q
  intro c hp
  have hC := hQ.cpus c
  have hcc : inCrit (s.cpu c) := by unfold inCrit; omega
  have hpl : (s.cpu c).l "p" < NPRIO := hC.pRq (by omega)
  have hm : (s.cpu c).l "t" ∈ Q ((s.cpu c).l "q" * NPRIO + (s.cpu c).l "p") := by
    rcases hp with hp | hp
    · have hof := hC.ofRq (by omega)
      have := (hQ.ofMem ((s.cpu c).l "t") (by omega)
        (hi.not_unlinked hQ hcc hof (by unfold unlinked; omega))).2
      rwa [hof, hC.same hp] at this
    · have := mem_of_getLast? (hC.last (by omega))
      rwa [hC.iIns (by omega)] at this
  obtain ⟨hS, hO, hL, _⟩ := hi.on_list hQ hcc hpl hm (by unfold linking; omega)
    (by unfold insDone; omega)
  exact ⟨(onFifo_mem hQ _ _).2 hm, hO, hL, hS⟩

/-! ## Of the states the program reaches

Each theorem above is stated of a state that satisfies the invariant,
so that it can be read of the states another program reaches too
(scheduler/runqueue3_tso.lean); these are the same of this
program's, under the first runqueue.lean's names. -/

theorem queues_separate {s : Sys n} (h : Reach prog (init n) s) : Separate s :=
  (inv_reach h).queues_separate

theorem runnable_iff {s : Sys n} (h : Reach prog (init n) s) : RunnableIff s :=
  (inv_reach h).runnable_iff

theorem active_owned {s : Sys n} (h : Reach prog (init n) s) : ActiveOwned s :=
  (inv_reach h).active_owned

theorem owned_off_fifo {s : Sys n} (h : Reach prog (init n) s) : OwnedOffFifo s :=
  (inv_reach h).owned_off_fifo

theorem blocked_nowhere {s : Sys n} (h : Reach prog (init n) s) : BlockedNowhere s :=
  (inv_reach h).blocked_nowhere

theorem take_is_best {s : Sys n} (h : Reach prog (init n) s) : TakeIsBest s :=
  (inv_reach h).take_is_best

theorem claim_wins {s : Sys n} (h : Reach prog (init n) s) : ClaimWins s :=
  (inv_reach h).claim_wins

theorem lock_exclusive {s : Sys n} (h : Reach prog (init n) s) : LockExclusive s :=
  (inv_reach h).lock_exclusive

theorem requeue_moves {s : Sys n} (h : Reach prog (init n) s) : Requeued s :=
  (inv_reach h).requeue_moves

/-- info: 'Scheduler.RunQueue3.queues_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queues_separate

/-- info: 'Scheduler.RunQueue3.runnable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runnable_iff

/-- info: 'Scheduler.RunQueue3.active_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms active_owned

/-- info: 'Scheduler.RunQueue3.blocked_nowhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blocked_nowhere

/-- info: 'Scheduler.RunQueue3.take_is_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms take_is_best

/-- info: 'Scheduler.RunQueue3.claim_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_wins

/-- info: 'Scheduler.RunQueue3.lock_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_exclusive

/-- info: 'Scheduler.RunQueue3.requeue_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms requeue_moves

end Scheduler.RunQueue3
