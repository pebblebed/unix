-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_ipi3

/-!
# scheduler/whole3_pass.lean

How many passes a listed thread waits (PLAN.md, X12b). With the
drain in batches a pass no longer empties what it took, so "a woken
thread is runnable within one pass of its CPU" is false of
scheduler/whole3.lean's program, and this module has the statement
that replaces it.

A thread is listed on CPU `d` while it is on `d`'s wake list, on the
remainder `d`'s last pass left, or on the chain `d`'s drain holds
(`Listed`). It stops being listed by one step only, the drain's
store that makes it RUNNABLE on a run queue (`unlisted_runnable`).
And while it stays listed, `d` enters at most `PASSES_MAX` passes
(`passes_bounded`):

    PASSES_MAX = ceil (THREADS_MAX / BATCH)
                 + 1 + (THREADS_MAX - 1) / BATCH

the first term the passes a remainder found at the push can take
before the list is looked at again, the rest the pass that takes the
list and the passes its chain then needs, the thread at worst the
last of THREADS_MAX. A thread woken alone waits one pass, as before
(`passes` is 1 for the only thread of a list beside an empty
remainder, by its definition).

The proof is a count, `passes s L d τ`, of the entries still needed:
by the thread's place on the chain against what the pass in hand may
still take (`cap`: the batch less the trips counted), by its place on
the remainder, or, on the list, by the length of what stands before
the list is taken. No step raises it while the thread stays listed
(`passes_step`), and `d`'s step at the pass's entry, the remainder's
exchange at 70, lowers it by one.

That a pass comes is scheduler/loop_ipi3.lean's (`listed_sent`,
`listed_enter_bounded`: the reschedule clock runs while a thread is
listed, the drain's own call a start of it), and that a pass ends is
scheduler/whole3_live.lean's (`schedule_bounded`); the three are not
joined into one bound in steps here.

BATCH is the program's batch, 2, the kernel's DRAIN_BATCH's stand-in:
the count is of this program. With the kernel's batch the same
expression is smaller; that is read, not proved.

## Of the loop before, with no limit (Linear PEB-726)

Since the pick is limited by level this module's theorems are of
scheduler/whole3.lean's loop under ONE MORE CLAUSE of the schedule's
discipline: the limit that loop chooses at its pick (pc 137, `choose
lw`) is the last level, 3 (scheduler/root_live3.lean, `sched`;
whole3_qv.lean's for the system with requeues). That clause is what
makes whole3 the old loop, whose pick scans every level; the
statements are word for word what they were. The kernel's loop is
scheduler/whole4.lean's, which computes the limit from its running
thread; its theorems are root_live4.lean's, whole4_prio.lean's and
the whole4_j family's, and nothing here is of it.
-/

set_option warningAsError true
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole3
open Model

variable {n : Nat} {s : Sys n}

/-! ## The count -/

/-- Batches needed for `x` threads. -/
def up (x : Nat) : Nat := (x + (BATCH - 1)) / BATCH

/-- A list's own share: the pass that takes it, and the passes its
chain needs for its last thread. -/
def LIST_PASSES : Nat := 1 + (Threads.THREADS_MAX - 1) / BATCH

/-- **The passes a listed thread waits at most.** -/
def PASSES_MAX : Nat := up Threads.THREADS_MAX + LIST_PASSES

/-- What the pass in hand may still take off its chain: the batch
before the loop, the batch less the trips counted in it (a thread
made RUNNABLE is counted four instructions later, at 112), nothing
once the loop is left. -/
def cap (c : Cpu) : Nat :=
  if c.pc ≤ 75 then BATCH
  else if c.pc ≤ 108 then BATCH - c.l "wi"
  else if c.pc ≤ 112 then BATCH - c.l "wi" - 1
  else if c.pc = 113 then BATCH - c.l "wi"
  else 0

/-- For a thread at place `i` of the chain. -/
def pD (i cp : Nat) : Nat := if i < cp then 0 else 1 + (i - cp) / BATCH

/-- For a thread at place `i` of the remainder. -/
def pR (i : Nat) : Nat := 1 + i / BATCH

/-- For a thread on the list: in a pass that will take the list (the
remainder found empty, at 71 and 72), the chain's share; in any other
pass, what the chain leaves and then the list's share; outside a
pass, the remainder's passes and the list's share. -/
def pH (pc lenD lenR cp : Nat) : Nat :=
  if 71 ≤ pc ∧ pc ≤ 114 then
    (if (pc = 71 ∨ pc = 72) ∧ lenD = 0 then (Threads.THREADS_MAX - 1) / BATCH
     else up (lenD - cp) + LIST_PASSES)
  else up lenR + LIST_PASSES

/-- On `d`'s chain, its remainder or its list. -/
def Listed (L : Lists n) (d : Fin n) (τ : Nat) : Prop :=
  τ ∈ L.LD d ∨ τ ∈ L.LH (d.val + 8) ∨ τ ∈ L.LH d.val

/-- The entries of `d` to a pass still needed before `τ` is taken off
its chain. -/
def passes (s : Sys n) (L : Lists n) (d : Fin n) (τ : Nat) : Nat :=
  if τ ∈ L.LD d then pD ((L.LD d).idxOf τ) (cap (s.cpu d))
  else if τ ∈ L.LH (d.val + 8) then pR ((L.LH (d.val + 8)).idxOf τ)
  else pH (s.cpu d).pc (L.LD d).length (L.LH (d.val + 8)).length (cap (s.cpu d))

theorem passes_D {L : Lists n} {d : Fin n} {τ : Nat} (h : τ ∈ L.LD d) :
    passes s L d τ = pD ((L.LD d).idxOf τ) (cap (s.cpu d)) := by
  simp only [passes, h, ↓reduceIte]

theorem passes_R {L : Lists n} {d : Fin n} {τ : Nat} (h1 : τ ∉ L.LD d)
    (h2 : τ ∈ L.LH (d.val + 8)) : passes s L d τ = pR ((L.LH (d.val + 8)).idxOf τ) := by
  simp only [passes, h1, h2, ↓reduceIte]

theorem passes_H {L : Lists n} {d : Fin n} {τ : Nat} (h1 : τ ∉ L.LD d)
    (h2 : τ ∉ L.LH (d.val + 8)) :
    passes s L d τ =
      pH (s.cpu d).pc (L.LD d).length (L.LH (d.val + 8)).length (cap (s.cpu d)) := by
  simp only [passes, h1, h2, ↓reduceIte]

/-- A step that leaves `d`'s chain and remainder as they are, and
what the pass may still take, raises no count. -/
theorem passes_same {s' : Sys n} {L L' : Lists n} {d : Fin n} (τ : Nat)
    (hD : L'.LD d = L.LD d) (hR : L'.LH (d.val + 8) = L.LH (d.val + 8))
    (hcap : L.LD d ≠ [] → cap (s'.cpu d) = cap (s.cpu d))
    (hH : pH (s'.cpu d).pc (L.LD d).length (L.LH (d.val + 8)).length (cap (s'.cpu d)) ≤
      pH (s.cpu d).pc (L.LD d).length (L.LH (d.val + 8)).length (cap (s.cpu d))) :
    passes s' L' d τ ≤ passes s L d τ := by
  by_cases h1 : τ ∈ L.LD d
  · rw [passes_D h1, passes_D (hD ▸ h1), hD, hcap (List.ne_nil_of_mem h1)]
    exact Nat.le_refl _
  · by_cases h2 : τ ∈ L.LH (d.val + 8)
    · rw [passes_R h1 h2, passes_R (hD ▸ h1) (hR ▸ h2), hR]
      exact Nat.le_refl _
    · rw [passes_H h1 h2, passes_H (hD ▸ h1) (hR ▸ h2), hD, hR]
      exact hH

/-! ## What a step does to one CPU's chain and remainder -/

/-- Only `d`'s four steps on its own lists change its chain or its
remainder: the two exchanges, the advance, the remainder's store. -/
theorem Lstep_keeps (hn : n ≤ Scheduler.Loop.NCPU) {L : Lists n} (hW : JW s L)
    (hid : ∀ k : Fin n, (s.cpu k).id = k.val) (k d : Fin n)
    (h : k ≠ d ∨ ((s.cpu k).pc ≠ 70 ∧ (s.cpu k).pc ≠ 72 ∧ (s.cpu k).pc ≠ 108 ∧
      (s.cpu k).pc ≠ 114)) :
    (Lstep s k L).LD d = L.LD d ∧
      (Lstep s k L).LH (d.val + 8) = L.LH (d.val + 8) := by
  have hN : Scheduler.Loop.NCPU = 4 := rfl
  have hk := k.isLt
  have hd := d.isLt
  have hdl : (s.cpu k).pc = 65 → (s.cpu k).l "d" < 4 := fun hp => (hW.cpu k).dlt (Or.inr hp)
  have hkd : (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 72 ∨ (s.cpu k).pc = 108 ∨ (s.cpu k).pc = 114 →
      d ≠ k := by
    intro hp e
    rcases h with h | h
    · exact h e.symm
    · omega
  have hv : ∀ e : d ≠ k, d.val ≠ k.val := fun e e' => e (Fin.ext e')
  by_cases h65 : (s.cpu k).pc = 65
  · have := hdl h65
    have hL : Lstep s k L = L.push ((s.cpu k).l "d") ((s.cpu k).l "t") := by simp [Lstep, h65]
    rw [hL]
    exact ⟨rfl, upd_ne _ _ _ _ (by omega)⟩
  · by_cases h70 : (s.cpu k).pc = 70
    · have e := hkd (Or.inl h70)
      have := hv e
      have hL : Lstep s k L = L.take k (k.val + 8) := by simp [Lstep, h70, hid k]
      rw [hL]
      exact ⟨upd_ne _ _ _ _ e, upd_ne _ _ _ _ (by omega)⟩
    · by_cases h72 : (s.cpu k).pc = 72
      · have e := hkd (Or.inr (Or.inl h72))
        have hL : Lstep s k L = L.take k k.val := by simp [Lstep, h72, hid k]
        rw [hL]
        exact ⟨upd_ne _ _ _ _ e, upd_ne _ _ _ _ (by omega)⟩
      · by_cases h108 : (s.cpu k).pc = 108
        · have e := hkd (Or.inr (Or.inr (Or.inl h108)))
          have hL : Lstep s k L = L.drop k := by simp [Lstep, h108]
          rw [hL]
          exact ⟨upd_ne _ _ _ _ e, rfl⟩
        · by_cases h114 : (s.cpu k).pc = 114
          · have e := hkd (Or.inr (Or.inr (Or.inr h114)))
            have := hv e
            have hL : Lstep s k L = L.leave k (k.val + 8) := by simp [Lstep, h114, hid k]
            rw [hL]
            exact ⟨upd_ne _ _ _ _ e, upd_ne _ _ _ _ (by omega)⟩
          · rw [Lstep_same ⟨h65, h70, h72, h108, h114⟩]
            exact ⟨rfl, rfl⟩

/-! ## The drain's enqueue: the count is kept, the pass stays in it -/

/-- An instruction of the enqueue inside the drain's loop goes on
inside it and does not assign the count. -/
def chkMid (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all (fun q => decide (77 ≤ q) && decide (q ≤ 108)) &&
    (ins.def? != some "wi")

def midPcs : List Nat := (List.range 108).filter (fun p => decide (77 ≤ p))

set_option maxRecDepth 100000 in
theorem tblMid : allAt chkMid midPcs = true := by decide +kernel

theorem midPcs_mem {p : Nat} (h : 77 ≤ p ∧ p ≤ 107) : p ∈ midPcs := by
  simp only [midPcs, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

theorem mid_step (d : Fin n) (v : Nat) (h : 77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 107) :
    77 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 108 ∧
      ((step prog s d v).cpu d).l "wi" = (s.cpu d).l "wi" := by
  obtain ⟨ins, hins, hchk⟩ := allAt_mem tblMid (midPcs_mem h)
  simp only [chkMid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at hchk
  obtain ⟨⟨hpl, hs⟩, hdf⟩ := hchk
  have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
    rw [e] at hpl; simp [Instr.plain] at hpl
  have hq := hs _ (step_pc_succs (v := v) hins hpl)
  exact ⟨hq.1, hq.2, step_keeps_local prog s d v hins hsw hdf⟩

/-! ## A step outside a pass stays outside -/

theorem out_step (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s) (d : Fin n)
    (v : Nat) (h : (s.cpu d).pc < 70 ∨ 114 < (s.cpu d).pc) :
    ¬ (71 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 114) := by
  obtain ⟨Q, L, hG⟩ := good_reach hn hr
  by_cases hlt : (s.cpu d).pc < 249
  · rcases coverDr _ hlt with hm | hp | hp | hp | hp | hp | hp | hp | hp
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblDr hm
      simp only [chkDr, Bool.and_eq_true] at hchk
      obtain ⟨hpl, hrest⟩ := hchk
      have hpc := step_pc_succs (v := v) hins hpl
      have hin : ¬ (73 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 113) := by omega
      have hcnd : ¬ (decide (73 ≤ (s.cpu d).pc) = true ∧
          decide ((s.cpu d).pc ≤ 113) = true) := by
        simp only [decide_eq_true_eq]; exact hin
      simp only [hcnd, ↓reduceIte] at hrest
      simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hrest
      have hq := hrest _ hpc
      omega
    · have : ((step prog s d v).cpu d).pc = 29 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
      omega
    · have := hG.land d v hp
      omega
    · omega
    · omega
    · omega
    · omega
    · by_cases hz : (s.cpu d).l "wc" = 0 ∧ (s.cpu d).l "wr" = 0
      · have : ((step prog s d v).cpu d).pc = 118 := by
          step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hz.1, hz.2]
        omega
      · have : ((step prog s d v).cpu d).pc = 116 := by
          step_simp hp prog_eq with [progL]
          by_cases a : (s.cpu d).l "wc" = 0 <;> by_cases b : (s.cpu d).l "wr" = 0 <;>
            simp_all [upd_apply]
        omega
    · have : ((step prog s d v).cpu d).pc = 117 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
      omega
  · have hnone : prog[(s.cpu d).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have e : step prog s d v = s := by simp only [step, hnone]
    rw [e]; omega

/-! ## No step raises the count -/

theorem idx_tail {a τ : Nat} {t : List Nat} (h : τ ≠ a) :
    (a :: t).idxOf τ = t.idxOf τ + 1 := by
  simp [List.idxOf_cons, Ne.symm h]

/-- **No step raises a listed thread's count, and its CPU's entry to
a pass lowers it.** -/
theorem passes_step (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s)
    {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d k : Fin n) (v : Nat) {τ : Nat}
    (hτ : Listed L d τ) (hτ' : Listed (Lstep s k L) d τ) :
    passes (step prog s k v) (Lstep s k L) d τ ≤ passes s L d τ ∧
      (k = d → (s.cpu d).pc = 70 →
        passes (step prog s k v) (Lstep s k L) d τ + 1 ≤ passes s L d τ) := by
  have hW := hG.jw
  have hid := hG.fw.1
  have hB : BATCH = 2 := rfl
  have hdv := d.isLt
  have hN : Scheduler.Loop.NCPU = 4 := rfl
  by_cases hkd' : k ≠ d
  · -- another CPU's step
    obtain ⟨e1, e2⟩ := Lstep_keeps hn hW hid k d (Or.inl hkd')
    have hc : (step prog s k v).cpu d = s.cpu d :=
      step_cpu_other prog s k d v (fun e => hkd' e.symm)
    exact ⟨passes_same τ e1 e2 (fun _ => by rw [hc]) (by rw [hc]; exact Nat.le_refl _),
      fun e => absurd e hkd'⟩
  have hkd : k = d := Classical.not_not.1 hkd'
  subst hkd
  have hloc := local_reach hn hr k
  -- the CPU's own step
  have keep : ((s.cpu k).pc ≠ 70 ∧ (s.cpu k).pc ≠ 72 ∧ (s.cpu k).pc ≠ 108 ∧
      (s.cpu k).pc ≠ 114) →
      (L.LD k ≠ [] → cap ((step prog s k v).cpu k) = cap (s.cpu k)) →
      pH ((step prog s k v).cpu k).pc (L.LD k).length (L.LH (k.val + 8)).length
          (cap ((step prog s k v).cpu k)) ≤
        pH (s.cpu k).pc (L.LD k).length (L.LH (k.val + 8)).length (cap (s.cpu k)) →
      passes (step prog s k v) (Lstep s k L) k τ ≤ passes s L k τ ∧
        (k = k → (s.cpu k).pc = 70 →
          passes (step prog s k v) (Lstep s k L) k τ + 1 ≤ passes s L k τ) := by
    intro hne hcap hH
    obtain ⟨e1, e2⟩ := Lstep_keeps hn hW hid k k (Or.inr hne)
    exact ⟨passes_same τ e1 e2 hcap hH, fun _ hp => absurd hp hne.1⟩
  by_cases hout : (s.cpu k).pc < 70 ∨ 114 < (s.cpu k).pc
  · -- outside a pass
    have hno := out_step hn hr k v hout
    refine keep (by omega) (fun hne => ?_) ?_
    · have a1 : ¬ ((s.cpu k).pc = 71 ∨ (s.cpu k).pc = 74) := by omega
      have a2 : ¬ ((s.cpu k).pc = 73 ∨ (75 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 108) ∨
          (112 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 114)) := by omega
      have a3 : ¬ (109 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 111) := by omega
      have := hW.chD k
      rw [show droot (s.cpu k) = 0 from by simp only [droot, a1, a2, a3, ↓reduceIte]] at this
      exact absurd this.zero hne
    · have h0 : ¬ (71 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 114) := by omega
      simp only [pH, hno, h0, ↓reduceIte]
      exact Nat.le_refl _
  have hin : 70 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 114 := by omega
  by_cases hmid : 77 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 107
  · -- the enqueue
    obtain ⟨m1, m2, m3⟩ := mid_step (s := s) k v hmid
    have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by
      have a1 : ¬ ((step prog s k v).cpu k).pc ≤ 75 := by omega
      have a2 : ((step prog s k v).cpu k).pc ≤ 108 := m2
      have b1 : ¬ (s.cpu k).pc ≤ 75 := by omega
      have b2 : (s.cpu k).pc ≤ 108 := by omega
      simp only [cap, a1, a2, b1, b2, ↓reduceIte, m3]
    refine keep (by omega) (fun _ => hc) ?_
    rw [hc]
    have a0 : 71 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 114 := by omega
    have a3 : ¬ (((step prog s k v).cpu k).pc = 71 ∨ ((step prog s k v).cpu k).pc = 72) := by
      omega
    have b0 : 71 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 114 := by omega
    have b3 : ¬ ((s.cpu k).pc = 71 ∨ (s.cpu k).pc = 72) := by omega
    simp only [pH, a0, a3, b0, b3, and_self, false_and, ↓reduceIte]
    exact Nat.le_refl _
  -- the drain's own instructions
  have hLDout : (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 72 → L.LD k = [] := by
    intro hp
    have := hW.chD k
    rw [show droot (s.cpu k) = 0 from by rcases hp with hp | hp <;> simp [droot, hp]] at this
    exact this.zero
  rcases (by omega : (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 71 ∨ (s.cpu k).pc = 72 ∨
      (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 74 ∨ (s.cpu k).pc = 75 ∨ (s.cpu k).pc = 76 ∨
      (s.cpu k).pc = 108 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 110 ∨ (s.cpu k).pc = 111 ∨
      (s.cpu k).pc = 112 ∨ (s.cpu k).pc = 113 ∨ (s.cpu k).pc = 114) with
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · -- 70: the remainder taken; the entry
    have hpc : ((step prog s k v).cpu k).pc = 71 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hD0 := hLDout (Or.inl hp)
    have eD : (Lstep s k L).LD k = L.LH (k.val + 8) := by
      simp [Lstep, hp, Lists.take, upd_same, hid k]
    have eR : (Lstep s k L).LH (k.val + 8) = [] := by
      simp [Lstep, hp, Lists.take, upd_same, hid k]
    have hcap' : cap ((step prog s k v).cpu k) = 2 := by simp [cap, hpc, hB]
    have hτD : τ ∉ L.LD k := by rw [hD0]; simp
    have key : passes (step prog s k v) (Lstep s k L) k τ + 1 ≤ passes s L k τ := by
      by_cases h2 : τ ∈ L.LH (k.val + 8)
      · rw [passes_R hτD h2, passes_D (eD ▸ h2), eD, hcap']
        unfold pD pR
        rw [hB]
        split <;> omega
      · have h1' : τ ∉ (Lstep s k L).LD k := by rw [eD]; exact h2
        have h2' : τ ∉ (Lstep s k L).LH (k.val + 8) := by rw [eR]; simp
        rw [passes_H hτD h2, passes_H h1' h2', eD, eR, hcap', hD0]
        have b0 : ¬ (71 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 114) := by omega
        simp only [pH, hpc, b0, ↓reduceIte, List.length_nil, true_or, true_and, and_self,
          Nat.le_refl, show (71 : Nat) ≤ 114 from by decide]
        unfold up LIST_PASSES
        rw [hB]
        split <;> omega
    exact ⟨by omega, fun _ _ => key⟩
  · -- 71: a remainder found, or not
    have hwr : droot (s.cpu k) = (s.cpu k).l "wr" := by simp [droot, hp]
    by_cases hz : (s.cpu k).l "wr" = 0
    · have hpc : ((step prog s k v).cpu k).pc = 72 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hz]
      have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp]
      refine keep (by omega) (fun _ => hc) ?_
      rw [hc]
      simp only [pH, hpc, hp]
      simp
    · have hpc : ((step prog s k v).cpu k).pc = 74 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hz]
      have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp]
      have hne : (L.LD k).length ≠ 0 := by
        have := hW.chD k
        rw [hwr] at this
        have := List.length_pos_of_mem (this.head_mem hz)
        omega
      refine keep (by omega) (fun _ => hc) ?_
      rw [hc]
      simp only [pH, hpc, hp, hne]
      simp
  · -- 72: the list taken
    have hpc : ((step prog s k v).cpu k).pc = 73 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hD0 := hLDout (Or.inr hp)
    have eD : (Lstep s k L).LD k = L.LH k.val := by
      simp [Lstep, hp, Lists.take, upd_same, hid k]
    have eR : (Lstep s k L).LH (k.val + 8) = L.LH (k.val + 8) := by
      simp only [Lstep, hp, Lists.take, hid k]
      simp only [show (72 : Nat) ≠ 65 from by decide, show (72 : Nat) ≠ 70 from by decide,
        ↓reduceIte]
      rw [upd_ne _ _ _ _ (by omega)]
    have eH : (Lstep s k L).LH k.val = [] := by
      simp [Lstep, hp, Lists.take, upd_same, hid k]
    have hcap' : cap ((step prog s k v).cpu k) = 2 := by simp [cap, hpc, hB]
    have hτD : τ ∉ L.LD k := by rw [hD0]; simp
    refine ⟨?_, fun _ h70 => by omega⟩
    by_cases h2 : τ ∈ L.LH (k.val + 8)
    · have h1' : τ ∉ (Lstep s k L).LD k := by
        rw [eD]; intro h3
        have := hW.HH _ _ τ h2 h3
        omega
      rw [passes_R hτD h2, passes_R h1' (eR ▸ h2), eR]
      exact Nat.le_refl _
    · have h3 : τ ∈ L.LH k.val := by
        rcases hτ with h | h | h
        · exact absurd h hτD
        · exact absurd h h2
        · exact h
      have hlen := LH_len hW k.val
      have hi := List.idxOf_lt_length_of_mem h3
      rw [passes_H hτD h2, passes_D (eD ▸ h3), eD, hcap', hD0]
      simp only [pH, hp, List.length_nil]
      unfold pD
      rw [hB]
      simp
      split <;> omega
  · -- 73
    have hpc : ((step prog s k v).cpu k).pc = 75 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp]
    refine keep (by omega) (fun _ => hc) ?_
    rw [hc]; simp only [pH, hpc, hp]; simp
  · -- 74
    have hpc : ((step prog s k v).cpu k).pc = 75 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp]
    refine keep (by omega) (fun _ => hc) ?_
    rw [hc]; simp only [pH, hpc, hp]; simp
  · -- 75: the count starts
    have hpc : ((step prog s k v).cpu k).pc = 76 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hwi : ((step prog s k v).cpu k).l "wi" = 0 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp, hwi]
    refine keep (by omega) (fun _ => hc) ?_
    rw [hc]; simp only [pH, hpc, hp]; simp
  · -- 76: the loop's test
    have hwc : droot (s.cpu k) = (s.cpu k).l "wc" := by simp [droot, hp]
    by_cases hgo : (s.cpu k).l "wc" ≠ 0 ∧ (s.cpu k).l "wi" < 2
    · have hpc : ((step prog s k v).cpu k).pc = 77 := by
        step_simp hp prog_eq with [progL]; simp [upd_apply, hp, hgo.1, hgo.2]
      have hwi : ((step prog s k v).cpu k).l "wi" = (s.cpu k).l "wi" := by
        step_simp hp prog_eq with [progL]; simp [upd_apply]
      have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp, hwi]
      refine keep (by omega) (fun _ => hc) ?_
      rw [hc]; simp only [pH, hpc, hp]; simp
    · have hpc : ((step prog s k v).cpu k).pc = 114 := by
        have hgo' : (s.cpu k).l "wc" = 0 ∨ ¬ (s.cpu k).l "wi" < 2 := by
          by_cases a : (s.cpu k).l "wc" = 0
          · exact Or.inl a
          · exact Or.inr (fun b => hgo ⟨a, b⟩)
        step_simp hp prog_eq with [progL]
        rcases hgo' with a | b
        · simp [upd_apply, hp, a]
        · by_cases a : (s.cpu k).l "wc" = 0 <;> simp [upd_apply, hp, a, b]
      have hc' : cap ((step prog s k v).cpu k) = 0 := by simp [cap, hpc]
      have hc0 : cap (s.cpu k) = 2 - (s.cpu k).l "wi" := by simp [cap, hp, hB]
      by_cases a : (s.cpu k).l "wc" = 0
      · have hD0 : L.LD k = [] := by
          have := hW.chD k
          rw [hwc, a] at this
          exact this.zero
        refine keep (by omega) (fun hne => absurd hD0 hne) ?_
        rw [hD0]
        simp only [pH, hpc, hp, List.length_nil]
        simp
      · have hwi : ¬ (s.cpu k).l "wi" < 2 := fun b => hgo ⟨a, b⟩
        have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by rw [hc', hc0]; omega
        refine keep (by omega) (fun _ => hc) ?_
        rw [hc]; simp only [pH, hpc, hp]; simp
  · -- 108: the thread at the chain's head is made RUNNABLE
    have hpc : ((step prog s k v).cpu k).pc = 109 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hwi : ((step prog s k v).cpu k).l "wi" = (s.cpu k).l "wi" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hlt := hloc.2.2 (by omega)
    rw [hB] at hlt
    have hc0 : cap (s.cpu k) = 2 - (s.cpu k).l "wi" := by simp [cap, hp, hB]
    have hc' : cap ((step prog s k v).cpu k) = 2 - (s.cpu k).l "wi" - 1 := by
      simp [cap, hpc, hwi, hB]
    have hmem := hW.wc_mem k (by omega)
    obtain ⟨a, t, hat⟩ : ∃ a t, L.LD k = a :: t := by
      cases hL : L.LD k with
      | nil => rw [hL] at hmem; simp at hmem
      | cons a t => exact ⟨a, t, rfl⟩
    have eD : (Lstep s k L).LD k = t := by
      simp [Lstep, hp, Lists.drop, upd_same, hat]
    have eR : (Lstep s k L).LH (k.val + 8) = L.LH (k.val + 8) := by
      simp [Lstep, hp, Lists.drop]
    have eH : (Lstep s k L).LH k.val = L.LH k.val := by
      simp [Lstep, hp, Lists.drop]
    have hnod := hW.nodD k
    rw [hat] at hnod
    refine ⟨?_, fun _ h70 => by omega⟩
    by_cases h1 : τ ∈ L.LD k
    · have h1' : τ ∈ t := by
        rcases hτ' with h | h | h
        · rwa [eD] at h
        · rw [eR] at h; exact absurd h1 (hW.HD _ k τ h)
        · rw [eH] at h; exact absurd h1 (hW.HD _ k τ h)
      have hne : τ ≠ a := fun e => (List.nodup_cons.1 hnod).1 (e ▸ h1')
      rw [passes_D h1, passes_D (eD ▸ h1'), eD, hat, idx_tail hne, hc0, hc']
      unfold pD
      rw [hB]
      split <;> split <;> omega
    · have h1' : τ ∉ (Lstep s k L).LD k := by
        rw [eD]; intro h; exact h1 (hat ▸ List.mem_cons_of_mem _ h)
      by_cases h2 : τ ∈ L.LH (k.val + 8)
      · rw [passes_R h1 h2, passes_R h1' (eR ▸ h2), eR]
        exact Nat.le_refl _
      · rw [passes_H h1 h2, passes_H h1' (eR ▸ h2), eD, eR, hat, hc0, hc']
        simp only [pH, hpc, hp, List.length_cons]
        simp
        unfold up
        rw [hB]
        omega
  · -- 109
    have hpc : ((step prog s k v).cpu k).pc = 110 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hwi : ((step prog s k v).cpu k).l "wi" = (s.cpu k).l "wi" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp, hwi]
    refine keep (by omega) (fun _ => hc) ?_
    rw [hc]; simp only [pH, hpc, hp]; simp
  · -- 110
    have hpc : ((step prog s k v).cpu k).pc = 111 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hwi : ((step prog s k v).cpu k).l "wi" = (s.cpu k).l "wi" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp, hwi]
    refine keep (by omega) (fun _ => hc) ?_
    rw [hc]; simp only [pH, hpc, hp]; simp
  · -- 111
    have hpc : ((step prog s k v).cpu k).pc = 112 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hwi : ((step prog s k v).cpu k).l "wi" = (s.cpu k).l "wi" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp, hwi]
    refine keep (by omega) (fun _ => hc) ?_
    rw [hc]; simp only [pH, hpc, hp]; simp
  · -- 112: the trip counted
    have hpc : ((step prog s k v).cpu k).pc = 113 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hwi : ((step prog s k v).cpu k).l "wi" = (s.cpu k).l "wi" + 1 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by
      simp [cap, hpc, hp, hwi, hB]; omega
    refine keep (by omega) (fun _ => hc) ?_
    rw [hc]; simp only [pH, hpc, hp]; simp
  · -- 113
    have hpc : ((step prog s k v).cpu k).pc = 76 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hwi : ((step prog s k v).cpu k).l "wi" = (s.cpu k).l "wi" := by
      step_simp hp prog_eq with [progL]; simp [upd_apply]
    have hc : cap ((step prog s k v).cpu k) = cap (s.cpu k) := by simp [cap, hpc, hp, hwi]
    refine keep (by omega) (fun _ => hc) ?_
    rw [hc]; simp only [pH, hpc, hp]; simp
  · -- 114: the remainder left
    have hpc : ((step prog s k v).cpu k).pc = 115 := by
      step_simp hp prog_eq with [progL]; simp [upd_apply, hp]
    have hc0 : cap (s.cpu k) = 0 := by simp [cap, hp]
    have hz := (hW.cpu k).rz (by omega)
    have hR0 : L.LH (k.val + 8) = [] := by
      have := hW.chH ((s.cpu k).id + 8)
      rw [hz] at this
      rw [← hid k]; exact this.zero
    have eD : (Lstep s k L).LD k = [] := by
      simp [Lstep, hp, Lists.leave, upd_same]
    have eR : (Lstep s k L).LH (k.val + 8) = L.LD k := by
      simp [Lstep, hp, Lists.leave, upd_same, hid k]
    refine ⟨?_, fun _ h70 => by omega⟩
    have h1' : τ ∉ (Lstep s k L).LD k := by rw [eD]; simp
    have h2 : τ ∉ L.LH (k.val + 8) := by rw [hR0]; simp
    by_cases h1 : τ ∈ L.LD k
    · rw [passes_D h1, passes_R h1' (eR ▸ h1), eR, hc0]
      unfold pD pR
      simp
    · have h2' : τ ∉ (Lstep s k L).LH (k.val + 8) := by rw [eR]; exact h1
      rw [passes_H h1 h2, passes_H h1' h2', eD, eR, hc0]
      simp only [pH, hpc, hp]
      simp

/-! ## The count's bound -/

theorem idx_lt {τ : Nat} {l : List Nat} (h : τ ∈ l) : l.idxOf τ < l.length :=
  List.idxOf_lt_length_of_mem h

/-- A listed thread's count is at most PASSES_MAX. -/
theorem passes_le {L : Lists n} (hW : JW s L) (d : Fin n)
    (hcap : (L.LD d).length ≤ Threads.THREADS_MAX) (τ : Nat) :
    passes s L d τ ≤ PASSES_MAX := by
  have hB : BATCH = 2 := rfl
  have hR := LH_len hW (d.val + 8)
  by_cases h1 : τ ∈ L.LD d
  · have := idx_lt h1
    rw [passes_D h1]
    unfold pD PASSES_MAX LIST_PASSES up
    rw [hB]
    split <;> omega
  · by_cases h2 : τ ∈ L.LH (d.val + 8)
    · have := idx_lt h2
      rw [passes_R h1 h2]
      unfold pR PASSES_MAX LIST_PASSES up
      rw [hB]
      omega
    · rw [passes_H h1 h2]
      unfold pH PASSES_MAX LIST_PASSES up
      rw [hB]
      split
      · split <;> omega
      · omega

/-! ## Leaving the lists -/

/-- A thread on `d`'s list stays on it, or `d`'s exchange takes it
onto `d`'s chain. -/
theorem list_step (hn : n ≤ Scheduler.Loop.NCPU) {L : Lists n}
    (hid : ∀ k : Fin n, (s.cpu k).id = k.val) (d k : Fin n) {τ : Nat} (h : τ ∈ L.LH d.val) :
    τ ∈ (Lstep s k L).LH d.val ∨ τ ∈ (Lstep s k L).LD d := by
  have hN : Scheduler.Loop.NCPU = 4 := rfl
  have hk := k.isLt
  have hd := d.isLt
  by_cases h65 : (s.cpu k).pc = 65
  · have hL : Lstep s k L = L.push ((s.cpu k).l "d") ((s.cpu k).l "t") := by simp [Lstep, h65]
    rw [hL]
    refine Or.inl ?_
    show τ ∈ upd L.LH ((s.cpu k).l "d") ((s.cpu k).l "t" :: L.LH ((s.cpu k).l "d")) d.val
    by_cases e : d.val = (s.cpu k).l "d"
    · rw [e, upd_same]; exact List.mem_cons_of_mem _ (e ▸ h)
    · rw [upd_ne _ _ _ _ e]; exact h
  · by_cases h70 : (s.cpu k).pc = 70
    · have hL : Lstep s k L = L.take k (k.val + 8) := by simp [Lstep, h70, hid k]
      rw [hL]
      refine Or.inl ?_
      show τ ∈ upd L.LH (k.val + 8) [] d.val
      rw [upd_ne _ _ _ _ (by omega)]; exact h
    · by_cases h72 : (s.cpu k).pc = 72
      · have hL : Lstep s k L = L.take k k.val := by simp [Lstep, h72, hid k]
        rw [hL]
        by_cases e : k = d
        · subst e
          refine Or.inr ?_
          show τ ∈ upd L.LD k (L.LH k.val) k
          rw [upd_same]; exact h
        · refine Or.inl ?_
          show τ ∈ upd L.LH k.val [] d.val
          rw [upd_ne _ _ _ _ (fun e' => e (Fin.ext e'.symm))]; exact h
      · by_cases h108 : (s.cpu k).pc = 108
        · have hL : Lstep s k L = L.drop k := by simp [Lstep, h108]
          rw [hL]; exact Or.inl h
        · by_cases h114 : (s.cpu k).pc = 114
          · have hL : Lstep s k L = L.leave k (k.val + 8) := by simp [Lstep, h114, hid k]
            rw [hL]
            refine Or.inl ?_
            show τ ∈ upd L.LH (k.val + 8) (L.LD k) d.val
            rw [upd_ne _ _ _ _ (by omega)]; exact h
          · rw [Lstep_same ⟨h65, h70, h72, h108, h114⟩]; exact Or.inl h

/-- **A thread stops being listed by one step only: its CPU's drain
makes it RUNNABLE, on a run queue.** -/
theorem unlisted_runnable (hn : n ≤ Scheduler.Loop.NCPU) {Q : Nat → List Nat} {L : Lists n}
    (hG : Good s Q L) (d k : Fin n) (v : Nat) {τ : Nat} (hτ : Listed L d τ)
    (hτ' : ¬ Listed (Lstep s k L) d τ) :
    k = d ∧ (s.cpu d).pc = 108 ∧ (step prog s k v).g "state" τ = 2 ∧
      ∃ Q', JQ (step prog s k v) Q' ∧ onQ Q' τ := by
  have hW := hG.jw
  have hid := hG.fw.1
  rcases hτ with h | h | h
  · obtain ⟨hk, h1 | h1⟩ := drained hG d k v h (fun h' => hτ' (Or.inl h'))
    · exact ⟨hk, h1.1, h1.2⟩
    · rw [hid d] at h1
      exact absurd (Or.inr (Or.inl h1.2)) hτ'
  · exfalso
    by_cases hk : k ≠ d ∨ ((s.cpu k).pc ≠ 70 ∧ (s.cpu k).pc ≠ 72 ∧ (s.cpu k).pc ≠ 108 ∧
        (s.cpu k).pc ≠ 114)
    · exact hτ' (Or.inr (Or.inl ((Lstep_keeps hn hW hid k d hk).2 ▸ h)))
    · have hkd : k = d := Classical.byContradiction fun e => hk (Or.inl e)
      subst hkd
      have hpc : (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 72 ∨ (s.cpu k).pc = 108 ∨
          (s.cpu k).pc = 114 := by
        apply Classical.byContradiction
        intro e
        exact hk (Or.inr ⟨fun a => e (Or.inl a), fun a => e (Or.inr (Or.inl a)),
          fun a => e (Or.inr (Or.inr (Or.inl a))), fun a => e (Or.inr (Or.inr (Or.inr a)))⟩)
      rcases hpc with hp | hp | hp | hp
      · have e := drain_takes_rest L k hp
        rw [hid k] at e
        exact hτ' (Or.inl (e ▸ h))
      · have hL : Lstep s k L = L.take k k.val := by simp [Lstep, hp, hid k]
        refine hτ' (Or.inr (Or.inl ?_))
        rw [hL]
        show τ ∈ upd L.LH k.val [] (k.val + 8)
        rw [upd_ne _ _ _ _ (by omega)]; exact h
      · have hL : Lstep s k L = L.drop k := by simp [Lstep, hp]
        refine hτ' (Or.inr (Or.inl ?_))
        rw [hL]; exact h
      · have hz := (hW.cpu k).rz (by omega)
        have := hW.chH ((s.cpu k).id + 8)
        rw [hz] at this
        have e0 := this.zero
        rw [hid k] at e0
        rw [e0] at h
        simp at h
  · exfalso
    rcases list_step hn hid d k h with h' | h'
    · exact hτ' (Or.inr (Or.inr h'))
    · exact hτ' (Or.inl h')

/-! ## The passes along a schedule -/

/-- The entries of `d` to a pass along a schedule: its steps at the
remainder's exchange. -/
def entries (d : Fin n) : Sys n → List (Fin n × Nat) → Nat
  | _, [] => 0
  | s, (k, v) :: σ =>
    (if k = d ∧ (s.cpu d).pc = 70 then 1 else 0) + entries d (step prog s k v) σ

/-- `τ` stays listed on `d` along a schedule. -/
def StaysListed (d : Fin n) (τ : Nat) : Sys n → Lists n → List (Fin n × Nat) → Prop
  | _, _, [] => True
  | s, L, (k, v) :: σ =>
    Listed (Lstep s k L) d τ ∧ StaysListed d τ (step prog s k v) (Lstep s k L) σ

theorem entries_le (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (τ : Nat) :
    ∀ (σ : List (Fin n × Nat)) {s : Sys n} {L : Lists n}, Reach prog (init n) s → JW s L →
      Listed L d τ → StaysListed d τ s L σ → entries d s σ ≤ passes s L d τ := by
  intro σ
  induction σ with
  | nil => intro s L _ _ _ _; exact Nat.zero_le _
  | cons x σ ih =>
    obtain ⟨k, v⟩ := x
    intro s L hr hW hτ hst
    obtain ⟨Q, L0, hG⟩ := good_reach hn hr
    have e : L0 = L := JW.unique hG.jw hW
    subst e
    have hW' : JW (step prog s k v) (Lstep s k L0) := JW_step_fn hG.jw hG.fw k v
    have h1 := passes_step hn hr hG d k v hτ hst.1
    have h2 := ih (Reach.next k v hr) hW' hst.1 hst.2
    show (if k = d ∧ (s.cpu d).pc = 70 then 1 else 0) + entries d (step prog s k v) σ ≤ _
    by_cases hc : k = d ∧ (s.cpu d).pc = 70
    · have := h1.2 hc.1 hc.2
      have hif : (if k = d ∧ (s.cpu d).pc = 70 then 1 else 0) = 1 := by
        simp only [hc.1, hc.2, and_self, ↓reduceIte]
      rw [hif]
      omega
    · have hif : (if k = d ∧ (s.cpu d).pc = 70 then 1 else 0) = 0 := by
        simp only [hc, ↓reduceIte]
      rw [hif]
      omega

/-- **While a thread stays listed on a CPU, on its wake list, its
remainder or its drain's chain, that CPU enters at most PASSES_MAX
passes**: along any schedule from any reachable state. -/
theorem passes_bounded (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s)
    {L : Lists n} (hW : JW s L) (d : Fin n) {τ : Nat} (hτ : Listed L d τ)
    (σ : List (Fin n × Nat)) (hst : StaysListed d τ s L σ) : entries d s σ ≤ PASSES_MAX :=
  Nat.le_trans (entries_le hn d τ σ hr hW hτ hst)
    (passes_le hW d (drain_chain_capped hn hr d (L.LD d) (hW.chD d)) τ)

/-- info: 'Scheduler.Whole3.passes_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms passes_bounded

/-- info: 'Scheduler.Whole3.unlisted_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unlisted_runnable

/-! No `sorry` beneath the theorems. -/

end Scheduler.Whole3
