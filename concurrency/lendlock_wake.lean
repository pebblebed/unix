-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_fifo
import concurrency.lendlock_flag

/-!
# concurrency/lendlock_wake.lean

"Every blocked thread is woken", in the form concurrency/
lendlock.lean's listing gives (PLAN.md, "G8i"; "G8a", (iv)): a
thread asleep on a lock is popped within a number of releases of
that lock that the theorem names. Proof-only; the listing is
unchanged. Of every trace the listing makes on at most four CPUs
(`n + n ≤ 8`), under SC.

concurrency/lendlock_fifo.lean counts pops: a sleeper at place `p` of
level `q`, with `r` threads on better levels, is taken within
`p + r + 1` pops of its lock and one more for each arrival at a
better level (`wake_order`). A pop is the end of a release that
found a sleeper, and what this module adds is that a release of the
lock, while the thread sleeps on it, does end in a pop:

* `flight_keep`: a CPU that has cleared the owner word of lock `l`
  (235) while a thread is queued on `l` is in flight (`inFlight`)
  until its pop (272). It does not return by the fast path: the lock
  names a turnstile, so its flag is set (concurrency/
  lendlock_flag.lean, `FInv.wf`) and the read at 236 finds it so. It
  finds a turnstile at 259, the thread being queued; and its scan
  ends at a head it unlinks by the head store (271 goes to 272: the
  view's `pv0`; 274 is not reached).
* `releases_le`: so, while the thread waits, the releases of `l`
  begun are at most the pops of `l` made and the CPUs in flight at
  the end; and there are at most `n` CPUs.
* `woken_within`: **while a thread sleeps on level `q` of lock `l`,
  at place `p` with `r` threads on better levels, at most
  `p + r + 1 + a + n` releases of `l` are begun**, `a` the arrivals
  at levels of `l` better than `q` meanwhile. So if the lock is
  released again that often, the thread is popped; and a popped
  thread is woken: its popper holds it to the compare-and-swap,
  which finds it BLOCKED (concurrency/lendlock_sleep.lean, `popped`;
  concurrency/lendlock_lists.lean, `wake_finds_blocked`).

What it assumes, said plainly. That the lock is released again: the
bound is on releases, in model/Progress.lean's form (the releases
counted while the goal is pending), as concurrency/
adaptive_progress.lean's bounds are on the steps of the CPUs waited
on; whether the lock's holder runs and releases is the client's and
the scheduler's. And `a`, the arrivals at better levels, which
nothing bounds: a sleeper at a worse level can be overtaken for ever
by blockers at better ones. That is what a priority queue is. The
first family's "every blocked thread is woken" (concurrency/
turnstile_fifo.lean, `wake_order`: within `p + 1` pops of its lock)
had no such term because its queue was one FIFO; it is this
theorem's case of one level. Lending adds nothing that bounds `a`:
it raises a lock's owner to its best sleeper's level, which is about
whether the release comes, and it moves a sleeper only when that
sleeper owns a lock a better thread blocks on. With no arrival at a
better level (`a = 0`) the bound is the first family's with the
releases in flight added.

The `n`: a release clears the owner word before it looks for a
sleeper, the lock barges, and so several releases of one lock can be
in flight at once, each begun and none yet at its pop; the count of
releases begun runs ahead of the pops by at most the CPUs.

Left: the bound is on the pop. That the popper then reaches its
compare-and-swap within a bound of its own steps (273 to 335: two
scans of at most NPRIO heads and lend_inherit) is a ranking by pc
and is not proved here. And the wait is counted on one level: a
sleeper the walk moves is unlinked from level `q` (`leaves_by`) and
is placed anew at the back of the mover's level (`move_last`), where
this theorem begins again.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model
open Concurrency.Turnstile2 (level waiters Placed better Verdict)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-- CPU `k`'s next step begins a release of lock `l`: the clear of
its owner word. -/
def releases (l : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (s.cpu k).pc = 235 ∧ (s.cpu k).l "l" = l

/-- A release of lock `l` in flight: the owner word cleared, the pop
to come. At the flag's read; past it with the flag read as set;
taking the chain and giving back what the record lent; with a
turnstile read; in the scan and the unlink, to the head store. -/
def inFlight (l : Nat) (c : Cpu) : Prop :=
  c.l "l" = l ∧ (c.pc = 236 ∨ (c.pc = 237 ∧ c.l "w" ≠ 0) ∨ (240 ≤ c.pc ∧ c.pc ≤ 259) ∨
    (c.pc = 260 ∧ c.l "tq" ≠ 0) ∨ (263 ≤ c.pc ∧ c.pc ≤ 272))

instance (l : Nat) (c : Cpu) : Decidable (inFlight l c) := by unfold inFlight; infer_instance

/-- The releases of `l` in flight. -/
def flights (l : Nat) (s : Sys n) : Nat := cpuSum s.cpu fun c => if inFlight l c then 1 else 0

theorem flights_le (l : Nat) (s : Sys n) : flights l s ≤ n := by
  have := cpuSum_le_mul (cpu := s.cpu) (h := fun c => if inFlight l c then 1 else 0) (B := 1)
    (fun c => by split <;> omega)
  simpa [flights] using this

/-! ## A release in flight reaches its pop -/

/-- The instruction keeps a release in flight: it goes on inside the
two stretches and does not assign the lock. -/
def wOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.def? != some "l") &&
  (ins.nextPcs p).all fun q => rg 240 259 q || rg 263 272 q

set_option maxRecDepth 100000 in
theorem tblFl : allPcs progL.1 351 (fun p => !(rg 240 258 p || rg 263 270 p)) wOK = true := by
  decide +kernel

/-- A lock with a thread on a level names a turnstile. -/
theorem placed_lts (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) {l q τ p : Nat}
    (hq : Placed s l q τ p) : s.g "lts" l ≠ 0 := by
  obtain ⟨W, hL, -⟩ := hT.lists
  have hq2 := (placed_congr hR.head hR.tnext hR.lts l q τ p).2 hq
  obtain ⟨hlt, pre, post, e, -⟩ := hq2
  have hm : τ ∈ W (s2.g "lts" l * Concurrency.Turnstile2.NPRIO + q) := by
    rw [← hL.level_eq, e]; simp
  have := Concurrency.Turnstile2.lts_ne_zero hL hlt hm
  rwa [hR.lts] at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **A release in flight stays in flight to its pop**, while a
thread is queued on the lock. -/
theorem flight_keep (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) {l q τ : Nat} (hw : OnLevel l q τ s) (hf : inFlight l (s.cpu k)) :
    popsOf l s k ∨ inFlight l ((step prog s k v).cpu k) := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  obtain ⟨p, hq⟩ := hw
  have hlts : s.g "lts" l ≠ 0 := placed_lts hT hR hq
  obtain ⟨hl, hpc⟩ := hf
  by_cases h272 : (s.cpu k).pc = 272
  · exact Or.inl ⟨h272, hl⟩
  right
  by_cases htab : (240 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 258) ∨
      (263 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 270)
  · -- by the table
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblFl (p := (s.cpu k).pc) (by omega)
      (by simp [rg] <;> omega)
    rw [← progL.2] at hi
    simp only [wOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at ho
    obtain ⟨⟨hpl, hd⟩, hnx⟩ := ho
    have hc : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
      rw [step_plain hi hpl]; exact upd_same _ _ _
    rw [hc]
    have hq' := hnx _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    simp only [rg, Bool.or_eq_true, decide_eq_true_eq] at hq'
    refine ⟨by rw [exec_frame s.g (s.cpu k) v ins "l" hd]; exact hl, ?_⟩
    rcases hq' with hq' | hq'
    · exact Or.inr (Or.inr (Or.inl hq'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hq')))
  have hcases : (s.cpu k).pc = 236 ∨ ((s.cpu k).pc = 237 ∧ (s.cpu k).l "w" ≠ 0) ∨
      (s.cpu k).pc = 259 ∨ ((s.cpu k).pc = 260 ∧ (s.cpu k).l "tq" ≠ 0) ∨ (s.cpu k).pc = 271 := by
    omega
  rcases hcases with hp | ⟨hp, hw0⟩ | hp | ⟨hp, htq⟩ | hp
  · -- the flag's read: the lock names a turnstile, so it is set
    have hfl : s.g "waiters" l = 1 := (finv_reach hn hr).wf l hlts
    step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, hfl]
  · step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, hw0]
  · -- the turnstile's read: the thread is queued, so there is one
    step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, hlts]
  · step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, htq]
  · -- the unlink's branch: the thread found is a head
    obtain ⟨W, -, hC2⟩ := hT.lists
    have hC := hR.cpu k
    have hp2 : (s2.cpu (aI k)).pc = 62 := by rw [hC.apc, hp]; rfl
    have hpv : (s.cpu k).l "pv" = 0 := by
      have h0 := ((hC2 (aI k)).pv0 (Or.inl hp2)).1
      have e : (s2.cpu (aI k)).l "pv" = (s.cpu k).l "pv" := by
        simpa [ρa] using hC.la "pv" (by rw [hp]; decide)
      rwa [e] at h0
    step_simp hp prog_eq
    simp [inFlight, upd_apply, hl, hpv]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- A release begun is in flight. -/
theorem flight_start (k : Fin n) (v : Nat) {l : Nat} (hx : releases l s k) :
    inFlight l ((step prog s k v).cpu k) ∧ ¬ inFlight l (s.cpu k) ∧ ¬ popsOf l s k := by
  obtain ⟨hp, hl⟩ := hx
  refine ⟨?_, fun hf => by unfold inFlight at hf; omega, fun hf => by unfold popsOf at hf; omega⟩
  step_simp hp prog_eq
  simp [inFlight, upd_apply, hl]

theorem step_cpu_eq (k : Fin n) (v : Nat) :
    (step prog s k v).cpu = upd s.cpu k ((step prog s k v).cpu k) := by
  funext j
  by_cases e : j = k
  · subst e; rw [upd_same]
  · rw [upd_ne _ _ _ _ e, step_cpu_other prog s k j v e]

/-- The releases in flight across a step, while a thread is queued
on the lock: one more when a release begins, one less at most when a
pop is made, and no fewer otherwise. -/
theorem flights_step (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) {l q τ : Nat} (hw : OnLevel l q τ s) :
    (releases l s k → flights l s + 1 ≤ flights l (step prog s k v)) ∧
    (popsOf l s k → flights l s ≤ flights l (step prog s k v) + 1) ∧
    (¬ popsOf l s k → flights l s ≤ flights l (step prog s k v)) := by
  have hsum := cpuSum_upd s.cpu k ((step prog s k v).cpu k)
    (fun c => if inFlight l c then 1 else 0)
  rw [← step_cpu_eq] at hsum
  have e1 : cpuSum (step prog s k v).cpu (fun c => if inFlight l c then 1 else 0) =
      flights l (step prog s k v) := rfl
  have e2 : cpuSum s.cpu (fun c => if inFlight l c then 1 else 0) = flights l s := rfl
  rw [e1, e2] at hsum
  refine ⟨fun hx => ?_, fun _ => ?_, fun hnp => ?_⟩
  · obtain ⟨a, b, -⟩ := flight_start k v hx
    simp only [a, b, ↓reduceIte] at hsum
    omega
  · have : (if inFlight l (s.cpu k) then 1 else 0) ≤ 1 := by split <;> omega
    omega
  · by_cases hf : inFlight l (s.cpu k)
    · rcases flight_keep hn hr k v hw hf with hx | hx
      · exact absurd hx hnp
      · simp only [hf, hx, ↓reduceIte] at hsum
        omega
    · simp only [hf, ↓reduceIte] at hsum
      omega

/-! ## The releases, of traces -/

/-- **The releases begun are the pops made, and the releases in
flight.** While thread `τ` is on level `q` of lock `l`: the releases
of `l` begun (`r`), with those in flight at the start, are at most
the pops of `l` made (`c`) and `n`, the CPUs, which bound the
releases in flight at any time. -/
theorem releases_le (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (l q τ : Nat) :
    ∀ (σ : Trace n) (s : Sys n) (r c : Nat), Reach prog (init n) s →
      Awaited prog (OnLevel l q τ) (releases l) s σ r →
      Awaited prog (OnLevel l q τ) (popsOf l) s σ c → r + flights l s ≤ c + n
  | [], s, _, _, _, hx, hc => by
    have := hx.nil_inv; have := hc.nil_inv; have := flights_le l s; omega
  | (k, v) :: σ, s, r, c, hr, hx, hc => by
    obtain ⟨hP, r', hx', hrr⟩ := hx.cons_inv
    obtain ⟨-, c', hc', hcc⟩ := hc.cons_inv
    have ih := releases_le hn l q τ σ _ _ _ (hr.next k v) hx' hc'
    obtain ⟨f1, f2, f3⟩ := flights_step hn hr k v hP
    rcases hrr with ⟨hrel, rfl⟩ | ⟨-, rfl⟩
    · have hnp : ¬ popsOf l s k := (flight_start k v hrel).2.2
      have := f1 hrel
      rcases hcc with ⟨hpop, -⟩ | ⟨-, rfl⟩
      · exact absurd hpop hnp
      · omega
    · rcases hcc with ⟨hpop, rfl⟩ | ⟨hnp, rfl⟩
      · have := f2 hpop; omega
      · have := f3 hnp; omega

/-- **Every blocked thread is popped within a number of releases of
its lock.** While thread `τ` is on level `q` of lock `l`, at place
`p` with `better s l q` threads on the lock's better levels, the
releases of `l` begun (`r`) are at most `p + better s l q + 1`, one
more for each arrival at a level of `l` better than `q` meanwhile
(`a`), and `n`, the CPUs, for the releases in flight. So if the lock
is released again that often the thread is popped, and its popper
wakes it (`popped`, `wake_finds_blocked`). The arrivals are not
bounded, by the queue or by lending: a sleeper at a worse level can
be overtaken for ever. -/
theorem woken_within (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (l q τ : Nat)
    {s : Sys n} {σ : Trace n} {p r c a : Nat} (hr : Reach prog (init n) s)
    (hq : Placed s l q τ p)
    (hx : Awaited prog (OnLevel l q τ) (releases l) s σ r)
    (hc : Awaited prog (OnLevel l q τ) (popsOf l) s σ c)
    (ha : Awaited prog (OnLevel l q τ) (arrives l q) s σ a) :
    r ≤ p + better s l q + 1 + a + n := by
  have h1 := releases_le hn l q τ σ s r c hr hx hc
  have h2 := wake_order hn l q τ σ s p c a hr hq hc ha
  omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.LendLock.flight_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flight_keep
/-- info: 'Concurrency.LendLock.releases_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms releases_le
/-- info: 'Concurrency.LendLock.woken_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms woken_within

end Concurrency.LendLock
