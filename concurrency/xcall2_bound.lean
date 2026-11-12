-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2_irq
import model.Pace
import model.Sim

/-!
# concurrency/xcall2_bound.lean

The bound on a cross-call of the second family (PLAN.md, "Cross-calls,
realised", the owner's decision of 2026-11-12; "In flight", row C2,
grain C2.4). This module is the grain's first checkpoint: the
interrupt's arrival, as a discipline with a clock in model/Pace.lean's
form (scheduler/loop_ipi2.lean is the worked example of a clock per
target), and its bound. The ranking of the whole call is checked on
executions by concurrency/xcall2_bound_sim.py and proved by grains
C2.4b to C2.4d, the call in concurrency/xcall2_call.lean
(`call_bounded`), which imports this module. Its constant
is not the one grain C2.1 printed: that was a sum by hand, and a
ranking counts a pending link as 16 steps, not 15, and two steps C2.1
did not see (the simulator's header says which), so

    CALL(n) = 19 + 14 (n-1) + (n-1) (IPI + 32 (n-2) + 21) + 11 + 16 (n-1).

The agents are concurrency/xcall2_irq.lean's: `thr c` is CPU `c`'s
thread level and `stub c` its interrupt level, on `n + n` agents.

## The discipline: `arrive IPI`

Each CPU has a clock (`Sent`), and the discipline is
xcall2_irq.lean's `Allowed masked` with two clauses more.

* The arrival. CPU `c`'s clock runs while `c` is `busy` (its mailbox
  is not empty and its stub is idle), counts the steps of `c`'s
  thread level, never slower, and is free otherwise; once it reads
  `IPI` the thread level may step only at a masked pc. So an unmasked
  CPU with a request on its mailbox has its stub started within IPI
  of its thread level's steps: the interrupt is delivered within
  IPI_MAX of the send, and the masked stretch that delays it is the
  one the CPU is in.
* The online count. The issue's choice of `online` (pc 13) is at most
  the number of CPUs, else the call counts a mailbox nobody drains.

## What is proved

* `busy_sent`: while a CPU is busy its clock is running (from no clock
  running at the start).
* `arrival_bounded`: on every schedule the discipline allows, a CPU
  whose mailbox is not empty, whose stub has not passed its exchange
  and whose thread level is not in its poll's walk, has its mailbox
  taken (its stub's exchange, pc 55, or its poll's, pc 34) before its
  two agents have taken `IPI + ARRIVE_MAX` steps between them:
  `ARRIVE_MAX` = `PW + ARRIVE` = 4 + 5, the push window the clock may
  run out in, and the stub's way from pc 0 to its exchange. The
  ranking is the clock's remainder, the push window's, and the stub's
  pcs to its exchange.
* `arrive_total`: the monitor is never what stops a step: every step
  has a next clock.

What is read, not proved: xcall2_irq.lean's list (that an x86
interrupt is this discipline, that `intr_disable` and `intr_set` bound
the masked stretches as the `prim`s do), and that the kernel's
schedules are this one, which is the cross-call IPI delivered within
IPI_MAX of the push to an unmasked CPU (arch/x86_64/INVARIANTS.md).
The send is the model's push's exchange (pc 22); `smp_send_xcall`
sends after the window, and the clock is counted from the exchange.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall2
open Model
open Concurrency.XCall (thr stub thr_ne_stub thr_inj stub_inj)

variable {n : Nat}

/-! ## The discipline -/

/-- Each CPU's clock: none, or the steps its thread level has taken
since it was last found busy with its clock stopped. -/
abbrev Sent (n : Nat) := Fin n → Option Nat

/-- CPU `c` has a request on its mailbox and its stub is idle. -/
def busy (s : Sys (n + n)) (c : Fin n) : Prop :=
  s.g "head" c.val ≠ 0 ∧ (s.cpu (stub c)).pc = 0

/-- The arrival within `IPI`, and the online count at most `n`. -/
def arrive (IPI : Nat) : Pace (n + n) (Sent n) where
  ok m s a v := Allowed masked s a v ∧
    (∀ c : Fin n, a = thr c → ∀ x, m c = some x → IPI ≤ x → busy s c →
      masked (s.cpu (thr c)).pc) ∧
    (∀ c : Fin n, a = thr c → (s.cpu a).pc = 13 → v ≤ n)
  next m s a v m' := ∀ c : Fin n, busy (Model.step prog s a v) c →
    (∀ x, busy s c → m c = some x → ∃ x', m' c = some x' ∧ x ≤ x' ∧ (a = thr c → x < x')) ∧
    m' c ≠ none

/-- The monitor stops no step. -/
theorem arrive_total (IPI : Nat) (m : Sent n) (s : Sys (n + n)) (a : Fin (n + n)) (v : Nat) :
    ∃ m', (arrive IPI : Pace (n + n) (Sent n)).next m s a v m' := by
  refine ⟨fun c => some ((m c).getD 0 + 1), fun c _ => ⟨fun x _ hx => ?_, by simp⟩⟩
  exact ⟨x + 1, by simp [hx], Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩

variable {IPI : Nat} {m0 m : Sent n} {s : Sys (n + n)}

/-- A paced run is a disciplined one: xcall2_irq.lean's facts hold of it. -/
theorem ireach_of (h : PReach prog (arrive IPI) m0 (init (n + n)) m s) : IReach masked s := by
  induction h with
  | refl => exact .init
  | next a v _ hok _ ih => exact .next a v ih hok.1

/-- **While a CPU is busy its clock is running**, from no clock running. -/
theorem busy_sent (h : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s) (c : Fin n)
    (hb : busy s c) : m c ≠ none := by
  induction h with
  | refl => exact absurd rfl hb.1
  | next a v _ _ hnx _ => exact (hnx c hb).2

/-! ## Where the thread level goes -/

/-- What a thread level's step may do to its pc around the masked
stretches: it enters the push window only at its start and leaves it
only at its end, enters the poll only by its exchange, and enters the
walk only from the exchange. -/
def TNext (p q : Nat) : Prop :=
  (21 ≤ q → q ≤ 24 → p = 20 ∨ (21 ≤ p ∧ p ≤ 23)) ∧ (21 ≤ p → p ≤ 23 → q = p + 1) ∧
  (p = 20 → q = 21) ∧ (p = 24 → q = 25) ∧ (q = 34 → p = 33) ∧ (p = 33 → q = 34) ∧
  (p = 34 → q = 35) ∧ (35 ≤ q → q ≤ 48 → 34 ≤ p ∧ p ≤ 47)

instance (p q : Nat) : Decidable (TNext p q) := by unfold TNext; infer_instance

def tnextAll : Bool :=
  (List.range 70).all fun p =>
    match prog[p]? with
    | some ins => ins.plain && (ins.succs p).all (fun q => decide (TNext p q))
    | none => false

theorem tnextAll_ok : tnextAll = true := by rw [tnextAll, prog_eq]; decide

theorem tnext_step (a : Fin (n + n)) (v : Nat) (hp : (s.cpu a).pc < 70) :
    TNext (s.cpu a).pc ((Model.step prog s a v).cpu a).pc := by
  have hall := tnextAll_ok
  unfold tnextAll at hall
  have hx := List.all_eq_true.1 hall _ (List.mem_range.2 hp)
  rcases hins : prog[(s.cpu a).pc]? with _ | ins
  · rw [hins] at hx; simp at hx
  · rw [hins] at hx
    simp only [Bool.and_eq_true] at hx
    exact of_decide_eq_true (List.all_eq_true.1 hx.2 _ (step_pc_succs hins hx.1))

/-! ## The ranking -/

/-- The stub's way from idle to its exchange: the start (pc 0), the
entry (1, 2), the choice of mailbox (54) and the exchange (55). -/
def ARRIVE : Nat := 5
/-- The push window, pcs 21 to 24: the masked stretch the clock may run
out in without the mailbox being taken. -/
def PW : Nat := 4
/-- The arrival's bound beyond the clock. -/
def ARRIVE_MAX : Nat := PW + ARRIVE

/-- What the thread level's pc and the clock leave of the arrival:
at the poll's exchange, one step; in the push window, its rest or the
clock's with a window more, whichever is longer; elsewhere the clock's
rest and a push window, or nothing once the clock has run out. Then
the stub's way. -/
def front (IPI p x : Nat) : Nat :=
  if p = 34 then 1
  else if 21 ≤ p ∧ p ≤ 24 then max (IPI + PW - x) (25 - p) + ARRIVE
  else (if x < IPI then IPI - x + PW else 0) + ARRIVE

def arank (IPI : Nat) (t : Fin n) (m : Sent n) (s : Sys (n + n)) : Nat :=
  if (s.cpu (stub t)).pc = 1 then 4
  else if (s.cpu (stub t)).pc = 2 then 3
  else if (s.cpu (stub t)).pc = 54 then 2
  else if (s.cpu (stub t)).pc = 55 then 1
  else front IPI (s.cpu (thr t)).pc ((m t).getD 0)

/-- The goal pending: CPU `t`'s mailbox is not empty and not yet taken
by either level. -/
def Untaken (t : Fin n) (s : Sys (n + n)) : Prop :=
  s.g "head" t.val ≠ 0 ∧
  ((s.cpu (stub t)).pc = 0 ∨ (s.cpu (stub t)).pc = 1 ∨ (s.cpu (stub t)).pc = 2 ∨
    (s.cpu (stub t)).pc = 54 ∨ (s.cpu (stub t)).pc = 55) ∧
  ¬ (35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 48)

/-- The awaited agents: CPU `t`'s two levels. -/
def AwT (t : Fin n) (_s : Sys (n + n)) (a : Fin (n + n)) : Prop := a = thr t ∨ a = stub t

def AMeas (IPI : Nat) (t : Fin n) (m : Sent n) (s : Sys (n + n)) (r : Nat) : Prop :=
  ((s.cpu (stub t)).pc = 0 → m t ≠ none) ∧ r = arank IPI t m s

theorem front_pos (IPI p x : Nat) : 0 < front IPI p x := by
  unfold front; split
  · omega
  · split <;> simp [ARRIVE]

theorem front_le (IPI p x : Nat) : front IPI p x ≤ IPI + ARRIVE_MAX := by
  unfold front ARRIVE_MAX PW ARRIVE; split
  · omega
  · split
    · omega
    · split <;> omega

theorem front_anti (IPI p : Nat) {x x' : Nat} (h : x ≤ x') : front IPI p x' ≤ front IPI p x := by
  unfold front PW ARRIVE; split
  · omega
  · split
    · omega
    · split <;> split <;> omega

/-- A thread level's step lowers the front: its clock ticks, the push
window shortens, and it enters a masked stretch only with the clock
not yet run out. -/
theorem front_thr {p q x x' : Nat} (ht : TNext p q) (hx : x < x')
    (hp : ¬ (35 ≤ p ∧ p ≤ 48)) (hq : ¬ (35 ≤ q ∧ q ≤ 48))
    (hun : ¬ masked p → x < IPI) : front IPI q x' < front IPI p x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := ht
  unfold masked at hun
  by_cases e34 : p = 34
  · exact absurd (h7 e34) (by omega)
  by_cases ew : 21 ≤ p ∧ p ≤ 24
  · by_cases e24 : p = 24
    · subst e24
      have e := h4 rfl; subst e
      simp only [front, PW, ARRIVE, show ¬ ((24 : Nat) = 34) from by omega,
        show (21 ≤ 24 ∧ 24 ≤ 24) from by omega, show ¬ ((25 : Nat) = 34) from by omega,
        show ¬ (21 ≤ 25 ∧ 25 ≤ 24) from by omega, and_self, ↓reduceIte]
      split <;> omega
    · have e := h2 ew.1 (by omega); subst e
      simp only [front, PW, ARRIVE, e34, ew, show ¬ (p + 1 = 34) from by omega,
        show (21 ≤ p + 1 ∧ p + 1 ≤ 24) from by omega, and_self, ↓reduceIte]
      omega
  · have hxi : x < IPI := hun (by omega)
    by_cases e20 : p = 20
    · subst e20
      have e := h3 rfl; subst e
      simp only [front, PW, ARRIVE, show ¬ ((20 : Nat) = 34) from by omega,
        show ¬ (21 ≤ 20 ∧ 20 ≤ 24) from by omega, show ¬ ((21 : Nat) = 34) from by omega,
        show (21 ≤ 21 ∧ 21 ≤ 24) from by omega, hxi, and_self, ↓reduceIte]
      omega
    by_cases e33 : p = 33
    · subst e33
      have e := h6 rfl; subst e
      simp only [front, PW, ARRIVE, show ¬ ((33 : Nat) = 34) from by omega,
        show ¬ (21 ≤ 33 ∧ 33 ≤ 24) from by omega, hxi, and_self, ↓reduceIte]
      omega
    · have hq34 : ¬ q = 34 := fun e => e33 (h5 e)
      have hqw : ¬ (21 ≤ q ∧ q ≤ 24) := fun e => by
        rcases h1 e.1 e.2 with h | h
        · exact e20 h
        · exact ew ⟨h.1, by omega⟩
      simp only [front, PW, ARRIVE, e34, ew, hq34, hqw, hxi, and_self, ↓reduceIte]
      split <;> omega

theorem arank_pos (IPI : Nat) (t : Fin n) (m : Sent n) (s : Sys (n + n)) : 0 < arank IPI t m s := by
  unfold arank
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  exact front_pos _ _ _

theorem arank_le (IPI : Nat) (t : Fin n) (m : Sent n) (s : Sys (n + n)) :
    arank IPI t m s ≤ IPI + ARRIVE_MAX := by
  have := front_le IPI (s.cpu (thr t)).pc ((m t).getD 0)
  unfold arank ARRIVE_MAX PW ARRIVE at *
  split; · omega
  split; · omega
  split; · omega
  split; · omega
  exact this

/-- What `arank` is when the stub is idle. -/
theorem arank_idle {t : Fin n} {m : Sent n} {s : Sys (n + n)} (h : (s.cpu (stub t)).pc = 0) :
    arank IPI t m s = front IPI (s.cpu (thr t)).pc ((m t).getD 0) := by
  simp [arank, h]

/-- An idle-stub front off the masked stretches is at least the stub's way. -/
theorem front_unmasked {p : Nat} (hp : ¬ masked p) (x : Nat) : ARRIVE + 0 ≤ front IPI p x := by
  unfold masked at hp
  simp only [front, show ¬ p = 34 from by omega, show ¬ (21 ≤ p ∧ p ≤ 24) from by omega, and_self, ↓reduceIte]
  omega

/-- A step that leaves CPU `t`'s two levels as they were raises nothing:
the clock only runs on. -/
theorem arank_frame {t : Fin n} {m m' : Sent n} {s s' : Sys (n + n)}
    (e1 : s'.cpu (stub t) = s.cpu (stub t)) (e2 : s'.cpu (thr t) = s.cpu (thr t))
    (hsp : (s.cpu (stub t)).pc = 0 ∨ (s.cpu (stub t)).pc = 1 ∨ (s.cpu (stub t)).pc = 2 ∨
      (s.cpu (stub t)).pc = 54 ∨ (s.cpu (stub t)).pc = 55)
    (hclk : (s.cpu (stub t)).pc = 0 → m t ≠ none)
    (hmono : ∀ x, (s.cpu (stub t)).pc = 0 → m t = some x → ∃ x', m' t = some x' ∧ x ≤ x') :
    arank IPI t m' s' ≤ arank IPI t m s := by
  by_cases h0 : (s.cpu (stub t)).pc = 0
  · rw [arank_idle h0, arank_idle (by rw [e1]; exact h0), e2]
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hclk h0)
    obtain ⟨x', hx', hle⟩ := hmono x h0 hx
    rw [hx, hx']
    exact front_anti _ _ hle
  · unfold arank; rw [e1]
    rcases hsp with h | h | h | h | h <;> simp [h] at h0 ⊢

/-! ## The ranking holds -/

/-- The stub's way, step by step. -/
theorem stub_way {s : Sys (n + n)} (t : Fin n) (v : Nat) (hst : StubAt (s.cpu (stub t))) :
    ((s.cpu (stub t)).pc = 0 → ((Model.step prog s (stub t) v).cpu (stub t)).pc = 1) ∧
    ((s.cpu (stub t)).pc = 1 → ((Model.step prog s (stub t) v).cpu (stub t)).pc = 2) ∧
    ((s.cpu (stub t)).pc = 2 → ((Model.step prog s (stub t) v).cpu (stub t)).pc = 54) ∧
    ((s.cpu (stub t)).pc = 54 → ((Model.step prog s (stub t) v).cpu (stub t)).pc = 55) ∧
    ((s.cpu (stub t)).pc = 55 → ((Model.step prog s (stub t) v).cpu (stub t)).pc = 56) := by
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · step_simp hp prog_eq; simp [upd_apply]
  · step_simp hp prog_eq; simp [upd_apply]
  · have hd : (s.cpu (stub t)).l "do" = 1 := by
      rcases hst with h | h | ⟨_, h⟩ | ⟨h1, _⟩
      · omega
      · omega
      · exact h
      · omega
    step_simp hp prog_eq; simp [upd_apply, hd]
  · step_simp hp prog_eq; simp [upd_apply]
  · step_simp hp prog_eq; simp [upd_apply]

theorem arrive_ranked (t : Fin n) :
    PRanked prog (arrive IPI) m0 (init (n + n)) (Untaken t) (AwT t) (AMeas IPI t) where
  pos := fun _ _ hm => by rw [hm.2]; exact arank_pos _ _ _ _
  step := by
    intro m m' s r a v hr hP hm hok hnx hP'
    have hI := ireach_of hr
    obtain ⟨hal, hforce, -⟩ := hok
    obtain ⟨hclk, rfl⟩ := hm
    obtain ⟨hh', hsp', hwk'⟩ := hP'
    obtain ⟨hh, hsp, hwk⟩ := hP
    have hclk' : ((Model.step prog s a v).cpu (stub t)).pc = 0 → m' t ≠ none :=
      fun h0' => (hnx t ⟨hh', h0'⟩).2
    -- an agent of another CPU: t's levels as they were, the clock run on
    have frame : (Model.step prog s a v).cpu (stub t) = s.cpu (stub t) →
        (Model.step prog s a v).cpu (thr t) = s.cpu (thr t) → ¬ AwT t s a →
        ∃ r', AMeas IPI t m' (Model.step prog s a v) r' ∧ r' ≤ arank IPI t m s ∧
          (AwT t s a → r' < arank IPI t m s) := by
      intro e1 e2 hna
      refine ⟨_, ⟨hclk', rfl⟩, arank_frame e1 e2 hsp hclk (fun x h0 hx => ?_), fun h => absurd h hna⟩
      obtain ⟨x', h1, h2, -⟩ := (hnx t ⟨hh', by rw [e1]; exact h0⟩).1 x ⟨hh, h0⟩ hx
      exact ⟨x', h1, h2⟩
    rcases thr_or_stub a with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have hidle : (s.cpu (stub c)).pc = 0 := by
        rcases hal with ⟨c', e, h0, _⟩ | ⟨c', e, _⟩
        · rw [thr_inj e]; exact h0
        · exact absurd e (thr_ne_stub c c')
      by_cases hct : c = t
      · -- t's thread level: its clock ticks
        subst hct
        have hs1 : (Model.step prog s (thr c) v).cpu (stub c) = s.cpu (stub c) :=
          step_other _ _ _ _ (fun e => thr_ne_stub c c e.symm)
        have hb : busy s c := ⟨hh, hidle⟩
        have hb' : busy (Model.step prog s (thr c) v) c := ⟨hh', by rw [hs1]; exact hidle⟩
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hclk hidle)
        obtain ⟨x', hx', -, hlt⟩ := (hnx c hb').1 x hb hx
        have hlt := hlt rfl
        have hpc : (s.cpu (thr c)).pc < 70 := by
          have := (hI.thrAt c).1; omega
        have hlow : arank IPI c m' (Model.step prog s (thr c) v) < arank IPI c m s := by
          rw [arank_idle hidle, arank_idle (by rw [hs1]; exact hidle), hx, hx']
          simp only [Option.getD_some]
          exact front_thr (tnext_step _ v hpc) hlt hwk hwk'
            (fun hm => Classical.byContradiction fun hge => hm (hforce c rfl x hx (by omega) hb))
        exact ⟨_, ⟨hclk', rfl⟩, Nat.le_of_lt hlow, fun _ => hlow⟩
      · exact frame (step_other _ _ _ _ (fun e => thr_ne_stub c t e.symm))
          (step_other _ _ _ _ (fun e => hct (thr_inj e).symm))
          (by rintro (e | e); exact hct (thr_inj e); exact thr_ne_stub c t e)
    · by_cases hct : c = t
      · -- t's stub: one step along its way
        subst hct
        obtain ⟨hv0, -, -⟩ : ((s.cpu (stub c)).pc = 0 → ¬ masked (s.cpu (thr c)).pc) ∧
            ((s.cpu (stub c)).pc = 1 → v = 1) ∧ ((s.cpu (stub c)).pc = 54 → v = c.val) := by
          rcases hal with ⟨c', e, _⟩ | ⟨c', e, h0, h1, h54⟩
          · exact absurd e.symm (thr_ne_stub c' c)
          · obtain rfl := stub_inj e; exact ⟨h0, h1, h54⟩
        obtain ⟨w0, w1, w2, w54, w55⟩ := stub_way c v (hI.stubAt c)
        have e2 : (Model.step prog s (stub c) v).cpu (thr c) = s.cpu (thr c) :=
          step_other _ _ _ _ (thr_ne_stub c c)
        have hlow : arank IPI c m' (Model.step prog s (stub c) v) < arank IPI c m s := by
          rcases hsp with h | h | h | h | h
          · have hf := front_unmasked (IPI := IPI) (hv0 h) ((m c).getD 0)
            rw [arank_idle h]
            unfold arank; rw [w0 h]; simp only [ite_true]; unfold ARRIVE at hf; omega
          · unfold arank; rw [w1 h, h]; simp
          · unfold arank; rw [w2 h, h]; simp
          · unfold arank; rw [w54 h, h]; simp
          · exact absurd (w55 h) (by omega)
        exact ⟨_, ⟨hclk', rfl⟩, Nat.le_of_lt hlow, fun _ => hlow⟩
      · exact frame (step_other _ _ _ _ (fun e => hct (stub_inj e).symm))
          (step_other _ _ _ _ (thr_ne_stub t c))
          (by rintro (e | e); exact thr_ne_stub t c e.symm; exact hct (stub_inj e))

/-! ## The theorems -/

/-- **The interrupt arrives.** On every schedule the discipline allows,
a CPU whose mailbox is not empty, whose stub has not passed its
exchange and whose thread level is not in its poll's walk has its
mailbox taken (by its stub's exchange or its poll's) before its two
levels have taken `IPI + ARRIVE_MAX` steps between them. -/
theorem arrival_bounded (t : Fin n) {m : Sent n}
    (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s) (hP : Untaken t s)
    {σ : Trace (n + n)} {c : Nat} (hd : Paced prog (arrive IPI) m s σ)
    (ha : Awaited prog (Untaken t) (AwT t) s σ c) : c ≤ IPI + ARRIVE_MAX := by
  have hm : AMeas IPI t m s (arank IPI t m s) :=
    ⟨fun h0 => busy_sent hr t ⟨hP.1, h0⟩, rfl⟩
  exact Nat.le_trans ((arrive_ranked t).bound hr hm hd ha) (arank_le _ _ _ _)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.XCall2.busy_sent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms busy_sent

/-- info: 'Concurrency.XCall2.arrival_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arrival_bounded

end Concurrency.XCall2
