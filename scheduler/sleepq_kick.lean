-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq_inv
import model.Frame
import model.Progress

/-!
# scheduler/sleepq_kick.lean

The kick's rounds (PLAN.md, X12f; scheduler/INVARIANTS.md, "The
kick's rounds"), of scheduler/sleepq.lean's program as it is (350
instructions, X12a (ii)), for any number of CPUs up to NTH. Proofs
only: no statement of the family changes, no instruction does.

`sleepq_kick` goes round its loop (pc 347, the read of `sq_idx` that
begins a new round) when the thread's index changed between the
kick's read of it and its check under the lock it named. The
theorem, `kick_rounds`: from its compare-and-swap of the mark (pc
310) until it returns or its thread's mark is cleared (pc 14, a new
wait's first store, by the thread's own CPU), a kick goes round at
most KICK_ROUNDS_MAX = 2 times.

What differs from the statement first asked. "At most twice between
two clearings of the kicked thread's mark" is false of this program:
after a clearing the mark is 0, requeues move the thread freely, and
a kick still in flight with a stale read goes round once a move
(scheduler/sleepq_kick_sim.py, schedule D: five rounds against five
requeues after one clearing). Such a kick is for a wait that has
ended. The count holds from the kick's compare-and-swap to the first
clearing after it, and that is what is proved; every round is
counted until then, across later kicks of the same CPU for the same
thread too (`rounds_ranked`).

The ranking (`mu`), for a kick on CPU `K` for thread `t`, while `t`'s
mark is set: the changes left to `t`'s index (`chg`: 1 while it is
not 0, for its last change to 0; 1 for a requeue past its read of a
clear mark with `t` in hand, its move to come; 2 for `t`'s own CPU
between the clearing and its publication) plus 1 while the kick
holds a stale read (`stale`). What makes `chg` finite is
`requeue_moves_unmarked` (sleepq_inv.lean): a requeue that reads the
mark set does not move the thread. Three facts:

* `mu_step`: no step raises `mu` while the mark is set but the
  thread's own clearing, and the kick's round lowers it by one;
* `mark_step`: no step but the clearing clears the mark once set;
* `chg_le`: `chg` is at most KICK_ROUNDS_MAX in every reachable
  state, so `mu` is at the kick's first read of the index.

The step is by a table of the program's text (model/Frame.lean;
HACKING.md, "A step theorem by table"): an instruction that writes
no lock index but a 0, keeps its CPU in its class of pcs or drops it
to none, and assigns no local its class reads leaves the CPU's part
of `mu` where it was or lowers it (`kOK`, `k_tbl`); ten pcs are
argued by name. `chg_le` is the invariant's: the thread is in one
requeue's hand at most (lock exclusion, the lists' disjointness and
the views' clauses), and not while its CPU is before its
publication.

The corollary for a timeout's kick (`timeout_kick_rounds`) needs one
fact this program does not have: that the kick's thread begins no
new wait while the kick is in flight. In the kernel it is
time/callout_thm.lean's `cancel_sync`, of another program (the wait
cancels its callout before it returns, and `callout_cancel` returns
only when the function, the kick, has); here the arm and the cancel
are prims, so it is a named hypothesis, `CancelSync`, and the two
programs are not joined. A signal's kick has no such fact: its count
is `kick_rounds`'.

Sequential consistency, as sleepq_inv.lean; the x86-TSO form is not
stated here (sleepq_tso.lean carries the family's invariant, not this
run's count).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Sleepq
open Model

variable {n : Nat}

/-- The most rounds a kick makes before its thread's mark is cleared
(arch/x86_64/INVARIANTS.md). -/
def KICK_ROUNDS_MAX : Nat := 2

/-! ## The ranking -/

/-- The pc classes the ranking reads: 1 a waiter before its
publication, 2 a requeue's test of the mark it read, 3 a requeue's
move, 4 a kick with an index read, 5 its test under the lock, 6 its
way to the next round. -/
def cls (p : Nat) : Nat :=
  if 15 ≤ p ∧ p ≤ 47 then 1 else if p = 243 then 2 else if 265 ≤ p ∧ p ≤ 290 then 3
  else if (312 ≤ p ∧ p ≤ 320) ∨ p = 348 then 4 else if p = 321 then 5
  else if 345 ≤ p ∧ p ≤ 347 then 6 else 0

/-- `t`'s own CPU between the clearing of its mark and its
publication: two changes of its index to come. -/
def wPre (t : Nat) (c : Cpu) : Nat := if c.id + 1 = t ∧ cls c.pc = 1 then 2 else 0

/-- A requeue past its read of a clear mark with `t` in hand, its
move to another lock to come. -/
def rqIn (t : Nat) (c : Cpu) : Prop :=
  ((cls c.pc = 2 ∧ c.l "mk" = 0) ∨ cls c.pc = 3) ∧ c.l "nc" = t ∧ c.l "i" ≠ c.l "j"

instance (t : Nat) (c : Cpu) : Decidable (rqIn t c) := by unfold rqIn; infer_instance

def rqMv (t : Nat) (c : Cpu) : Nat := if rqIn t c then 1 else 0

/-- What one CPU adds to the changes left to `t`'s index. -/
def hOf (t : Nat) (c : Cpu) : Nat := wPre t c + rqMv t c

/-- The changes left to `t`'s index while its mark is set. -/
def chg (t : Nat) (s : Sys n) : Nat := (if s.g "sqi" t ≠ 0 then 1 else 0) + cpuSum s.cpu (hOf t)

/-- A kick for `t` holding a read of its index that is not `x`, the
index now: a round to come if nothing changes. -/
def staleP (t x : Nat) (c : Cpu) : Prop :=
  c.l "kt" = t ∧ ((cls c.pc = 4 ∧ c.l "i" ≠ x) ∨ (cls c.pc = 5 ∧ c.l "i2" ≠ c.l "i") ∨ cls c.pc = 6)

instance (t x : Nat) (c : Cpu) : Decidable (staleP t x c) := by unfold staleP; infer_instance

def stale (t x : Nat) (c : Cpu) : Nat := if staleP t x c then 1 else 0

/-- The ranking of the kick on CPU `K` for thread `t`. -/
def mu (K : Fin n) (t : Nat) (s : Sys n) : Nat := chg t s + stale t (s.g "sqi" t) (s.cpu K)

/-- The clearing of `t`'s mark: the store at a wait's start, by `t`'s
own CPU. -/
def Clears (t : Nat) (c : Cpu) : Prop := c.pc = 14 ∧ c.id + 1 = t

theorem stale_le (t x : Nat) (c : Cpu) : stale t x c ≤ 1 := by
  unfold stale; split <;> omega

theorem stale_zero {t x : Nat} {c : Cpu} (h : cls c.pc = 0 ∨ cls c.pc = 1 ∨ cls c.pc = 2 ∨ cls c.pc = 3) :
    stale t x c = 0 := by
  unfold stale staleP; split
  · rename_i hs; omega
  · rfl

theorem stale_zz {t x : Nat} {c c' : Cpu} (h' : cls c'.pc = 0 ∨ cls c'.pc = 1 ∨ cls c'.pc = 2 ∨ cls c'.pc = 3)
    (h : cls c.pc = 0 ∨ cls c.pc = 1 ∨ cls c.pc = 2 ∨ cls c.pc = 3) : stale t x c' ≤ stale t x c := by
  rw [stale_zero h', stale_zero h]; exact Nat.le_refl _

/-- The kick's read, when the stepping CPU may be the kick. -/
theorem stale_if (s : Sys n) {t x : Nat} {K k : Fin n} {c' : Cpu} (h : stale t x c' ≤ stale t x (s.cpu k)) :
    stale t x (if K = k then c' else s.cpu K) ≤ stale t x (s.cpu K) := by
  by_cases e : K = k
  · subst e; simp only [ite_true]; exact h
  · simp only [e, ite_false]; exact Nat.le_refl _

theorem hOf_zero {t : Nat} {c : Cpu} (h : cls c.pc = 0 ∨ 4 ≤ cls c.pc) : hOf t c = 0 := by
  unfold hOf wPre rqMv rqIn; split <;> split <;> omega

theorem hOf_zz {t : Nat} {c c' : Cpu} (h' : cls c'.pc = 0 ∨ 4 ≤ cls c'.pc) (h : cls c.pc = 0 ∨ 4 ≤ cls c.pc) :
    hOf t c' ≤ hOf t c := by
  rw [hOf_zero h', hOf_zero h]; exact Nat.le_refl _

/-- One CPU's step, as the ranking sees it: the index word, the
stepping CPU's part, and the kick's read. -/
theorem post_le (s : Sys n) (K k : Fin n) (t : Nat) (g' : Store) (c' : Cpu) (r : Nat)
    (hle : (if g' "sqi" t ≠ 0 then 1 else 0) + hOf t c' + stale t (g' "sqi" t) (if K = k then c' else s.cpu K) + r ≤
      (if s.g "sqi" t ≠ 0 then 1 else 0) + hOf t (s.cpu k) + stale t (s.g "sqi" t) (s.cpu K)) :
    mu K t { s with g := g', cpu := upd s.cpu k c' } + r ≤ mu K t s := by
  have e := cpuSum_upd s.cpu k c' (hOf t)
  unfold mu chg
  simp only [upd_apply]
  omega

/-- The arithmetic of a step that writes `t`'s index only with 0. -/
theorem frame_le {x x' hc hc' sK sK' : Nat} (hx : x' = x ∨ x' = 0) (hh : hc' ≤ hc)
    (hs : x' = x → sK' ≤ sK) (h1 : sK' ≤ 1) :
    (if x' ≠ 0 then 1 else 0) + hc' + sK' + 0 ≤ (if x ≠ 0 then 1 else 0) + hc + sK := by
  rcases hx with e | e
  · subst e; have := hs rfl; omega
  · subst e
    by_cases h0 : x = 0
    · subst h0; have := hs rfl; simp only [ne_eq, not_true_eq_false, ite_false]; omega
    · simp only [ne_eq, not_true_eq_false, ite_false, h0, not_false_eq_true, ite_true]; omega

/-- A compare-and-swap's store, applied to a word. -/
theorem ite_app {P : Prop} [Decidable P] (f g : Store) (w : String) (x : Nat) :
    (if P then f else g) w x = if P then f w x else g w x := by
  split <;> rfl

/-! ## The table of the text -/

/-- An exchange of 0 into a word. -/
def zeroW : Instr → Bool
  | .xchg _ _ e => e == .lit 0
  | _ => false

theorem exec_zeroW {ins : Instr} (h : zeroW ins = true) (g : Store) (c : Cpu) (v : Nat) (w : String) (x : Nat) :
    (execInstr g c v ins).1 w x = g w x ∨ (execInstr g c v ins).1 w x = 0 := by
  cases ins <;> simp only [zeroW, Bool.false_eq_true] at h
  rename_i y r e
  have e0 : e = .lit 0 := by simpa using h
  subst e0
  simp only [execInstr, Store.set_def, Expr.eval]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The instruction at `p` leaves its CPU's part of the ranking where
it was or lowers it, and writes a lock index only with 0. -/
def kOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.keepsW "sqi" || zeroW ins) &&
  (ins.nextPcs p).all (fun q => decide (cls q = cls p ∨ cls q = 0)) &&
  decide ((cls p = 2 ∨ cls p = 3) →
    ins.def? ≠ some "nc" ∧ ins.def? ≠ some "i" ∧ ins.def? ≠ some "j" ∧ ins.def? ≠ some "mk") &&
  decide (4 ≤ cls p → ins.def? ≠ some "kt" ∧ ins.def? ≠ some "i" ∧ ins.def? ≠ some "i2")

/-- The pcs argued by name: the waiter's clearing (which ends the
count) and publication, the requeue's read and test of the mark and
its move, the kick's reads and its test, and a dead jump. -/
def KX (p : Nat) : Prop :=
  p = 14 ∨ p = 47 ∨ p = 242 ∨ p = 243 ∨ p = 290 ∨ p = 311 ∨ p = 320 ∨ p = 321 ∨ p = 344 ∨ p = 347

instance : DecidablePred KX := fun p => by unfold KX; infer_instance

set_option maxRecDepth 100000 in
/-- Every instruction but those of `KX` passes: the program's text,
read by the kernel. -/
theorem k_tbl : allPcs progL 350 (fun p => decide (KX p)) kOK = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- No instruction switches. -/
theorem plain_tbl : allPcs progL 350 (fun _ => false) (fun _ ins => ins.plain) = true := by decide +kernel

/-- The instruction at a CPU's pc, in every state the invariant
admits. -/
theorem ins_at {s : Sys n} (h : Inv s) (k : Fin n) : ∃ ins, prog[(s.cpu k).pc]? = some ins ∧ ins.plain = true := by
  have hlt : (s.cpu k).pc < 350 := by have := (h.loc k).pcMax; omega
  obtain ⟨ins, hi, hp⟩ := allPcs_get plain_tbl hlt rfl
  exact ⟨ins, by rw [prog_eq]; exact hi, hp⟩

/-- A step at a pc whose instruction is known. -/
theorem step_at {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr} (hi : prog[(s.cpu k).pc]? = some ins)
    (hp : ins.plain = true) :
    step prog s k v = { s with g := (execInstr s.g (s.cpu k) v ins).1,
                               cpu := upd s.cpu k (execInstr s.g (s.cpu k) v ins).2 } :=
  step_plain hi hp

/-- An instruction that passes the table. -/
theorem k_of_ok {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (h : kOK c.pc ins = true) (t : Nat) :
    hOf t (execInstr g c v ins).2 ≤ hOf t c ∧
    (∀ x, stale t x (execInstr g c v ins).2 ≤ stale t x c) ∧
    ((execInstr g c v ins).1 "sqi" t = g "sqi" t ∨ (execInstr g c v ins).1 "sqi" t = 0) := by
  simp only [kOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, hw⟩, hq⟩, hr⟩, hk⟩ := h
  have hc := hq _ (Wait.exec_pc_mem g c v ins)
  have hid := Wait.exec_id g c v ins
  have hl : ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
    fun y hy => Wait.exec_keeps g c v hy
  refine ⟨?_, fun x => ?_, ?_⟩
  · rcases hc with e | e
    · by_cases h23 : cls c.pc = 2 ∨ cls c.pc = 3
      · obtain ⟨a1, a2, a3, a4⟩ := hr h23
        simp only [hOf, wPre, rqMv, rqIn, e, hid, hl _ a1, hl _ a2, hl _ a3, hl _ a4, Nat.le_refl]
      · have h1 : ¬ rqIn t (execInstr g c v ins).2 := fun hh => by unfold rqIn at hh; omega
        have h2 : ¬ rqIn t c := fun hh => by unfold rqIn at hh; omega
        simp only [hOf, wPre, rqMv, e, hid, h1, h2, ite_false, Nat.le_refl]
    · rw [hOf_zero (Or.inl e)]; exact Nat.zero_le _
  · rcases hc with e | e
    · by_cases h4 : 4 ≤ cls c.pc
      · obtain ⟨a1, a2, a3⟩ := hk h4
        simp only [stale, staleP, e, hl _ a1, hl _ a2, hl _ a3, Nat.le_refl]
      · rw [stale_zero (by omega), stale_zero (by omega)]; exact Nat.le_refl _
    · rw [stale_zero (Or.inl e)]; exact Nat.zero_le _
  · rcases hw with hw | hw
    · exact Or.inl (by rw [exec_keepsW hw])
    · exact exec_zeroW hw g c v "sqi" t

/-! ## The step -/

@[simp] theorem str_ne_sqi_mark : ("sqi" = "mark") = False := by decide
@[simp] theorem str_ne_mark_sqi : ("mark" = "sqi") = False := by decide

set_option maxHeartbeats 1000000 in
/-- No step raises the ranking while `t`'s mark is set but `t`'s own
clearing of it; the kick's round lowers it by one. -/
theorem mu_step {s : Sys n} (h : Inv s) (k K : Fin n) (v t : Nat) (hm : s.g "mark" t ≠ 0)
    (hcl : ¬ Clears t (s.cpu k)) :
    mu K t (step prog s k v) + (if k = K ∧ (s.cpu k).pc = 347 ∧ (s.cpu k).l "kt" = t then 1 else 0) ≤
      mu K t s := by
  obtain ⟨ins, hi, hpl⟩ := ins_at h k
  rw [step_at hi hpl]
  have hl := h.loc k
  have hg := h.glob k
  by_cases hx : KX (s.cpu k).pc
  · have hround : (s.cpu k).pc ≠ 347 →
        (if k = K ∧ (s.cpu k).pc = 347 ∧ (s.cpu k).l "kt" = t then 1 else 0) = 0 := fun h0 => by
      simp [h0]
    have hget : ∀ {p : Nat} {i : Instr}, (s.cpu k).pc = p → progL[p]? = some i → ins = i := by
      intro p i hp hq
      rw [hp, prog_eq, hq] at hi; cases hi; rfl
    unfold KX at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · -- 14: another thread's clearing
      obtain rfl := hget hp rfl
      rw [hround (by omega)]
      have hid : (s.cpu k).id + 1 ≠ t := fun e => hcl ⟨hp, e⟩
      refine post_le s K k t _ _ _ ?_
      simp only [hp, execInstr, Store.set_def, str_ne_sqi_mark, false_and, ite_false, Nat.reduceEqDiff,
        and_false]
      refine frame_le (Or.inl rfl) ?_ (fun _ => ?_) (stale_le _ _ _)
      · unfold hOf wPre rqMv rqIn; simp [cls, hid]
      · exact stale_if s (stale_zz (by simp [cls]) (by simp [hp, cls]))
    · -- 47: the publication
      obtain rfl := hget hp rfl
      rw [hround (by omega)]
      have ht : (s.cpu k).l "t" = (s.cpu k).id + 1 := hl.wT (by omega)
      refine post_le s K k t _ _ _ ?_
      by_cases e : (s.cpu k).id + 1 = t
      · have h2 : hOf t (s.cpu k) = 2 := by
          unfold hOf wPre rqMv rqIn; simp [hp, cls, e]
        have := stale_le t ((execInstr s.g (s.cpu k) v (.xchg "_" (Ref.at "sqi" (.var "t")) (.var "i"))).1 "sqi" t)
          (if K = k then (execInstr s.g (s.cpu k) v (.xchg "_" (Ref.at "sqi" (.var "t")) (.var "i"))).2 else s.cpu K)
        have h0 : hOf t (execInstr s.g (s.cpu k) v (.xchg "_" (Ref.at "sqi" (.var "t")) (.var "i"))).2 = 0 := by
          apply hOf_zero; left; simp [execInstr, hp, cls]
        rw [h2, h0]
        split <;> omega
      · have hs : (execInstr s.g (s.cpu k) v (.xchg "_" (Ref.at "sqi" (.var "t")) (.var "i"))).1 "sqi" t =
            s.g "sqi" t := by
          simp only [execInstr, Store.set_def, Ref.at_name, Ref.eval_at, Expr.eval, ht, true_and]
          split
          · rename_i e'; exact absurd e'.symm e
          · rfl
        rw [hs]
        refine frame_le (Or.inl rfl) ?_ (fun _ => ?_) (stale_le _ _ _)
        · rw [hOf_zero (by simp [execInstr, hp, cls])]; exact Nat.zero_le _
        · exact stale_if s (stale_zz (by simp [execInstr, hp, cls]) (by simp [hp, cls]))
    · -- 242: the requeue reads the mark, which is set if it is `t`'s
      obtain rfl := hget hp rfl
      rw [hround (by omega)]
      refine post_le s K k t _ _ _ ?_
      simp only [execInstr]
      refine frame_le (Or.inl rfl) ?_ (fun _ => ?_) (stale_le _ _ _)
      · have key : ∀ c' : Cpu, c'.pc = 243 → c'.l "nc" = (s.cpu k).l "nc" →
            c'.l "mk" = s.g "mark" ((s.cpu k).l "nc") → hOf t c' = 0 := by
          intro c' h1 h2 h3
          have hn : ¬ rqIn t c' := fun ⟨hh, hnc, _⟩ => by
            rcases hh with ⟨_, hmk⟩ | hh
            · rw [h3, ← h2, hnc] at hmk; exact hm hmk
            · rw [h1] at hh; simp [cls] at hh
          simp [hOf, wPre, rqMv, hn, h1, cls]
        rw [key _ (by simp [hp]) (by simp [upd_apply]) (by simp [upd_apply, Ref.eval_at, Ref.at_name, Expr.eval])]
        exact Nat.zero_le _
      · exact stale_if s (stale_zz (by simp [hp, cls]) (by simp [hp, cls]))
    · -- 243: the test of the mark read
      obtain rfl := hget hp rfl
      rw [hround (by omega)]
      refine post_le s K k t _ _ _ ?_
      simp only [execInstr]
      refine frame_le (Or.inl rfl) ?_ (fun _ => ?_) (stale_le _ _ _)
      · simp only [Cond.eval, Expr.eval, hp]
        by_cases hmk : (s.cpu k).l "mk" = 0
        · have : ((s.cpu k).l "mk" != 0) = false := by simp [hmk]
          rw [this]
          unfold hOf wPre rqMv rqIn
          simp [cls, hp, hmk]
        · have : ((s.cpu k).l "mk" != 0) = true := by simp [hmk]
          rw [this]
          rw [hOf_zero (by simp [cls])]; exact Nat.zero_le _
      · refine stale_if s ?_
        exact stale_zz (by by_cases hb : ((s.cpu k).l "mk" != 0) = true <;> simp [execInstr, Cond.eval, Expr.eval, hb, hp, cls]) (by simp [hp, cls])
    · -- 290: the move's exchange of the index
      obtain rfl := hget hp rfl
      rw [hround (by omega)]
      refine post_le s K k t _ _ _ ?_
      have hij : (s.cpu k).l "i" ≠ (s.cpu k).l "j" := hl.rIJ (by omega)
      have hi1 : (s.cpu k).l "i" = (s.cpu k).l "c.a" % 2 + 1 := hl.rI (by omega)
      have hj1 : (s.cpu k).l "j" = (s.cpu k).l "d.a" % 2 + 1 := hl.rJ (by omega)
      have hmv : s.g "sqi" ((s.cpu k).l "nc") = (s.cpu k).l "i" := hg.mvSqi (by omega)
      have h0 : hOf t (execInstr s.g (s.cpu k) v (.xchg "_" (Ref.at "sqi" (.var "nc")) (.var "j"))).2 = 0 := by
        apply hOf_zero; left; simp [execInstr, hp, cls]
      rw [h0]
      by_cases e : (s.cpu k).l "nc" = t
      · have h1 : hOf t (s.cpu k) = 1 := by
          unfold hOf wPre rqMv rqIn; simp [hp, cls, e, hij]
        have hs : (execInstr s.g (s.cpu k) v (.xchg "_" (Ref.at "sqi" (.var "nc")) (.var "j"))).1 "sqi" t =
            (s.cpu k).l "j" := by
          simp [execInstr, Store.set_def, Expr.eval, e]
        have := stale_le t ((execInstr s.g (s.cpu k) v (.xchg "_" (Ref.at "sqi" (.var "nc")) (.var "j"))).1 "sqi" t)
          (if K = k then (execInstr s.g (s.cpu k) v (.xchg "_" (Ref.at "sqi" (.var "nc")) (.var "j"))).2 else s.cpu K)
        rw [e] at hmv
        rw [h1, hs, hmv]
        have a : (s.cpu k).l "j" ≠ 0 := by omega
        have b : (s.cpu k).l "i" ≠ 0 := by omega
        simp only [ne_eq, a, b, not_false_eq_true, ite_true]
        rw [hs] at this
        omega
      · have hs : (execInstr s.g (s.cpu k) v (.xchg "_" (Ref.at "sqi" (.var "nc")) (.var "j"))).1 "sqi" t =
            s.g "sqi" t := by
          simp only [execInstr, Store.set_def, Ref.at_name, Ref.eval_at, Expr.eval, true_and]
          split
          · rename_i e'; exact absurd e'.symm e
          · rfl
        rw [hs]
        refine frame_le (Or.inl rfl) (Nat.zero_le _) (fun _ => ?_) (stale_le _ _ _)
        exact stale_if s (stale_zz (by simp [execInstr, hp, cls]) (by simp [hp, cls]))
    · -- 311: the kick's first read of the index
      obtain rfl := hget hp rfl
      rw [hround (by omega)]
      refine post_le s K k t _ _ _ ?_
      refine frame_le (Or.inl rfl) (hOf_zz (by simp [execInstr, hp, cls]) (by simp [hp, cls])) (fun _ => ?_)
        (stale_le _ _ _)
      refine stale_if s ?_
      have hz : stale t (s.g "sqi" t) (execInstr s.g (s.cpu k) v (.load "i" (Ref.at "sqi" (.var "kt")))).2 = 0 := by
        simp only [stale]; split
        · rename_i hh; exfalso; obtain ⟨e1, hh⟩ := hh
          simp only [execInstr, upd_apply, String.reduceEq, ite_false] at e1
          simp [execInstr, upd_apply, hp, cls, Expr.eval, e1] at hh
        · rfl
      rw [show (execInstr s.g (s.cpu k) v (.load "i" (Ref.at "sqi" (.var "kt")))).1 = s.g from rfl, hz]
      exact Nat.zero_le _
    · -- 320: the read under the lock
      obtain rfl := hget hp rfl
      rw [hround (by omega)]
      refine post_le s K k t _ _ _ ?_
      refine frame_le (Or.inl rfl) (hOf_zz (by simp [execInstr, hp, cls]) (by simp [hp, cls])) (fun _ => ?_)
        (stale_le _ _ _)
      refine stale_if s (Nat.le_of_eq ?_)
      by_cases e1 : (s.cpu k).l "kt" = t
      · simp [stale, staleP, execInstr, upd_apply, hp, cls, e1, Expr.eval, eq_comm]
      · simp [stale, staleP, execInstr, upd_apply, e1]
    · -- 321: the test under the lock
      obtain rfl := hget hp rfl
      rw [hround (by omega)]
      refine post_le s K k t _ _ _ ?_
      by_cases e2 : (s.cpu k).l "i2" = (s.cpu k).l "i"
      · have hb : ((s.cpu k).l "i2" == (s.cpu k).l "i") = true := by simp [e2]
        refine frame_le (Or.inl rfl) (hOf_zz (by simp [execInstr, Cond.eval, Expr.eval, hb, hp, cls])
          (by simp [hp, cls])) (fun _ => ?_) (stale_le _ _ _)
        refine stale_if s (Nat.le_of_eq ?_)
        simp [stale, staleP, execInstr, Cond.eval, Expr.eval, hb, hp, cls, e2]
      · have hb : ((s.cpu k).l "i2" == (s.cpu k).l "i") = false := by simp [e2]
        refine frame_le (Or.inl rfl) (hOf_zz (by simp [execInstr, Cond.eval, Expr.eval, hb, hp, cls])
          (by simp [hp, cls])) (fun _ => ?_) (stale_le _ _ _)
        refine stale_if s (Nat.le_of_eq ?_)
        simp [stale, staleP, execInstr, Cond.eval, Expr.eval, hb, hp, cls, e2]
    · -- 344: dead
      exact absurd hp hl.dead.2
    · -- 347: the round
      obtain rfl := hget hp rfl
      refine post_le s K k t _ _ _ ?_
      have hx1 : (execInstr s.g (s.cpu k) v (.load "i" (Ref.at "sqi" (.var "kt")))).1 = s.g := rfl
      rw [hx1]
      have h0 : hOf t (s.cpu k) = 0 := hOf_zero (by simp [hp, cls])
      have h0' : hOf t (execInstr s.g (s.cpu k) v (.load "i" (Ref.at "sqi" (.var "kt")))).2 = 0 :=
        hOf_zero (by simp [execInstr, hp, cls])
      rw [h0, h0']
      by_cases e : K = k
      · subst e
        have hs1 : stale t (s.g "sqi" t) (s.cpu K) = if (s.cpu K).l "kt" = t then 1 else 0 := by
          unfold stale staleP; simp [hp, cls]
        have hs2 : stale t (s.g "sqi" t) (execInstr s.g (s.cpu K) v (.load "i" (Ref.at "sqi" (.var "kt")))).2 = 0 := by
          simp only [stale]; split
          · rename_i hh; exfalso; obtain ⟨e1, hh⟩ := hh
            simp only [execInstr, upd_apply, String.reduceEq, ite_false] at e1
            simp [execInstr, upd_apply, hp, cls, Expr.eval, e1] at hh
          · rfl
        simp only [ite_true, hs2, hs1, hp, true_and]
        split <;> omega
      · have : ¬ (k = K ∧ (s.cpu k).pc = 347 ∧ (s.cpu k).l "kt" = t) := fun hh => e hh.1.symm
        simp only [e, ite_false, this]
        omega
  · have hok : kOK (s.cpu k).pc ins = true := by
      have hlt : (s.cpu k).pc < 350 := by have := hl.pcMax; omega
      obtain ⟨i, hi', hk⟩ := allPcs_get k_tbl hlt (decide_eq_false hx)
      rw [prog_eq, hi'] at hi; cases hi; exact hk
    obtain ⟨h1, h2, h3⟩ := k_of_ok (g := s.g) (v := v) hok t
    have hr : ¬ (k = K ∧ (s.cpu k).pc = 347 ∧ (s.cpu k).l "kt" = t) := fun hh =>
      hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh.2.1)))))))))
    simp only [hr, ite_false]
    refine post_le s K k t _ _ _ (frame_le h3 h1 (fun e => ?_) (stale_le _ _ _))
    rw [e]
    exact stale_if s (h2 _)

set_option maxRecDepth 100000 in
/-- Every instruction but five writes no mark. -/
theorem mark_tbl : allPcs progL 350 (fun p => decide (p = 14 ∨ p = 139 ∨ p = 216 ∨ p = 261 ∨ p = 310))
    (fun _ ins => ins.keepsW "mark") = true := by decide +kernel

set_option maxHeartbeats 400000 in
/-- Once set, `t`'s mark is cleared by no step but `t`'s own
clearing: the dequeues store a reason, which is not 0, and the kick's
compare-and-swap stores only into a clear mark. -/
theorem mark_step {s : Sys n} (h : Inv s) (k : Fin n) (v t : Nat) (hm : s.g "mark" t ≠ 0)
    (hcl : ¬ Clears t (s.cpu k)) : (step prog s k v).g "mark" t ≠ 0 := by
  obtain ⟨ins, hi, hpl⟩ := ins_at h k
  have hl := h.loc k
  by_cases hx : (s.cpu k).pc = 14 ∨ (s.cpu k).pc = 139 ∨ (s.cpu k).pc = 216 ∨ (s.cpu k).pc = 261 ∨
      (s.cpu k).pc = 310
  · rw [step_at hi hpl]
    have hget : ∀ {p : Nat} {i : Instr}, (s.cpu k).pc = p → progL[p]? = some i → ins = i := by
      intro p i hp hq
      rw [hp, prog_eq, hq] at hi; cases hi; rfl
    rcases hx with hp | hp | hp | hp | hp
    · obtain rfl := hget hp rfl
      have hid : (s.cpu k).id + 1 ≠ t := fun e => hcl ⟨hp, e⟩
      have ht : (s.cpu k).l "t" = (s.cpu k).id + 1 := hl.wT (by omega)
      simp only [execInstr, Store.set_def, Ref.at_name, Ref.eval_at, Expr.eval, ht, true_and]
      split
      · rename_i e; exact absurd e.symm hid
      · exact hm
    · obtain rfl := hget hp rfl
      have hr : (s.cpu k).l "reason" = 1 := hl.rs1 (by omega)
      simp only [execInstr, Store.set_def, Ref.at_name, Ref.eval_at, Expr.eval, hr, true_and]
      split <;> omega
    · obtain rfl := hget hp rfl
      have hr : (s.cpu k).l "reason" = 1 := hl.rs2 (by omega)
      simp only [execInstr, Store.set_def, Ref.at_name, Ref.eval_at, Expr.eval, hr, true_and]
      split <;> omega
    · obtain rfl := hget hp rfl
      have hr : (s.cpu k).l "reason" = (s.cpu k).l "mk" := hl.rs3 (by omega)
      have hz : (s.cpu k).l "mk" ≠ 0 := hl.mkNZ (by omega)
      simp only [execInstr, Store.set_def, Ref.at_name, Ref.eval_at, Expr.eval, hr, true_and]
      split <;> omega
    · obtain rfl := hget hp rfl
      have hz : (s.cpu k).l "kr" ≠ 0 := hl.kR (by omega)
      simp only [execInstr]
      rw [ite_app]
      split
      · simp only [Store.set_def, Ref.at_name, Ref.eval_at, Expr.eval, true_and]
        split
        · exact hz
        · exact hm
      · exact hm
  · have hk : ∀ i, prog[(s.cpu k).pc]? = some i → i.keepsW "mark" = true := by
      intro i hi'
      have hlt : (s.cpu k).pc < 350 := by have := hl.pcMax; omega
      obtain ⟨j, hj, hk⟩ := allPcs_get mark_tbl hlt (decide_eq_false hx)
      rw [prog_eq, hj] at hi'; cases hi'; exact hk
    rw [step_keepsW hk]; exact hm

/-! ## The bound on the changes left -/

theorem cls_one {p : Nat} (h : cls p = 1) : 15 ≤ p ∧ p ≤ 47 := by
  unfold cls at h
  repeat' (split at h)
  all_goals omega

theorem cls_hand {p : Nat} (h : cls p = 2 ∨ cls p = 3) : p = 243 ∨ (265 ≤ p ∧ p ≤ 290) := by
  unfold cls at h
  repeat' (split at h)
  all_goals omega

/-- A waiter's phase 2 to 4: linked, its lock held, or asleep. -/
theorem view_ph2 {c : Cpu} (h : 2 ≤ (view c).ph) : 76 ≤ c.pc := by
  by_cases a : ph1 c
  · simp [view, a] at h
  by_cases b : c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 80)
  · omega
  by_cases d : c.pc = 81
  · omega
  by_cases e : 82 ≤ c.pc ∧ c.pc ≤ 86
  · omega
  simp [view, a, b, d, e] at h

/-- Where a requeue with `t` in hand has it: on the list of its lock
`i`, which it holds; off every list, in its hand; or moved to the
list of its lock `j`, which it holds, the index not yet written. -/
theorem rq_hand {s : Sys n} (h : Inv s) {L : Nat → List Nat} (hc : Cross s.g L (fun c => view (s.cpu c)))
    (hh : ∀ c, HoldOK s.g L (s.cpu c)) (c : Fin n) {t : Nat} (hr : rqIn t (s.cpu c)) :
    t ≠ 0 ∧ ((t ∈ L ((s.cpu c).l "i") ∧ ownsQ (s.cpu c) ((s.cpu c).l "i")) ∨ (view (s.cpu c)).off = t ∨
      ((view (s.cpu c)).lag = t ∧ t ∈ L ((s.cpu c).l "j") ∧ ownsQ (s.cpu c) ((s.cpu c).l "j"))) := by
  have hl := h.loc c
  obtain ⟨hk, hnc, _⟩ := hr
  have hp := cls_hand (by omega : cls (s.cpu c).pc = 2 ∨ cls (s.cpu c).pc = 3)
  have hpc : 241 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 293 := by omega
  have h0 : (s.cpu c).l "nc" ≠ 0 := hl.ncNZ (by omega)
  refine ⟨by rw [← hnc]; exact h0, ?_⟩
  have own_i := mover_owns hl (by omega) (Or.inl rfl)
  have own_j := mover_owns hl (by omega) (Or.inr rfl)
  by_cases hs : scanning (s.cpu c)
  · left
    rcases (hh c).scan hs with e | e
    · exact absurd e h0
    · rw [← hnc]; exact ⟨e, own_i⟩
  have hp' : 268 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 290 := by unfold scanning at hs; omega
  have hut : (s.cpu c).l "ut" = (s.cpu c).l "nc" := hl.uMb (by omega)
  by_cases hu : unlPre (s.cpu c)
  · left
    have := (hh c).unlA hu
    rw [hl.uMa (by omega), hut, hnc] at this
    exact ⟨this, own_i⟩
  by_cases ht : transit (s.cpu c)
  · right; left
    rw [view_off_of (Or.inr ht), hut, hnc]
  · right; right
    have hq : sqiLag (s.cpu c) := by
      unfold unlPre unlAt at hu; unfold transit at ht; unfold sqiLag; omega
    have e1 : (view (s.cpu c)).lag = t := by
      have : (view (s.cpu c)).lag = (s.cpu c).l "ut" := by unfold view; simp [hq]
      rw [this, hut, hnc]
    have e2 : (view (s.cpu c)).lagJ = (s.cpu c).l "j" := by unfold view; simp [hq]
    have := hc.th.lagOn c (by rw [e1, ← hnc]; exact h0)
    rw [e1, e2] at this
    exact ⟨e1, this, own_j⟩

/-- A thread in a requeue's hand is its CPU's, asleep or linked. -/
theorem rq_owner {s : Sys n} (h : Inv s) (c : Fin n) {t : Nat} (hr : rqIn t (s.cpu c)) :
    ∃ w : Fin n, w.val + 1 = t ∧ 76 ≤ (s.cpu w).pc := by
  obtain ⟨L, hc, hh⟩ := h.lists
  obtain ⟨_, hw⟩ := rq_hand h hc hh c hr
  rcases hw with ⟨hm, _⟩ | ho | ⟨_, hm, _⟩
  · obtain ⟨w, e, h2, _⟩ := hc.th.member _ _ hm
    exact ⟨w, e, view_ph2 h2⟩
  · obtain ⟨w, e, h4, _⟩ := hc.th.pendSt c (by rw [ho]; exact (rq_hand h hc hh c hr).1)
    rw [ho] at e
    exact ⟨w, e, view_ph2 (by omega)⟩
  · obtain ⟨w, e, h2, _⟩ := hc.th.member _ _ hm
    exact ⟨w, e, view_ph2 h2⟩

/-- At most one requeue has `t` in hand. -/
theorem rq_unique {s : Sys n} (h : Inv s) {c c' : Fin n} {t : Nat} (hr : rqIn t (s.cpu c))
    (hr' : rqIn t (s.cpu c')) : c = c' := by
  obtain ⟨L, hc, hh⟩ := h.lists
  obtain ⟨t0, a⟩ := rq_hand h hc hh c hr
  obtain ⟨_, b⟩ := rq_hand h hc hh c' hr'
  have off_not : ∀ (d : Fin n) q, (view (s.cpu d)).off = t → t ∉ L q := fun d q e => by
    have := hc.th.offNot d q (by rw [e]; exact t0); rwa [e] at this
  rcases a with ⟨ma, oa⟩ | oa | ⟨_, ma, oa⟩ <;> rcases b with ⟨mb, ob⟩ | ob | ⟨_, mb, ob⟩
  · have := hc.ls.disj _ _ _ ma mb; rw [this] at oa; exact h.excl hc oa ob
  · exact absurd ma (off_not c' _ ob)
  · have := hc.ls.disj _ _ _ ma mb; rw [this] at oa; exact h.excl hc oa ob
  · exact absurd mb (off_not c _ oa)
  · refine Classical.byContradiction fun hne => ?_
    have := hc.th.pendU c c' hne (by rw [oa]; exact t0); rw [oa, ob] at this; exact this rfl
  · exact absurd mb (off_not c _ oa)
  · have := hc.ls.disj _ _ _ ma mb; rw [this] at oa; exact h.excl hc oa ob
  · exact absurd ma (off_not c' _ ob)
  · have := hc.ls.disj _ _ _ ma mb; rw [this] at oa; exact h.excl hc oa ob

/-- A sum with at most one term not 0. -/
theorem sum_one {α : Type} (f : α → Nat) (B : Nat) :
    ∀ L : List α, L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a ≠ 0 → f b ≠ 0 → a = b) → (∀ a ∈ L, f a ≤ B) →
      (L.map f).sum ≤ B
  | [], _, _, _ => Nat.zero_le _
  | a :: L, hnd, hu, hb => by
    simp only [List.map_cons, List.sum_cons]
    have hna := (List.nodup_cons.1 hnd).1
    by_cases h0 : f a = 0
    · rw [h0, Nat.zero_add]
      exact sum_one f B L (List.nodup_cons.1 hnd).2 (fun x hx y hy => hu x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy)) (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    · have hz : (L.map f).sum = 0 := sum_map_zero f L (fun x hx => Classical.byContradiction fun hx0 => by
        have := hu a (List.mem_cons.2 (Or.inl rfl)) x (List.mem_cons_of_mem _ hx) h0 hx0
        subst this; exact hna hx)
      rw [hz, Nat.add_zero]; exact hb a (List.mem_cons.2 (Or.inl rfl))

/-- The changes left to a thread's index are at most two, in every
state the invariant admits: one requeue at most has it in hand, and
none while its CPU is before its publication, when its index is 0. -/
theorem chg_le {s : Sys n} (h : Inv s) (t : Nat) : chg t s ≤ KICK_ROUNDS_MAX := by
  have wpre : ∀ c, wPre t (s.cpu c) ≠ 0 → c.val + 1 = t ∧ (s.cpu c).pc ≤ 47 := fun c hw => by
    unfold wPre at hw
    split at hw
    · rename_i hh; rw [h.ids] at hh; exact ⟨hh.1, (cls_one hh.2).2⟩
    · exact absurd rfl hw
  have notboth : ∀ c c', wPre t (s.cpu c) ≠ 0 → ¬ rqIn t (s.cpu c') := fun c c' hw hr => by
    obtain ⟨e, hp⟩ := wpre c hw
    obtain ⟨w, e', hw'⟩ := rq_owner h c' hr
    have : w = c := Fin.ext (by omega)
    subst this; omega
  have hle : ∀ c, hOf t (s.cpu c) ≤ 2 ∧ (s.g "sqi" t ≠ 0 → hOf t (s.cpu c) ≤ 1) := fun c => by
    unfold hOf rqMv
    by_cases hw : wPre t (s.cpu c) = 0
    · rw [hw]; split <;> omega
    · have := notboth c c hw
      simp only [this, ite_false, Nat.add_zero]
      refine ⟨by unfold wPre; split <;> omega, fun hs => ?_⟩
      obtain ⟨e, hp⟩ := wpre c hw
      have := (h.glob c).sqiRun (Or.inl hp)
      rw [h.ids, e] at this; exact absurd this hs
  have huniq : ∀ c c', hOf t (s.cpu c) ≠ 0 → hOf t (s.cpu c') ≠ 0 → c = c' := fun c c' a b => by
    have split_h : ∀ d, hOf t (s.cpu d) ≠ 0 → wPre t (s.cpu d) ≠ 0 ∨ rqIn t (s.cpu d) := fun d hd => by
      unfold hOf rqMv at hd
      by_cases hw : wPre t (s.cpu d) = 0
      · rw [hw] at hd; right; split at hd
        · assumption
        · exact absurd rfl hd
      · exact Or.inl hw
    rcases split_h c a with wa | ra <;> rcases split_h c' b with wb | rb
    · obtain ⟨e, _⟩ := wpre c wa; obtain ⟨e', _⟩ := wpre c' wb; exact Fin.ext (by omega)
    · exact absurd rb (notboth c c' wa)
    · exact absurd ra (notboth c' c wb)
    · exact rq_unique h ra rb
  unfold chg cpuSum KICK_ROUNDS_MAX
  by_cases hs : s.g "sqi" t ≠ 0
  · have := sum_one (fun c => hOf t (s.cpu c)) 1 (List.finRange n) (List.nodup_finRange n)
      (fun a _ b _ => huniq a b) (fun a _ => (hle a).2 hs)
    simp only [hs, ne_eq, not_false_eq_true, ite_true]; omega
  · have := sum_one (fun c => hOf t (s.cpu c)) 2 (List.finRange n) (List.nodup_finRange n)
      (fun a _ b _ => huniq a b) (fun a _ => (hle a).1)
    simp only [hs, ite_false]; omega

/-! ## The rounds of a run -/

instance (t : Nat) (c : Cpu) : Decidable (Clears t c) := by unfold Clears; infer_instance

/-- The rounds the CPU `K` makes as a kick for `t` along a run, until
the first clearing of `t`'s mark (counted no further). -/
def rounds (K : Fin n) (t : Nat) : Sys n → Trace n → Nat
  | _, [] => 0
  | s, x :: σ =>
    if Clears t (s.cpu x.1) then 0
    else (if x.1 = K ∧ (s.cpu x.1).pc = 347 ∧ (s.cpu x.1).l "kt" = t then 1 else 0) +
      rounds K t (step prog s x.1 x.2) σ

/-- The ranking bounds the rounds: from a state with `t`'s mark set,
the rounds of the run until the first clearing are at most `mu`. -/
theorem rounds_ranked (hn : n ≤ NTH) (K : Fin n) (t : Nat) :
    ∀ (σ : Trace n) {s : Sys n}, Reach prog (init n) s → s.g "mark" t ≠ 0 → rounds K t s σ ≤ mu K t s
  | [], _, _, _ => Nat.zero_le _
  | x :: σ, s, hr, hm => by
    unfold rounds
    split
    · exact Nat.zero_le _
    · rename_i hcl
      have hi := inv_reach hn hr
      have h1 := mu_step hi x.1 K x.2 t hm hcl
      have h2 := rounds_ranked hn K t σ (hr.next x.1 x.2) (mark_step hi x.1 x.2 t hm hcl)
      omega

/-- The theorem: a kick goes round at most KICK_ROUNDS_MAX times from
its compare-and-swap of the mark (the CPU `K` at pc 310, for the
thread `kt`) until the first clearing of the thread's mark after it,
whatever every CPU does meanwhile; its later kicks for the same
thread in the same stretch included. -/
theorem kick_rounds {s : Sys n} (hn : n ≤ NTH) (hr : Reach prog (init n) s) (K : Fin n)
    (hK : (s.cpu K).pc = 310) (v : Nat) (σ : Trace n) :
    rounds K ((s.cpu K).l "kt") (step prog s K v) σ ≤ KICK_ROUNDS_MAX := by
  have hi := inv_reach hn hr
  have hkr : (s.cpu K).l "kr" ≠ 0 := (hi.loc K).kR (by omega)
  have hins : prog[(s.cpu K).pc]? = some (.cas "old" (Ref.at "mark" (.var "kt")) (.lit 0) (.var "kr")) := by
    rw [hK, prog_eq]; rfl
  have hs1 := step_at (v := v) hins rfl
  have hm : (step prog s K v).g "mark" ((s.cpu K).l "kt") ≠ 0 := by
    rw [hs1]
    simp only [execInstr]
    rw [ite_app]
    split
    · simp only [Store.set_def, Ref.at_name, Ref.eval_at, Expr.eval, and_self, ite_true]; exact hkr
    · rename_i h0; simpa [Expr.eval, Ref.eval_at] using h0
  have hc1 : ((step prog s K v).cpu K).pc = 311 := by
    rw [hs1]; simp [execInstr, hK]
  have h1 := rounds_ranked hn K _ σ (hr.next K v) hm
  have h2 := chg_le (inv_reach hn (hr.next K v)) ((s.cpu K).l "kt")
  have h3 : stale ((s.cpu K).l "kt") ((step prog s K v).g "sqi" ((s.cpu K).l "kt")) ((step prog s K v).cpu K) = 0 :=
    stale_zero (by rw [hc1]; simp [cls])
  unfold mu at h1
  omega

/-! ## A timeout's kick -/

/-- A kick for `t` in flight on `c`: past its compare-and-swap, not
yet returned. -/
def kickOn (t : Nat) (c : Cpu) : Prop := 311 ≤ c.pc ∧ c.pc ≤ 348 ∧ c.l "kt" = t

instance (t : Nat) (c : Cpu) : Decidable (kickOn t c) := by unfold kickOn; infer_instance

/-- The rounds of the one kick in flight on `K`, to its return. -/
def flightRounds (K : Fin n) (t : Nat) : Sys n → Trace n → Nat
  | _, [] => 0
  | s, x :: σ =>
    if kickOn t (s.cpu K) then
      (if x.1 = K ∧ (s.cpu x.1).pc = 347 ∧ (s.cpu x.1).l "kt" = t then 1 else 0) +
        flightRounds K t (step prog s x.1 x.2) σ
    else 0

/-- The hypothesis a timeout's kick has from another program: while
the kick is in flight its thread begins no new wait. In the kernel
the kick is the callout's function, the wait cancels its callout
before it returns, and `callout_cancel` returns only when no CPU is
at the function (time/callout_thm.lean, `cancel_sync`), so no wait
of the thread begins until the kick has returned. Here the callout's
arm and cancel are prims, and the hypothesis is named, not proved: a
signal's kick does not have it. -/
def CancelSync (K : Fin n) (t : Nat) : Sys n → Trace n → Prop
  | _, [] => True
  | s, x :: σ => (kickOn t (s.cpu K) → ¬ Clears t (s.cpu x.1)) ∧ CancelSync K t (step prog s x.1 x.2) σ

theorem flight_le_rounds (K : Fin n) (t : Nat) :
    ∀ (σ : Trace n) {s : Sys n}, CancelSync K t s σ → flightRounds K t s σ ≤ rounds K t s σ
  | [], _, _ => Nat.le_refl _
  | x :: σ, s, ⟨h1, h2⟩ => by
    unfold flightRounds rounds
    split
    · rename_i hk
      have hcl := h1 hk
      simp only [hcl, ite_false]
      have := flight_le_rounds K t σ h2
      omega
    · exact Nat.zero_le _

/-- The corollary for a timeout's kick: given callout_cancel's
synchrony (`CancelSync`), every round of the kick is before any
clearing of its thread's mark, and the kick goes round at most
KICK_ROUNDS_MAX times from its compare-and-swap to its return. -/
theorem timeout_kick_rounds {s : Sys n} (hn : n ≤ NTH) (hr : Reach prog (init n) s) (K : Fin n)
    (hK : (s.cpu K).pc = 310) (v : Nat) (σ : Trace n)
    (hsync : CancelSync K ((s.cpu K).l "kt") (step prog s K v) σ) :
    flightRounds K ((s.cpu K).l "kt") (step prog s K v) σ ≤ KICK_ROUNDS_MAX :=
  Nat.le_trans (flight_le_rounds K _ σ hsync) (kick_rounds hn hr K hK v σ)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Sleepq.kick_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kick_rounds
/-- info: 'Scheduler.Sleepq.timeout_kick_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms timeout_kick_rounds
/-- info: 'Scheduler.Sleepq.mu_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mu_step
/-- info: 'Scheduler.Sleepq.chg_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chg_le

end Scheduler.Sleepq
