-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_r
import scheduler.whole4_wait

/-!
# scheduler/whole4_live.lean

How long a pass of the scheduler the kernel runs takes (PLAN.md, G8p,
Part 2): scheduler/whole3_live.lean's theorem for scheduler/
whole4.lean's program, the loop whose enqueue reads the thread's level
under the queue's lock, and with it the cost of the default build's
lock-order checker, which runs inside the pass's own acquires and
releases and inside the tenures the pass waits behind.

The pass is ranked on this program's own pcs. Nothing here is read
across scheduler/whole4_r.lean's refinement but four facts of the
wake list's link and where the switch lands (`LinkFacts`): a bound
does not cross a refinement whose stutters are a lock holder's steps.

## What is counted

A CPU `d` in `schedule`, from the remainder's exchange (83) to the
return (298), waits on others in two places, as in whole3_live.lean:
behind the tickets taken before its own at a queue's lock, and on a
link that reads PENDING until its pusher stores it. So the count is
of the steps of the CPU awaited (`Aw`): `d`; or the holder of the
ticket being served while `d`'s is not; or that link's pusher.

Each awaited step costs 1 and what the build attaches to it
(`charge`, by the step's pc alone):

* `adm`, at `d`'s own entry to an acquire (the `preempt_disable` at
  100, 168, 252): the wrapper's class lookup and order check before
  the ticket;
* `rec`, at the successful poll's edge into the section (the branch
  at 43, 103, 171, 255 that finds the ticket served): the wrapper's
  record of the held lock, made by whoever holds the ticket served;
* `drop`, at a release (73, 133, 197, 285): the wrapper's search of
  its record and removal, before the real release;
* `serve`, at the finish's `corelock_serve` of a sleep-queue lock
  (294, one `prim` step of this program): that wrapper's removal.

`Costs` holds the four and `core`, what a served tenure costs those
behind it. The theorem is of every `Costs` with `core` at least the
loop's own longest tenure (`Whole3.CORE`, 53: `owner_work`) and
`serve` no more than `adm + 51` (so that the finish's blocked arm is
not longer than its enqueue): `pass_bounded`. With every charge 0 it
is the plain bound of the model's steps (`schedule_bounded`); with
concurrency/lockorder_cost.lean's constants it is the default
build's (scheduler/whole4_pass.lean).

## The bound

    SCHED_MAX_OF K n = DRAIN_BATCH * TB K n + 11 + LIMIT_MAX + B157 K n

with, for `W = (n - 1) * (core + rec + drop)` the tenures ahead at
one lock,

    LKE = 40 + rec + drop + W        an enqueue's wait and tenure
    LKP = 53 + rec + drop + W        a pick's
    TB  = 19 + adm + LKE             a drained thread
    RB  = 11 + adm + LKP             a round of the pick
    B157 = 125 + 6 adm + LKE + 5 LKP the pick's five rounds, the
                                     switch and the finish

that is DRAIN_BATCH + 6 queue operations, each at most `adm + n *
(core + rec + drop)` with its own tenure counted among the `n`, and
the pass's own steps between them. whole3_live.lean budgeted `n`
tenures ahead of every ticket where at most `n - 1` CPUs can be
ahead (`wait_le`); at 93 steps a tenure in the default build the
difference is no longer small, so this ranking counts `n - 1`.

scheduler/whole4_sim.py runs this ranking, both builds, on random
executions; it was tried there first.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Scheduler.Whole4
open Model

variable {n : Nat} {s : Sys n}

abbrev PENDING : Nat := 65
/-- The program's batch: the loop's test at 89 reads it. -/
abbrev BATCH : Nat := 2
/-- The kernel's batch: what the bound is stated in. -/
abbrev DB : Nat := Scheduler.WakeBatch.DRAIN_BATCH

theorem batch_le : BATCH ≤ DB := by decide

theorem batch_in_prog : prog[89]? = some (.br (.and (.ne (.var "wc") (.sym "THREAD_NONE" 0))
    (.lt (.var "wi") (.sym "DRAIN_BATCH" BATCH))) 138) := by
  rw [prog_eq]; rfl

/-! ## The costs -/

/-- What one build charges: `core`, a served tenure's cost to those
behind it, in its holder's model steps; and the checker's source
steps at an acquire's entry, at the record, at a release's drop and
at the finish's serve. -/
structure Costs where
  core : Nat
  adm : Nat
  record : Nat
  drop : Nat
  serve : Nat

/-- A tenure ahead, whole. -/
def Costs.tenure (K : Costs) : Nat := K.core + K.record + K.drop

/-- What the ranking needs of a build's costs. -/
structure Costs.OK (K : Costs) : Prop where
  core : Whole3.CORE ≤ K.core
  serve : K.serve ≤ K.adm + 51

/-- The tenures ahead at one lock: every other CPU's. -/
def WAIT (K : Costs) (n : Nat) : Nat := (n - 1) * K.tenure
/-- An enqueue's lock: the tenures ahead, the spin's exit, the section
and its record and drop. -/
def LKE (K : Costs) (n : Nat) : Nat := 40 + K.record + K.drop + WAIT K n
/-- The pick's. -/
def LKP (K : Costs) (n : Nat) : Nat := 53 + K.record + K.drop + WAIT K n
/-- `sched_finish`, from ENTRY. -/
def FIN0 (K : Costs) (n : Nat) : Nat := 35 + K.adm + LKE K n
/-- From the pick's end through the switch and the finish. -/
def B207 (K : Costs) (n : Nat) : Nat := 25 + FIN0 K n
/-- One round of the pick. -/
def RB (K : Costs) (n : Nat) : Nat := 11 + K.adm + LKP K n
/-- From the drain's end. -/
def B157 (K : Costs) (n : Nat) : Nat := B207 K n + 5 * RB K n + 10
/-- The pick's limit (Linear PEB-726; scheduler/runqueue3.lean,
`limit`), 142 to 156: seven instructions around a scan of the
lending counts at the levels better than the base, six a level,
`NPRIO - 1` levels at most. Outside every lock. -/
def LIMIT_MAX : Nat := 7 + 6 * (RunQueue3.NPRIO - 1)
/-- From the drain's end: the limit, then the pick. -/
def B142 (K : Costs) (n : Nat) : Nat := LIMIT_MAX + B157 K n
/-- One drained thread. -/
def TB (K : Costs) (n : Nat) : Nat := 19 + K.adm + LKE K n

/-- **The bound**: a whole pass through `schedule` on `n` CPUs, in
steps of the CPUs awaited and the charges on them. -/
def SCHED_MAX_OF (K : Costs) (n : Nat) : Nat := DB * TB K n + 11 + B142 K n

/-! ## The lock -/

/-- A served tenure's cost to those behind it: its holder's steps to
the release, the record if it is still to be made, the drop. -/
def ownerCost (K : Costs) (c : Cpu) : Nat :=
  ownerRank c + (if inSec c.pc then 0 else K.record) + K.drop

/-- What CPU `c` costs a CPU waiting with ticket `tk` at lock `q`
whose owner word reads `o`. -/
def costAhead (K : Costs) (o q tk : Nat) (c : Cpu) : Nat :=
  if inTenure c.pc ∧ lq c = q ∧ ltk c < tk then
    (if ltk c = o then ownerCost K c else K.tenure)
  else 0

/-- The tenures ahead of `c` at its lock. -/
def wait (K : Costs) (s : Sys n) (c : Cpu) : Nat :=
  cpuSum s.cpu (costAhead K (s.g "lk_owner" (lq c)) (lq c) (ltk c))

/-- A ticket's tenure for its holder. -/
def lockPart (K : Costs) (s : Sys n) (c : Cpu) : Nat :=
  if inTenure c.pc then
    (if s.g "lk_owner" (lq c) = ltk c then ownerCost K c
     else SECM c + 6 + K.record + K.drop + wait K s c)
  else 0

theorem lockPart_out {K : Costs} {c : Cpu} (h : ¬ inTenure c.pc) : lockPart K s c = 0 := by
  simp [lockPart, h]

/-- The checker's steps attached to this CPU's next step. -/
def charge (K : Costs) (c : Cpu) : Nat :=
  if c.pc = 40 ∨ c.pc = 100 ∨ c.pc = 168 ∨ c.pc = 252 then K.adm
  else if c.pc = 73 ∨ c.pc = 133 ∨ c.pc = 197 ∨ c.pc = 285 then K.drop
  else if c.pc = 294 then K.serve
  else if (c.pc = 43 ∨ c.pc = 103 ∨ c.pc = 255) ∧ c.l "es" = c.l "ek" then K.record
  else if c.pc = 171 ∧ c.l "ps" = c.l "pk" then K.record
  else 0

theorem sum_map_drop {α : Type} (f f' : α → Nat) (δ : Nat) :
    ∀ (L : List α), (∀ x ∈ L, f' x ≤ f x) → ∀ k ∈ L, f' k + δ ≤ f k →
      (L.map f').sum + δ ≤ (L.map f).sum
  | [], _, _, hk, _ => by simp at hk
  | a :: L, hle, k, hk, hd => by
    have h1 := hle a (List.mem_cons.2 (Or.inl rfl))
    have h2 := sum_map_le f' f L (fun b hb => hle b (List.mem_cons.2 (Or.inr hb)))
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hk with e | e
    · subst e; omega
    · have := sum_map_drop f f' δ L (fun b hb => hle b (List.mem_cons.2 (Or.inr hb))) k e hd
      omega

/-- A sum no term of which grew fell by what one term fell by. -/
theorem cpuSum_drop {cpu cpu' : Fin n → Cpu} {h h' : Cpu → Nat}
    (hle : ∀ c, h' (cpu' c) ≤ h (cpu c)) (k : Fin n) (δ : Nat)
    (hk : h' (cpu' k) + δ ≤ h (cpu k)) : cpuSum cpu' h' + δ ≤ cpuSum cpu h :=
  sum_map_drop (fun c => h (cpu c)) (fun c => h' (cpu' c)) δ (List.finRange n)
    (fun c _ => hle c) k (List.mem_finRange k) hk

theorem sum_map_spare {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (L : List α), (∀ a ∈ L, f a ≤ B) → ∀ k ∈ L, f k = 0 → (L.map f).sum + B ≤ L.length * B
  | [], _, _, hk, _ => by simp at hk
  | a :: L, h, k, hk, hz => by
    have h1 := h a (List.mem_cons.2 (Or.inl rfl))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rcases List.mem_cons.1 hk with e | e
    · subst e
      have := sum_map_le_mul f B L (fun b hb => h b (List.mem_cons.2 (Or.inr hb)))
      omega
    · have := sum_map_spare f B L (fun b hb => h b (List.mem_cons.2 (Or.inr hb))) k e hz
      omega

/-- A sum over the CPUs with one term nothing is within the bound of
the others. -/
theorem cpuSum_spare {cpu : Fin n → Cpu} {h : Cpu → Nat} {B : Nat} (hb : ∀ c, h (cpu c) ≤ B)
    (k : Fin n) (hz : h (cpu k) = 0) : cpuSum cpu h ≤ (n - 1) * B := by
  have := sum_map_spare (fun c => h (cpu c)) B (List.finRange n) (fun c _ => hb c) k
    (List.mem_finRange k) hz
  rw [List.length_finRange] at this
  have hn : 0 < n := Fin.pos k
  have e : n * B = (n - 1) * B + B := by
    have : n = (n - 1) + 1 := by omega
    rw [this, Nat.succ_mul]; simp
  unfold cpuSum; omega

variable {K : Costs}

theorem ownerCost_le (hK : K.OK) (hr : Reach prog (init n) s) {k : Fin n} {q : Nat}
    (held : HoldsTicket (s.cpu k) q (s.g "lk_owner" q)) : ownerCost K (s.cpu k) ≤ K.tenure := by
  have := (owner_work 0 hr held).2.1
  have := hK.core
  unfold ownerCost Costs.tenure
  split <;> omega

theorem costAhead_le (hK : K.OK) (hr : Reach prog (init n) s) (q tk : Nat) (j : Fin n) :
    costAhead K (s.g "lk_owner" q) q tk (s.cpu j) ≤ K.tenure := by
  unfold costAhead
  split
  · rename_i h
    split
    · rename_i ho
      exact ownerCost_le hK hr (holds_tenure.2 ⟨h.1, h.2.1, ho⟩)
    · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- At most every other CPU is ahead. -/
theorem wait_le (hK : K.OK) (hr : Reach prog (init n) s) (d : Fin n) :
    wait K s (s.cpu d) ≤ WAIT K n := by
  unfold wait WAIT
  refine cpuSum_spare (fun j => costAhead_le hK hr _ _ j) d ?_
  simp [costAhead]

/-- A step of `k` that is not a release, from a tenure being served:
the tenure's cost falls by the step and its charge. -/
private def secStays : List Nat := [73, 133, 197, 285]

private theorem sec_tbl : allPcs prog 299 (fun p => !decide (inSec p) || secStays.contains p)
    (fun p i => i.plain && (i.succs p).all (fun q => decide (inSec q))) = true := by
  decide +kernel

theorem charge_poll {c : Cpu} (ht : inTenure c.pc) (hs : ¬ inSec c.pc) :
    charge K c = if ((c.pc = 43 ∨ c.pc = 103 ∨ c.pc = 255) ∧ c.l "es" = c.l "ek") ∨
      (c.pc = 171 ∧ c.l "ps" = c.l "pk") then K.record else 0 := by
  unfold inTenure at ht; unfold inSec at hs
  unfold charge
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h1 : (c.pc = 43 ∨ c.pc = 103 ∨ c.pc = 255) ∧ c.l "es" = c.l "ek"
  · simp [h1]
  · by_cases h2 : c.pc = 171 ∧ c.l "ps" = c.l "pk"
    · have : ¬ (c.pc = 43 ∨ c.pc = 103 ∨ c.pc = 255) := by omega
      simp [h2, this]
    · simp [h1, h2]

theorem charge_sec {c : Cpu} (hs : inSec c.pc)
    (hnr : c.pc ≠ 73 ∧ c.pc ≠ 133 ∧ c.pc ≠ 197 ∧ c.pc ≠ 285) : charge K c = 0 := by
  unfold inSec at hs
  unfold charge
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem served_step (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) {q : Nat}
    (held : HoldsTicket (s.cpu k) q (s.g "lk_owner" q))
    (hnr : (s.cpu k).pc ≠ 73 ∧ (s.cpu k).pc ≠ 133 ∧ (s.cpu k).pc ≠ 197 ∧ (s.cpu k).pc ≠ 285) :
    HoldsTicket ((step prog s k v).cpu k) q ((step prog s k v).g "lk_owner" q) ∧
    ownerCost K ((step prog s k v).cpu k) + 1 + charge K (s.cpu k) ≤ ownerCost K (s.cpu k) := by
  have hown := owner_keep (s := s) k v q hnr
  have hkeep := keep_issued k k v q _ (tickets_safe hr) held (Nat.le_of_eq hown)
  have hdec := (owner_work v hr held).2.2
  have ht := (holds_tenure.1 held).1
  refine ⟨by rw [hown]; exact hkeep, ?_⟩
  unfold ownerCost
  by_cases hs : inSec (s.cpu k).pc
  · have hlt : (s.cpu k).pc < 299 := by unfold inSec at hs; omega
    obtain ⟨i, hi, chk⟩ := allPcs_get sec_tbl hlt (by
      simp [hs, secStays]; omega)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
    have hs' := chk.2 _ (step_pc_succs (v := v) hi chk.1)
    rw [charge_sec hs hnr]
    simp only [hs, hs', ite_true]
    omega
  · rw [charge_poll ht hs]
    by_cases hc : ((s.cpu k).pc = 43 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 255) ∧
        (s.cpu k).l "es" = (s.cpu k).l "ek" ∨ ((s.cpu k).pc = 171 ∧
        (s.cpu k).l "ps" = (s.cpu k).l "pk")
    · have hs' : inSec ((step prog s k v).cpu k).pc := by
        rcases hc with ⟨hp | hp | hp, he⟩ | ⟨hp, he⟩
        all_goals
          step_simp hp prog_eq with [progL]
          simp [inSec, upd_same, he]
      simp only [hc, hs, hs', ite_true, ite_false]
      omega
    · simp only [hc, hs, ite_false]
      split <;> omega

/-! ## The link -/

/-- Steps for a drainer whose thread's link is written to pass the
test for PENDING. -/
def pnotice (c : Cpu) : Nat :=
  if c.pc = 90 then 2 else if c.pc = 92 then 3
  else if c.pc = 91 then (if c.l "wn" = PENDING then 4 else 1)
  else (if c.l "wn" = PENDING then 5 else 2)

/-- The wait on a link: one step of its pusher while it reads PENDING. -/
def pn (g : Store) (c : Cpu) : Nat :=
  if 90 ≤ c.pc ∧ c.pc ≤ 93 then (if g "wnext" (c.l "wc") = PENDING then 6 else pnotice c) else 0

theorem pnotice_le (c : Cpu) : pnotice c ≤ 5 := by
  unfold pnotice; (repeat' split) <;> omega

theorem pn_out {g : Store} {c : Cpu} (h : ¬ (90 ≤ c.pc ∧ c.pc ≤ 93)) : pn g c = 0 := by
  simp only [pn, h, ite_false]

/-- Exchanged `τ` onto a wake list, its link not yet written. -/
def linking (c : Cpu) (τ : Nat) : Prop := c.l "t" = τ ∧ c.pc = 79

/-- What the ranking reads across the refinement: Whole3's wake-list
invariant at this program's pcs, and where the switch lands. -/
structure LinkFacts (c : Sys n) : Prop where
  /-- A thread about to be pushed is on no drainer's chain. -/
  fresh : ∀ d k, 90 ≤ (c.cpu d).pc → (c.cpu d).pc ≤ 93 → (c.cpu k).pc = 77 →
    (c.cpu d).l "wc" ≠ (c.cpu k).l "t"
  /-- What a pusher is about to store is a thread or none. -/
  wp : ∀ k, (c.cpu k).pc = 79 → (c.cpu k).l "wp" ≠ PENDING
  /-- A link just read is PENDING or is the word. -/
  wn : ∀ d, ((c.cpu d).pc = 91 ∨ (c.cpu d).pc = 93) →
    (c.cpu d).l "wn" = PENDING ∨ c.g "wnext" ((c.cpu d).l "wc") = (c.cpu d).l "wn"
  /-- A PENDING link on a drainer's chain has its pusher. -/
  linker : ∀ d, 90 ≤ (c.cpu d).pc → (c.cpu d).pc ≤ 93 →
    c.g "wnext" ((c.cpu d).l "wc") = PENDING → ∃ k, linking (c.cpu k) ((c.cpu d).l "wc")
  /-- The thread switched to resumes at ENTRY. -/
  land : ∀ k v, (c.cpu k).pc = 231 → ((step prog c k v).cpu k).pc = 232

private def PhiAt (p : Nat) : Prop :=
    (90 ≤ p ∧ p ≤ 93 → 77 ≤ phi p ∧ phi p ≤ 80 ∧ phi p = p - 13) ∧
    (p = 77 → phi p = 64) ∧ (p = 79 → phi p = 66) ∧
    (phi p = 66 → p = 79) ∧ (phi p = 193 → p = 232)

private instance (p : Nat) : Decidable (PhiAt p) := by unfold PhiAt; infer_instance

private theorem phi_at_tbl : ∀ p : Fin 299, PhiAt p.val := by decide +kernel

private theorem phi_at (p : Nat) : PhiAt p := by
  by_cases h : p < 299
  · exact phi_at_tbl ⟨p, h⟩
  · have e : phi p = p - 50 := phi_big (by omega)
    unfold PhiAt; rw [e]; omega

theorem link_reach {c : Sys n} (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) c) :
    LinkFacts c := by
  obtain ⟨a, ha, he⟩ := refines hr
  obtain ⟨Q, L, hG⟩ := Whole3.good_reach hn ha
  have hw : a.g "wnext" = c.g "wnext" := word_eq he "wnext" (by decide)
  have hwc : ∀ d, (a.cpu d).l "wc" = (c.cpu d).l "wc" := fun d => local_eq he d "wc" (by decide)
  have ht : ∀ d, (a.cpu d).l "t" = (c.cpu d).l "t" := fun d => local_eq he d "t" (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d k h1 h2 hk e
    have hpd := (phi_at (c.cpu d).pc).1 ⟨h1, h2⟩
    have hmem : (a.cpu d).l "wc" ∈ L.LD d :=
      hG.jw.wc_mem d (by rw [pc_eq he d]; omega)
    have hf := (hG.fw.2 k (Or.inl (by rw [pc_eq he k]; exact (phi_at _).2.1 hk))).2.2
    exact hf (Or.inr ⟨d, by rw [ht k, ← e, ← hwc d]; exact hmem⟩)
  · intro k hk
    have := ((hG.jw.cpu k).lnk (by rw [pc_eq he k]; exact (phi_at _).2.2.1 hk)).2
    rw [local_eq he k "wp" (by decide)] at this
    intro e; simp only [PENDING] at e; omega
  · intro d hd
    have hpd : (a.cpu d).pc = 78 ∨ (a.cpu d).pc = 80 := by
      rw [pc_eq he d]
      rcases hd with h | h
      · exact Or.inl (by have := (phi_at (c.cpu d).pc).1 (by omega); omega)
      · exact Or.inr (by have := (phi_at (c.cpu d).pc).1 (by omega); omega)
    have := (hG.jw.cpu d).wnR hpd
    rwa [local_eq he d "wn" (by decide), hw, hwc d] at this
  · intro d h1 h2 hm
    have hpd := (phi_at (c.cpu d).pc).1 ⟨h1, h2⟩
    have hmem : (a.cpu d).l "wc" ∈ L.LD d :=
      hG.jw.wc_mem d (by rw [pc_eq he d]; omega)
    obtain ⟨b, hb⟩ := (hG.jw.chD d).succ_of_mem hmem
    rcases hb with ⟨hne, -⟩ | ⟨-, k, hk, -⟩
    · rw [hw, hwc d] at hne; exact absurd hm hne
    · refine ⟨k, ?_, ?_⟩
      · rw [← ht k, ← hwc d]; exact hk.1
      · have := hk.2; rw [pc_eq he k] at this; exact (phi_at _).2.2.2.1 this
  · intro k v hp
    have h3 : (a.cpu k).pc = 192 := by rw [pc_eq he k, hp]; rfl
    have hl := hG.land k v h3
    have he' := switch_refines he k v hp
    rw [pc_eq he' k] at hl
    exact (phi_at _).2.2.2.2 hl

/-- The link word: written by the push only. -/
private def writesLink : List Nat := [77, 79]

private theorem link_tbl : allPcs prog 299 writesLink.contains
    (fun _ i => i.keepsW "wnext") = true := by decide +kernel

theorem wnext_step (k : Fin n) (v : Nat) (x : Nat) :
    (step prog s k v).g "wnext" x =
      if (s.cpu k).pc = 77 ∧ x = (s.cpu k).l "t" then PENDING
      else if (s.cpu k).pc = 79 ∧ x = (s.cpu k).l "t" then (s.cpu k).l "wp"
      else s.g "wnext" x := by
  by_cases hlt : (s.cpu k).pc < 299
  · by_cases h77 : (s.cpu k).pc = 77
    · step_simp h77 prog_eq with [progL]
      simp only [h77, Store.set_def, true_and]
      by_cases e : x = (s.cpu k).l "t" <;> simp [e]
    · by_cases h79 : (s.cpu k).pc = 79
      · step_simp h79 prog_eq with [progL]
        simp only [h79, Store.set_def, true_and]
        by_cases e : x = (s.cpu k).l "t" <;> simp [e]
      · obtain ⟨i, hi, chk⟩ := allPcs_get link_tbl hlt (by simp [writesLink, h77, h79])
        simp only [h77, h79, false_and, ite_false]
        exact step_keepsW (fun i' hi' => by cases hi.symm.trans hi'; exact chk) x
  · have off : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none off]
    simp only [show ¬ (s.cpu k).pc = 77 from by omega, show ¬ (s.cpu k).pc = 79 from by omega,
      false_and, ite_false]

/-- The link `d` waits on: another CPU's step leaves it written if it
was, and its pusher's step writes it. -/
theorem pn_other (hL : LinkFacts s) (d k : Fin n) (v : Nat) :
    pn (step prog s k v).g (s.cpu d) ≤ pn s.g (s.cpu d) ∧
    ((90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93) → s.g "wnext" ((s.cpu d).l "wc") = PENDING →
      linking (s.cpu k) ((s.cpu d).l "wc") →
      pn (step prog s k v).g (s.cpu d) < pn s.g (s.cpu d)) := by
  by_cases hr : 90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93
  · have hpn := pnotice_le (s.cpu d)
    have hP : PENDING = 65 := rfl
    simp only [pn, hr, and_self, ite_true]
    rw [wnext_step k v]
    by_cases h77 : (s.cpu k).pc = 77 ∧ (s.cpu d).l "wc" = (s.cpu k).l "t"
    · exact absurd h77.2 (hL.fresh d k hr.1 hr.2 h77.1)
    · by_cases h79 : (s.cpu k).pc = 79 ∧ (s.cpu d).l "wc" = (s.cpu k).l "t"
      · have hw := hL.wp k h79.1
        rw [ite_eq_right h77, ite_eq_left h79, ite_eq_right hw]
        refine ⟨by split <;> omega, fun _ hm _ => ?_⟩
        rw [ite_eq_left hm]; omega
      · rw [ite_eq_right h77, ite_eq_right h79]
        exact ⟨Nat.le_refl _, fun _ _ hl => absurd ⟨hl.2, hl.1.symm⟩ h79⟩
  · simp only [pn, hr, ite_false]
    exact ⟨Nat.le_refl _, fun h => h.elim⟩

/-! ## The measure -/

/-- What `c` has left to do itself, every wait ahead of it budgeted at
its worst. The drain's trips are counted by the batch. -/
def rest (K : Costs) (n : Nat) (c : Cpu) : Nat :=
  if c.pc ≤ 88 then DB * TB K n + (94 - c.pc) + B142 K n
  else if c.pc = 89 then (BATCH - c.l "wi") * TB K n + 5 + B142 K n
  else if c.pc ≤ 93 then (BATCH - c.l "wi" - 1) * TB K n + (17 + K.adm + LKE K n) + B142 K n
  else if c.pc ≤ 100 then
    (BATCH - c.l "wi" - 1) * TB K n + ((100 - c.pc) + 11 + K.adm + LKE K n) + B142 K n
  else if c.pc = 101 then (BATCH - c.l "wi" - 1) * TB K n + (10 + LKE K n) + B142 K n
  else if c.pc ≤ 134 then (BATCH - c.l "wi" - 1) * TB K n + 9 + B142 K n
  else if c.pc ≤ 136 then (BATCH - c.l "wi" - 1) * TB K n + (143 - c.pc) + B142 K n
  else if c.pc = 137 then (BATCH - c.l "wi") * TB K n + 6 + B142 K n
  else if c.pc ≤ 141 then (142 - c.pc) + B142 K n
  else if c.pc ≤ 145 then (150 - c.pc) + 17 + B157 K n
  else if c.pc = 146 then 6 * (3 - c.l "lsq") + 3 + B157 K n
  else if c.pc = 147 then 6 * (3 - c.l "lsq") + 2 + B157 K n
  else if c.pc = 148 then 6 * (3 - c.l "lsq") + 1 + B157 K n
  else if c.pc = 149 then 6 * (3 - c.l "lsq") + B157 K n
  else if c.pc = 150 then 3 + B157 K n
  else if c.pc = 151 then 2 + B157 K n
  else if c.pc = 152 then 6 * (3 - (c.l "lsq" + 1)) + 6 + B157 K n
  else if c.pc = 153 then 6 * (3 - (c.l "lsq" + 1)) + 5 + B157 K n
  else if c.pc = 154 then 6 * (3 - c.l "lsq") + 4 + B157 K n
  else if c.pc = 155 then 2 + B157 K n
  else if c.pc = 156 then 1 + B157 K n
  else if c.pc ≤ 165 then B207 K n + 5 * RB K n + 1 + (166 - c.pc)
  else if c.pc = 166 then B207 K n + (c.l "lim" - c.l "rnd") * RB K n + 1
  else if c.pc = 167 then B207 K n + (c.l "lim" - c.l "rnd" - 1) * RB K n + RB K n
  else if c.pc = 168 then
    B207 K n + (c.l "lim" - c.l "rnd" - 1) * RB K n + (10 + K.adm + LKP K n)
  else if c.pc = 169 then B207 K n + (c.l "lim" - c.l "rnd" - 1) * RB K n + (9 + LKP K n)
  else if c.pc ≤ 198 then B207 K n + (c.l "lim" - c.l "rnd" - 1) * RB K n + 8
  else if c.pc ≤ 200 then B207 K n + (c.l "lim" - c.l "rnd" - 1) * RB K n + (206 - c.pc)
  else if c.pc = 201 then B207 K n + (c.l "lim" - c.l "rnd") * RB K n + 5
  else if c.pc = 202 then B207 K n + (c.l "lim" - c.l "rnd") * RB K n + 4
  else if c.pc = 203 then B207 K n + (c.l "lim" - c.l "rnd") * RB K n + 3
  else if c.pc = 204 then B207 K n + (c.l "lim" - c.l "rnd") * RB K n + 4
  else if c.pc = 205 then B207 K n + (c.l "lim" - c.l "rnd") * RB K n + 3
  else if c.pc = 206 then B207 K n + (c.l "lim" - c.l "rnd") * RB K n + 2
  else if c.pc ≤ 231 then (232 - c.pc) + FIN0 K n
  else if c.pc ≤ 252 then (252 - c.pc) + (15 + K.adm + LKE K n)
  else if c.pc = 253 then 14 + LKE K n
  else if c.pc ≤ 286 then 13
  else if 288 ≤ c.pc ∧ c.pc ≤ 294 then (299 - c.pc) + K.serve
  else 299 - c.pc

/-- The ranking of `d`'s pass through `schedule`. -/
def mu (K : Costs) (s : Sys n) (d : Fin n) : Nat :=
  rest K n (s.cpu d) + pn s.g (s.cpu d) + lockPart K s (s.cpu d)

/-- In `schedule`, past the test's arrivals. -/
def inSched (p : Nat) : Prop := 83 ≤ p ∧ p ≤ 298

/-- The pick's round count is at most five, and inside a trip the
batch is not spent: what the locals hold. -/
def LocalInv (c : Cpu) : Prop :=
  ((158 ≤ c.pc ∧ c.pc ≤ 160) → c.l "nc" ≤ 4) ∧
  ((c.pc = 159 ∨ (161 ≤ c.pc ∧ c.pc ≤ 206)) → c.l "lim" ≤ 5) ∧
  ((90 ≤ c.pc ∧ c.pc ≤ 136) → c.l "wi" < BATCH) ∧
  ((147 ≤ c.pc ∧ c.pc ≤ 149) → c.l "lsq" < c.l "lbs")

/-- The CPU `d` is waiting on: the holder of the ticket being served
while `d`'s is not; the pusher of the thread whose link `d` reads as
PENDING; otherwise `d` itself. -/
def Aw (d : Fin n) (s : Sys n) (k : Fin n) : Prop :=
  if inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) then
    HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d)))
  else if (90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93) ∧
      s.g "wnext" ((s.cpu d).l "wc") = PENDING then
    linking (s.cpu k) ((s.cpu d).l "wc")
  else k = d

/-! ## A step of another CPU -/

/-- Another CPU's step at the lock `d` holds a ticket of: `d`'s part
does not grow, and falls by the step and its charge if the CPU is the
one `d` waits on. -/
theorem lockPart_other (hK : K.OK) (hr : Reach prog (init n) s) (d k : Fin n) (hkd : k ≠ d)
    (v : Nat) :
    lockPart K (step prog s k v) (s.cpu d) ≤ lockPart K s (s.cpu d) ∧
    (inTenure (s.cpu d).pc → s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) →
      HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) →
      lockPart K (step prog s k v) (s.cpu d) + 1 + charge K (s.cpu k) ≤
        lockPart K s (s.cpu d)) := by
  by_cases hnt : ¬ inTenure (s.cpu d).pc
  · rw [lockPart_out hnt, lockPart_out hnt]; exact ⟨Nat.le_refl _, fun h => absurd h hnt⟩
  have ht : inTenure (s.cpu d).pc := Decidable.not_not.1 hnt
  have hd := holds_self ht
  have hr' := hr.next k v
  have hother : ∀ j, j ≠ k → (step prog s k v).cpu j = s.cpu j :=
    fun j hj => step_cpu_other prog s k j v hj
  have hd' : HoldsTicket ((step prog s k v).cpu d) (lq (s.cpu d)) (ltk (s.cpu d)) := by
    rw [hother d (Ne.symm hkd)]; exact hd
  by_cases hs : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d)
  · -- served: no other CPU moves the owner word
    have hown := served_owner_stable v hkd hr (hs ▸ hd)
    simp only [lockPart, ht, hs, hown, ite_true, ite_false]
    exact ⟨Nat.le_refl _, fun _ h => absurd rfl h⟩
  · have hb := held_bounds hr hd
    by_cases hrel : (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 197 ∨
        (s.cpu k).pc = 285
    · -- a release
      have hsk : inSec (s.cpu k).pc := by unfold inSec; omega
      have htk : inTenure (s.cpu k).pc := by unfold inTenure; omega
      have hk := holds_self htk
      have hksv := section_served hr k hsk
      have hk' : ¬ inTenure ((step prog s k v).cpu k).pc := by
        rcases hrel with hp | hp | hp | hp
        all_goals
          step_simp hp prog_eq with [progL]
          simp [inTenure, upd_same]
      have hch : charge K (s.cpu k) = K.drop := by
        unfold charge
        rw [ite_eq_right (by omega), ite_eq_left hrel]
      have hown := owner_release (s := s) k v (lq (s.cpu d)) hrel
      by_cases hq : lq (s.cpu d) = lq (s.cpu k)
      · -- at `d`'s lock: `k` held the ticket served
        rw [ite_eq_left hq] at hown
        have hk0 : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d)) := by rw [hq]; exact hksv
        have hkc : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
            (s.cpu k) = ownerCost K (s.cpu k) := by
          unfold costAhead
          rw [ite_eq_left ⟨htk, hq.symm, by omega⟩, ite_eq_left hk0]
        have hpos := (owner_work v hr (hq ▸ hksv ▸ hk : HoldsTicket (s.cpu k) (lq (s.cpu d))
          (s.g "lk_owner" (lq (s.cpu d))))).1
        have hkcost : 1 + K.drop ≤ ownerCost K (s.cpu k) := by
          unfold ownerCost; simp only [hsk, ite_true]; omega
        have hge := cpuSum_ge s.cpu
          (costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))) k
        rw [hkc] at hge
        by_cases ht' : s.g "lk_owner" (lq (s.cpu d)) + 1 = ltk (s.cpu d)
        · -- `d`'s turn
          have hnsd : ¬ inSec (s.cpu d).pc := fun h => hs (section_served hr d h).symm
          have hpl := ownerRank_poll_le ht hnsd
          have e : (step prog s k v).g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) :=
            hown.trans ht'
          simp only [lockPart, ht, hs, e, ite_true, ite_false]
          unfold wait
          unfold ownerCost
          simp only [hnsd, ite_false]
          rw [hch]
          constructor <;> intros <;> omega
        · -- still behind: `k`'s tenure is gone, the next is at most a tenure
          have e : (step prog s k v).g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) := by
            rw [hown]; exact ht'
          have X : wait K (step prog s k v) (s.cpu d) + (1 + K.drop) ≤ wait K s (s.cpu d) := by
            unfold wait
            rw [hown]
            refine cpuSum_drop (fun j => ?_) k (1 + K.drop) ?_
            · by_cases hj : j = k
              · subst hj
                unfold costAhead
                rw [ite_eq_right (fun h => hk' h.1)]; exact Nat.zero_le _
              · rw [hother j hj]
                unfold costAhead
                by_cases ha : inTenure (s.cpu j).pc ∧ lq (s.cpu j) = lq (s.cpu d) ∧
                    ltk (s.cpu j) < ltk (s.cpu d)
                · have hjo : ltk (s.cpu j) ≠ s.g "lk_owner" (lq (s.cpu d)) := fun e' =>
                    hj (holders_distinct hr (holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩)
                      (holds_tenure.2 ⟨htk, hq.symm, hk0⟩))
                  rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hjo]
                  split
                  · rename_i e'
                    have hj' : HoldsTicket ((step prog s k v).cpu j) (lq (s.cpu d))
                        ((step prog s k v).g "lk_owner" (lq (s.cpu d))) := by
                      rw [hother j hj, hown]; exact holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩
                    have := ownerCost_le hK hr' hj'
                    rwa [hother j hj] at this
                  · exact Nat.le_refl _
                · rw [ite_eq_right ha, ite_eq_right ha]; exact Nat.le_refl _
            · unfold costAhead
              rw [ite_eq_right (fun h => hk' h.1)]
              have : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                  (s.cpu k) = ownerCost K (s.cpu k) := hkc
              unfold costAhead at this
              rw [this]; omega
          simp only [lockPart, ht, hs, e, ite_false, ite_true]
          rw [hch]
          constructor <;> intros <;> omega
      · -- at another lock: nothing of `d`'s moves
        rw [ite_eq_right hq] at hown
        have e : (step prog s k v).g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) := by
          rw [hown]; exact hs
        have X : wait K (step prog s k v) (s.cpu d) ≤ wait K s (s.cpu d) := by
          unfold wait
          rw [hown]
          refine cpuSum_mono (fun j => ?_)
          by_cases hj : j = k
          · subst hj
            unfold costAhead
            rw [ite_eq_right (fun h => hk' h.1)]; exact Nat.zero_le _
          · rw [hother j hj]; exact Nat.le_refl _
        simp only [lockPart, ht, hs, e, ite_false, ite_true]
        refine ⟨by omega, fun _ _ h => ?_⟩
        exact absurd ((holds_tenure.1 h).2.1) (fun e' => hq e'.symm)
    · -- no release: the owner word stands
      have hnr : (s.cpu k).pc ≠ 73 ∧ (s.cpu k).pc ≠ 133 ∧ (s.cpu k).pc ≠ 197 ∧
          (s.cpu k).pc ≠ 285 := by omega
      have hown := owner_keep (s := s) k v (lq (s.cpu d)) hnr
      have e : (step prog s k v).g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) := by
        rw [hown]; exact hs
      -- `k`'s own term
      have hterm : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
            ((step prog s k v).cpu k) ≤
          costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d)) (s.cpu k) ∧
          (HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) →
            costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                ((step prog s k v).cpu k) + (1 + charge K (s.cpu k)) ≤
              costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                (s.cpu k)) := by
        by_cases hkt : inTenure (s.cpu k).pc
        · have hk := holds_self hkt
          have hkb := held_bounds hr hk
          have hkown := owner_keep (s := s) k v (lq (s.cpu k)) hnr
          have hk' := keep_issued k k v _ _ (tickets_safe hr) hk
            (by rw [hkown]; exact hkb.1)
          obtain ⟨hkt', hq', htk'⟩ := holds_tenure.1 hk'
          by_cases ha : lq (s.cpu k) = lq (s.cpu d) ∧ ltk (s.cpu k) < ltk (s.cpu d)
          · have e1 : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                (s.cpu k) = (if ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d)) then
                  ownerCost K (s.cpu k) else K.tenure) := by
              unfold costAhead; exact ite_eq_left ⟨hkt, ha⟩
            have e2 : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                ((step prog s k v).cpu k) = (if ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d)) then
                  ownerCost K ((step prog s k v).cpu k) else K.tenure) := by
              unfold costAhead
              rw [ite_eq_left ⟨hkt', by rw [hq']; exact ha.1, by rw [htk']; exact ha.2⟩, htk']
            rw [e1, e2]
            by_cases ho : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d))
            · rw [ite_eq_left ho, ite_eq_left ho]
              have hsv : HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) :=
                holds_tenure.2 ⟨hkt, ha.1, ho⟩
              have := (served_step (K := K) hr k v hsv hnr).2
              exact ⟨by omega, fun _ => by omega⟩
            · rw [ite_eq_right ho, ite_eq_right ho]
              exact ⟨Nat.le_refl _, fun h => absurd (holds_tenure.1 h).2.2 ho⟩
          · have e1 : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                (s.cpu k) = 0 := by
              unfold costAhead; exact ite_eq_right (fun h => ha h.2)
            have e2 : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                ((step prog s k v).cpu k) = 0 := by
              unfold costAhead
              exact ite_eq_right (fun h => ha ⟨by rw [← hq']; exact h.2.1, by
                rw [← htk']; exact h.2.2⟩)
            rw [e1, e2]
            exact ⟨Nat.le_refl _, fun h => absurd ⟨(holds_tenure.1 h).2.1, by
              have := (holds_tenure.1 h).2.2; have := hb.1; omega⟩ ha⟩
        · -- outside a tenure: a ticket taken now is behind `d`'s
          refine ⟨?_, fun h => absurd (holds_tenure.1 h).1 hkt⟩
          have hz : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
              ((step prog s k v).cpu k) = 0 := by
            unfold costAhead
            refine ite_eq_right (fun h => ?_)
            have hk' := holds_tenure.2 ⟨h.1, h.2.1, rfl⟩
            have hkb' := held_bounds hr' hk'
            have hlo : s.g "lk_owner" (lq (s.cpu d)) ≤ ltk ((step prog s k v).cpu k) := by
              have := hkb'.1; rw [hown] at this; exact this
            obtain ⟨j, hj⟩ := tickets_covered hr _ _ hlo (by omega)
            have hjk : j ≠ k := fun e' => hkt (by rw [← e']; exact (holds_tenure.1 hj).1)
            have hj' : HoldsTicket ((step prog s k v).cpu j) (lq (s.cpu d))
                (ltk ((step prog s k v).cpu k)) := by rw [hother j hjk]; exact hj
            exact hjk (holders_distinct hr' hj' hk')
          rw [hz]; exact Nat.zero_le _
      have X : wait K (step prog s k v) (s.cpu d) ≤ wait K s (s.cpu d) ∧
          (HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) →
            wait K (step prog s k v) (s.cpu d) + (1 + charge K (s.cpu k)) ≤
              wait K s (s.cpu d)) := by
        unfold wait
        rw [hown]
        have hle : ∀ j, costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d))
            (ltk (s.cpu d)) ((step prog s k v).cpu j) ≤
            costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
              (s.cpu j) := fun j => by
          by_cases hj : j = k
          · subst hj; exact hterm.1
          · rw [hother j hj]; exact Nat.le_refl _
        exact ⟨cpuSum_mono hle, fun h => cpuSum_drop hle k _ (hterm.2 h)⟩
      simp only [lockPart, ht, hs, e, ite_false, ite_true]
      exact ⟨by omega, fun _ _ h => by have := X.2 h; omega⟩

/-- No step of another CPU raises `d`'s ranking, and a step of the CPU
`d` is waiting on lowers it by the step and its charge. -/
theorem mu_other (hK : K.OK) (hr : Reach prog (init n) s) (hL : LinkFacts s) (d k : Fin n)
    (hkd : k ≠ d) (v : Nat) :
    mu K (step prog s k v) d ≤ mu K s d ∧
    (Aw d s k → mu K (step prog s k v) d + 1 + charge K (s.cpu k) ≤ mu K s d) := by
  have hc : (step prog s k v).cpu d = s.cpu d := step_cpu_other prog s k d v (Ne.symm hkd)
  unfold mu
  rw [hc]
  have h1 := lockPart_other hK hr d k hkd v
  have h2 := pn_other hL d k v
  refine ⟨by omega, fun ha => ?_⟩
  unfold Aw at ha
  split at ha
  · rename_i c1
    have := h1.2 c1.1 c1.2 ha
    omega
  · split at ha
    · rename_i c1 c2
      have := h2.2 c2.1 c2.2 ha
      have hch : charge K (s.cpu k) = 0 := by
        have hp := ha.2
        unfold charge
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      omega
    · exact absurd ha hkd

/-! ## Its own steps -/

theorem mul_pred (a R : Nat) (h : 0 < a) : a * R = (a - 1) * R + R := by
  cases a with
  | zero => omega
  | succ b => simp [Nat.succ_mul]

/-- One step of `d` outside a tenure and not a ticket's fetch: it
lowers `rest + pn` by the step and its charge, or `d` is waiting on a
link and it leaves them as they were. -/
def NStep (K : Costs) (s : Sys n) (d : Fin n) (v : Nat) : Prop :=
  inSched ((step prog s d v).cpu d).pc →
  LocalInv ((step prog s d v).cpu d) ∧ ¬ inTenure ((step prog s d v).cpu d).pc ∧
  (rest K n ((step prog s d v).cpu d) + pn (step prog s d v).g ((step prog s d v).cpu d) + 1 +
      charge K (s.cpu d) ≤ rest K n (s.cpu d) + pn s.g (s.cpu d) ∨
   (rest K n ((step prog s d v).cpu d) + pn (step prog s d v).g ((step prog s d v).cpu d) =
      rest K n (s.cpu d) + pn s.g (s.cpu d) ∧
    (90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93) ∧ s.g "wnext" ((s.cpu d).l "wc") = PENDING))

set_option hygiene false in
/-- A step that lowers the ranking. -/
macro "n4_k " hp:ident : tactic =>
  `(tactic| (have hl := hloc
             simp [LocalInv, $hp:ident] at hl
             step_simp $hp prog_eq with [progL]
             intro _
             refine ⟨?_, ?_, Or.inl ?_⟩
             · first
                 | (simp [LocalInv, upd_apply, *]; done)
                 | (simp [LocalInv, upd_apply, *]; omega)
             · simp [inTenure, upd_apply, *]
             · first
                 | (simp [rest, pn, pnotice, charge, PENDING, BATCH, $hp:ident, upd_apply, *]
                    done)
                 | (simp [rest, pn, pnotice, charge, PENDING, BATCH, $hp:ident, upd_apply, *]
                    omega)))

set_option hygiene false in
/-- The same, leaving the arithmetic. -/
macro "n4_s " hp:ident : tactic =>
  `(tactic| (have hl := hloc
             simp [LocalInv, $hp:ident] at hl
             step_simp $hp prog_eq with [progL]
             intro _
             refine ⟨?_, ?_, Or.inl ?_⟩
             · first
                 | (simp [LocalInv, upd_apply, *]; done)
                 | (simp [LocalInv, upd_apply, *]; omega)
             · simp [inTenure, upd_apply, *]
             simp [rest, pn, pnotice, charge, PENDING, BATCH, $hp:ident, upd_apply, *]))

set_option hygiene false in
/-- A step round the test of a link that still reads PENDING. -/
macro "p4_k " hp:ident : tactic =>
  `(tactic| (have hl := hloc
             simp [LocalInv, $hp:ident] at hl
             step_simp $hp prog_eq with [progL]
             intro _
             refine ⟨?_, ?_, Or.inr ⟨?_, by omega, by simpa [PENDING] using hm⟩⟩
             · first
                 | (simp [LocalInv, upd_apply, *]; done)
                 | (simp [LocalInv, upd_apply, *]; omega)
             · simp [inTenure, upd_apply, *]
             first
               | (simp [rest, pn, pnotice, charge, PENDING, BATCH, $hp:ident, upd_apply, *]
                  done)
               | (simp [rest, pn, pnotice, charge, PENDING, BATCH, $hp:ident, upd_apply, *]
                  omega)))

/-- The drain's entry and its walk, to the home queue's acquire. -/
theorem own_N1 (hL : LinkFacts s) (d : Fin n) (v : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 83 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 100) : NStep K s d v := by
  unfold NStep
  have hTB : TB K n ≤ 19 + K.adm + LKE K n := Nat.le_of_eq rfl
  have hTB' : 19 + K.adm + LKE K n ≤ TB K n := Nat.le_of_eq rfl
  pc_cases (s.cpu d).pc : 83 .. 101 with hp
  · omega
  · n4_k hp   -- 83
  · by_cases hc : (s.cpu d).l "wr" = 0   -- 84
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 85
  · n4_k hp   -- 86
  · n4_k hp   -- 87
  · n4_s hp   -- 88
    have hBD : 2 * TB K n ≤ DB * TB K n := Nat.mul_le_mul_right (TB K n) batch_le
    omega
  · by_cases hc : (s.cpu d).l "wc" = 0   -- 89
    · n4_k hp
    · by_cases hb : (s.cpu d).l "wi" < 2
      · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
        · n4_s hp
          have e := mul_pred (2 - (s.cpu d).l "wi") (TB K n) (by omega)
          omega
        · n4_s hp
          have e := mul_pred (2 - (s.cpu d).l "wi") (TB K n) (by omega)
          omega
      · n4_k hp
  · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65   -- 90
    · p4_k hp
    · n4_k hp
  · have hw := hL.wn d (Or.inl hp)   -- 91
    simp only [PENDING] at hw
    by_cases hc : (s.cpu d).l "wn" = 65
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · p4_k hp
      · n4_k hp
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · exfalso; omega
      · n4_k hp
  · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65   -- 92
    · p4_k hp
    · n4_k hp
  · by_cases hc : (s.cpu d).l "wn" = 65   -- 93
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · p4_k hp
      · n4_k hp
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · p4_k hp
      · n4_k hp
  · n4_k hp   -- 94
  · n4_k hp   -- 95
  · by_cases hc : (s.cpu d).l "pin" = 1   -- 96
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 97
  · n4_k hp   -- 98
  · n4_k hp   -- 99
  · n4_k hp   -- 100
  · omega

/-- From the drained thread's release to the pick's acquire. -/
theorem own_N2 (d : Fin n) (v : Nat) (hloc : LocalInv (s.cpu d))
    (hbs : (s.cpu d).l "lbs" < RunQueue3.NPRIO)
    (hr : 134 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 168) : NStep K s d v := by
  unfold NStep
  simp only [RunQueue3.NPRIO] at hbs
  have hLM : LIMIT_MAX = 25 := by decide
  have hBl : B142 K n ≤ LIMIT_MAX + B157 K n := Nat.le_of_eq rfl
  have hBl' : LIMIT_MAX + B157 K n ≤ B142 K n := Nat.le_of_eq rfl
  have hTB : TB K n ≤ 19 + K.adm + LKE K n := Nat.le_of_eq rfl
  have hTB' : 19 + K.adm + LKE K n ≤ TB K n := Nat.le_of_eq rfl
  have hRB : RB K n ≤ 11 + K.adm + LKP K n := Nat.le_of_eq rfl
  have hRB' : 11 + K.adm + LKP K n ≤ RB K n := Nat.le_of_eq rfl
  have hB : B157 K n ≤ B207 K n + 5 * RB K n + 10 := Nat.le_of_eq rfl
  have hB' : B207 K n + 5 * RB K n + 10 ≤ B157 K n := Nat.le_of_eq rfl
  pc_cases (s.cpu d).pc : 134 .. 169 with hp
  · omega
  · n4_k hp   -- 134
  · n4_k hp   -- 135
  · n4_s hp   -- 136
    have e1 : (2 - ((s.cpu d).l "wi" + 1)) * TB K n = (2 - (s.cpu d).l "wi" - 1) * TB K n := by
      rw [Nat.sub_add_eq]
    have e2 : (1 - (s.cpu d).l "wi") * TB K n = (2 - (s.cpu d).l "wi" - 1) * TB K n := by
      congr 1; omega
    omega
  · n4_k hp   -- 137
  · n4_k hp   -- 138
  · by_cases hc : (s.cpu d).l "wc" = 0   -- 139
    · by_cases hb : (s.cpu d).l "wr" = 0
      · n4_k hp
      · n4_k hp
    · by_cases hb : (s.cpu d).l "wr" = 0
      · n4_k hp
      · n4_k hp
  · n4_k hp   -- 140
  · n4_k hp   -- 141
  -- the pick's limit (Linear PEB-726)
  · n4_k hp   -- 142
  · by_cases hc : (s.cpu d).l "cur" ≠ (s.cpu d).l "idl" ∧ (s.cpu d).l "st" = 1   -- 143
    · obtain ⟨hc1, hc2⟩ := hc
      n4_k hp
    · have hc' : (s.cpu d).l "cur" = (s.cpu d).l "idl" ∨ (s.cpu d).l "st" ≠ 1 := by
        by_cases h1 : (s.cpu d).l "cur" = (s.cpu d).l "idl"
        · exact Or.inl h1
        · exact Or.inr (fun h2 => hc ⟨h1, h2⟩)
      rcases hc' with hc1 | hc1 <;> n4_k hp
  · n4_k hp   -- 144
  · n4_k hp   -- 145
  · by_cases hc : (s.cpu d).l "lsq" < (s.cpu d).l "lbs"   -- 146
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 147
  · n4_k hp   -- 148
  · by_cases hc : (s.cpu d).l "lbk" = (s.cpu d).l "lln"   -- 149
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 150
  · n4_k hp   -- 151
  · n4_k hp   -- 152
  · n4_k hp   -- 153
  · n4_k hp   -- 154
  · n4_k hp   -- 155
  · n4_k hp   -- 156
  · by_cases hv : v < 5   -- 157
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 158
  · by_cases hc : (s.cpu d).l "cur" = (s.cpu d).l "idl"   -- 159
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 160
  · n4_k hp   -- 161
  · n4_k hp   -- 162
  · n4_k hp   -- 163
  · n4_k hp   -- 164
  · have hl5 := hloc   -- 165
    simp [LocalInv, hp] at hl5
    have := Nat.mul_le_mul_right (RB K n) hl5
    n4_k hp
  · by_cases hc : (s.cpu d).l "rnd" < (s.cpu d).l "lim"   -- 166
    · n4_s hp
      have e := mul_pred ((s.cpu d).l "lim" - (s.cpu d).l "rnd") (RB K n) (by omega)
      have hF : B207 K n ≤ 25 + FIN0 K n := Nat.le_of_eq rfl
      have hF' : 25 + FIN0 K n ≤ B207 K n := Nat.le_of_eq rfl
      omega
    · n4_s hp
      have hF : B207 K n ≤ 25 + FIN0 K n := Nat.le_of_eq rfl
      have hF' : 25 + FIN0 K n ≤ B207 K n := Nat.le_of_eq rfl
      omega
  · by_cases hc : (s.cpu d).l "next" = 0   -- 167
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 168
  · omega

/-- From a round's release to the switch. -/
theorem own_N3 (d : Fin n) (v : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 198 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 230) : NStep K s d v := by
  unfold NStep
  have hRB : RB K n ≤ 11 + K.adm + LKP K n := Nat.le_of_eq rfl
  have hRB' : 11 + K.adm + LKP K n ≤ RB K n := Nat.le_of_eq rfl
  have hF : B207 K n ≤ 25 + FIN0 K n := Nat.le_of_eq rfl
  have hF' : 25 + FIN0 K n ≤ B207 K n := Nat.le_of_eq rfl
  pc_cases (s.cpu d).pc : 198 .. 231 with hp
  · omega
  · n4_k hp   -- 198
  · n4_k hp   -- 199
  · have e : ((s.cpu d).l "lim" - ((s.cpu d).l "rnd" + 1)) * RB K n =   -- 200
        ((s.cpu d).l "lim" - (s.cpu d).l "rnd" - 1) * RB K n := by rw [Nat.sub_add_eq]
    n4_k hp
  · by_cases hc : (s.cpu d).l "rnd" = 1   -- 201
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 202
  · n4_k hp   -- 203
  · n4_k hp   -- 204
  · n4_k hp   -- 205
  · n4_k hp   -- 206
  · by_cases hc : (s.cpu d).l "next" = 0   -- 207
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 208
  · by_cases hc : (s.cpu d).l "cur" = (s.cpu d).l "idl"   -- 209
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 210
  · n4_k hp   -- 211
  · by_cases hc : (s.cpu d).l "st" = 1   -- 212
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 213
  · n4_k hp   -- 214
  · by_cases hc : (s.cpu d).l "keep" = 1   -- 215
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 216
  · n4_k hp   -- 217
  · n4_k hp   -- 218
  · n4_k hp   -- 219
  · n4_k hp   -- 220
  · n4_k hp   -- 221
  · n4_k hp   -- 222
  · n4_k hp   -- 223
  · n4_k hp   -- 224
  · by_cases hc : (s.cpu d).l "dosw" = 1   -- 225
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 226
  · n4_k hp   -- 227
  · n4_k hp   -- 228
  · n4_k hp   -- 229
  · n4_k hp   -- 230
  · omega

/-- The switch: the thread switched to resumes at ENTRY. -/
theorem own_231 (hL : LinkFacts s) (d : Fin n) (v : Nat) (hp : (s.cpu d).pc = 231) :
    NStep K s d v := by
  unfold NStep
  have h232 := hL.land d v hp
  intro _
  refine ⟨by simp [LocalInv, h232], by simp [inTenure, h232], Or.inl ?_⟩
  simp [rest, pn, charge, hp, h232, FIN0]
  omega

/-- The finish, to its enqueue's acquire. -/
theorem own_N4 (hK : K.OK) (d : Fin n) (v : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 232 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 252) : NStep K s d v := by
  unfold NStep
  have hsv := hK.serve
  have hLK : 40 ≤ LKE K n := by unfold LKE; omega
  pc_cases (s.cpu d).pc : 232 .. 253 with hp
  · omega
  · by_cases hc : (s.cpu d).l "fresh" = 1   -- 232
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 233
  · n4_k hp   -- 234
  · n4_k hp   -- 235
  · n4_k hp   -- 236
  · n4_k hp   -- 237
  · n4_k hp   -- 238
  · n4_k hp   -- 239
  · n4_k hp   -- 240
  · by_cases hc : (s.cpu d).l "p" = (s.cpu d).l "idl"   -- 241
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 242
  · n4_k hp   -- 243
  · by_cases hc : (s.cpu d).l "pst" = 1   -- 244
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 245
  · n4_k hp   -- 246
  · n4_k hp   -- 247
  · by_cases hc : (s.cpu d).l "pin" = 1   -- 248
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 249
  · n4_k hp   -- 250
  · n4_k hp   -- 251
  · n4_k hp   -- 252
  · omega

/-- After the finish's lock, to the return. -/
theorem own_N5 (d : Fin n) (v : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 286 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 298) : NStep K s d v := by
  unfold NStep
  pc_cases (s.cpu d).pc : 286 .. 299 with hp
  · omega
  · n4_k hp   -- 286
  · n4_k hp   -- 287
  · n4_k hp   -- 288
  · n4_k hp   -- 289
  · n4_k hp   -- 290
  · n4_k hp   -- 291
  · by_cases hc : (s.cpu d).l "lk" = 0   -- 292
    · n4_k hp
    · n4_k hp
  · n4_k hp   -- 293
  · n4_k hp   -- 294
  · n4_k hp   -- 295
  · n4_k hp   -- 296
  · n4_k hp   -- 297
  · step_simp hp prog_eq with [progL]   -- 298
    intro h
    simp [inSched, upd_same] at h
  · omega

/-! ## Its own steps at a lock -/

/-- Taking a ticket: the wait budgeted in `rest` becomes the wait. -/
theorem own_take (d : Fin n) (v : Nat) (hloc : LocalInv (s.cpu d))
    (hp : (s.cpu d).pc = 101 ∨ (s.cpu d).pc = 169 ∨ (s.cpu d).pc = 253) :
    LocalInv ((step prog s d v).cpu d) ∧ inTenure ((step prog s d v).cpu d).pc ∧
    ¬ inSec ((step prog s d v).cpu d).pc ∧
    pn s.g (s.cpu d) = 0 ∧ pn (step prog s d v).g ((step prog s d v).cpu d) = 0 ∧
    charge K (s.cpu d) = 0 ∧
    rest K n ((step prog s d v).cpu d) + SECM ((step prog s d v).cpu d) + 6 + K.record + K.drop +
      WAIT K n + 1 ≤ rest K n (s.cpu d) := by
  rcases hp with hp | hp | hp <;>
  · have hl := hloc
    simp [LocalInv, hp] at hl
    step_simp hp prog_eq with [progL]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · first
        | (simp [LocalInv, upd_apply, *]; done)
        | (simp [LocalInv, upd_apply, *]; omega)
    · simp [inTenure]
    · simp [inSec]
    · simp [pn, hp]
    · simp [pn]
    · simp [charge, hp]
    · first
        | (simp [rest, SECM, LKE, LKP, ENQUEUE_MAX, RunQueue3.NPRIO, hp, upd_apply]; done)
        | (simp [rest, SECM, LKE, LKP, ENQUEUE_MAX, RunQueue3.NPRIO, hp, upd_apply]; omega)

/-- What a tenure's instructions leave alone. -/
private def tenureB (p : Nat) : Bool :=
  (decide (102 ≤ p) && decide (p ≤ 133)) || (decide (170 ≤ p) && decide (p ≤ 197)) ||
  (decide (254 ≤ p) && decide (p ≤ 285))

private def tenureKeeps (p : Nat) (i : Instr) : Bool :=
  i.plain && i.def? != some "wi" && i.def? != some "lim" && i.def? != some "rnd" &&
  i.def? != some "nc" && i.keepsW "wnext" &&
  (i.succs p).all (fun q =>
    (decide (102 ≤ p) && decide (p ≤ 133) && decide (102 ≤ q) && decide (q ≤ 134)) ||
    (decide (170 ≤ p) && decide (p ≤ 197) && decide (170 ≤ q) && decide (q ≤ 198)) ||
    (decide (254 ≤ p) && decide (p ≤ 285) && decide (254 ≤ q) && decide (q ≤ 286)))

private theorem tenure_tbl : allPcs prog 299 (fun p => !tenureB p) tenureKeeps = true := by
  decide +kernel

theorem rest_D {c : Cpu} (h1 : 102 ≤ c.pc) (h2 : c.pc ≤ 134) :
    rest K n c = (BATCH - c.l "wi" - 1) * TB K n + 9 + B142 K n := by
  unfold rest
  simp only [show ¬ c.pc ≤ 88 from by omega, show ¬ c.pc = 89 from by omega,
    show ¬ c.pc ≤ 93 from by omega, show ¬ c.pc ≤ 100 from by omega,
    show ¬ c.pc = 101 from by omega, h2, ite_true, ite_false]

theorem rest_P {c : Cpu} (h1 : 170 ≤ c.pc) (h2 : c.pc ≤ 198) :
    rest K n c = B207 K n + (c.l "lim" - c.l "rnd" - 1) * RB K n + 8 := by
  unfold rest
  simp only [show ¬ c.pc ≤ 88 from by omega, show ¬ c.pc = 89 from by omega,
    show ¬ c.pc ≤ 93 from by omega, show ¬ c.pc ≤ 100 from by omega,
    show ¬ c.pc = 101 from by omega, show ¬ c.pc ≤ 134 from by omega,
    show ¬ c.pc ≤ 136 from by omega, show ¬ c.pc = 137 from by omega,
    show ¬ c.pc ≤ 141 from by omega, show ¬ c.pc ≤ 145 from by omega,
    show ¬ c.pc = 146 from by omega, show ¬ c.pc = 147 from by omega,
    show ¬ c.pc = 148 from by omega, show ¬ c.pc = 149 from by omega,
    show ¬ c.pc = 150 from by omega, show ¬ c.pc = 151 from by omega,
    show ¬ c.pc = 152 from by omega, show ¬ c.pc = 153 from by omega,
    show ¬ c.pc = 154 from by omega, show ¬ c.pc = 155 from by omega,
    show ¬ c.pc = 156 from by omega, show ¬ c.pc ≤ 165 from by omega,
    show ¬ c.pc = 166 from by omega, show ¬ c.pc = 167 from by omega,
    show ¬ c.pc = 168 from by omega, show ¬ c.pc = 169 from by omega, h2, ite_true, ite_false]

theorem rest_F {c : Cpu} (h1 : 254 ≤ c.pc) (h2 : c.pc ≤ 286) : rest K n c = 13 := by
  unfold rest
  simp only [show ¬ c.pc ≤ 88 from by omega, show ¬ c.pc = 89 from by omega,
    show ¬ c.pc ≤ 93 from by omega, show ¬ c.pc ≤ 100 from by omega,
    show ¬ c.pc = 101 from by omega, show ¬ c.pc ≤ 134 from by omega,
    show ¬ c.pc ≤ 136 from by omega, show ¬ c.pc = 137 from by omega,
    show ¬ c.pc ≤ 141 from by omega, show ¬ c.pc ≤ 145 from by omega,
    show ¬ c.pc = 146 from by omega, show ¬ c.pc = 147 from by omega,
    show ¬ c.pc = 148 from by omega, show ¬ c.pc = 149 from by omega,
    show ¬ c.pc = 150 from by omega, show ¬ c.pc = 151 from by omega,
    show ¬ c.pc = 152 from by omega, show ¬ c.pc = 153 from by omega,
    show ¬ c.pc = 154 from by omega, show ¬ c.pc = 155 from by omega,
    show ¬ c.pc = 156 from by omega, show ¬ c.pc ≤ 165 from by omega,
    show ¬ c.pc = 166 from by omega, show ¬ c.pc = 167 from by omega,
    show ¬ c.pc = 168 from by omega, show ¬ c.pc = 169 from by omega,
    show ¬ c.pc ≤ 198 from by omega, show ¬ c.pc ≤ 200 from by omega,
    show ¬ c.pc = 201 from by omega, show ¬ c.pc = 202 from by omega,
    show ¬ c.pc = 203 from by omega, show ¬ c.pc = 204 from by omega,
    show ¬ c.pc = 205 from by omega, show ¬ c.pc = 206 from by omega,
    show ¬ c.pc ≤ 231 from by omega, show ¬ c.pc ≤ 252 from by omega,
    show ¬ c.pc = 253 from by omega, h2, ite_true, ite_false]

/-- A step of `d` inside a tenure of the pass, the release included:
what it has left after the tenure is as it was, no link is waited on,
and the locals the ranking reads stand. -/
theorem rest_same (d : Fin n) (v : Nat) (hloc : LocalInv (s.cpu d))
    (hin : inSched (s.cpu d).pc) (ht : inTenure (s.cpu d).pc) :
    rest K n ((step prog s d v).cpu d) = rest K n (s.cpu d) ∧
    pn s.g (s.cpu d) = 0 ∧ pn (step prog s d v).g ((step prog s d v).cpu d) = 0 ∧
    LocalInv ((step prog s d v).cpu d) := by
  unfold inSched at hin
  unfold inTenure at ht
  have hlt : (s.cpu d).pc < 299 := by omega
  have hb : tenureB (s.cpu d).pc = true := by simp [tenureB]; omega
  obtain ⟨i, hi, chk⟩ := allPcs_get tenure_tbl hlt (by simp [hb])
  simp only [tenureKeeps, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at chk
  obtain ⟨⟨⟨⟨⟨⟨hpl, hwi⟩, hlim⟩, hrnd⟩, hnc⟩, hwn⟩, hsucc⟩ := chk
  have hpc := hsucc _ (step_pc_succs (v := v) hi hpl)
  have hc := step_cpu (v := v) hi hpl
  have ewi : ((step prog s d v).cpu d).l "wi" = (s.cpu d).l "wi" := by
    rw [hc]; exact Wait.exec_keeps _ _ _ hwi
  have elim : ((step prog s d v).cpu d).l "lim" = (s.cpu d).l "lim" := by
    rw [hc]; exact Wait.exec_keeps _ _ _ hlim
  have ernd : ((step prog s d v).cpu d).l "rnd" = (s.cpu d).l "rnd" := by
    rw [hc]; exact Wait.exec_keeps _ _ _ hrnd
  have enc : ((step prog s d v).cpu d).l "nc" = (s.cpu d).l "nc" := by
    rw [hc]; exact Wait.exec_keeps _ _ _ hnc
  have hp0 : pn s.g (s.cpu d) = 0 := pn_out (by omega)
  have hp1 : pn (step prog s d v).g ((step prog s d v).cpu d) = 0 := pn_out (by omega)
  obtain ⟨l1, l2, l3, _⟩ := hloc
  refine ⟨?_, hp0, hp1, ?_⟩
  · have hpc' : (102 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 133 ∧ 102 ≤ ((step prog s d v).cpu d).pc ∧
          ((step prog s d v).cpu d).pc ≤ 134) ∨
        (170 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 197 ∧ 170 ≤ ((step prog s d v).cpu d).pc ∧
          ((step prog s d v).cpu d).pc ≤ 198) ∨
        (254 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 285 ∧ 254 ≤ ((step prog s d v).cpu d).pc ∧
          ((step prog s d v).cpu d).pc ≤ 286) := by omega
    rcases hpc' with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · rw [rest_D a3 a4, rest_D a1 (by omega), ewi]
    · rw [rest_P a3 a4, rest_P a1 (by omega), elim, ernd]
    · rw [rest_F a3 a4, rest_F a1 (by omega)]
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [enc]; exact l1 (by omega)
    · rw [elim]; exact l2 (by omega)
    · rw [ewi]; exact l3 (by omega)
    · omega

/-- No step of `d` raises its ranking, and every step it takes while
it is not waiting on another CPU lowers it by the step and its
charge. -/
theorem mu_own (hK : K.OK) (hr : Reach prog (init n) s) (hL : LinkFacts s) (d : Fin n) (v : Nat)
    (hloc : LocalInv (s.cpu d)) (hP : inSched (s.cpu d).pc)
    (hP' : inSched ((step prog s d v).cpu d).pc) :
    LocalInv ((step prog s d v).cpu d) ∧
    mu K (step prog s d v) d ≤ mu K s d ∧
    (Aw d s d → mu K (step prog s d v) d + 1 + charge K (s.cpu d) ≤ mu K s d) := by
  have hPs := hP
  unfold inSched at hP
  have hr' := hr.next d v
  by_cases ht : inTenure (s.cpu d).pc
  · -- at a lock
    have hd := holds_self ht
    obtain ⟨hrs, hp0, hp1, hl'⟩ := rest_same (K := K) d v hloc hPs ht
    have hother : ∀ j, j ≠ d → (step prog s d v).cpu j = s.cpu j :=
      fun j hj => step_cpu_other prog s d j v hj
    by_cases hs : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d)
    · -- served
      have hsv : HoldsTicket (s.cpu d) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) := by
        rw [hs]; exact hd
      by_cases hrel : (s.cpu d).pc = 73 ∨ (s.cpu d).pc = 133 ∨ (s.cpu d).pc = 197 ∨
          (s.cpu d).pc = 285
      · have ht' : ¬ inTenure ((step prog s d v).cpu d).pc := by
          rcases hrel with hp | hp | hp | hp
          all_goals
            step_simp hp prog_eq with [progL]
            simp [inTenure, upd_same]
        have hsk : inSec (s.cpu d).pc := by unfold inSec; omega
        have hpos := (owner_work v hr hsv).1
        have hch : charge K (s.cpu d) = K.drop := by
          unfold charge
          rw [ite_eq_right (by omega), ite_eq_left hrel]
        unfold mu
        rw [hrs, hp0, hp1, lockPart_out ht', hch]
        simp only [lockPart, ht, hs, ite_true, ownerCost, hsk, ite_false]
        exact ⟨hl', by omega, fun _ => by omega⟩
      · have hnr : (s.cpu d).pc ≠ 73 ∧ (s.cpu d).pc ≠ 133 ∧ (s.cpu d).pc ≠ 197 ∧
            (s.cpu d).pc ≠ 285 := by omega
        obtain ⟨hsv', hdec⟩ := served_step (K := K) hr d v hsv hnr
        obtain ⟨ht', hq', htk'⟩ := holds_tenure.1 hsv'
        have hlp' : lockPart K (step prog s d v) ((step prog s d v).cpu d) =
            ownerCost K ((step prog s d v).cpu d) := by
          simp only [lockPart, ht', ite_true, hq', htk', ite_false]
        unfold mu
        rw [hrs, hp0, hp1, hlp']
        simp only [lockPart, ht, hs, ite_true, ite_false]
        exact ⟨hl', by omega, fun _ => by omega⟩
    · -- behind others: its own steps go round the poll
      have hb := held_bounds hr hd
      have hnsd : ¬ inSec (s.cpu d).pc := fun h => hs (section_served hr d h).symm
      have hnr : (s.cpu d).pc ≠ 73 ∧ (s.cpu d).pc ≠ 133 ∧ (s.cpu d).pc ≠ 197 ∧
          (s.cpu d).pc ≠ 285 := by unfold inSec at hnsd; omega
      have hown := owner_keep (s := s) d v (lq (s.cpu d)) hnr
      have hd' := keep_issued d d v _ _ (tickets_safe hr) hd (by rw [hown]; exact hb.1)
      obtain ⟨ht', hq', htk'⟩ := holds_tenure.1 hd'
      have hns' : ¬ inSec ((step prog s d v).cpu d).pc := fun h => by
        have := section_served hr' d h
        rw [hq', htk', hown] at this
        exact hs this.symm
      have hsecm : SECM ((step prog s d v).cpu d) = SECM (s.cpu d) := by
        unfold SECM
        unfold inTenure at ht ht'
        unfold inSec at hnsd hns'
        have hlt : (s.cpu d).pc < 299 := by omega
        have hbt : tenureB (s.cpu d).pc = true := by simp [tenureB]; omega
        obtain ⟨i, hi, chk⟩ := allPcs_get tenure_tbl hlt (by simp [hbt])
        simp only [tenureKeeps, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at chk
        have hpc := chk.2 _ (step_pc_succs (v := v) hi chk.1.1.1.1.1.1)
        by_cases hpk : 170 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 197
        · rw [ite_eq_left hpk, ite_eq_left (by omega)]
        · rw [ite_eq_right hpk, ite_eq_right (by omega)]
      have hw : wait K (step prog s d v) ((step prog s d v).cpu d) = wait K s (s.cpu d) := by
        unfold wait
        rw [hq', htk', hown]
        refine cpuSum_congr (fun j => ?_)
        by_cases hj : j = d
        · subst hj
          unfold costAhead
          rw [ite_eq_right (fun h => by rw [htk'] at h; omega), ite_eq_right (fun h => by omega)]
        · rw [hother j hj]
      have hlp : lockPart K (step prog s d v) ((step prog s d v).cpu d) =
          lockPart K s (s.cpu d) := by
        simp only [lockPart, ht, ht', ite_true, hq', htk', hown, hs, ite_false, hsecm, hw]
      unfold mu
      rw [hrs, hp0, hp1, hlp]
      refine ⟨hl', Nat.le_refl _, fun ha => ?_⟩
      exfalso
      unfold Aw at ha
      rw [ite_eq_left ⟨ht, hs⟩] at ha
      exact hs ((holds_tenure.1 ha).2.2).symm
  · -- outside a tenure
    by_cases htake : (s.cpu d).pc = 101 ∨ (s.cpu d).pc = 169 ∨ (s.cpu d).pc = 253
    · obtain ⟨hl', ht', hns', hp0, hp1, hch, hlt⟩ := own_take (K := K) (s := s) d v hloc htake
      have hd' := holds_self ht'
      have hw := wait_le hK hr' d
      have hlp : lockPart K (step prog s d v) ((step prog s d v).cpu d) ≤
          SECM ((step prog s d v).cpu d) + 6 + K.record + K.drop + WAIT K n := by
        unfold lockPart
        rw [ite_eq_left ht']
        split
        · rename_i hs'
          have := ownerRank_poll_le ht' hns'
          unfold ownerCost
          rw [ite_eq_right hns']
          omega
        · omega
      unfold mu
      rw [hp0, hp1, lockPart_out ht, hch]
      exact ⟨hl', by omega, fun _ => by omega⟩
    · have hN : NStep K s d v := by
        unfold inTenure at ht
        by_cases a1 : (s.cpu d).pc ≤ 100
        · exact own_N1 hL d v hloc (by omega)
        · by_cases a2 : (s.cpu d).pc ≤ 168
          · exact own_N2 d v hloc (limit_base_lt hr d) (by omega)
          · by_cases a3 : (s.cpu d).pc ≤ 230
            · exact own_N3 d v hloc (by omega)
            · by_cases a4 : (s.cpu d).pc = 231
              · exact own_231 hL d v a4
              · by_cases a5 : (s.cpu d).pc ≤ 252
                · exact own_N4 hK d v hloc (by omega)
                · exact own_N5 d v hloc (by omega)
      obtain ⟨hl', ht', hcase⟩ := hN hP'
      unfold mu
      rw [lockPart_out ht, lockPart_out ht']
      refine ⟨hl', ?_, fun ha => ?_⟩
      · rcases hcase with h | ⟨h, -⟩ <;> omega
      · rcases hcase with h | ⟨-, hr2, hm⟩
        · omega
        · exfalso
          unfold Aw at ha
          rw [ite_eq_right (fun h => ht h.1), ite_eq_left ⟨hr2, hm⟩] at ha
          have := ha.2; omega

/-! ## The theorems -/

/-- `Charged K P A s σ c`: along `σ` from `s`, with the goal `P`
pending at every state a step is taken from, the steps of the CPU
awaited at the time (`A`) and the charges on them come to `c`.
model/Progress.lean's `Awaited`, weighted. -/
inductive Charged (K : Costs) (P : Sys n → Prop) (A : Sys n → Fin n → Prop) :
    Sys n → Trace n → Nat → Prop
  | nil (s : Sys n) : Charged K P A s [] 0
  | hit {s : Sys n} {k : Fin n} {v : Nat} {σ : Trace n} {c : Nat} :
      P s → A s k → Charged K P A (step prog s k v) σ c →
      Charged K P A s ((k, v) :: σ) (c + 1 + charge K (s.cpu k))
  | miss {s : Sys n} {k : Fin n} {v : Nat} {σ : Trace n} {c : Nat} :
      P s → ¬ A s k → Charged K P A (step prog s k v) σ c →
      Charged K P A s ((k, v) :: σ) c

theorem Charged.zero_of_done {P : Sys n → Prop} {A : Sys n → Fin n → Prop} {σ : Trace n}
    {c : Nat} (h : Charged K P A s σ c) (hP : ¬ P s) : c = 0 := by
  cases h with
  | nil => rfl
  | hit h1 _ _ => exact absurd h1 hP
  | miss h1 _ _ => exact absurd h1 hP

/-- A weighted ranking bounds the weighted count: a measure `M` that,
while the goal is pending and `I` holds, no step raises and a step of
the awaited CPU lowers by one and its charge (or, if the step ends the
goal, that is at least that much). -/
theorem Charged.bound {P : Sys n → Prop} {A : Sys n → Fin n → Prop} {I : Sys n → Prop}
    {M : Sys n → Nat}
    (hstep : ∀ (s : Sys n) (k : Fin n) (v : Nat), Reach prog (init n) s → I s → P s →
      (P (step prog s k v) → I (step prog s k v) ∧ M (step prog s k v) ≤ M s ∧
        (A s k → M (step prog s k v) + 1 + charge K (s.cpu k) ≤ M s)) ∧
      (¬ P (step prog s k v) → A s k → 1 + charge K (s.cpu k) ≤ M s))
    {σ : Trace n} {c : Nat} (hr : Reach prog (init n) s) (hI : I s)
    (ha : Charged K P A s σ c) : c ≤ M s := by
  induction ha with
  | nil => exact Nat.zero_le _
  | @hit s k v σ c hP hA hrest ih =>
    obtain ⟨h1, h2⟩ := hstep s k v hr hI hP
    by_cases hP' : P (step prog s k v)
    · obtain ⟨hI', -, hlt⟩ := h1 hP'
      have := ih (hr.next k v) hI'
      have := hlt hA
      omega
    · have h0 := hrest.zero_of_done hP'
      have := h2 hP' hA
      omega
  | @miss s k v σ c hP hA hrest ih =>
    obtain ⟨h1, -⟩ := hstep s k v hr hI hP
    by_cases hP' : P (step prog s k v)
    · obtain ⟨hI', hle, -⟩ := h1 hP'
      have := ih (hr.next k v) hI'
      omega
    · have h0 := hrest.zero_of_done hP'
      omega

/-- `d` is in its pass. -/
def InSched (d : Fin n) (s : Sys n) : Prop := inSched (s.cpu d).pc

/-- The pass is left by its last instruction only. -/
private def leaves (p : Nat) (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun q => decide (83 ≤ q) && decide (q ≤ 298))

private theorem leave_tbl : allPcs prog 299
    (fun p => !(decide (83 ≤ p) && decide (p ≤ 297)) || p == 231) leaves = true := by
  decide +kernel

theorem exit_at (hL : LinkFacts s) (d k : Fin n) (v : Nat) (hP : InSched d s)
    (hP' : ¬ InSched d (step prog s k v)) : k = d ∧ (s.cpu d).pc = 298 := by
  unfold InSched inSched at hP hP'
  by_cases hk : k = d
  · subst hk
    refine ⟨rfl, ?_⟩
    apply Classical.byContradiction
    intro h298
    by_cases h231 : (s.cpu k).pc = 231
    · rw [hL.land k v h231] at hP'; omega
    · obtain ⟨i, hi, chk⟩ := allPcs_get leave_tbl (show (s.cpu k).pc < 299 by omega) (by
        simp [h231]; omega)
      simp only [leaves, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
      exact hP' (chk.2 _ (step_pc_succs (v := v) hi chk.1))
  · rw [step_cpu_other prog s k d v (Ne.symm hk)] at hP'; exact absurd hP hP'

/-- **A pass is bounded, charges and all.** From any state of the pass
with the locals as the pass leaves them, the awaited steps and their
charges are within the ranking. -/
theorem charged_le_mu (hK : K.OK) (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {σ : Trace n}
    {c : Nat} (hr : Reach prog (init n) s) (hloc : LocalInv (s.cpu d))
    (ha : Charged K (InSched d) (Aw d) s σ c) : c ≤ mu K s d := by
  refine Charged.bound (I := fun s => LocalInv (s.cpu d)) (M := fun s => mu K s d) ?_ hr hloc ha
  intro s k v hr hloc hP
  have hL := link_reach hn hr
  refine ⟨fun hP' => ?_, fun hP' hA => ?_⟩
  · by_cases hk : k = d
    · subst hk; exact mu_own hK hr hL k v hloc hP hP'
    · refine ⟨?_, mu_other hK hr hL d k hk v⟩
      show LocalInv ((step prog s k v).cpu d)
      rw [step_cpu_other prog s k d v (Ne.symm hk)]; exact hloc
  · obtain ⟨hk, hp⟩ := exit_at hL d k v hP hP'
    subst hk
    have hch : charge K (s.cpu k) = 0 := by
      unfold charge
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    have hrest1 : rest K n (s.cpu k) = 1 := by simp [rest, hp]
    show 1 + charge K (s.cpu k) ≤ mu K s k
    unfold mu
    omega

theorem mu_entry (d : Fin n) (hp : (s.cpu d).pc = 83) : mu K s d = SCHED_MAX_OF K n := by
  have h1 : pn s.g (s.cpu d) = 0 := pn_out (by omega)
  have h2 : lockPart K s (s.cpu d) = 0 := lockPart_out (by unfold inTenure; omega)
  unfold mu
  rw [h1, h2]
  simp [rest, hp, SCHED_MAX_OF]

/-- **A whole pass, for any build's costs.** From the pass's entry
(the remainder's exchange at 83) the CPU and the CPUs it waits on
(the holders of the tickets ahead at a queue's lock; the pusher of a
thread whose link it reads as PENDING) take, between them and with
what each step is charged, at most `SCHED_MAX_OF K n`. -/
theorem pass_bounded (hK : K.OK) (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 83) {σ : Trace n} {c : Nat}
    (ha : Charged K (InSched d) (Aw d) s σ c) : c ≤ SCHED_MAX_OF K n := by
  rw [← mu_entry (K := K) d hp]
  exact charged_le_mu hK hn d hr
    ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩ ha

/-! ## The model's own steps

With no charge the count is `Awaited`'s, and the bound is the plain
one: whole3_live.lean's `schedule_bounded` for this program. -/

/-- The loop's own costs: a tenure at most CORE, nothing charged. -/
def PLAIN : Costs := { core := Whole3.CORE, adm := 0, record := 0, drop := 0, serve := 0 }

theorem plain_ok : PLAIN.OK := ⟨Nat.le_refl _, by decide⟩

theorem charge_plain (c : Cpu) : charge PLAIN c = 0 := by
  unfold charge PLAIN; (repeat' split) <;> rfl

theorem charged_of_awaited {P : Sys n → Prop} {A : Sys n → Fin n → Prop} {σ : Trace n} {c : Nat}
    (ha : Awaited prog P A s σ c) : Charged PLAIN P A s σ c := by
  induction ha with
  | nil s => exact .nil s
  | @hit s k v σ c hP hA _ ih =>
    have := Charged.hit (K := PLAIN) hP hA ih
    rwa [charge_plain, Nat.add_zero] at this
  | miss hP hA _ ih => exact .miss hP hA ih

/-- The plain bound's constant. -/
def SCHED_MAX (n : Nat) : Nat := SCHED_MAX_OF PLAIN n

/-- **A pass ends, in the model's steps.** Whole3's `schedule_bounded`
of the program the kernel runs: from the pass's entry the CPU and the
CPUs it waits on take at most `SCHED_MAX n` steps between them. -/
theorem schedule_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 83) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InSched d) (Aw d) s σ c) : c ≤ SCHED_MAX n :=
  pass_bounded plain_ok hn d hr hp (charged_of_awaited ha)

/-- The plain bound, written out: DRAIN_BATCH trips of 6 + 53 n, and
148 + 318 n (123 + 318 n before the pick limited by level, Linear
PEB-726: the limit's LIMIT_MAX, 25, is the difference). -/
theorem sched_max_eq (n : Nat) (hn : 0 < n) :
    SCHED_MAX n = DB * (6 + 53 * n) + 148 + 318 * n := by
  have e : (n - 1) * 53 + 53 = n * 53 := by
    have : n = (n - 1) + 1 := by omega
    rw [this, Nat.succ_mul]; simp
  have hTB : TB PLAIN n = 6 + 53 * n := by
    simp only [TB, LKE, WAIT, Costs.tenure, PLAIN, Whole3.CORE]; omega
  have hB : B157 PLAIN n = 112 + 318 * n := by
    simp only [B157, B207, RB, FIN0, LKE, LKP, WAIT, Costs.tenure, PLAIN, Whole3.CORE]; omega
  unfold SCHED_MAX SCHED_MAX_OF B142
  rw [hTB, hB]
  have hL : LIMIT_MAX = 25 := by decide
  omega

/-! ## One enqueue outside a pass

`make_runnable_here` and the test's local arrival: the thread's
assignment (34), the queue's choice, the acquire with its wait, the
section, the release and the `preempt_enable` after it (74). The lock
is ranked as in the pass; this is the term the interrupt chain has
for an enqueue made from a masked head (arch/x86_64/hal/
intr_off_max.lean, `runnable`). -/

/-- In the arrival's enqueue. -/
def inWork (p : Nat) : Prop := 34 ≤ p ∧ p ≤ 74
def InWork (d : Fin n) (s : Sys n) : Prop := inWork (s.cpu d).pc

/-- The enqueue's own steps outside its tenure. -/
def restW (K : Costs) (n : Nat) (c : Cpu) : Nat :=
  if c.pc ≤ 40 then (40 - c.pc) + 3 + K.adm + LKE K n
  else if c.pc = 41 then 2 + LKE K n
  else 1

def muW (K : Costs) (s : Sys n) (d : Fin n) : Nat :=
  restW K n (s.cpu d) + lockPart K s (s.cpu d)

/-- Whom the enqueue waits on: the holder of the ticket being served
while its own is not; otherwise itself. -/
def AwW (d : Fin n) (s : Sys n) (k : Fin n) : Prop :=
  if inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) then
    HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d)))
  else k = d

/-- **One enqueue's bound**: its own steps, its admission, its wait
and its tenure. -/
def WORK_OF (K : Costs) (n : Nat) : Nat := 9 + K.adm + LKE K n

private def workKeeps (p : Nat) (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun q => decide (42 ≤ q) && decide (q ≤ 74))

private theorem work_tbl : allPcs prog 299
    (fun p => !(decide (42 ≤ p) && decide (p ≤ 73))) workKeeps = true := by decide +kernel

theorem muW_own (hK : K.OK) (hr : Reach prog (init n) s) (d : Fin n) (v : Nat)
    (hP : inWork (s.cpu d).pc) :
    (inWork ((step prog s d v).cpu d).pc →
      muW K (step prog s d v) d ≤ muW K s d ∧
      (AwW d s d → muW K (step prog s d v) d + 1 + charge K (s.cpu d) ≤ muW K s d)) ∧
    (¬ inWork ((step prog s d v).cpu d).pc → 1 + charge K (s.cpu d) ≤ muW K s d) := by
  unfold inWork at hP
  have hr' := hr.next d v
  have hLK : 40 ≤ LKE K n := by unfold LKE; omega
  by_cases ht : inTenure (s.cpu d).pc
  · have hd := holds_self ht
    have hlo : 42 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 73 := by unfold inTenure at ht; omega
    obtain ⟨i, hi, chk⟩ := allPcs_get work_tbl (show (s.cpu d).pc < 299 by omega) (by
      simp; omega)
    simp only [workKeeps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
    have hpc := chk.2 _ (step_pc_succs (v := v) hi chk.1)
    have hin' : inWork ((step prog s d v).cpu d).pc := by unfold inWork; omega
    have hr1 : restW K n (s.cpu d) = 1 := by
      unfold restW; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hr2 : restW K n ((step prog s d v).cpu d) = 1 := by
      unfold restW; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨fun _ => ?_, fun h => absurd hin' h⟩
    have hother : ∀ j, j ≠ d → (step prog s d v).cpu j = s.cpu j :=
      fun j hj => step_cpu_other prog s d j v hj
    by_cases hs : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d)
    · have hsv : HoldsTicket (s.cpu d) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) := by
        rw [hs]; exact hd
      by_cases hrel : (s.cpu d).pc = 73
      · have ht' : ¬ inTenure ((step prog s d v).cpu d).pc := by
          step_simp hrel prog_eq with [progL]
          simp [inTenure, upd_same]
        have hsk : inSec (s.cpu d).pc := by unfold inSec; omega
        have hpos := (owner_work v hr hsv).1
        have hch : charge K (s.cpu d) = K.drop := by
          unfold charge
          rw [ite_eq_right (by omega), ite_eq_left (Or.inl hrel)]
        unfold muW
        rw [hr1, hr2, lockPart_out ht', hch]
        simp only [lockPart, ht, hs, ite_true, ownerCost, hsk, ite_false]
        exact ⟨by omega, fun _ => by omega⟩
      · have hnr : (s.cpu d).pc ≠ 73 ∧ (s.cpu d).pc ≠ 133 ∧ (s.cpu d).pc ≠ 197 ∧
            (s.cpu d).pc ≠ 285 := by omega
        obtain ⟨hsv', hdec⟩ := served_step (K := K) hr d v hsv hnr
        obtain ⟨ht', hq', htk'⟩ := holds_tenure.1 hsv'
        have hlp' : lockPart K (step prog s d v) ((step prog s d v).cpu d) =
            ownerCost K ((step prog s d v).cpu d) := by
          simp only [lockPart, ht', ite_true, hq', htk', ite_false]
        unfold muW
        rw [hr1, hr2, hlp']
        simp only [lockPart, ht, hs, ite_true, ite_false]
        exact ⟨by omega, fun _ => by omega⟩
    · have hb := held_bounds hr hd
      have hnsd : ¬ inSec (s.cpu d).pc := fun h => hs (section_served hr d h).symm
      have hnr : (s.cpu d).pc ≠ 73 ∧ (s.cpu d).pc ≠ 133 ∧ (s.cpu d).pc ≠ 197 ∧
          (s.cpu d).pc ≠ 285 := by unfold inSec at hnsd; omega
      have hown := owner_keep (s := s) d v (lq (s.cpu d)) hnr
      have hd' := keep_issued d d v _ _ (tickets_safe hr) hd (by rw [hown]; exact hb.1)
      obtain ⟨ht', hq', htk'⟩ := holds_tenure.1 hd'
      have hsecm : SECM ((step prog s d v).cpu d) = SECM (s.cpu d) := by
        unfold SECM; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hw : wait K (step prog s d v) ((step prog s d v).cpu d) = wait K s (s.cpu d) := by
        unfold wait
        rw [hq', htk', hown]
        refine cpuSum_congr (fun j => ?_)
        by_cases hj : j = d
        · subst hj
          unfold costAhead
          rw [ite_eq_right (fun h => by rw [htk'] at h; omega), ite_eq_right (fun h => by omega)]
        · rw [hother j hj]
      have hlp : lockPart K (step prog s d v) ((step prog s d v).cpu d) =
          lockPart K s (s.cpu d) := by
        simp only [lockPart, ht, ht', ite_true, hq', htk', hown, hs, ite_false, hsecm, hw]
      unfold muW
      rw [hr1, hr2, hlp]
      refine ⟨Nat.le_refl _, fun ha => ?_⟩
      exfalso
      unfold AwW at ha
      rw [ite_eq_left ⟨ht, hs⟩] at ha
      exact hs ((holds_tenure.1 ha).2.2).symm
  · have hnt := ht
    unfold inTenure at hnt
    have hlp0 : lockPart K s (s.cpu d) = 0 := lockPart_out ht
    pc_cases (s.cpu d).pc : 34 .. 75 with hp
    all_goals first | omega | skip
    all_goals
      first
      | (guard_hyp hp : (s.cpu d).pc = 41
         -- the ticket's fetch
         have ht' : inTenure ((step prog s d v).cpu d).pc := by
           step_simp hp prog_eq with [progL]; simp [inTenure, upd_same]
         have hns' : ¬ inSec ((step prog s d v).cpu d).pc := by
           step_simp hp prog_eq with [progL]; simp [inSec, upd_same]
         have hpc' : ((step prog s d v).cpu d).pc = 42 := by
           step_simp hp prog_eq with [progL]; simp [upd_same]
         have hw := wait_le hK hr' d
         have hsm : SECM ((step prog s d v).cpu d) = 34 := by
           unfold SECM; rw [ite_eq_right (by omega)]; rfl
         have hlp : lockPart K (step prog s d v) ((step prog s d v).cpu d) ≤ LKE K n := by
           unfold lockPart
           rw [ite_eq_left ht']
           split
           · have := ownerRank_poll_le ht' hns'
             unfold ownerCost
             rw [ite_eq_right hns']
             unfold LKE; omega
           · unfold LKE; omega
         have hch : charge K (s.cpu d) = 0 := by simp [charge, hp]
         have h1 : restW K n (s.cpu d) = 2 + LKE K n := by simp [restW, hp]
         have h2 : restW K n ((step prog s d v).cpu d) = 1 := by simp [restW, hpc']
         unfold muW
         rw [hlp0, hch, h1, h2]
         exact ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun _ => by omega⟩)
      | (guard_hyp hp : (s.cpu d).pc = 74
         have hch : charge K (s.cpu d) = 0 := by simp [charge, hp]
         have h1 : restW K n (s.cpu d) = 1 := by simp [restW, hp]
         refine ⟨fun h => ?_, fun _ => by unfold muW; omega⟩
         exfalso; revert h
         step_simp hp prog_eq with [progL]
         simp [inWork, upd_same])
      | (-- a step of the enqueue before its ticket
         have ht' : ¬ inTenure ((step prog s d v).cpu d).pc := by
           step_simp hp prog_eq with [progL]
           simp only [upd_same]
           (try split) <;> simp [inTenure]
         have hdec : restW K n ((step prog s d v).cpu d) + 1 + charge K (s.cpu d) ≤
             restW K n (s.cpu d) := by
           step_simp hp prog_eq with [progL]
           simp only [upd_same]
           (try split) <;> simp [restW, charge, hp] <;> omega
         unfold muW
         rw [hlp0, lockPart_out ht']
         exact ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun _ => by omega⟩)

/-- **One enqueue is bounded, charges and all.** From the thread's
assignment (34) to past the `preempt_enable` after the release, the
enqueue's CPU and the holders it waits behind take, with what each
step is charged, at most `WORK_OF K n`. -/
theorem work_bounded (hK : K.OK) (d : Fin n) (hr : Reach prog (init n) s)
    (hp : (s.cpu d).pc = 34) {σ : Trace n} {c : Nat}
    (ha : Charged K (InWork d) (AwW d) s σ c) : c ≤ WORK_OF K n := by
  have hm : muW K s d = WORK_OF K n := by
    have h2 : lockPart K s (s.cpu d) = 0 := lockPart_out (by unfold inTenure; omega)
    unfold muW
    rw [h2]
    simp [restW, hp, WORK_OF]
  rw [← hm]
  refine Charged.bound (I := fun _ => True) (M := fun s => muW K s d) ?_ hr trivial ha
  intro s k v hr _ hP
  by_cases hk : k = d
  · subst hk
    obtain ⟨h1, h2⟩ := muW_own hK hr k v hP
    exact ⟨fun hP' => ⟨trivial, h1 hP'⟩, fun hP' _ => h2 hP'⟩
  · have hc : (step prog s k v).cpu d = s.cpu d := step_cpu_other prog s k d v (Ne.symm hk)
    have h1 := lockPart_other hK hr d k hk v
    refine ⟨fun _ => ⟨trivial, ?_, fun ha => ?_⟩, fun hP' _ => ?_⟩
    · show muW K (step prog s k v) d ≤ muW K s d
      unfold muW; rw [hc]; omega
    · show muW K (step prog s k v) d + 1 + charge K (s.cpu k) ≤ muW K s d
      unfold AwW at ha
      split at ha
      · rename_i c1
        have := h1.2 c1.1 c1.2 ha
        unfold muW; rw [hc]; omega
      · exact absurd ha hk
    · exact absurd hP (by unfold InWork at hP' ⊢; rwa [hc] at hP')

/-- Someone is always awaited: a ticket ahead has its holder, a
PENDING link its pusher. -/
theorem awaited_exists (hn : n ≤ Scheduler.Loop.NCPU) (hr : Reach prog (init n) s) (d : Fin n) :
    ∃ k, Aw d s k := by
  have hL := link_reach hn hr
  unfold Aw
  split
  · rename_i c1
    have hb := held_bounds hr (holds_self c1.1)
    exact tickets_covered hr _ _ (Nat.le_refl _) (by omega)
  · split
    · rename_i c2
      exact hL.linker d c2.1.1 c2.1.2 c2.2
    · exact ⟨d, rfl⟩

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4.pass_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pass_bounded

end Scheduler.Whole4
