-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_tickets
import concurrency.lockorder_bound

/-! # Waiting for an issued queue ticket

Once its ticket is served, a picker can keep an enqueue waiting through
the scan of four levels. The budget includes its poll and the release.
Every outstanding ticket has a unique holder. Weight each earlier ticket
by CORE and charge the remaining rank of the holder now being served.
These are steps of Whole4 before accounting for the checked wrappers.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
namespace Scheduler.Whole4
open Model
variable {n : Nat}

/-- Steps remaining in a served pick. Inside a scan iteration even
an arbitrary cursor must still have enough rank to finish that trip.
Setting the cursor to four terminates a successful scan. -/
def pickRank (c : Cpu) : Nat :=
  match c.pc with
  | 170 => 49
  | 171 => 47 + (if c.l "ps" = c.l "pk" then 1 else 5)
  | 172 => 51
  | 173 => 50
  | 174 => 47 + (if c.l "ps" = c.l "pk" then 2 else 6)
  | 175 => 47
  | 176 => 14 + 8 * (4 - c.l "pp")
  | 177 => 13 + 8 * (4 - c.l "pp")
  | 178 => 2 + max 18 (16 + 8 * (3 - c.l "pp"))
  | 179 => 1 + max 18 (16 + 8 * (3 - c.l "pp"))
  | 180 => max 18 (16 + 8 * (3 - c.l "pp"))
  | 181 => 17
  | 182 => 16
  | 183 => 15 + 8 * (4 - c.l "pp")
  | 184 => 15 + 8 * (3 - c.l "pp")
  | 185 => 14 + 8 * (4 - c.l "pp")
  | pc => if 186 ≤ pc ∧ pc ≤ 197 then 198 - pc else 0

theorem pickRank_le (c : Cpu) : pickRank c ≤ Whole3.CORE := by
  unfold pickRank Whole3.CORE; split <;> (repeat' split) <;> omega

theorem pickRank_own {s : Sys n} (k : Fin n) (v : Nat)
    (lo : 170 ≤ (s.cpu k).pc) (hi : (s.cpu k).pc ≤ 197)
    (served : (s.cpu k).l "pk" = s.g "lk_owner" ((s.cpu k).l "q")) :
    pickRank ((step prog s k v).cpu k) < pickRank (s.cpu k) := by
  pc_cases (s.cpu k).pc : 170 .. 198 with hp
  all_goals first | omega | skip
  all_goals
    step_simp hp prog_eq with [progL]
    first
    | (guard_hyp hp : (s.cpu k).pc = 171; by_cases hit : (s.cpu k).l "ps" = (s.cpu k).l "pk")
    | (guard_hyp hp : (s.cpu k).pc = 174; by_cases hit : (s.cpu k).l "ps" = (s.cpu k).l "pk")
    | (guard_hyp hp : (s.cpu k).pc = 177
       by_cases more : (s.cpu k).l "pp" < 4 <;>
         by_cases within : (s.cpu k).l "pp" < (s.cpu k).l "lw" + 1)
    | (first | guard_hyp hp : (s.cpu k).pc = 180 | guard_hyp hp : (s.cpu k).pc = 186 |
           guard_hyp hp : (s.cpu k).pc = 194
       by_cases empty : (s.cpu k).l "next" = 0)
    | (guard_hyp hp : (s.cpu k).pc = 189; by_cases empty : (s.cpu k).l "nx" = 0)
    | skip
    all_goals try rw [served] at hit
    all_goals simp [pickRank, hp, upd_apply, *] <;> (repeat' split) <;> omega


def which (p : Nat) : Option EnqueueSite :=
  if p < 80 then some .arrival else if p < 140 then some .drain
  else if p < 205 then none else some .finish

/-- Steps left in a tenure whose ticket is being served: the enqueue's
or the pick's, by where the CPU is. -/
def ownerRank (c : Cpu) : Nat := match which c.pc with
  | some site => enqueueRank site c
  | none => pickRank c


private def sameBody (p : Nat) (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun a => which a == which p)

private theorem enqueueWhich (site : EnqueueSite) : ∀ d : Fin 32,
    let p := site.poll + d.val
    (which p == some site && (prog[p]?).any (sameBody p)) = true := by
  cases site <;> decide +kernel

private theorem pickWhich : ∀ d : Fin 28, let p := 170 + d.val
    (which p == none && (prog[p]?).any (sameBody p)) = true := by decide +kernel

private theorem which_step {s : Sys n} {k : Fin n} {body : Option EnqueueSite} (v : Nat)
    (ok : (which (s.cpu k).pc == body &&
      (prog[(s.cpu k).pc]?).any (sameBody (s.cpu k).pc)) = true) :
    which (s.cpu k).pc = body ∧ which ((step prog s k v).cpu k).pc = body := by
  cases hi : prog[(s.cpu k).pc]? with
  | none => simp [hi] at ok
  | some i =>
    simp only [hi, Option.any_some, sameBody, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    exact ⟨ok.1, (ok.2.2 _ (step_pc_succs (v := v) hi ok.2.1)).trans ok.1⟩

/-- A served tenure's rank is positive, at most CORE, and every step of
its holder lowers it: of any state whose bases are levels, reachable
by the loop alone or not (Linear PEB-1165). -/
theorem owner_work_of {s : Sys n} {k : Fin n} {q : Nat} (v : Nat)
    (hP : PriorityInv s) (held : HoldsTicket (s.cpu k) q (s.g "lk_owner" q)) :
    0 < ownerRank (s.cpu k) ∧ ownerRank (s.cpu k) ≤ Whole3.CORE ∧
      ownerRank ((step prog s k v).cpu k) < ownerRank (s.cpu k) := by
  rcases ticket_site held with ⟨site, win, hq, ht⟩ | ⟨lo, hi, hq, ht⟩
  · obtain ⟨lo, hi⟩ := win
    have ok := enqueueWhich site ⟨(s.cpu k).pc - site.poll, by omega⟩
    simp only [Nat.add_sub_of_le lo] at ok
    obtain ⟨side, after⟩ := which_step v ok
    have served := ht.trans (congrArg (s.g "lk_owner") hq.symm)
    simp only [ownerRank, side, after]
    exact ⟨enqueueRank_pos_any site _ ⟨lo, hi⟩,
      Nat.le_trans (enqueueRank_le_of site _ (hP.cpus k).2) (by decide),
      enqueueRank_own site k v ⟨lo, hi⟩ served hP.bases⟩
  · have ok := pickWhich ⟨(s.cpu k).pc - 170, by omega⟩
    simp only [Nat.add_sub_of_le lo] at ok
    obtain ⟨side, after⟩ := which_step v ok
    simp only [ownerRank, side, after]
    have dec := pickRank_own k v lo hi (ht.trans (congrArg (s.g "lk_owner") hq.symm))
    exact ⟨by omega, pickRank_le _, dec⟩

/-- A served tenure's rank is positive, at most CORE, and every step of
its holder lowers it. -/
theorem owner_work {s : Sys n} {k : Fin n} {q : Nat} (v : Nat)
    (hr : Reach prog (init n) s) (held : HoldsTicket (s.cpu k) q (s.g "lk_owner" q)) :
    0 < ownerRank (s.cpu k) ∧ ownerRank (s.cpu k) ≤ Whole3.CORE ∧
      ownerRank ((step prog s k v).cpu k) < ownerRank (s.cpu k) :=
  owner_work_of v (priority_reach hr) held

/-- A tenure still at its poll has at most the section and the spin's
exit ahead of it once it is served. -/
def SECM (c : Cpu) : Nat := if 170 ≤ c.pc ∧ c.pc ≤ 197 then 47 else ENQUEUE_MAX

theorem ownerRank_poll_le {c : Cpu} (ht : inTenure c.pc) (hs : ¬ inSec c.pc) :
    ownerRank c ≤ SECM c + 6 := by
  unfold inTenure at ht; unfold inSec at hs
  by_cases hp : 170 ≤ c.pc ∧ c.pc ≤ 197
  · have hw : which c.pc = none := by unfold which; (repeat' split) <;> first | rfl | omega
    have := pickRank_le c
    simp only [ownerRank, hw, SECM, hp, and_self, ite_true]
    unfold Whole3.CORE at this; omega
  · simp only [SECM, hp, ite_false]
    by_cases h1 : c.pc ≤ 73
    · have hw : which c.pc = some .arrival := by unfold which; (repeat' split) <;> first | rfl | omega
      simp only [ownerRank, hw]
      exact enqueueRank_poll_le .arrival c (by show c.pc < 47; omega)
    · by_cases h2 : c.pc ≤ 133
      · have hw : which c.pc = some .drain := by unfold which; (repeat' split) <;> first | rfl | omega
        simp only [ownerRank, hw]
        exact enqueueRank_poll_le .drain c (by show c.pc < 107; omega)
      · have hw : which c.pc = some .finish := by unfold which; (repeat' split) <;> first | rfl | omega
        simp only [ownerRank, hw]
        exact enqueueRank_poll_le .finish c (by show c.pc < 259; omega)

/-- Count steps of the holder whose ticket the queue is currently serving.
The trace may interleave any number of steps of other CPUs. -/
theorem ticket_release_bounded {s : Sys n} (hr : Reach prog (init n) s)
    {q t : Nat} {k : Fin n} (held : HoldsTicket (s.cpu k) q t) {σ : Trace n} {count : Nat}
    (h : Awaited prog (fun s => s.g "lk_owner" q ≤ t ∧ t < s.g "lk_next" q)
      (fun s j => HoldsTicket (s.cpu j) q (s.g "lk_owner" q)) s σ count) :
    count ≤ n * Whole3.CORE := by
  let M := fun (s : Sys n) (r : Nat) => ∃ j, HoldsTicket (s.cpu j) q (s.g "lk_owner" q) ∧
    r = (t - s.g "lk_owner" q) * Whole3.CORE + ownerRank (s.cpu j)
  have ranking : Ranked prog (init n) (fun s => s.g "lk_owner" q ≤ t ∧ t < s.g "lk_next" q)
      (fun s j => HoldsTicket (s.cpu j) q (s.g "lk_owner" q)) M := by
    constructor
    · intro s r reached _ hm
      obtain ⟨j, hj, rfl⟩ := hm
      have := (owner_work 0 reached hj).1
      omega
    · intro s r i v reached pending hm pending'
      obtain ⟨j, hj, rfl⟩ := hm
      let s' := step prog s i v
      change s'.g "lk_owner" q ≤ t ∧ t < s'.g "lk_next" q at pending'
      have mono := (ticket_words_step (s := s) i v q).1
      change s.g "lk_owner" q ≤ s'.g "lk_owner" q at mono
      by_cases eq : s'.g "lk_owner" q = s.g "lk_owner" q
      · have keep := keep_issued i j v q _ (tickets_safe reached) hj (Nat.le_of_eq eq)
        have same : HoldsTicket (s'.cpu j) q (s'.g "lk_owner" q) := eq ▸ keep
        refine ⟨_, ⟨j, same, rfl⟩, ?_⟩
        simp only [show (step prog s i v).g "lk_owner" q = _ from eq,
          Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left]
        by_cases own : i = j
        · subst i; have dec := (owner_work v reached hj).2.2
          exact ⟨Nat.le_of_lt dec, fun _ => dec⟩
        · rw [step_cpu_other prog s i j v (Ne.symm own)]
          have unique := (ticket_ahead reached hj).2
          obtain ⟨u, _, only⟩ := unique
          exact ⟨Nat.le_refl _, fun other => False.elim (own ((only i other).trans (only j hj).symm))⟩
      · obtain ⟨j', hj'⟩ := tickets_covered (reached.next i v) q _ (Nat.le_refl _)
            (Nat.lt_of_le_of_lt pending'.1 pending'.2)
        refine ⟨_, ⟨j', hj', rfl⟩, ?_⟩
        have pos := (owner_work v reached hj).1
        have cap := (owner_work v (reached.next i v) hj').2.1
        change ownerRank (s'.cpu j') ≤ Whole3.CORE at cap
        have dec : (t - s'.g "lk_owner" q) * Whole3.CORE + ownerRank (s'.cpu j') <
            (t - s.g "lk_owner" q) * Whole3.CORE + ownerRank (s.cpu j) := by
          unfold Whole3.CORE at *; omega
        exact ⟨Nat.le_of_lt dec, fun _ => dec⟩
  obtain ⟨ahead, j, serves, _⟩ := ticket_ahead hr held
  have cap := (owner_work 0 hr serves).2.1
  have bound := ranking.bound hr (show M s _ from ⟨j, serves, rfl⟩) h
  unfold Whole3.CORE at *; omega


/-! ## The default checker's release work

A checked queue release searches a private array of held locks and moves
the newer entries. Charge those operations to the ticket whose release
advances the queue owner. A trace may stop partway through that search
or copy. In that case its final prefix can be charged to the still
outstanding ticket. The record added after acquire, other fixed wrapper
instructions and the checks before drawing a ticket are separate costs.
-/

open Concurrency.LockOrder

/-- Work up to a point in a returning core_drop, witnessed by its full
search and copy. For a completed release the counts can equal both totals. -/
structure DropPrefix (probes moves : Nat) : Prop where
  counted : ∃ held lock n r totalMoves, DepthReach n ∧
    findHeld held lock n = some r ∧ Forward n r.pos totalMoves ∧
    probes ≤ r.probes ∧ moves ≤ totalMoves

theorem DropPrefix.bound {p m : Nat} (h : DropPrefix p m) :
    p ≤ CORE_DEPTH ∧ m ≤ CORE_DEPTH - 1 := by
  obtain ⟨held, lock, depth, r, total, reached, found, copy, hp, hm⟩ := h.counted
  have := reachable_drop_bounded reached found copy
  omega

/-- Accumulate the checked releases of queue q up to and including ticket
t. Each change of its owner accounts for one core_drop. A final incomplete
release may already have done some work before the owner word changes. -/
inductive QueueDrops (q t : Nat) : Sys n → Trace n → Nat → Nat → Prop where
  | nil (s) : QueueDrops q t s [] 0 0
  | partialDrop {p m : Nat} {s : Sys n} : s.g "lk_owner" q ≤ t → DropPrefix p m → QueueDrops q t s [] p m
  | same {σ : Trace n} {p m : Nat} {s : Sys n} {k : Fin n} {v : Nat} :
      (step prog s k v).g "lk_owner" q = s.g "lk_owner" q →
      QueueDrops q t (step prog s k v) σ p m → QueueDrops q t s ((k, v) :: σ) p m
  | release {p m : Nat} {σ : Trace n} {restP restM : Nat}
      {s : Sys n} {k : Fin n} {v : Nat} : s.g "lk_owner" q ≤ t →
      (step prog s k v).g "lk_owner" q = s.g "lk_owner" q + 1 → DropPrefix p m →
      QueueDrops q t (step prog s k v) σ restP restM →
      QueueDrops q t s ((k, v) :: σ) (p + restP) (m + restM)

private theorem QueueDrops.remaining {q t p m : Nat} {s : Sys n} {σ : Trace n}
    (h : QueueDrops q t s σ p m) :
    p ≤ (t + 1 - s.g "lk_owner" q) * CORE_DEPTH ∧
    m ≤ (t + 1 - s.g "lk_owner" q) * (CORE_DEPTH - 1) := by
  induction h with
  | nil => simp
  | partialDrop pending part =>
    have := part.bound
    unfold CORE_DEPTH at *; omega
  | same same _ ih => simpa only [same] using ih
  | release pending advanced part _ ih =>
    rw [advanced] at ih
    have := part.bound
    unfold CORE_DEPTH at *; omega

/-- Work attributable to an issued ticket through release, including
a trace ending inside the checker's last core_drop. The first count is
awaited Whole4 steps, the next two are C array comparisons and moves. -/
theorem checked_ticket_work {s : Sys n} (hr : Reach prog (init n) s)
    {q t : Nat} {k : Fin n} (held : HoldsTicket (s.cpu k) q t) {σ : Trace n}
    {count probes moves : Nat}
    (work : Awaited prog (fun s => s.g "lk_owner" q ≤ t ∧ t < s.g "lk_next" q)
      (fun s j => HoldsTicket (s.cpu j) q (s.g "lk_owner" q)) s σ count)
    (drops : QueueDrops q t s σ probes moves) :
    count ≤ n * Whole3.CORE ∧ probes ≤ n * CORE_DEPTH ∧ moves ≤ n * (CORE_DEPTH - 1) := by
  have ahead := (ticket_ahead hr held).1
  have budget := drops.remaining
  refine ⟨ticket_release_bounded hr held work, ?_⟩
  unfold CORE_DEPTH at *; omega

end Scheduler.Whole4
