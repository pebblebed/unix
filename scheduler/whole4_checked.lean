-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_wait
import concurrency.lockorder_cost

/-! # One checked run-queue operation, wrapper entry through ticket release

The caller pays admission once. After issue, count steps of the CPU
whose ticket this queue is serving, as in ticket_release_bounded.
Fuse the successful poll with the checker's subsequent record, and the
release fetch-add with the preceding core_drop. A slice starting or ending
inside a fused step costs at most that step. Competing CPUs can interleave
while the holder does either piece of private bookkeeping.
-/
set_option warningAsError true
set_option maxRecDepth 16000
namespace Scheduler.Whole4
open Model Concurrency.LockOrder
variable {n : Nat}

/-- True from the successful poll through the instruction after release.
That last PC makes the successor check apply to the release as well. -/
private def recorded (p : Nat) : Bool :=
  (47 ≤ p && p ≤ 74) || (107 ≤ p && p ≤ 134) ||
  (175 ≤ p && p ≤ 198) || (259 ≤ p && p ≤ 286)

/-- The four edges that can charge recordPath. Instructions in a
held tenure are plain, so their next PCs are among these successors. -/
theorem record_edges :
    ((List.range prog.length).flatMap fun p =>
      if recorded p then [] else
        (((prog[p]?).toList.flatMap (fun i => i.succs p)).filter recorded).map (p, ·)) =
      [(43, 47), (103, 107), (171, 175), (255, 259)] := by decide +kernel

private def sectionPC (p : Nat) : Bool :=
  (47 ≤ p && p ≤ 73) || (107 ≤ p && p ≤ 133) ||
  (175 ≤ p && p ≤ 197) || (259 ≤ p && p ≤ 285)

private theorem section_edges : allPcs prog 299 (fun p => !sectionPC p)
    (fun p i => i.plain && (i.succs p).all recorded) = true := by decide +kernel

private theorem after_record {s : Sys n} {k : Fin n} {q t : Nat} (v : Nat)
    (held : HoldsTicket (s.cpu k) q t) (done : recorded (s.cpu k).pc = true) :
    recorded ((step prog s k v).cpu k).pc = true := by
  have inside : sectionPC (s.cpu k).pc = true ∧ (s.cpu k).pc < 299 := by
    rcases ticket_site held with ⟨site, win, _, _⟩ | ⟨_, _, _, _⟩
    · cases site <;> simp [enqueueTenure, EnqueueSite.poll] at win
      all_goals simp [recorded] at done; simp [sectionPC]; omega
    · simp [recorded] at done; simp [sectionPC]; omega
  obtain ⟨i, hi, checked⟩ := allPcs_get section_edges inside.2 (by simp [inside.1])
  simp only [Bool.and_eq_true, List.all_eq_true] at checked
  exact checked.2 _ (step_pc_succs (v := v) hi checked.1)

/-- The admission cut is the actual fetch-add in each of the three
enqueues or the pick. It produces the ticket that the suffix measures. -/
def Draws (c : Cpu) (q : Nat) : Prop :=
  ((c.pc = 41 ∨ c.pc = 101 ∨ c.pc = 253) ∧ c.l "eq" = q) ∨
  (c.pc = 169 ∧ c.l "q" = q)

private theorem draws_issued {s : Sys n} (k : Fin n) (v : Nat) {q : Nat}
    (fetch : Draws (s.cpu k) q) :
    HoldsTicket ((step prog s k v).cpu k) q (s.g "lk_next" q) := by
  have inc : (step prog s k v).g "lk_next" q = s.g "lk_next" q + 1 := by
    rcases fetch with ⟨(pc | pc | pc), rfl⟩ | ⟨pc, rfl⟩
    all_goals step_simp pc prog_eq with [progL]; simp [Store.set_def]
  rcases (ticket_words_step (s := s) k v q).2 with no | ⟨_, fresh⟩
  · omega
  · exact fresh

private abbrev pending (q t : Nat) (s : Sys n) :=
  s.g "lk_owner" q ≤ t ∧ t < s.g "lk_next" q

private abbrev serving (q : Nat) (s : Sys n) (k : Fin n) :=
  HoldsTicket (s.cpu k) q (s.g "lk_owner" q)

/-- Extra source steps at an awaited instruction. The successful poll
has the only edge into the recorded region. On release, charge the
private-array work that precedes the increment of this queue's owner:
a returning drop of a run-queue lock, which finds it newest.
At every other instruction the extra charge is zero. -/
inductive Extra (q : Nat) (s : Sys n) (k : Fin n) (v : Nat) : Nat → Prop where
  | same (owner : (step prog s k v).g "lk_owner" q = s.g "lk_owner" q) :
      Extra q s k v (if !recorded (s.cpu k).pc && recorded ((step prog s k v).cpu k).pc
                     then recordPath.length else 0)
  | release {p m : Nat} (advance : (step prog s k v).g "lk_owner" q = s.g "lk_owner" q + 1)
      (drop : QueueDropPrefix p m) : Extra q s k v (dropCost p m)

/-- A checked trace after ticket issue. A hit counts the underlying
Whole4 instruction once. Its extra work may be a slice of the attached
checker block, so a bound also covers a boundary inside that block. -/
inductive CheckedTrace (q t : Nat) : Sys n → Trace n → Nat → Nat → Prop where
  | nil (s) : CheckedTrace q t s [] 0 0
  | hit {full charged : Nat} {σ : Trace n} {base extra : Nat}
      {s : Sys n} {k : Fin n} {v : Nat} : pending q t s → serving q s k →
      Extra q s k v full → charged ≤ full →
      CheckedTrace q t (step prog s k v) σ base extra →
      CheckedTrace q t s ((k,v) :: σ) (base + 1) (extra + charged)
  | miss {σ : Trace n} {base extra : Nat}
      {s : Sys n} {k : Fin n} {v : Nat} : pending q t s → ¬ serving q s k →
      CheckedTrace q t (step prog s k v) σ base extra →
      CheckedTrace q t s ((k,v) :: σ) base extra

/-- Attach complete checker blocks to any underlying awaited trace, for
any observations of the C drop paths. An advance always costs the supplied
drop and a successful poll always costs the record. Thus the bound applies
even when every attached block runs in full. -/
def fullExtras (q : Nat) (drop : Sys n → Fin n → Nat → Nat × Nat)
    (s : Sys n) : Trace n → Nat
  | [] => 0
  | (k, v) :: rest =>
    let next := step prog s k v
    let cost := if serving q s k then
        if next.g "lk_owner" q ≠ s.g "lk_owner" q then
          dropCost (drop s k v).1 (drop s k v).2
        else if !recorded (s.cpu k).pc && recorded (next.cpu k).pc then recordPath.length else 0
      else 0
    cost + fullExtras q drop next rest

theorem checked_trace_full {q t base : Nat} {s : Sys n} {σ : Trace n}
    (ordinary : Awaited prog (pending q t) (serving q) s σ base)
    (drop : Sys n → Fin n → Nat → Nat × Nat)
    (observed : ∀ r k v, (step prog r k v).g "lk_owner" q = r.g "lk_owner" q + 1 →
      QueueDropPrefix (drop r k v).1 (drop r k v).2) :
    CheckedTrace q t s σ base (fullExtras q drop s σ) := by
  induction ordinary with
  | nil => exact .nil _
  | @hit s k v rest count active own _ ih =>
    rcases owner_same_or_next (s := s) k v q with eq | advance
    · simpa only [fullExtras, own, ite_true, eq, ne_self_iff_false, ite_false, Nat.add_comm] using
        (CheckedTrace.hit active own (.same eq) (Nat.le_refl _) ih)
    · have ne : (step prog s k v).g "lk_owner" q ≠ s.g "lk_owner" q := by omega
      rw [fullExtras, ite_eq_left own, ite_eq_left ne, Nat.add_comm (dropCost _ _)]
      exact CheckedTrace.hit active own (.release advance (observed s k v advance)) (Nat.le_refl _) ih
  | miss active other _ ih =>
    simpa only [fullExtras, other, ite_false, Nat.zero_add] using CheckedTrace.miss active other ih

private theorem CheckedTrace.project {q t base extra} {s : Sys n} {σ}
    (h : CheckedTrace q t s σ base extra) : Awaited prog (pending q t) (serving q) s σ base := by
  induction h with
  | nil => exact .nil _
  | hit active own _ _ _ ih => exact .hit active own ih
  | miss active other _ ih => exact .miss active other ih

private theorem CheckedTrace.finished {q t base extra} {s : Sys n} {σ}
    (h : CheckedTrace q t s σ base extra) (done : t < s.g "lk_owner" q) : extra = 0 := by
  cases h with
  | nil => rfl
  | hit active _ _ _ _ => exact False.elim ((Nat.not_le_of_lt done) active.1)
  | miss active _ _ => exact False.elim ((Nat.not_le_of_lt done) active.1)

private def recordLeft (c : Cpu) : Nat := if recorded c.pc then 0 else recordPath.length

private theorem record_once {s : Sys n} {q t : Nat} {k : Fin n} (v : Nat)
    (held : HoldsTicket (s.cpu k) q t) :
    recordLeft ((step prog s k v).cpu k) +
      (if !recorded (s.cpu k).pc && recorded ((step prog s k v).cpu k).pc then recordPath.length else 0)
      = recordLeft (s.cpu k) := by
  cases before : recorded (s.cpu k).pc
  · cases after : recorded ((step prog s k v).cpu k).pc <;> simp [recordLeft, before, after]
  · simp [recordLeft, before, after_record v held before]

private theorem CheckedTrace.remaining {q t base extra : Nat} {s : Sys n} {σ}
    (trace : CheckedTrace q t s σ base extra) (hr : Reach prog (init n) s)
    {j : Fin n} (holder : serving q s j) :
    extra ≤ (t - s.g "lk_owner" q) * (recordPath.length + QUEUE_DROP_MAX) +
      recordLeft (s.cpu j) + QUEUE_DROP_MAX := by
  induction trace generalizing j with
  | nil => omega
  | @hit full charged σ base extra s i v active serves event slice tail ih =>
    obtain ⟨u, _, unique⟩ := (ticket_ahead hr holder).2
    have me := (unique i serves).trans (unique j holder).symm
    subst i
    cases event with
    | same eq =>
      have keep := keep_issued j j v q _ (tickets_safe hr) holder (Nat.le_of_eq eq)
      have next := ih (hr.next j v) (show serving q (step prog s j v) j from by simpa only [serving, eq] using keep)
      rw [eq] at next
      have once := record_once v holder
      omega
    | release advance drop =>
      have cap := queue_drop_le drop
      by_cases last : t = s.g "lk_owner" q
      · have done := tail.finished (by omega)
        omega
      · have old := (ticket_words_step (s := s) j v q).2
        have live := active.2
        have room : (step prog s j v).g "lk_owner" q < (step prog s j v).g "lk_next" q := by
          have lo := active.1
          rcases old with a | ⟨a, _⟩ <;> omega
        obtain ⟨nextCPU, held⟩ := tickets_covered (hr.next j v) q _ (Nat.le_refl _) room
        have rest := ih (hr.next j v) held
        rw [advance] at rest
        have left : recordLeft ((step prog s j v).cpu nextCPU) ≤ recordPath.length := by
          unfold recordLeft; split <;> omega
        have dist : t - s.g "lk_owner" q = (t - (s.g "lk_owner" q + 1)) + 1 := by
          have lo := active.1; omega
        rw [dist, Nat.succ_mul]; omega
  | @miss σ base extra s i v active other tail ih =>
    have neq : i ≠ j := fun eq => other (eq ▸ holder)
    have eq : (step prog s i v).g "lk_owner" q = s.g "lk_owner" q :=
      served_owner_stable v neq hr holder
    have keep := keep_issued i j v q _ (tickets_safe hr) holder (Nat.le_of_eq eq)
    have next := ih (hr.next i v) (show serving q (step prog s i v) j from by simpa only [serving, eq] using keep)
    simpa only [eq, step_cpu_other prog s i j v (Ne.symm neq)] using next

def CHECKED_QUEUE_MAX (n : Nat) : Nat :=
  ADMISSION_MAX + n * (Whole3.CORE + recordPath.length + QUEUE_DROP_MAX)

/- Join a successful admission count with the post-fetch bounds. -/
private theorem issued_bound {s : Sys n} (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) {q : Nat} (fetch : Draws (s.cpu k) q)
    {rqOff pinOff off tests depth leaves}
    (lookup : QueueLookup rqOff pinOff off tests) (depthOK : DepthReach depth)
    (check : Forward depth 0 leaves.length) (gate : depth ≤ RQ_UNDER) {σ base extra}
    (trace : CheckedTrace q (s.g "lk_next" q) (step prog s k v) σ base extra) :
    admissionCost tests leaves + base + extra ≤ CHECKED_QUEUE_MAX n := by
  have fresh := draws_issued k v fetch
  have reach := hr.next k v
  have before := admission_le lookup depthOK check gate
  have ordinary := ticket_release_bounded reach fresh trace.project
  obtain ⟨ahead, j, holder, _⟩ := ticket_ahead reach fresh
  have checker := trace.remaining reach holder
  have left : recordLeft ((step prog s k v).cpu j) ≤ recordPath.length := by
    unfold recordLeft; split <;> omega
  unfold CHECKED_QUEUE_MAX
  have slots : (s.g "lk_next" q - (step prog s k v).g "lk_owner" q + 1) *
      (recordPath.length + QUEUE_DROP_MAX) ≤ n * (recordPath.length + QUEUE_DROP_MAX) :=
    Nat.mul_le_mul_right _ ahead
  rw [Nat.succ_mul] at slots
  rw [show Whole3.CORE + recordPath.length + QUEUE_DROP_MAX =
      Whole3.CORE + (recordPath.length + QUEUE_DROP_MAX) by omega, Nat.mul_add]
  omega

/-- Entry to the actual acquire at arrival, drain, pick or finish. -/
def AcquireEntry (c : Cpu) (q : Nat) : Prop :=
  ((c.pc = 40 ∨ c.pc = 100 ∨ c.pc = 252) ∧ c.l "eq" = q) ∨
  (c.pc = 168 ∧ c.l "q" = q)

/-- In Whole4 exactly one local instruction, preempt_disable, precedes
the fetch. Other CPUs can step anywhere in the caller's admission. -/
inductive ToFetch (k : Fin n) : Sys n → Sys n → Prop where
  | own s v : ToFetch k s (step prog s k v)
  | before {s r} (j v) : j ≠ k → ToFetch k (step prog s j v) r → ToFetch k s r
  | after {s r} (j v) : ToFetch k s r → j ≠ k → ToFetch k s (step prog r j v)

private theorem ToFetch.draws {s r : Sys n} {k : Fin n} {q : Nat}
    (h : ToFetch k s r) (hr : Reach prog (init n) s) (entry : AcquireEntry (s.cpu k) q) :
    Reach prog (init n) r ∧ Draws (r.cpu k) q := by
  induction h with
  | own s v =>
    refine ⟨hr.next k v, ?_⟩
    rcases entry with ⟨(pc | pc | pc), rfl⟩ | ⟨pc, rfl⟩
    all_goals step_simp pc prog_eq with [progL]; simp [Draws]
  | before j v diff _ ih =>
    apply ih (hr.next j v)
    rwa [step_cpu_other prog _ j k v (Ne.symm diff)]
  | after j v _ diff ih =>
    obtain ⟨reached, fetch⟩ := ih hr entry
    exact ⟨reached.next j v, by rwa [step_cpu_other prog _ j k v (Ne.symm diff)]⟩

/-- The successful queue lookup uses the ccb[] field offset selected by
RQ_LOCK(q), in constant time independent of MAX_CPUS (PEB-1129). -/
structure Admission (q : Fin (2 * Loop.MAXCPUS)) where
  rqOff : Nat
  pinOff : Nat
  tests : Nat
  depth : Nat
  leaves : List Bool
  lookup : QueueLookup rqOff pinOff
    (if q.val < Loop.MAXCPUS then rqOff else pinOff) tests
  reachableDepth : DepthReach depth
  checks : Forward depth 0 leaves.length
  /-- core_check's first test, passed: the acquire returned. -/
  gate : depth ≤ RQ_UNDER

/-- One checked operation from wrapper entry to the release fetch-add.
The private-array observations describe returning C paths. Ordinary
interleaved work and the identity of each awaited holder come from
Whole4. The cost correspondence with trusted C is in lockorder_cost. -/
theorem checked_queue_bounded {s r : Sys n} {q : Fin (2 * Loop.MAXCPUS)} {k : Fin n}
    (hr : Reach prog (init n) s) (entry : AcquireEntry (s.cpu k) q)
    (admit : Admission q) (toFetch : ToFetch k s r) (v : Nat) {σ base extra}
    (trace : CheckedTrace q (r.g "lk_next" q) (step prog r k v) σ base extra) :
    admissionCost admit.tests admit.leaves + base + extra ≤ CHECKED_QUEUE_MAX n := by
  obtain ⟨reached, fetch⟩ := toFetch.draws hr entry
  exact issued_bound reached k v fetch admit.lookup admit.reachableDepth admit.checks admit.gate trace

/-- The same bound for every ordinary awaited trace when every attached
wrapper block is charged in full, with observations from the C paths. -/
theorem full_queue_bounded {s r : Sys n} {q : Fin (2 * Loop.MAXCPUS)} {k : Fin n}
    (hr : Reach prog (init n) s) (entry : AcquireEntry (s.cpu k) q)
    (admit : Admission q) (toFetch : ToFetch k s r) (v : Nat) {σ base}
    (work : Awaited prog (pending q (r.g "lk_next" q)) (serving q) (step prog r k v) σ base)
    (drop : Sys n → Fin n → Nat → Nat × Nat)
    (observed : ∀ a j x, (step prog a j x).g "lk_owner" q = a.g "lk_owner" q + 1 →
      QueueDropPrefix (drop a j x).1 (drop a j x).2) :
    admissionCost admit.tests admit.leaves + base + fullExtras q drop (step prog r k v) σ ≤
      CHECKED_QUEUE_MAX n :=
  checked_queue_bounded hr entry admit toFetch v (checked_trace_full work drop observed)

theorem checked_queue_max_eq (n : Nat) : CHECKED_QUEUE_MAX n = 231 + n * 93 := by rfl

theorem checked_queue_max_four : CHECKED_QUEUE_MAX 4 = 603 := by decide

end Scheduler.Whole4
