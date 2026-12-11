-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4
import scheduler.whole3_live
import model.Frame
import model.Progress
import model.Tactics

/-! # The under-lock enqueue in the scheduler loop

Each of the three copies reads the base priority after acquiring the
queue lock. Bound the section in its owner's steps, even when steps
of other CPUs are interleaved.
-/
set_option warningAsError true
set_option maxRecDepth 16000
namespace Scheduler.Whole4
open Model

variable {n : Nat}

/-- Thread creation supplies a valid base. A context switch saves and
restores the creator's choice along with its other locals. The base
the pick's limit reads (`lbs`; Linear PEB-726) is one too. -/
private def ValidPriorities (l : String → Nat) : Prop :=
  (l "bp" < RunQueue3.NPRIO ∧ l "lbs" < RunQueue3.NPRIO) ∧ l "ebs" < RunQueue3.NPRIO

structure PriorityInv (s : Sys n) : Prop where
  bases : ∀ t, s.g "prio" t < RunQueue3.NPRIO
  cpus : ∀ k, ValidPriorities (s.cpu k).l
  saved : ∀ t, ValidPriorities (s.ctx t).l

private def priorityOK (i : Instr) : Bool :=
  i == .choose "bp" (.lit RunQueue3.NPRIO) ||
  i == .store (Ref.at "prio" (.var "t")) (.var "bp") ||
  i == .load "ebs" (Ref.at "prio" (.var "et")) ||
  i == .load "lbs" (Ref.at "prio" (.var "cur")) ||
  (i.keepsW "prio" && i.def? != some "bp" && i.def? != some "ebs" && i.def? != some "lbs")

private theorem priorities_checked : prog.all priorityOK = true := by decide

private theorem priority_step (s : Sys n) (k : Fin n) (v : Nat) (h : PriorityInv s) :
    PriorityInv (step prog s k v) := by
  cases hi : prog[(s.cpu k).pc]? with
  | none => rwa [step_none hi]
  | some i =>
    have ok := List.all_eq_true.mp priorities_checked i (List.mem_of_getElem? hi)
    by_cases plain : i.plain = true
    · rw [step_plain hi plain]
      simp only [priorityOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at ok
      refine ⟨?_, ?_, h.saved⟩
      · intro t
        change (execInstr s.g (s.cpu k) v i).1 "prio" t < _
        rcases ok with ((((rfl | rfl) | rfl) | rfl) | ⟨⟨⟨hw, _⟩, _⟩, _⟩)
        · exact h.bases t
        · simp [execInstr, Store.set, Ref.at, Ref.eval, Expr.eval]
          split <;> first | exact (h.cpus k).1.1 | exact h.bases t
        · exact h.bases t
        · exact h.bases t
        · rw [exec_keepsW hw]; exact h.bases t
      · intro j
        change ValidPriorities (upd s.cpu k (execInstr s.g (s.cpu k) v i).2 j).l
        by_cases hj : j = k
        · subst j; rw [upd_same]
          rcases ok with ((((rfl | rfl) | rfl) | rfl) | ⟨⟨⟨_, bp⟩, bs⟩, lbs⟩)
          · refine ⟨⟨?_, (h.cpus k).1.2⟩, (h.cpus k).2⟩
            simp only [execInstr, Expr.eval, upd_same]
            change (if v < RunQueue3.NPRIO then v else 0) < RunQueue3.NPRIO
            split <;> first | assumption | decide
          · exact h.cpus k
          · exact ⟨(h.cpus k).1, by simpa [execInstr, Ref.at, Ref.eval, Expr.eval] using h.bases ((s.cpu k).l "et")⟩
          · exact ⟨⟨(h.cpus k).1.1,
              by simpa [execInstr, Ref.at, Ref.eval, Expr.eval] using h.bases ((s.cpu k).l "cur")⟩,
              (h.cpus k).2⟩
          · unfold ValidPriorities
            rw [Wait.exec_keeps _ _ _ bp, Wait.exec_keeps _ _ _ bs, Wait.exec_keeps _ _ _ lbs]
            exact h.cpus k
        · rw [upd_ne _ _ _ _ hj]; exact h.cpus j
    · cases i with
      | switch a b =>
        simp only [step, hi]
        refine ⟨h.bases, ?_, ?_⟩
        · intro j
          simp only [upd_apply]
          split <;> simp_all only [h.cpus]
          split <;> simp_all only [h.cpus, h.saved]
        · intro t
          simp only [upd_apply]; split <;> simp_all only [h.cpus, h.saved]
      | ctxinit t pc =>
        simp only [step, hi]
        refine ⟨h.bases, ?_, ?_⟩
        · intro j
          simp only [upd_apply]; split <;> simp_all only [h.cpus]
        · intro j
          simp only [upd_apply]; split <;> simp_all only [h.cpus, h.saved]
      | _ => exact absurd rfl plain

/-- The base's invariant in step form: of any state that has it, not
only one the loop reaches alone (for the joined system of
scheduler/whole4_la.lean; Linear PEB-1171, PEB-1165). -/
theorem priorityInv_step (s : Sys n) (k : Fin n) (v : Nat) (h : PriorityInv s) :
    PriorityInv (step prog s k v) := priority_step s k v h

theorem priority_reach {s : Sys n} (hr : Reach prog (init n) s) : PriorityInv s := by
  have base : 0 < RunQueue3.NPRIO := by decide
  exact Reach.inv (P := PriorityInv)
    ⟨fun _ => base, fun _ => ⟨⟨base, base⟩, base⟩, fun _ => ⟨⟨base, base⟩, base⟩⟩ priority_step hr

/-- The base a scan holds in its local is a level. -/
theorem scan_base_lt {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) :
    (s.cpu k).l "ebs" < RunQueue3.NPRIO := ((priority_reach hr).cpus k).2

/-- The base the pick's limit holds in its local is a level (Linear
PEB-726): its scan ends within the levels. -/
theorem limit_base_lt {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) :
    (s.cpu k).l "lbs" < RunQueue3.NPRIO := ((priority_reach hr).cpus k).1.2

/-- The same of any state with the invariant (the joined system's). -/
theorem PriorityInv.limit_base {s : Sys n} (h : PriorityInv s) (k : Fin n) :
    (s.cpu k).l "lbs" < RunQueue3.NPRIO := (h.cpus k).1.2

inductive EnqueueSite where
  | arrival | drain | finish
  deriving DecidableEq

def EnqueueSite.first : EnqueueSite → Nat
  | .arrival => 47 | .drain => 107 | .finish => 259

/-- The queue exchange through the ticket release. The only operands
that vary across copies are the targets of local jumps. -/
private def sectionCode (a : Nat) : List Instr := [
    .xchg "_" (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1)),
    .load "ebs" (Ref.at "prio" (.var "et")),
    .assign "esq" (.lit 0),
    .br (.lt (.var "esq") (.var "ebs")) (a + 12),
    .load "ebk" (Ref.at "back" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),
    .load "eln" (Ref.at "lent" (.add (.mul (.var "et") (.lit 4)) (.var "esq"))),
    .br (.ne (.var "ebk") (.var "eln")) (a + 10),
    .assign "ep" (.var "esq"),
    .jmp (a + 13),
    .jmp (a + 10),
    .assign "esq" (.add (.var "esq") (.lit 1)),
    .jmp (a + 3),
    .assign "ep" (.var "ebs"),
    .assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep")),
    .store (Ref.at "qnext" (.var "et")) (.sym "THREAD_NONE" 0),
    .load "eh" (Ref.at "qhead" (.var "ei")),
    .br (.eq (.var "eh") (.sym "THREAD_NONE" 0)) (a + 20),
    .store (Ref.at "qprev" (.var "et")) (.sym "THREAD_NONE" 0),
    .store (Ref.at "qhead" (.var "ei")) (.var "et"),
    .jmp (a + 23),
    .load "el" (Ref.at "qtail" (.var "ei")),
    .store (Ref.at "qprev" (.var "et")) (.var "el"),
    .store (Ref.at "qnext" (.var "el")) (.var "et"),
    .store (Ref.at "qtail" (.var "ei")) (.var "et"),
    .store (Ref.at "qlv" (.var "et")) (.var "ep"),
    .store (Ref.at "state" (.var "et")) (.lit 2),
    .fetchAdd "_" (Ref.at "lk_owner" (.var "eq")) (.lit 1)]

private theorem section_at (site : EnqueueSite) : ∀ d : Fin 27,
    prog[site.first + d.val]? = (sectionCode site.first)[d.val]? := by
  cases site <;> decide +kernel

def ENQUEUE_MAX : Nat := 16 + 6 * (RunQueue3.NPRIO - 1)

/-- Steps left including the release. From the loop test (offset 3)
a full trip costs six; either arm of the link takes three steps. -/
private def sectionRest (d bs sq : Nat) : Nat :=
  match d with
  | 0 => ENQUEUE_MAX
  | 1 => ENQUEUE_MAX - 1
  | 2 => 14 + 6 * bs
  | 3 => 13 + 6 * (bs - sq)
  | 4 => 18 + 6 * (bs - (sq + 1))
  | 5 => 17 + 6 * (bs - (sq + 1))
  | 6 => 16 + 6 * (bs - (sq + 1))
  | 7 => 13
  | 8 => 12
  | 9 => 16 + 6 * (bs - (sq + 1))
  | 10 => 15 + 6 * (bs - (sq + 1))
  | 11 => 14 + 6 * (bs - sq)
  | 12 => 12
  | 13 => 11
  | 14 => 10
  | 15 => 9
  | 16 => 8
  | d => 27 - d - (if d ≤ 19 then 3 else 0)

def inSection (site : EnqueueSite) (c : Cpu) : Prop :=
  site.first ≤ c.pc ∧ c.pc < site.first + 27

def sectionRank (site : EnqueueSite) (c : Cpu) : Nat :=
  sectionRest (c.pc - site.first) (c.l "ebs") (c.l "esq")

private theorem section_own {s : Sys n} (site : EnqueueSite) (k : Fin n) (v : Nat)
    (hp : inSection site (s.cpu k)) (hb : ∀ t, s.g "prio" t < RunQueue3.NPRIO) :
    sectionRank site ((step prog s k v).cpu k) < sectionRank site (s.cpu k) := by
  obtain ⟨hlo, hhi⟩ := hp
  let d := (s.cpu k).pc - site.first
  have hpc : (s.cpu k).pc = site.first + d := by dsimp [d]; omega
  have hlt : d < 27 := by dsimp [d]; omega
  have hins := section_at site ⟨d, hlt⟩
  change prog[site.first + d]? = (sectionCode site.first)[d]? at hins
  rw [← hpc] at hins
  have hbase := hb ((s.cpu k).l "et")
  simp only [RunQueue3.NPRIO] at hbase
  pc_cases d : 0 .. 27 with hd
  all_goals first | omega | skip
  all_goals
    simp only [hd, sectionCode, List.getElem?_cons_succ, List.getElem?_cons_zero] at hins
    rw [step_cpu hins (by rfl)]
    unfold sectionRank
    rw [hd] at hpc
    first
    | (guard_hyp hd : d = 3; by_cases hx : (s.cpu k).l "esq" < (s.cpu k).l "ebs")
    | (guard_hyp hd : d = 6; by_cases hx : (s.cpu k).l "ebk" = (s.cpu k).l "eln")
    | (guard_hyp hd : d = 16; by_cases hx : (s.cpu k).l "eh" = 0)
    | skip
    all_goals simp [execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval, sectionRest,
      ENQUEUE_MAX, Nat.add_assoc, RunQueue3.NPRIO, *] <;> omega

private theorem section_ranked (site : EnqueueSite) (k : Fin n) :
    Ranked prog (init n) (fun s => inSection site (s.cpu k)) (fun _ j => j = k)
      (fun s r => r = sectionRank site (s.cpu k)) where
  pos := by
    intro s r _ hp hm
    rw [hm]; obtain ⟨lo, hi⟩ := hp
    unfold sectionRank sectionRest
    split <;> try simp [ENQUEUE_MAX, RunQueue3.NPRIO]
    all_goals (repeat' split) <;> omega
  step := by
    intro s r j v hr hp hm _
    subst r
    refine ⟨_, rfl, ?_⟩
    by_cases hj : j = k
    · subst j
      have h := section_own site k v hp (priority_reach hr).bases
      exact ⟨Nat.le_of_lt h, fun _ => h⟩
    · rw [Model.step_cpu_other prog s j k v (Ne.symm hj)]
      exact ⟨Nat.le_refl _, fun e => absurd e hj⟩

/-- From publication of queue membership through ticket release,
including both instructions. Interleaved steps of any other CPU are
permitted. The scan runs at most NPRIO - 1 full trips. -/
theorem enqueue_section_bounded (site : EnqueueSite) (k : Fin n) {s : Sys n}
    (hr : Reach prog (init n) s) (entry : (s.cpu k).pc = site.first)
    {σ : Trace n} {count : Nat}
    (h : Awaited prog (fun s => inSection site (s.cpu k)) (fun _ j => j = k) s σ count) :
    count ≤ ENQUEUE_MAX := by
  have bound := (section_ranked site k).bound hr rfl h
  simpa [sectionRank, entry, sectionRest] using bound

/-- The first load of the owner word after the fetch of our ticket. -/
def EnqueueSite.poll : EnqueueSite → Nat
  | .arrival => 42 | .drain => 102 | .finish => 254

private def pollCode (p : Nat) : List Instr := [
  .load "es" (Ref.at "lk_owner" (.var "eq")),
  .br (.ne (.var "es") (.var "ek")) (p + 5),
  .prim "pause",
  .load "es" (Ref.at "lk_owner" (.var "eq")),
  .jmp (p + 1)]

private theorem poll_at (site : EnqueueSite) : ∀ d : Fin 5,
    prog[site.poll + d.val]? = (pollCode site.poll)[d.val]? := by
  cases site <;> decide +kernel

/-- The current ticket is being served, but this CPU may still have
an earlier value in its last observation of the owner word. -/
def pollingServed (site : EnqueueSite) (k : Fin n) (s : Sys n) : Prop :=
  site.poll ≤ (s.cpu k).pc ∧ (s.cpu k).pc < site.poll + 5 ∧
    (s.cpu k).l "ek" = s.g "lk_owner" ((s.cpu k).l "eq")

private def pollRank (site : EnqueueSite) (c : Cpu) : Nat :=
  match c.pc - site.poll with
  | 0 => 2
  | 1 => if c.l "es" = c.l "ek" then 1 else 5
  | 2 => 4
  | 3 => 3
  | 4 => if c.l "es" = c.l "ek" then 2 else 6
  | _ => 0

private theorem poll_own {s : Sys n} (site : EnqueueSite) (k : Fin n) (v : Nat)
    (hp : pollingServed site k s) :
    pollRank site ((step prog s k v).cpu k) < pollRank site (s.cpu k) := by
  obtain ⟨lo, hi, served⟩ := hp
  let d := (s.cpu k).pc - site.poll
  have hpc : (s.cpu k).pc = site.poll + d := by dsimp [d]; omega
  have hlt : d < 5 := by dsimp [d]; omega
  have hins := poll_at site ⟨d, hlt⟩
  change prog[site.poll + d]? = (pollCode site.poll)[d]? at hins
  rw [← hpc] at hins
  pc_cases d : 0 .. 5 with hd
  all_goals first | omega | skip
  all_goals
    simp only [hd, pollCode, List.getElem?_cons_succ, List.getElem?_cons_zero] at hins
    rw [step_cpu hins (by rfl)]
    rw [hd] at hpc
    by_cases observed : (s.cpu k).l "es" = (s.cpu k).l "ek"
    all_goals simp [pollRank, execInstr, Ref.eval, Ref.at, Expr.eval, Cond.eval,
      Nat.add_assoc, hpc, observed, ← served]

/-- During the part of the poll where the ticket is being served, at
most six steps of its CPU are spent observing that fact. This includes
a stale observation and arbitrary intervening steps by other CPUs. -/
theorem served_poll_bounded (site : EnqueueSite) (k : Fin n) {s : Sys n}
    (hr : Reach prog (init n) s) {σ : Trace n} {count : Nat}
    (h : Awaited prog (pollingServed site k) (fun _ j => j = k) s σ count) :
    count ≤ 6 := by
  have ranked : Ranked prog (init n) (pollingServed site k) (fun _ j => j = k)
      (fun s r => r = pollRank site (s.cpu k)) := by
    constructor
    · intro s m _ hp hm
      obtain ⟨lo, hi, _⟩ := hp
      rw [hm]
      have small : (s.cpu k).pc - site.poll < 5 := by omega
      pc_cases (s.cpu k).pc - site.poll : 0 .. 5 with hd
      all_goals first | omega | (simp [pollRank, hd] <;> split <;> decide)
    · intro s m j v _ hp hm _
      subst m
      refine ⟨_, rfl, ?_⟩
      by_cases hj : j = k
      · subst j
        have dec := poll_own site k v hp
        exact ⟨Nat.le_of_lt dec, fun _ => dec⟩
      · rw [Model.step_cpu_other prog s j k v (Ne.symm hj)]
        exact ⟨Nat.le_refl _, fun e => absurd e hj⟩
  apply Nat.le_trans (ranked.bound hr rfl h)
  unfold pollRank; split <;> (repeat' split) <;> decide

/-- The sum of the served poll and enqueue section fits the old core bound. -/
theorem enqueue_tenure_le_core : 6 + ENQUEUE_MAX ≤ Scheduler.Whole3.CORE := by decide


/-- From the first owner load after taking a ticket, up to and
including its release. -/
def enqueueTenure (site : EnqueueSite) (c : Cpu) : Prop :=
  site.poll ≤ c.pc ∧ c.pc < site.poll + 32

theorem first_after_poll (site : EnqueueSite) : site.first = site.poll + 5 := by
  cases site <;> rfl

/-- The control flow crosses from polling into the section at its
first instruction. A step in the section never goes back to the poll. -/
private theorem phase_edges (site : EnqueueSite) : ∀ d : Fin 32,
    let p := site.poll + d.val
    (prog[p]?).any (fun i => i.plain && (i.succs p).all (fun q =>
      if p < site.first then decide (q ≤ site.first) else decide (site.first ≤ q))) = true := by
  cases site <;> decide +kernel

def enqueueRank (site : EnqueueSite) (c : Cpu) : Nat :=
  if c.pc < site.first then ENQUEUE_MAX + pollRank site c else sectionRank site c

theorem enqueueRank_pos (site : EnqueueSite) (k : Fin n) {s : Sys n}
    (hr : Reach prog (init n) s) (win : enqueueTenure site (s.cpu k)) :
    0 < enqueueRank site (s.cpu k) := by
  unfold enqueueRank; split
  · simp [ENQUEUE_MAX, RunQueue3.NPRIO]; omega
  · apply (section_ranked site k).pos hr _ rfl
    obtain ⟨lo, hi⟩ := win
    unfold inSection; have := first_after_poll site; omega

/-- The same of any CPU in the tenure, reachable or not: nothing of
the state is read (for the joined system of
scheduler/whole4_la.lean; Linear PEB-1165). -/
theorem enqueueRank_pos_any (site : EnqueueSite) (c : Cpu) (win : enqueueTenure site c) :
    0 < enqueueRank site c := by
  unfold enqueueRank; split
  · simp [ENQUEUE_MAX, RunQueue3.NPRIO]; omega
  · obtain ⟨lo, hi⟩ := win
    have := first_after_poll site
    unfold sectionRank sectionRest
    split <;> try simp [ENQUEUE_MAX, RunQueue3.NPRIO]
    all_goals (repeat' split) <;> omega

theorem enqueueRank_poll_le (site : EnqueueSite) (c : Cpu) (poll : c.pc < site.first) :
    enqueueRank site c ≤ ENQUEUE_MAX + 6 := by
  simp only [enqueueRank, poll, ite_true, Nat.add_le_add_iff_left]
  unfold pollRank; split <;> (repeat' split) <;> decide

/-- A contender can start waiting partway through the holder's scan.
The earlier load left a valid base in its private local. -/
theorem enqueueRank_le {s : Sys n} (hr : Reach prog (init n) s) (site : EnqueueSite) (k : Fin n) :
    enqueueRank site (s.cpu k) ≤ ENQUEUE_MAX + 6 := by
  by_cases pol : (s.cpu k).pc < site.first
  · exact enqueueRank_poll_le site _ pol
  · have base := ((priority_reach hr).cpus k).2
    simp only [RunQueue3.NPRIO] at base
    simp only [enqueueRank, pol, ite_false, sectionRank, sectionRest, ENQUEUE_MAX, RunQueue3.NPRIO]
    split <;> (repeat' split) <;> omega

/-- The same from the base's bound alone. -/
theorem enqueueRank_le_of (site : EnqueueSite) (c : Cpu) (base : c.l "ebs" < RunQueue3.NPRIO) :
    enqueueRank site c ≤ ENQUEUE_MAX + 6 := by
  by_cases pol : c.pc < site.first
  · exact enqueueRank_poll_le site _ pol
  · simp only [RunQueue3.NPRIO] at base
    simp only [enqueueRank, pol, ite_false, sectionRank, sectionRest, ENQUEUE_MAX, RunQueue3.NPRIO]
    split <;> (repeat' split) <;> omega

theorem enqueueRank_own {s : Sys n} (site : EnqueueSite) (k : Fin n) (v : Nat)
    (win : enqueueTenure site (s.cpu k)) (served : (s.cpu k).l "ek" = s.g "lk_owner" ((s.cpu k).l "eq"))
    (hb : ∀ t, s.g "prio" t < RunQueue3.NPRIO) :
    enqueueRank site ((step prog s k v).cpu k) < enqueueRank site (s.cpu k) := by
  obtain ⟨lo, hi⟩ := win
  have d : (s.cpu k).pc - site.poll < 32 := by omega
  have check := phase_edges site ⟨_, d⟩
  simp only [Nat.add_sub_of_le lo] at check
  cases ins : prog[(s.cpu k).pc]? with
  | none => simp [ins] at check
  | some i =>
    simp only [ins, Option.any_some, Bool.and_eq_true, List.all_eq_true] at check
    have edge := check.2 _ (step_pc_succs (v := v) ins check.1)
    have offset := first_after_poll site
    by_cases pol : (s.cpu k).pc < site.first
    · have pending : pollingServed site k s := ⟨lo, by omega, served⟩
      have dec := poll_own site k v pending
      simp only [pol, ite_true, decide_eq_true_eq] at edge
      by_cases more : ((step prog s k v).cpu k).pc < site.first
      · simpa [enqueueRank, pol, more] using dec
      · have entry : ((step prog s k v).cpu k).pc = site.first := by omega
        have pos : 0 < pollRank site (s.cpu k) := by omega
        simpa [enqueueRank, pol, more, sectionRank, entry, sectionRest] using pos
    · simp only [pol, ite_false, decide_eq_true_eq] at edge
      have crit : inSection site (s.cpu k) := ⟨by omega, by omega⟩
      simpa only [enqueueRank, pol, ite_false, Nat.not_lt.mpr edge] using section_own site k v crit hb

end Scheduler.Whole4
