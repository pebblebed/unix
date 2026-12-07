-- Copyright 2026 Pebblebed Management Company, LLC.
import files.rw

/-!
# files/rw_ledger.lean

The stage frame's ledger (PLAN.md, the pipe's row, g7b): every run of
files/rw.lean's staged write gives back the frame it took, exactly
once, and takes none while it holds one.

The form is memory_management/page_alloc/frame.lean's for its owners:
a client keeps a ghost record of what it holds (there `held`, the
frame its thread holds), the record changes only at the client's own
call of `frame_alloc` and `frame_free`, and the theorems are read off
that record by pc. Here the record is rw.lean's ghost `held`, the
count of stage frames the CPU holds: up by one where the take
returned a frame (pc 52), down by one at the free (pc 102), and
nowhere else (`held_writes`). The ledger (`LedgerCpu`), in every
reachable state of any number of CPUs, under SC and x86-TSO:

* `held` is 0 outside the write's frame window, in the read loop and
  before the take included (`take_fresh`: no take while one is held);
* between the take and the free it is 1 if the take returned a frame
  (`fr ≠ 0`) and 0 if it did not, through every way out of the loop
  (done, short piece, fault, error; and the no-frame ENOMEM, which
  holds nothing);
* at the free it is 1 with `fr ≠ 0` (`free_holds`: what is given back
  was taken and not yet given back), and after it 0 (`returned`: at
  the result, every run holds nothing, whichever way it ended);
* at most 1 everywhere (`held_le_one`).

So a frame taken is freed exactly once: the one increment of a run is
matched by the one decrement on its way out, and no second free can
happen with `held` at 0. What the model does not see, as rw.lean
says: `frame_alloc` and `frame_free` are calls whose text the C has;
that the frame given back is the one taken is that `fr` is assigned
only at the take (pcs 44 and 50) and read at the free, which the
listing shows (`fr_writes`).
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.RW
open Model
variable {n : Nat}

/-! ## Who writes the ledger -/

/-- Whether an instruction assigns the local `x`. -/
def assigns (x : String) : Instr → Bool
  | .assign y _ | .load y _ | .fetchAdd y _ _ | .cas y _ _ _ | .xchg y _ _ | .choose y _ => y == x
  | _ => false

/-- The pcs of the program whose instruction assigns `x`. -/
def writersOf (x : String) : List Nat :=
  ((List.range prog.length).filter fun i => (prog[i]?.map (assigns x)).getD false)

/-- The only instructions that assign `held` are the take's increment
and the free's decrement; the only ones that assign `fr` are the
reset and the take. -/
theorem held_writes :
    writersOf "held" = [52, 102] ∧
    prog[52]? = some (.assign "held" (.add (.var "held") (.lit 1))) ∧
    prog[102]? = some (.assign "held" (.sub (.var "held") (.lit 1))) := by
  simp only [writersOf, prog_eq]; decide

theorem fr_writes :
    writersOf "fr" = [44, 50] ∧
    prog[44]? = some (.assign "fr" (.sym "FRAME_NONE" 0)) ∧
    prog[50]? = some (.choose "fr" (.lit 2)) := by
  simp only [writersOf, prog_eq]; decide

/-! ## The ledger -/

/-- The stage frame's ledger, by pc (rw.lean's prog_eq): the take is
pcs 50 to 53, the loop 59 to 100, the free's test 101 and the free 102. -/
def LedgerCpu (c : Cpu) : Prop :=
  (c.pc ≤ 51 → c.l "held" = 0) ∧
  (45 ≤ c.pc ∧ c.pc ≤ 50 → c.l "fr" = 0) ∧
  (51 ≤ c.pc ∧ c.pc ≤ 101 → c.l "fr" ≤ 1) ∧
  (c.pc = 52 → c.l "fr" ≠ 0 ∧ c.l "held" = 0) ∧
  (53 ≤ c.pc ∧ c.pc ≤ 101 → c.l "fr" = 0 → c.l "held" = 0) ∧
  (53 ≤ c.pc ∧ c.pc ≤ 101 → c.l "fr" ≠ 0 → c.l "held" = 1) ∧
  (c.pc = 102 → c.l "held" = 1 ∧ c.l "fr" ≠ 0) ∧
  (103 ≤ c.pc → c.l "held" = 0)

def Ledger (s : Sys n) : Prop := ∀ c, LedgerCpu (s.cpu c)

theorem ledger_init (n : Nat) : Ledger (init n) := by
  intro c; simp [LedgerCpu, init]

/-- rw.lean's closer with the ledger's clauses in place of the
bookkeeping's. -/
macro "ledger_closer " hp:ident hi:ident : tactic =>
  `(tactic| (
      simp only [step, prog_eq, $hp:ident, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                 beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar,
                 Ref.scalar_name, Ref.eval_at, Ref.at_name, upd_same]
      try simp only [$hp:ident, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
                     and_false, true_implies, false_implies, implies_true, and_self] at $hi:ident
      (try split)
        <;> (try simp only [LedgerCpu,
                            Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                            false_and, and_false, true_implies, false_implies, implies_true, and_self])
        <;> (try simp only [Expr.eval, upd_apply, String.reduceEq, ite_true, ite_false, and_true,
                            true_and] at *)
        <;> (try split)
        <;> omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem ledger_step_w0 (s : Sys n) (c : Fin n) (v : Nat) (h : Ledger s)
    (hw : (s.cpu c).pc < 59) : LedgerCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 59 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [LedgerCpu] at hi
       ledger_closer hp hi)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem ledger_step_w1 (s : Sys n) (c : Fin n) (v : Nat) (h : Ledger s)
    (hlo : 59 ≤ (s.cpu c).pc) : LedgerCpu ((step prog s c v).cpu c) := by
  pc_cases (s.cpu c).pc : 59 .. 108 with hp
  all_goals first
    | (exfalso; omega)
    | (have hi := h c
       simp only [LedgerCpu] at hi
       ledger_closer hp hi)
    | (have hc := h c
       step_halted prog prog_eq hc (s.cpu c).pc)

theorem ledger_step (s : Sys n) (k : Fin n) (v : Nat) (h : Ledger s) :
    Ledger (step prog s k v) := by
  intro c
  by_cases hck : c = k
  · subst hck
    rcases (by omega : (s.cpu c).pc < 59 ∨ 59 ≤ (s.cpu c).pc) with hw | hw
    · exact ledger_step_w0 s c v h hw
    · exact ledger_step_w1 s c v h hw
  · rw [step_other s k c v hck]; exact h c

/-! ## The theorems -/

/-- In every reachable state of any number of CPUs, every CPU's
ledger holds. -/
theorem ledger (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    LedgerCpu (s.cpu c) :=
  Reach.inv (ledger_init n) (fun s k v hs => ledger_step s k v hs) h c

/-- The ledger under x86 total store order: the program is
store-free (rw.lean's `prog_storeFree`). -/
theorem ledger_tso (n : Nat) {T : SysT n} (h : ReachT prog (initT n) T) (c : Fin n) :
    LedgerCpu (T.cpu c) :=
  ledger n (ReachT_storeFree prog_storeFree h).1 c

/-- No take while a stage is held: at the take, `held` is 0. -/
theorem take_fresh (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 50) : (s.cpu c).l "held" = 0 := by
  have hc := ledger n h c
  simp only [LedgerCpu] at hc
  omega

/-- What the free gives back was taken by this run and not yet given
back: at the free, `held` is 1 and the take returned a frame. -/
theorem free_holds (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 102) : (s.cpu c).l "held" = 1 ∧ (s.cpu c).l "fr" ≠ 0 := by
  have hc := ledger n h c
  simp only [LedgerCpu] at hc
  omega

/-- Every run gives back what it took: at the result (pc 104, every
way out of the write passes it), the CPU holds no stage. -/
theorem returned (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 104) : (s.cpu c).l "held" = 0 := by
  have hc := ledger n h c
  simp only [LedgerCpu] at hc
  omega

/-- A CPU holds at most one stage frame. -/
theorem held_le_one (n : Nat) {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) :
    (s.cpu c).l "held" ≤ 1 := by
  have hc := ledger n h c
  simp only [LedgerCpu] at hc
  omega

/-- info: 'Files.RW.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ledger
/-- info: 'Files.RW.ledger_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ledger_tso

end Files.RW
