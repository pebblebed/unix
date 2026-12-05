-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lx

/-!
# scheduler/whole4_le.lean

The ENTRIES of the loop's four stretches as cases of "every step
keeps R" (Linear PEB-1171): seven of scheduler/whole4_lf.lean's
twenty-three boundary pcs. The other sixteen, 25, 31, 274 and the
wake lists are not here, and NO REACHABLE-STATE THEOREM OF THE
LISTS FOLLOWS FROM THIS FILE.

    R_pick_enter     152  to 153, or past the pick to 185
    R_arrive_enter   38, 39  to 40
    R_drain_enter    98, 99  to 100
    R_yield_enter    235, 236  to 237

each of a reachable state `x` related by R to a state `S` having
runqueue3's invariant, giving such a state after the step.

## How a seat enters

R's clause for a stretch (scheduler/whole4_lr.lean, `oPick`,
`oEnq`, `siteA`, `siteB`) wants the seat at runqueue3's matching pc
with locals CORRESPONDING to the loop's over the stretch's whole
vocabulary. Before the entry the seat is where R's clause for the
hand puts it, and it gets to the stretch's first pc in two moves:

  1. it WALKS there by steps of runqueue3's own program, the
     invariant following by `RunQueue3.inv_step`:

       walk0_19      from rest: 0, 1 (choosing the pick), 2, 7, 18
       walk151_153   parked with a thread: 151, 152
       walk51_151    running a thread: 51, 52 (choosing the
                     yield), 53, 54, 55, 61, 63, then as parked

     None of these steps is at runqueue3's pc 72.
  2. it is RE-SEATED (scheduler/whole4_lx.lean, `inv_reseat`): at
     19 or 153 the invariant reads no local but an enqueue's `t`,
     so the seat is given the loop's locals, renamed. `t` is kept:
     the loop's `et` after the step is the thread the seat held.

`seat_to_pick`, `seat_to_enq` and `seat_run_to_enq` are the two
moves together: the invariant of `S` with the seat at 19 or 153
and ANY locals (that keep `t`). `seat_hand_to_enq` puts a third
move before them: a parked seat HANDS its thread to a seat at rest
(scheduler/whole4_lx.lean, `inv_move`), which then enters as
`seat_to_enq`; the seat that held the thread is at rest.

Which seat, and why it is where the walk starts:

  - THE PICK (152): the CPU's other seat. The step goes into the
    pick only with `next = NONE` (the instruction's own test), and
    R's `oNext` then has the seat at rest. With a thread already
    found the step goes to 185 and `S` is as it was.
  - THE ARRIVAL (38, 39) and THE DRAIN (98, 99): the CPU's other
    seat, at rest (`oRest`), TAKES the thread `et` from the
    WORKER's seat, which R's `WakeHand.hand` and `.drain` have
    parked with it and which is at rest after. The hand ends here
    (`inWakeHand` is false from 40 and from 100). The waker's
    hand is established at 25 (scheduler/whole4_lk.lean); NO STEP
    PROVED SO FAR puts a thread in a drain's hand (91, 94: the
    wake lists'), so the drain's entry starts from a clause not
    yet shown to be established.
  - THE YIELD (235, 236): the CPU's other seat, which R's `oYield`
    has holding `prev[k]`. That thread is not NONE
    (scheduler/whole4_lo.lean) and not the idle thread (below), so
    the seat RUNS it and can yield it.

## Three facts of the loop's locals

`ent_jreach`, of every reachable state of the two together, by a
table decided of the loop's listing and six edges (28, 34, 192,
216, 226, 231):

    35..39     et = t        (34 assigns it; the arrival's)
    232..236   et = p        (231 assigns it; the yield's)
    229..275   p ≠ idl       (the finish's test at 226 failed)
    227        p = idl       (it passed)
    193..206   next = NONE   (the test at 192 found none picked)

The last two are not used here; they are for the boundary pcs 227
and 206 (scheduler/whole4_lb.lean).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole

variable {n m : Nat}

/-! ## A seat brought to a stretch's first pc -/

/-- From rest to the pick's first pc: 0, 1 (choosing the pick), 2,
7, 18. -/
theorem walk0_19 {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 0) :
    stepsK RunQueue3.prog i S [0, 1, 0, 0, 0] =
      { S with cpu := (upd S.cpu i (walkC (S.cpu i) 19 (upd (upd (S.cpu i).l "op" 1) "q" 0))) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with cpu := upd S.cpu i (walkC (S.cpu i) 1 (S.cpu i).l) } := by
    have := seated_step S i (S.cpu i) (walkC (S.cpu i) 1 (S.cpu i).l) 0
      (ins := .br .tt 190) (by rw [hp, RunQueue3.prog_eq]; rfl) rfl
      (by simp [execInstr, Cond.eval, walkC, hp])
    rw [upd_eq_self] at this; exact this
  have h2 := seated_step S i (walkC (S.cpu i) 1 (S.cpu i).l)
    (walkC (S.cpu i) 2 (upd (S.cpu i).l "op" 1)) 1 (ins := .choose "op" (.lit 3))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h3 := seated_step S i (walkC (S.cpu i) 2 (upd (S.cpu i).l "op" 1))
    (walkC (S.cpu i) 7 (upd (S.cpu i).l "op" 1)) 0 (ins := .br (.eq (.var "op") (.lit 2)) 7)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h4 := seated_step S i (walkC (S.cpu i) 7 (upd (S.cpu i).l "op" 1))
    (walkC (S.cpu i) 18 (upd (S.cpu i).l "op" 1)) 0 (ins := .br (.eq (.var "op") (.lit 0)) 18)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h5 := seated_step S i (walkC (S.cpu i) 18 (upd (S.cpu i).l "op" 1))
    (walkC (S.cpu i) 19 (upd (upd (S.cpu i).l "op" 1) "q" 0)) 0 (ins := .choose "q" (.lit 16))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  simp only [stepsK_cons, stepsK_nil, h1, h2, h3, h4, h5]

/-- **A seat at rest may stand at the pick's first pc with any
locals**: it walks there by runqueue3's own steps and is re-seated
(scheduler/whole4_lx.lean). -/
theorem seat_to_pick {N : Nat} {S : Sys N} (inv : RunQueue3.Inv S) (i : Fin N)
    (hp : (S.cpu i).pc = 0) (l : String → Nat) :
    RunQueue3.Inv { S with cpu := upd S.cpu i (walkC (S.cpu i) 19 l) } := by
  have inv1 := inv_stepsK i [0, 1, 0, 0, 0] S inv
  rw [walk0_19 S i hp] at inv1
  have := RunQueue3.inv_reseat inv1 i (walkC (S.cpu i) 19 l)
    (by
      show RunQueue3.Reseat (upd S.cpu i _ i) _
      rw [upd_same]
      exact ⟨Or.inl rfl, rfl, rfl, fun e => by simp [walkC] at e⟩)
  simpa only [upd_twice] using this

/-- From parked with a thread to an enqueue's first pc: 151, 152. -/
theorem walk151_153 {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 151)
    (hm : (S.cpu i).l "mode" = 1) :
    stepsK RunQueue3.prog i S [0, 0] =
      { S with cpu := (upd S.cpu i (walkC (S.cpu i) 153 (upd (S.cpu i).l "q" 0))) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with cpu := upd S.cpu i (walkC (S.cpu i) 152 (S.cpu i).l) } := by
    have := seated_step S i (S.cpu i) (walkC (S.cpu i) 152 (S.cpu i).l) 0
      (ins := .br (.eq (.var "mode") (.lit 1)) 189) (by rw [hp, RunQueue3.prog_eq]; rfl) rfl
      (by simp [execInstr, Cond.eval, Expr.eval, walkC, hp, hm])
    rw [upd_eq_self] at this; exact this
  have h2 := seated_step S i (walkC (S.cpu i) 152 (S.cpu i).l)
    (walkC (S.cpu i) 153 (upd (S.cpu i).l "q" 0)) 0 (ins := .choose "q" (.lit 16))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  simp only [stepsK_cons, stepsK_nil, h1, h2]

/-- **A seat parked with a thread may stand at an enqueue's first pc
with any locals that keep the thread.** -/
theorem seat_to_enq {N : Nat} {S : Sys N} (inv : RunQueue3.Inv S) (i : Fin N)
    (hp : (S.cpu i).pc = 151) (hm : (S.cpu i).l "mode" = 1) (l : String → Nat)
    (ht : l "t" = (S.cpu i).l "t") :
    RunQueue3.Inv { S with cpu := upd S.cpu i (walkC (S.cpu i) 153 l) } := by
  have inv1 := inv_stepsK i [0, 0] S inv
  rw [walk151_153 S i hp hm] at inv1
  have := RunQueue3.inv_reseat inv1 i (walkC (S.cpu i) 153 l)
    (by
      show RunQueue3.Reseat (upd S.cpu i _ i) _
      rw [upd_same]
      exact ⟨Or.inr rfl, rfl, rfl, fun _ => by
        show l "t" = upd (S.cpu i).l "q" 0 "t"
        rw [upd_ne _ _ _ _ (by decide), ht]⟩)
  simpa only [upd_twice] using this

/-- From `running` to parked with the thread, by the yield: 51, 52
(choosing it), 53, 54, 55, 61, 63. -/
theorem walk51_151 {N : Nat} (S : Sys N) (i : Fin N) (hp : (S.cpu i).pc = 51) :
    stepsK RunQueue3.prog i S [0, 0, 0, 0, 0, 0, 0] =
      { S with
        cpu := (upd S.cpu i (walkC (S.cpu i) 151 (upd (upd (S.cpu i).l "b" 0) "mode" 1))) } := by
  have h1 : step RunQueue3.prog S i 0 =
      { S with cpu := upd S.cpu i (walkC (S.cpu i) 52 (S.cpu i).l) } := by
    have := seated_step S i (S.cpu i) (walkC (S.cpu i) 52 (S.cpu i).l) 0
      (ins := .label "running") (by rw [hp, RunQueue3.prog_eq]; rfl) rfl
      (by simp [execInstr, walkC, hp])
    rw [upd_eq_self] at this; exact this
  have h2 := seated_step S i (walkC (S.cpu i) 52 (S.cpu i).l)
    (walkC (S.cpu i) 53 (upd (S.cpu i).l "b" 0)) 0 (ins := .choose "b" (.lit 3))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h3 := seated_step S i (walkC (S.cpu i) 53 (upd (S.cpu i).l "b" 0))
    (walkC (S.cpu i) 54 (upd (S.cpu i).l "b" 0)) 0 (ins := .br (.eq (.var "b") (.lit 0)) 56)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  have h4 := seated_step S i (walkC (S.cpu i) 54 (upd (S.cpu i).l "b" 0))
    (walkC (S.cpu i) 55 (upd (upd (S.cpu i).l "b" 0) "mode" 1)) 0 (ins := .assign "mode" (.lit 1))
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Expr.eval, walkC])
  have h5 := seated_step S i (walkC (S.cpu i) 55 (upd (upd (S.cpu i).l "b" 0) "mode" 1))
    (walkC (S.cpu i) 61 (upd (upd (S.cpu i).l "b" 0) "mode" 1)) 0 (ins := .jmp 61)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  have h6 := seated_step S i (walkC (S.cpu i) 61 (upd (upd (S.cpu i).l "b" 0) "mode" 1))
    (walkC (S.cpu i) 63 (upd (upd (S.cpu i).l "b" 0) "mode" 1)) 0 (ins := .jmp 63)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, walkC])
  have h7 := seated_step S i (walkC (S.cpu i) 63 (upd (upd (S.cpu i).l "b" 0) "mode" 1))
    (walkC (S.cpu i) 151 (upd (upd (S.cpu i).l "b" 0) "mode" 1)) 0
    (ins := .br (.lt (.lit 1) (.var "mode")) 151)
    (by rw [RunQueue3.prog_eq]; rfl) rfl (by simp [execInstr, Cond.eval, Expr.eval, walkC])
  simp only [stepsK_cons, stepsK_nil, h1, h2, h3, h4, h5, h6, h7]

/-- **A seat running a thread may stand at an enqueue's first pc
with any locals that keep the thread**: it yields, then as
`seat_to_enq`. -/
theorem seat_run_to_enq {N : Nat} {S : Sys N} (inv : RunQueue3.Inv S) (i : Fin N)
    (hp : (S.cpu i).pc = 51) (l : String → Nat) (ht : l "t" = (S.cpu i).l "t") :
    RunQueue3.Inv { S with cpu := upd S.cpu i (walkC (S.cpu i) 153 l) } := by
  have inv1 := inv_stepsK i [0, 0, 0, 0, 0, 0, 0] S inv
  rw [walk51_151 S i hp] at inv1
  have := seat_to_enq inv1 i (by simp only [upd_same]; rfl)
    (by simp only [upd_same]; rfl) l
    (by
      show l "t" = (upd S.cpu i _ i).l "t"
      rw [upd_same]
      show l "t" = upd (upd (S.cpu i).l "b" 0) "mode" 1 "t"
      rw [upd_ne _ _ _ _ (by decide), upd_ne _ _ _ _ (by decide), ht])
  simpa only [upd_twice, upd_same, walkC] using this

/-- **A seat parked with a thread may hand it to a seat at rest,
which then stands at an enqueue's first pc with any locals that
keep the thread** (scheduler/whole4_lx.lean, `inv_move`, then as
`seat_to_enq`). The seat that held the thread is at rest. -/
theorem seat_hand_to_enq {N : Nat} {S : Sys N} (inv : RunQueue3.Inv S) (a b : Fin N)
    (hab : a ≠ b) (ha : (S.cpu a).pc = 151) (hm : (S.cpu a).l "mode" = 1)
    (hb : (S.cpu b).pc = 0) (l : String → Nat) (ht : l "t" = (S.cpu a).l "t") :
    RunQueue3.Inv { S with
      cpu := upd (upd S.cpu a { pc := 0, id := (S.cpu a).id, l := (S.cpu a).l }) b
        { pc := 153, id := (S.cpu b).id, l := l } } := by
  have inv1 := RunQueue3.inv_move inv a b hb
    (upd (upd S.cpu a { pc := 0, id := (S.cpu a).id, l := (S.cpu a).l }) b
      { S.cpu a with id := (S.cpu b).id })
    (by rw [upd_ne _ _ _ _ hab, upd_same]) (by rw [upd_ne _ _ _ _ hab, upd_same])
    (by rw [upd_same])
    (fun c h1 h2 => by rw [upd_ne _ _ _ _ h2, upd_ne _ _ _ _ h1])
  have := seat_to_enq inv1 b (by simp only [upd_same]; exact ha) (by simp only [upd_same]; exact hm)
    l (by simp only [upd_same]; exact ht)
  simpa only [upd_twice, upd_same, walkC] using this

/-! ## Three facts of the loop's locals at the enqueues' entries -/

def eT (p : Nat) : Bool := 35 ≤ p && p ≤ 39
def eP (p : Nat) : Bool := 232 ≤ p && p ≤ 236
def eN (p : Nat) : Bool := 229 ≤ p && p ≤ 275
def eI (p : Nat) : Bool := p == 227
def eK (p : Nat) : Bool := 193 ≤ p && p ≤ 206

/-- The arrival's `et` is the wake's thread up to its enqueue; the
yield's is the thread switched from; and past the finish's test
that thread is not the idle thread (at 227 it is); and from the
test that no thread was picked to the choice of the idle thread,
`next` is NONE. -/
structure EntCpu (c : Cpu) : Prop where
  et : eT c.pc = true → c.l "et" = c.l "t"
  ep : eP c.pc = true → c.l "et" = c.l "p"
  pn : eN c.pc = true → c.l "p" ≠ c.l "idl"
  pi : eI c.pc = true → c.l "p" = c.l "idl"
  nk : eK c.pc = true → c.l "next" = 0

private def entChk (p : Nat) (i : Instr) : Bool :=
  i.plain &&
  (i.succs p).all (fun q =>
    (!eT q || (eT p && i.def? != some "et" && i.def? != some "t")) &&
    (!eP q || (eP p && i.def? != some "et" && i.def? != some "p")) &&
    (!eN q || (eN p && i.def? != some "p" && i.def? != some "idl")) &&
    (!eI q || (eI p && i.def? != some "p" && i.def? != some "idl")) &&
    (!eK q || (eK p && i.def? != some "next")))

private theorem ent_tbl :
    allPcs prog 284 (fun p => p == 28 || p == 34 || p == 192 || p == 216 || p == 226 || p == 231) entChk =
      true := by decide +kernel

local macro "ent_edge " hc:ident : tactic => `(tactic|
  (rw [$hc:ident]
   constructor <;> intro hr <;>
     simp [execInstr, Expr.eval, Cond.eval, eT, eP, eN, eI, eK, upd_apply] at hr ⊢ <;>
     first | done | omega | simp_all [eT, eP, eN, eI, eK]))

private theorem ent_self {s : Sys n} (k : Fin n) (h : EntCpu (s.cpu k)) (hs : SavedAt s)
    (v : Nat) : EntCpu ((step prog s k v).cpu k) := by
  by_cases bound : (s.cpu k).pc < 284
  · by_cases h216 : (s.cpu k).pc = 216
    · have hsw : prog[(s.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
        rw [h216]; exact entry_is.1
      have hpc : ((step prog s k v).cpu k).pc = 0 ∨ ((step prog s k v).cpu k).pc = ENTRY := by
        have := savedAt_step hs k v ((s.cpu k).l "next")
        simpa [step, hsw, Expr.eval] using this
      constructor <;> intro hr <;> rcases hpc with e | e <;> rw [e] at hr <;>
        simp [eT, eP, eN, eI, eK, ENTRY] at hr
    by_cases h28 : (s.cpu k).pc = 28
    · have hc : (step prog s k v).cpu k = walkC (s.cpu k) 29 (s.cpu k).l := by
        simp [step, h28, entry_is.2, walkC]
      rw [hc]
      constructor <;> intro hr <;> simp [eT, eP, eN, eI, eK, walkC] at hr
    by_cases h34 : (s.cpu k).pc = 34
    · have hi : prog[(s.cpu k).pc]? = some (.assign "et" (.var "t")) := by
        rw [h34, prog_eq]; rfl
      have hc := step_cpu (v := v) hi rfl
      ent_edge hc
    by_cases h231 : (s.cpu k).pc = 231
    · have hi : prog[(s.cpu k).pc]? = some (.assign "et" (.var "p")) := by
        rw [h231, prog_eq]; rfl
      have hc := step_cpu (v := v) hi rfl
      have := h.pn (by rw [h231]; decide)
      ent_edge hc
    by_cases h226 : (s.cpu k).pc = 226
    · have hi : prog[(s.cpu k).pc]? = some (.br (.eq (.var "p") (.var "idl")) 229) := by
        rw [h226, prog_eq]; rfl
      have hc := step_cpu (v := v) hi rfl
      by_cases e : (s.cpu k).l "p" = (s.cpu k).l "idl" <;> ent_edge hc
    by_cases h192 : (s.cpu k).pc = 192
    · have hi : prog[(s.cpu k).pc]? =
          some (.br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 209) := by
        rw [h192, prog_eq]; rfl
      have hc := step_cpu (v := v) hi rfl
      by_cases e : (s.cpu k).l "next" = 0 <;> ent_edge hc
    obtain ⟨i, hi, chk⟩ := allPcs_get ent_tbl bound (by simp [h216, h28, h34, h231, h226, h192])
    simp only [entChk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at chk
    obtain ⟨pl, hall⟩ := chk
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hall _ (step_pc_succs (v := v) hi pl)
    have hl : ∀ y, i.def? ≠ some y →
        ((step prog s k v).cpu k).l y = (s.cpu k).l y := fun y hy =>
      step_keeps_local prog s k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) hy
    constructor
    · intro hr
      rcases c1 with f | ⟨⟨f, d1⟩, d2⟩
      · rw [hr] at f; cases f
      · rw [hl _ d1, hl _ d2]; exact h.et f
    · intro hr
      rcases c2 with f | ⟨⟨f, d1⟩, d2⟩
      · rw [hr] at f; cases f
      · rw [hl _ d1, hl _ d2]; exact h.ep f
    · intro hr
      rcases c3 with f | ⟨⟨f, d1⟩, d2⟩
      · rw [hr] at f; cases f
      · rw [hl _ d1, hl _ d2]; exact h.pn f
    · intro hr
      rcases c4 with f | ⟨⟨f, d1⟩, d2⟩
      · rw [hr] at f; cases f
      · rw [hl _ d1, hl _ d2]; exact h.pi f
    · intro hr
      rcases c5 with f | ⟨f, d1⟩
      · rw [hr] at f; cases f
      · rw [hl _ d1]; exact h.nk f
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]; exact h

/-- **Of every state the joined system reaches.** -/
theorem ent_jreach {x : Joint n m} (h : JReach x) : ∀ k, EntCpu (x.p.cpu k) := by
  induction h with
  | init =>
    intro k
    constructor <;> intro hr <;> simp [jinit, init, eT, eP, eN, eI, eK] at hr
  | @step x0 y0 hr hs ih =>
    obtain ⟨_, _, saved⟩ := boot_jreach hr
    cases hs with
    | prog k v =>
      intro j
      by_cases hj : j = k
      · subst hj; exact ent_self j (ih j) saved v
      · show EntCpu ((step prog x0.p k v).cpu j)
        rw [step_cpu_other prog x0.p k j v hj]; exact ih j
    | lender j v _ => exact ih
    | call j _ => exact ih

/-- info: 'Scheduler.Whole4.ent_jreach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ent_jreach

/-! ## The pick's entry -/

/-- **The step into the pick keeps R**: at pc 152 with no thread
found yet the picking seat, at rest, is brought to runqueue3's 19
with the loop's locals; with a thread found the loop goes round and
the related state is as it was. -/
theorem R_pick_enter {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.Inv S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 152) :
    ∃ S', RunQueue3.Inv S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  have hO := hb.oNext (Or.inl ⟨by omega, by omega⟩)
  have hN := hb.nCur (Or.inl (by omega))
  have hi : prog[(x.p.cpu k).pc]? =
      some (.br (.eq (.var "next") (.sym "THREAD_NONE" 0)) 185) := by rw [hp, prog_eq]; rfl
  have hc : (step prog x.p k v).cpu k = _ := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hl : ∀ y, ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun y => by rw [hc]; rfl
  have hkeep : ∀ τ, inWakeHand (x.p.cpu k) τ → inWakeHand ((step prog x.p k v).cpu k) τ :=
    fun τ hτ => by unfold inWakeHand at hτ; omega
  by_cases h0 : (x.p.cpu k).l "next" = 0
  · have hpc : ((step prog x.p k v).cpu k).pc = 153 := by
      rw [hc]; simp [execInstr, Cond.eval, Expr.eval, h0, hp]
    have hrest : (S.cpu (oSeat b k)).pc = 0 := by
      have : Holds (x.p.cpu k).id 0 (S.cpu (oSeat b k)) := by rw [← h0]; exact hO
      simpa [Holds, Rest] using this
    refine ⟨_, seat_to_pick inv (oSeat b k) hrest (fun y => ((step prog x.p k v).cpu k).l (renP y)),
      ?_⟩
    refine R_of_seats hr h k v b (by rw [hgE]; exact h.store) (fun c _ hc' => upd_ne _ _ _ _ hc')
      ⟨b, ?_⟩ (fun w => by constructor <;> intro hq' <;> omega) hkeep
      (fun τ hτ => by unfold inWakeHand at hτ; omega)
    simp only [upd_ne _ _ _ _ (nSeat_ne_o b k), upd_same]
    constructor
    · intro _; rw [hid, hgE]; exact hN
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro _; exact ⟨by rw [hpc]; rfl, fun y _ => rfl⟩
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
  · have hpc : ((step prog x.p k v).cpu k).pc = 185 := by
      rw [hc]; simp [execInstr, Cond.eval, Expr.eval, h0, hp]
    refine ⟨S, inv, ?_⟩
    refine R_of_seats hr h k v b (by rw [hgE]; exact h.store) (fun c _ _ => rfl)
      ⟨b, ?_⟩ (fun w => by constructor <;> intro hq' <;> omega) hkeep
      (fun τ hτ => by unfold inWakeHand at hτ; omega)
    constructor
    · intro _; rw [hid, hgE]; exact hN
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro _; rw [hid, hl]; exact hO
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega

/-- info: 'Scheduler.Whole4.R_pick_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_pick_enter

/-! ## The enqueues' entries -/

/-- The six pcs before an enqueue's first: plain, writing none of
the CPU's own words and neither `et` nor `t`, and going to the
enqueue's first pc. -/
private theorem entry_tbl :
    allPcs prog 284
      (fun p => !(p == 38 || p == 39 || p == 98 || p == 99 || p == 235 || p == 236))
      (fun p i => i.plain && i.keepsW "current" && i.keepsW "prev" && i.keepsW "next" &&
        i.def? != some "et" && i.def? != some "t" &&
        (i.succs p).all (fun q => q == (if p ≤ 39 then 40 else if p ≤ 99 then 100 else 237))) =
      true := by decide +kernel

/-- **The step into the arrival's enqueue keeps R**: the worker's
seat, parked with the thread, hands it to the CPU's other seat, at
rest, which is brought to runqueue3's 153 with the loop's locals. -/
theorem R_arrive_enter (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.Inv S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 38 ∨ (x.p.cpu k).pc = 39) :
    ∃ S', RunQueue3.Inv S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  have het : 5 ≤ (x.p.cpu k).l "et" ∧ (x.p.cpu k).l "et" ≤ 12 := ((more_jreach hn hr) k).etA (by
    rcases hp with e | e <;> rw [e] <;> decide)
  have hett : (x.p.cpu k).l "et" = (x.p.cpu k).l "t" := (ent_jreach hr k).et (by
    rcases hp with e | e <;> rw [e] <;> decide)
  obtain ⟨w, hw⟩ : ∃ w : Fin Scheduler.Loop.NWORK, workerOf w = (x.p.cpu k).l "et" :=
    ⟨⟨(x.p.cpu k).l "et" - 5, by unfold Scheduler.Loop.NWORK; omega⟩,
     by unfold workerOf Scheduler.Loop.NCPU; simp only []; omega⟩
  have hin : inWakeHand (x.p.cpu k) (workerOf w) :=
    Or.inl ⟨by omega, by omega, by rw [hw, hett], fun e => by omega⟩
  have hP : Parked (workerOf w) (S.cpu (seatT w)) :=
    (h.hands k w).hand ⟨Or.inl ⟨by omega, by omega⟩, by rw [hw, hett]⟩
  obtain ⟨tpc, tmode, tt⟩ := hP
  have hOr : (S.cpu (oSeat b k)).pc = 0 := hb.oRest (by omega)
  obtain ⟨i, hi, chk⟩ := allPcs_get entry_tbl (by omega : (x.p.cpu k).pc < 284)
    (by rcases hp with e | e <;> rw [e] <;> decide)
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at chk
  obtain ⟨⟨⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, de⟩, dt⟩, hsucc⟩ := chk
  have hq : ((step prog x.p k v).cpu k).pc = 40 := by
    have := hsucc _ (step_pc_succs (v := v) hi pl)
    rcases hp with e | e <;> simpa [e] using this
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have het' : ((step prog x.p k v).cpu k).l "et" = (x.p.cpu k).l "et" :=
    step_keeps_local prog x.p k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) de
  have hv : viewG (step prog x.p k v).g = viewG x.p.g :=
    loop_frame_reach hn hr k v (by rcases hp with e | e <;> rw [e] <;> decide)
  have hnew : ∀ τ, ¬ inWakeHand ((step prog x.p k v).cpu k) τ := fun τ hτ => by
    unfold inWakeHand at hτ; omega
  refine ⟨_, seat_hand_to_enq inv (seatT w) (oSeat b k) (seatT_ne_o b k w) tpc tmode hOr
    (fun y => ((step prog x.p k v).cpu k).l (enqueueLocal y)) (by
      show ((step prog x.p k v).cpu k).l (enqueueLocal "t") = _
      rw [show enqueueLocal "t" = "et" from rfl, het', tt, hw]), ?_⟩
  refine R_of_hand hr h k v w b (by rw [hv]; exact h.store)
    (fun c h1 _ h3 => by
      show upd (upd S.cpu (seatT w) _) (oSeat b k) _ c = S.cpu c
      rw [upd_ne _ _ _ _ h3, upd_ne _ _ _ _ h1])
    (fun k' hk' hh => hk' (h.oneHand k' k w hh hin)) (fun hW => h.offHand w hW k hin) ?_ ?_
    (fun hne => absurd (by
      show (upd (upd S.cpu (seatT w) _) (oSeat b k) _ (seatT w)).pc = 0
      rw [upd_ne _ _ _ _ (seatT_ne_o b k w), upd_same]) hne)
    (fun w' hw' => ⟨fun h1 => absurd (workerOf_inj (inWakeHand_unique h1 hin)) hw',
      fun h2 => absurd h2 (hnew _)⟩)
    (fun w' _ => WakeHand.vac (hnew _) _)
  · simp only [upd_same, upd_ne _ _ _ _ (nSeat_ne_o b k)]
    rw [upd_ne _ _ _ _ (seatT_ne_n b k w).symm]
    constructor
    · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro _; exact ⟨by rw [hq], fun y _ => rfl⟩
    · intro hq'; omega
  · exact WakeHand.vac (hnew _) _

/-- **The step into the drain's enqueue keeps R**: the worker's
seat, parked with the thread, hands it to the CPU's other seat, at
rest, which is brought to runqueue3's 153 with the loop's locals. -/
theorem R_drain_enter (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.Inv S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 98 ∨ (x.p.cpu k).pc = 99) :
    ∃ S', RunQueue3.Inv S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  have het : 5 ≤ (x.p.cpu k).l "et" ∧ (x.p.cpu k).l "et" ≤ 12 :=
    (workers_listed hn hr).2.2.2 k (by omega)
  obtain ⟨w, hw⟩ : ∃ w : Fin Scheduler.Loop.NWORK, workerOf w = (x.p.cpu k).l "et" :=
    ⟨⟨(x.p.cpu k).l "et" - 5, by unfold Scheduler.Loop.NWORK; omega⟩,
     by unfold workerOf Scheduler.Loop.NCPU; simp only []; omega⟩
  have hin : inWakeHand (x.p.cpu k) (workerOf w) :=
    Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hw.symm⟩))
  have hP : Parked (workerOf w) (S.cpu (seatT w)) :=
    (h.hands k w).drain (Or.inr ⟨by omega, by omega, hw.symm⟩)
  obtain ⟨tpc, tmode, tt⟩ := hP
  have hOr : (S.cpu (oSeat b k)).pc = 0 := hb.oRest (by omega)
  obtain ⟨i, hi, chk⟩ := allPcs_get entry_tbl (by omega : (x.p.cpu k).pc < 284)
    (by rcases hp with e | e <;> rw [e] <;> decide)
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at chk
  obtain ⟨⟨⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, de⟩, dt⟩, hsucc⟩ := chk
  have hq : ((step prog x.p k v).cpu k).pc = 100 := by
    have := hsucc _ (step_pc_succs (v := v) hi pl)
    rcases hp with e | e <;> simpa [e] using this
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have het' : ((step prog x.p k v).cpu k).l "et" = (x.p.cpu k).l "et" :=
    step_keeps_local prog x.p k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) de
  have hv : viewG (step prog x.p k v).g = viewG x.p.g :=
    loop_frame_reach hn hr k v (by rcases hp with e | e <;> rw [e] <;> decide)
  have hnew : ∀ τ, ¬ inWakeHand ((step prog x.p k v).cpu k) τ := fun τ hτ => by
    unfold inWakeHand at hτ; omega
  refine ⟨_, seat_hand_to_enq inv (seatT w) (oSeat b k) (seatT_ne_o b k w) tpc tmode hOr
    (fun y => ((step prog x.p k v).cpu k).l (enqueueLocal y)) (by
      show ((step prog x.p k v).cpu k).l (enqueueLocal "t") = _
      rw [show enqueueLocal "t" = "et" from rfl, het', tt, hw]), ?_⟩
  refine R_of_hand hr h k v w b (by rw [hv]; exact h.store)
    (fun c h1 _ h3 => by
      show upd (upd S.cpu (seatT w) _) (oSeat b k) _ c = S.cpu c
      rw [upd_ne _ _ _ _ h3, upd_ne _ _ _ _ h1])
    (fun k' hk' hh => hk' (h.oneHand k' k w hh hin)) (fun hW => h.offHand w hW k hin) ?_ ?_
    (fun hne => absurd (by
      show (upd (upd S.cpu (seatT w) _) (oSeat b k) _ (seatT w)).pc = 0
      rw [upd_ne _ _ _ _ (seatT_ne_o b k w), upd_same]) hne)
    (fun w' hw' => ⟨fun h1 => absurd (workerOf_inj (inWakeHand_unique h1 hin)) hw',
      fun h2 => absurd h2 (hnew _)⟩)
    (fun w' _ => WakeHand.vac (hnew _) _)
  · simp only [upd_same, upd_ne _ _ _ _ (nSeat_ne_o b k)]
    rw [upd_ne _ _ _ _ (seatT_ne_n b k w).symm]
    constructor
    · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro hq'; omega
    · intro _; exact ⟨by rw [hq], fun y _ => rfl⟩
  · exact WakeHand.vac (hnew _) _

/-- **The step into the yield's enqueue keeps R**: the seat that
runs the thread switched from yields in runqueue3's test and is
brought to its 153 with the loop's locals. That thread is not the
idle thread (the finish's test at 226) and not NONE. -/
theorem R_yield_enter (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (inv : RunQueue3.Inv S) (h : R Wk x S) (k : Fin n)
    (v : Nat) (hp : (x.p.cpu k).pc = 235 ∨ (x.p.cpu k).pc = 236) :
    ∃ S', RunQueue3.Inv S' ∧ R Wk { x with p := step prog x.p k v } S' := by
  obtain ⟨b, hb⟩ := h.loop k
  have ent := ent_jreach hr k
  have own := own_jreach hr k
  have hep : (x.p.cpu k).l "et" = (x.p.cpu k).l "p" := ent.ep (by
    rcases hp with e | e <;> rw [e] <;> decide)
  have hpn : (x.p.cpu k).l "p" ≠ (x.p.cpu k).l "idl" := ent.pn (by
    rcases hp with e | e <;> rw [e] <;> decide)
  have hidl : (x.p.cpu k).l "idl" = (x.p.cpu k).id + 1 := own.idl (by
    rcases hp with e | e <;> rw [e] <;> decide)
  have hpp : (x.p.cpu k).l "p" = x.p.g "prev" (x.p.cpu k).id := own.p (by
    rcases hp with e | e <;> rw [e] <;> decide)
  have hp0 : x.p.g "prev" (x.p.cpu k).id ≠ 0 := ((more_jreach hn hr) k).prev (by
    rcases hp with e | e <;> rw [e] <;> decide)
  have hO := hb.oYield ⟨by omega, by omega⟩
  have hrun : Runs (x.p.g "prev" (x.p.cpu k).id) (S.cpu (oSeat b k)) := by
    have hne : ¬ (x.p.g "prev" (x.p.cpu k).id = 0 ∨
        x.p.g "prev" (x.p.cpu k).id = (x.p.cpu k).id + 1) := by
      rw [← hpp, ← hidl]; rintro (e | e)
      · rw [hpp] at e; exact hp0 e
      · exact hpn e
    have : Holds (x.p.cpu k).id (x.p.g "prev" (x.p.cpu k).id) (S.cpu (oSeat b k)) := hO
    unfold Holds at this; rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at this; exact this
  obtain ⟨opc, ot⟩ := hrun
  obtain ⟨i, hi, chk⟩ := allPcs_get entry_tbl (by omega : (x.p.cpu k).pc < 284)
    (by rcases hp with e | e <;> rw [e] <;> decide)
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at chk
  obtain ⟨⟨⟨⟨⟨⟨pl, kc⟩, kp⟩, kn⟩, de⟩, dt⟩, hsucc⟩ := chk
  have hq : ((step prog x.p k v).cpu k).pc = 237 := by
    have := hsucc _ (step_pc_succs (v := v) hi pl)
    rcases hp with e | e <;> simpa [e] using this
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [step_cpu hi pl, exec_id]
  have hg : ∀ w, i.keepsW w = true → ∀ z, (step prog x.p k v).g w z = x.p.g w z := fun w hw z =>
    step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact hw) z
  have het' : ((step prog x.p k v).cpu k).l "et" = (x.p.cpu k).l "et" :=
    step_keeps_local prog x.p k v hi (fun a b e => by subst e; simp [Instr.plain] at pl) de
  have hv : viewG (step prog x.p k v).g = viewG x.p.g :=
    loop_frame_reach hn hr k v (by rcases hp with e | e <;> rw [e] <;> decide)
  refine ⟨{ S with cpu := upd S.cpu (oSeat b k) (walkC (S.cpu (oSeat b k)) 153
      (fun y => ((step prog x.p k v).cpu k).l (enqueueLocal y))) },
    seat_run_to_enq inv (oSeat b k) opc _ (by
      show ((step prog x.p k v).cpu k).l (enqueueLocal "t") = _
      rw [show enqueueLocal "t" = "et" from rfl, het', ot, hep, hpp]), ?_⟩
  refine R_of_seats hr h k v b (by rw [hv]; exact h.store) (fun c _ hc' => upd_ne _ _ _ _ hc')
    ⟨b, ?_⟩ (fun w => by constructor <;> intro hq' <;> omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  simp only [upd_ne _ _ _ _ (nSeat_ne_o b k), upd_same]
  constructor
  · intro _; rw [hid, hg _ kc]; exact hb.nCur (by omega)
  · intro hq'; omega
  · intro hq'; omega
  · intro hq'; omega
  · intro hq'; omega
  · intro hq'; omega
  · intro hq'; omega
  · intro hq'; omega
  · intro _; exact ⟨by rw [hq]; rfl, fun y _ => rfl⟩
  · intro hq'; omega
  · intro hq'; omega

/-- info: 'Scheduler.Whole4.R_arrive_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_arrive_enter

/-- info: 'Scheduler.Whole4.R_drain_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_drain_enter

/-- info: 'Scheduler.Whole4.R_yield_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_yield_enter

end Scheduler.Whole4
