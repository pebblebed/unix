-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe
import model.Wait

/-!
# files/pipe_lock.lean

The pipe's program (files/pipe.lean): who holds a pipe's lock. A
CHECKPOINT on the way to the pipe's invariant; files/pipe.c is still
the trusted C, and PLAN.md says what is owed.

Proved, of every state the program reaches (the lock by its
specification, concurrency/adaptive_spec.lean):

* `pipe_mutex`: two CPUs inside sections of one pipe's lock are one
  CPU. A CPU is inside (`holding`) from its acquire's successful
  exchange to its release; the pcs are the six sections of the
  program (read, write, the close's in each of its two copies, the
  two polls).
* `holds_owner`: the holder's lock is its pipe's (`l` is `p`) and the
  owner word names it.

It is the first layer of the invariant files/pipe_sim.py checks by pc
(`check_pc`: "held", "mutex"), and what every later clause about a
word under the lock stands on.

## How it is proved

Of the 314 instructions, 289 neither exchange an owner word nor test
an exchange's result, and for them the invariant is kept for a reason
that can be read off the program's text: each role a CPU has after
the step (its `me` is its id, its `self` its thread, its `l` its
pipe, it holds) it had before, or the instruction is the assignment
that gives it. `edgeOK` is that check of one instruction and its
successors, `quiet_table` runs it over the program by `decide`, and
`CpuOK.quiet` is the one lemma that turns a checked instruction into
a step. The other 25 (pc 0, the six exchanges, their six tests, the
twelve releases) are a case each.

`tailPc` is the pc after each release: where, in the program that
inlines the real lock, adaptive_release's instructions after its
exchange stand (concurrency/adaptive_spec.lean, `releaseMap`). The
invariant keeps `l` the pipe there (`tl`), which is what
files/pipe_safe.lean's `lock_outlives` reads the lock's pipe from.

Pcs after an early return are dead (`deadPc`): nothing jumps to them,
and the invariant says no CPU is there.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-! ## Roles by pc -/

/-- Membership of a pc in a list of closed ranges. -/
def inR (rs : List (Nat × Nat)) (pc : Nat) : Bool :=
  rs.any fun r => decide (r.1 ≤ pc) && decide (pc ≤ r.2)

/-- Inside a section of the lock, past the exchange's test. -/
def heldPc (pc : Nat) : Bool :=
  inR [(62, 62), (65, 82), (87, 89), (93, 94), (98, 99),
       (135, 135), (138, 140), (149, 157), (164, 165), (183, 199),
       (216, 216), (219, 225), (247, 247), (250, 256), (276, 276), (279, 281), (299, 299), (302, 304)] pc

/-- The acquire's exchange, the test of its result, and the releases. -/
def casPc (pc : Nat) : Bool :=
  inR [(60, 60), (133, 133), (214, 214), (245, 245), (274, 274), (297, 297)] pc
def testPc (pc : Nat) : Bool :=
  inR [(61, 61), (134, 134), (215, 215), (246, 246), (275, 275), (298, 298)] pc
def relPc (pc : Nat) : Bool :=
  inR [(82, 82), (89, 89), (94, 94), (99, 99), (140, 140), (157, 157), (165, 165), (199, 199),
       (225, 225), (256, 256), (281, 281), (304, 304)] pc

/-- Inside an acquire: `l` is set, `me` is set, `self` is set. -/
def lpPc (pc : Nat) : Bool :=
  inR [(57, 64), (130, 137), (211, 218), (242, 249), (271, 278), (294, 301)] pc
def mePc (pc : Nat) : Bool :=
  inR [(58, 64), (131, 137), (212, 218), (243, 249), (272, 278), (295, 301)] pc
def selfPc (pc : Nat) : Bool :=
  inR [(59, 64), (132, 137), (213, 218), (244, 249), (273, 278), (296, 301)] pc

/-- The pc after a release: the real release is still running. -/
def tailPc (pc : Nat) : Bool :=
  inR [(83, 83), (90, 90), (95, 95), (100, 100), (141, 141), (158, 158), (166, 166), (200, 200),
       (226, 226), (257, 257), (282, 282), (305, 305)] pc

/-- Pcs after an early return: nothing jumps to them. -/
def deadPc (pc : Nat) : Bool :=
  inR [(63, 63), (86, 86), (92, 92), (97, 97), (112, 112), (136, 136), (144, 144), (148, 148),
       (163, 163), (181, 181), (217, 217), (248, 248), (277, 277),
       (300, 300)] pc

/-- This CPU's thread owns its lock: from the successful exchange to
the release. -/
def holding (c : Cpu) : Prop := heldPc c.pc = true ∨ (testPc c.pc = true ∧ c.l "old" = 0)

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur   : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me    : mePc c.pc = true → c.l "me" = c.id
  self  : selfPc c.pc = true → c.l "self" = c.id + 1
  lp    : lpPc c.pc = true ∨ heldPc c.pc = true → c.l "l" = c.l "p"
  holds : holding c → g "owner" (c.l "l") = c.id + 1
  alive : deadPc c.pc = false
  tl    : tailPc c.pc = true → c.l "l" = c.l "p"

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor <;> simp [init, holding, heldPc, testPc, mePc, selfPc, lpPc, deadPc, tailPc, inR]

/-- Another CPU's step keeps this CPU's clauses if it leaves this CPU's
`current` word alone and, while this CPU holds, its lock's owner word. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holding c → g' "owner" (c.l "l") = g "owner" (c.l "l")) : CpuOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lp := h.lp
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  alive := h.alive
  tl := h.tl

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- Two holders of one lock are one CPU. -/
theorem mutex_l (h : Inv s) (c c' : Fin n) (hc : holding (s.cpu c)) (hc' : holding (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  have h1 := (h.cpu c).holds hc
  have h2 := (h.cpu c').holds hc'
  rw [hl, h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

/-! ## The quiet instructions, by a table -/

/-- Where an instruction goes: `nextPcs`, but a `while (true)`'s test
only falls through. -/
def succs (pc : Nat) : Instr → List Nat
  | .br .tt _ => [pc + 1]
  | ins => ins.nextPcs pc

theorem exec_pc_succs (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ succs c.pc ins := by
  cases ins with
  | br cnd t =>
    cases cnd with
    | tt => simp [succs, execInstr, Cond.eval]
    | _ => exact exec_pc_mem g c v _
  | _ => exact exec_pc_mem g c v _

/-- An instruction at `pc` that keeps the invariant for a reason in the
program's text: it writes neither a `current` nor an owner word, and
every role its successors have, `pc` has, with the locals the role
reads left alone, or the instruction is the assignment that makes the
role true. -/
def edgeOK (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
    | .switch _ _ => false
    | .ctxinit _ _ => false
    | _ => true) &&
  (match ins.wref? with
    | some r => r.name != "current" && r.name != "owner"
    | none => true) &&
  decide (1 ≤ pc) &&
  (succs pc ins).all fun q =>
    (!mePc q || (mePc pc && ins.def? != some "me") || decide (ins = .assign "me" .cpu)) &&
    (!selfPc q || (selfPc pc && ins.def? != some "self") ||
      (decide (ins = .load "self" (Ref.at "current" (.var "me"))) && mePc pc)) &&
    (!(lpPc q || heldPc q) ||
      ((lpPc pc || heldPc pc) && ins.def? != some "l" && ins.def? != some "p") ||
      decide (ins = .assign "l" (.var "p"))) &&
    (!heldPc q || (heldPc pc && ins.def? != some "l")) &&
    !testPc q && !deadPc q && !tailPc q

/-- The instructions with a case of their own. -/
def specialPc (pc : Nat) : Bool := pc == 0 || casPc pc || testPc pc || relPc pc

set_option maxRecDepth 100000 in
theorem quiet_table : allPcs prog (fun pc ins => specialPc pc || deadPc pc || edgeOK pc ins) = true := by
  decide +kernel

/-- A checked instruction keeps its CPU's clauses. -/
theorem CpuOK.quiet {g : Store} {c : Cpu} (h : CpuOK g c) (v : Nat) {ins : Instr}
    (he : edgeOK c.pc ins = true) :
    CpuOK (execInstr g c v ins).1 (execInstr g c v ins).2 := by
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨-, hw⟩, hpc⟩, hall⟩ := he
  have hq := List.all_eq_true.1 hall _ (exec_pc_succs g c v ins)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨hme, hself⟩, hlp⟩, hheld⟩, htest⟩, hdead⟩, htail⟩ := hq
  have hid := Wait.exec_id g c v ins
  have hcurw : ∀ i, (execInstr g c v ins).1 "current" i = g "current" i := fun i =>
    exec_g_frame ins g c v (fun r hr e => by
      rw [hr] at hw
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
      exact hw.1 e.1.symm)
  have hownw : ∀ i, (execInstr g c v ins).1 "owner" i = g "owner" i := fun i =>
    exec_g_frame ins g c v (fun r hr e => by
      rw [hr] at hw
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
      exact hw.2 e.1.symm)
  refine ⟨fun _ => ?_, fun hm => ?_, fun hs => ?_, fun hl => ?_, fun hh => ?_, hdead,
    fun ht => by rw [htail] at ht; cases ht⟩
  · rw [hcurw, hid]; exact h.cur hpc
  · rcases hme with (hm' | ⟨hm', hd⟩) | rfl
    · rw [hm'] at hm; cases hm
    · rw [exec_keeps g c v hd, hid]; exact h.me hm'
    · simp [execInstr, upd_apply, Expr.eval]
  · rcases hself with (hs' | ⟨hs', hd⟩) | ⟨rfl, hm'⟩
    · rw [hs'] at hs; cases hs
    · rw [exec_keeps g c v hd, hid]; exact h.self hs'
    · simp only [execInstr, upd_apply, ite_true, Ref.eval_at, Ref.at_name, Expr.eval]
      rw [h.me hm']; exact h.cur hpc
  · rcases hlp with (hn | ⟨⟨hl', hd1⟩, hd2⟩) | rfl
    · rcases hl with hl | hl <;> simp [hl] at hn
    · rw [exec_keeps g c v hd1, exec_keeps g c v hd2]
      exact h.lp (by simpa using hl')
    · simp [execInstr, upd_apply, Expr.eval]
  · rcases hh with hh | ⟨hh, -⟩
    · rcases hheld with hn | ⟨hh', hd⟩
      · rw [hn] at hh; cases hh
      · rw [exec_keeps g c v hd, hownw, hid]; exact h.holds (Or.inl hh')
    · rw [htest] at hh; cases hh

/-- A checked instruction keeps the invariant. -/
theorem Inv.quiet (h : Inv s) (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (he : edgeOK (s.cpu k).pc ins = true) :
    Inv (step prog s k v) := by
  have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
    constructor
    · rintro a b rfl; simp [edgeOK] at he
    · rintro t p rfl; simp [edgeOK] at he
  rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
  have hw : ∀ r, ins.wref? = some r → r.name ≠ "current" ∧ r.name ≠ "owner" := by
    intro r hr
    simp only [edgeOK, Bool.and_eq_true] at he
    have := he.1.1.2
    rw [hr] at this
    simpa using this
  refine ⟨ids_upd' h k _ (Wait.exec_id _ _ _ _), fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    exact (h.cpu k).quiet v he
  · simp only [upd_ne _ _ _ _ hck]
    exact (h.cpu c).frame
      (exec_g_frame ins _ _ v (fun r hr e => (hw r hr).1 e.1.symm))
      (fun _ => exec_g_frame ins _ _ v (fun r hr e => (hw r hr).2 e.1.symm))

/-! ## The twenty-five others -/

def casIns : Instr := .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")
def relIns : Instr := .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)
def testIns (pc : Nat) : Instr := .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) (pc + 3)

/-- What the special instructions are, and the roles of the pcs around
them. -/
def specialOK (pc : Nat) (ins : Instr) : Bool :=
  (!casPc pc || (decide (ins = casIns) && mePc pc && selfPc pc && lpPc pc && mePc (pc + 1) &&
    !heldPc (pc + 1) && testPc (pc + 1) && !deadPc (pc + 1) && !tailPc (pc + 1))) &&
  (!testPc pc || (decide (ins = testIns pc) &&
    mePc pc && selfPc pc && lpPc pc && heldPc (pc + 1) && !testPc (pc + 1) && !deadPc (pc + 1) &&
    !heldPc (pc + 3) && !testPc (pc + 3) && !deadPc (pc + 3) && !tailPc (pc + 1) &&
    !tailPc (pc + 3))) &&
  (!relPc pc || (decide (ins = relIns) && heldPc pc && !heldPc (pc + 1) && !testPc (pc + 1) &&
    !mePc (pc + 1) && !selfPc (pc + 1) && !lpPc (pc + 1) && !deadPc (pc + 1)))

set_option maxRecDepth 100000 in
theorem special_table : allPcs prog specialOK = true := by
  decide +kernel

theorem i0 : prog[0]? = some (.xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1))) := by
  rw [prog_eq]; rfl

/-- pc 0: a CPU names its thread. -/
theorem Inv.boot (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) := by
  rw [Model.step_exec prog s k v (by rw [hp]; exact i0) (fun _ _ e => by cases e)
    (fun _ _ e => by cases e)]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor <;>
      simp [execInstr, hp, holding, heldPc, testPc, mePc, selfPc, lpPc, deadPc, tailPc, inR,
        Store.set_def, Expr.eval, upd_apply]
  · simp only [upd_ne _ _ _ _ hck]
    refine (h.cpu c).frame ?_ (fun _ => ?_)
    · simp [execInstr, Store.set_def, Expr.eval, id_ne h hck]
    · simp [execInstr, Store.set_def]

/-- The exchange leaves every word but its lock's owner alone. -/
theorem cas_frame (g : Store) (c : Cpu) (v : Nat) {w : String} {x : Nat}
    (h : ¬ (w = "owner" ∧ x = c.l "l")) : (execInstr g c v casIns).1 w x = g w x :=
  exec_g_frame casIns g c v (fun r hr e => by
    simp only [casIns, Instr.wref?, Option.some.injEq] at hr
    subst hr
    exact h (by simpa [Expr.eval] using e))

/-- It takes a free lock for its thread, and leaves a held one. -/
theorem cas_win (g : Store) (c : Cpu) (v : Nat) (e : g "owner" (c.l "l") = 0) :
    (execInstr g c v casIns).1 "owner" (c.l "l") = c.l "self" := by
  simp [casIns, execInstr, Expr.eval, e, Store.set_def]

theorem cas_lose (g : Store) (c : Cpu) (v : Nat) (e : g "owner" (c.l "l") ≠ 0) :
    (execInstr g c v casIns).1 = g := by
  simp [casIns, execInstr, Expr.eval, e]

theorem cas_cpu (g : Store) (c : Cpu) (v : Nat) :
    (execInstr g c v casIns).2 =
      { c with pc := c.pc + 1, l := upd c.l "old" (g "owner" (c.l "l")) } := by
  simp [casIns, execInstr, Expr.eval]

theorem pc_pos_of_me {pc : Nat} (h : mePc pc = true) : 1 ≤ pc := by
  refine Nat.pos_of_ne_zero fun e => ?_
  rw [e] at h; simp [mePc, inR] at h

/-- An acquire's exchange. -/
theorem Inv.cas (h : Inv s) (k : Fin n) (v : Nat) (hins : prog[(s.cpu k).pc]? = some casIns)
    (hme : mePc (s.cpu k).pc = true) (hself : selfPc (s.cpu k).pc = true)
    (hlp : lpPc (s.cpu k).pc = true)
    (hh1 : heldPc ((s.cpu k).pc + 1) = false) (hd1 : deadPc ((s.cpu k).pc + 1) = false)
    (ht1 : tailPc ((s.cpu k).pc + 1) = false) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  rw [Model.step_exec prog s k v hins (fun _ _ e => by cases e) (fun _ _ e => by cases e)]
  have kself := hk.self hself
  refine ⟨ids_upd' h k _ (by rw [cas_cpu]), fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun hh => ?_, ?_,
      fun ht => by rw [cas_cpu] at ht; simp [ht1] at ht⟩
    · rw [cas_frame _ _ _ (fun e => absurd e.1 (by decide)), cas_cpu]
      exact hk.cur (pc_pos_of_me hme)
    · rw [cas_cpu]; simpa [upd_apply] using hk.me hme
    · rw [cas_cpu]; simpa [upd_apply] using kself
    · rw [cas_cpu]; simpa [upd_apply] using hk.lp (Or.inl hlp)
    · rw [cas_cpu] at hh ⊢
      rcases hh with hh | ⟨-, hold⟩
      · simp [hh1] at hh
      · simp only [upd_apply, ite_true] at hold
        simp only [upd_apply, String.reduceEq, ite_false]
        rw [cas_win _ _ _ hold, kself]
    · rw [cas_cpu]; exact hd1
  · simp only [upd_ne _ _ _ _ hck]
    refine (h.cpu c).frame (cas_frame _ _ _ (fun e => absurd e.1 (by decide))) (fun hh => ?_)
    have hc := (h.cpu c).holds hh
    by_cases hl : (s.cpu c).l "l" = (s.cpu k).l "l"
    · rw [cas_lose _ _ _ (by rw [← hl, hc]; omega)]
    · exact cas_frame _ _ _ (fun e => hl e.2)

/-- The test of an exchange's result. -/
theorem Inv.test (h : Inv s) (k : Fin n) (v : Nat)
    (hins : prog[(s.cpu k).pc]? = some (testIns (s.cpu k).pc))
    (ht : testPc (s.cpu k).pc = true)
    (hme : mePc (s.cpu k).pc = true) (hself : selfPc (s.cpu k).pc = true)
    (hlp : lpPc (s.cpu k).pc = true)
    (hd1 : deadPc ((s.cpu k).pc + 1) = false)
    (hht : heldPc ((s.cpu k).pc + 3) = false) (htt : testPc ((s.cpu k).pc + 3) = false)
    (hdt : deadPc ((s.cpu k).pc + 3) = false)
    (hl1 : tailPc ((s.cpu k).pc + 1) = false) (hl3 : tailPc ((s.cpu k).pc + 3) = false) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  rw [Model.step_exec prog s k v hins (fun _ _ e => by cases e) (fun _ _ e => by cases e)]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    simp only [testIns, execInstr, Cond.eval, Expr.eval, beq_iff_eq]
    by_cases e : (s.cpu k).l "old" = 0
    · simp only [e, ite_true]
      exact ⟨fun _ => hk.cur (pc_pos_of_me hme), fun _ => hk.me hme, fun _ => hk.self hself,
        fun _ => hk.lp (Or.inl hlp), fun _ => hk.holds (Or.inr ⟨ht, e⟩), hd1,
        fun hh => by simp [hl1] at hh⟩
    · simp only [e, ite_false]
      refine ⟨fun _ => hk.cur (pc_pos_of_me hme), fun _ => hk.me hme, fun _ => hk.self hself,
        fun _ => hk.lp (Or.inl hlp), fun hh => ?_, hdt, fun hh => by simp [hl3] at hh⟩
      rcases hh with hh | ⟨hh, -⟩
      · simp [hht] at hh
      · simp [htt] at hh
  · simp only [upd_ne _ _ _ _ hck]
    exact (h.cpu c).frame (by simp [testIns, execInstr]) (fun _ => by simp [testIns, execInstr])

/-- A release. -/
theorem Inv.rel (h : Inv s) (k : Fin n) (v : Nat) (hins : prog[(s.cpu k).pc]? = some relIns)
    (hh : heldPc (s.cpu k).pc = true) (hh1 : heldPc ((s.cpu k).pc + 1) = false)
    (ht1 : testPc ((s.cpu k).pc + 1) = false) (hme1 : mePc ((s.cpu k).pc + 1) = false)
    (hs1 : selfPc ((s.cpu k).pc + 1) = false) (hl1 : lpPc ((s.cpu k).pc + 1) = false)
    (hd1 : deadPc ((s.cpu k).pc + 1) = false) : Inv (step prog s k v) := by
  have hk := h.cpu k
  rw [Model.step_exec prog s k v hins (fun _ _ e => by cases e) (fun _ _ e => by cases e)]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    refine ⟨fun _ => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, ?_,
      fun _ => by simpa [relIns, execInstr] using hk.lp (Or.inr hh)⟩
    · have := hk.cur (by
        refine Nat.pos_of_ne_zero fun e => ?_
        rw [e] at hh; simp [heldPc, inR] at hh)
      simpa [relIns, execInstr, Store.set_def] using this
    · simp [relIns, execInstr, hme1] at hm
    · simp [relIns, execInstr, hs1] at hm
    · simp [relIns, execInstr, hl1, hh1] at hm
    · rcases hm with hm | ⟨hm, -⟩
      · simp [relIns, execInstr, hh1] at hm
      · simp [relIns, execInstr, ht1] at hm
    · simpa [relIns, execInstr] using hd1
  · simp only [upd_ne _ _ _ _ hck]
    refine (h.cpu c).frame (by simp [relIns, execInstr, Store.set_def]) (fun hc => ?_)
    by_cases hl : (s.cpu c).l "l" = (s.cpu k).l "l"
    · exact absurd (mutex_l h c k hc (Or.inl hh) hl) hck
    · simp [relIns, execInstr, Store.set_def, Expr.eval, hl]

/-! ## The step, and the theorems -/

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; exact h
  have hq := allPcs_at quiet_table hins
  have hsp := allPcs_at special_table hins
  have halive := (h.cpu k).alive
  simp only [Bool.or_eq_true, halive, Bool.false_eq_true, or_false] at hq
  by_cases hspc : specialPc (s.cpu k).pc = true
  case neg =>
    rcases hq with hq | hq
    · exact absurd hq hspc
    · exact h.quiet k v hins hq
  clear hq
  have hq := hspc
  simp only [specialOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hsp
  obtain ⟨⟨hcas, htest⟩, hrel⟩ := hsp
  simp only [specialPc, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with ((h0 | hc) | ht) | hr
  · exact h.boot k v h0
  · rcases hcas with hn | ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hme⟩, hself⟩, hlp⟩, -⟩, hh1⟩, -⟩, hd1⟩, hl1⟩
    · rw [hn] at hc; cases hc
    · exact h.cas k v hins hme hself hlp hh1 hd1 hl1
  · rcases htest with hn | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hme⟩, hself⟩, hlp⟩, -⟩, -⟩, hd1⟩, hht⟩, htt⟩, hdt⟩, hl1⟩, hl3⟩
    · rw [hn] at ht; cases ht
    · exact h.test k v hins ht hme hself hlp hd1 hht htt hdt hl1 hl3
  · rcases hrel with hn | ⟨⟨⟨⟨⟨⟨⟨rfl, hh⟩, hh1⟩, ht1⟩, hme1⟩, hs1⟩, hl1⟩, hd1⟩
    · rw [hn] at hr; cases hr
    · exact h.rel k v hins hh hh1 ht1 hme1 hs1 hl1 hd1

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-- **The holder's lock is its pipe's, and names it.** -/
theorem holds_owner {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hc : holding (s.cpu c)) :
    (s.cpu c).l "l" = (s.cpu c).l "p" ∧ s.g "owner" ((s.cpu c).l "p") = c.val + 1 := by
  have hi := inv_reach h
  have hlp : (s.cpu c).l "l" = (s.cpu c).l "p" := by
    rcases hc with hh | ⟨ht, -⟩
    · exact (hi.cpu c).lp (Or.inr hh)
    · refine (hi.cpu c).lp (Or.inl ?_)
      have : ∀ pc, testPc pc = true → lpPc pc = true := by
        intro pc hpc
        simp only [testPc, lpPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at hpc ⊢
        omega
      exact this _ ht
  refine ⟨hlp, ?_⟩
  rw [← hlp, (hi.cpu c).holds hc, hi.ids]

/-- **Mutual exclusion**: two CPUs inside sections of one pipe's lock
are one CPU. -/
theorem pipe_mutex {s : Sys n} (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : holding (s.cpu c)) (hc' : holding (s.cpu c'))
    (hp : (s.cpu c).l "p" = (s.cpu c').l "p") : c = c' :=
  mutex_l (inv_reach h) c c' hc hc' (by rw [(holds_owner h c hc).1, (holds_owner h c' hc').1, hp])

/-- info: 'Files.Pipe.pipe_mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pipe_mutex

end Files.Pipe
