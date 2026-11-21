-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2
import model.Wait

/-!
# files/pipe2_lock.lean

The pipe's second program (files/pipe2.lean; PLAN.md, p3, step 2b):
who holds a pipe's lock and who holds its call mutex. The first layer
of the second program's invariant, as files/pipe_lock.lean is the
first program's.

Proved, of every state the program reaches (each lock by its
specification, concurrency/adaptive_spec.lean):

* `pipe_mutex`: two CPUs inside sections of one pipe's lock are one
  CPU (`holding`: from the acquire's successful exchange to its
  release).
* `call_mutex`: two CPUs holding one pipe's call mutex are one CPU
  (`holdingC`: the read of a pipe's file from its first acquire, a
  write of a pipe's file, `cm` not 0, likewise; each through the
  waits, which release and take the mutex again).
* `holds_owner`, `holdsC_owner`: the holder's lock is its pipe's (`l`
  is `p`, the call mutex `p + NP`) and the owner word names it.

## How it is proved

As pipe_lock.lean: the roles by pc are tables (`heldPc`, `heldCPc`,
`lpPc`, ...), computed from the flat form by a dataflow over its
edges (which locks are held, what `l` names, what is known of `cm`),
and `edgeOK` checks every instruction but the special ones against
them, by `decide` (`quiet_table`): each role a successor has, the
instruction's pc has, the locals it reads left alone, or the
instruction makes it. What is new beside the first program: the call
mutex is held under a condition in a write's call (`heldCmPc`: held
when `cm` is not 0), entered from a branch on `cm` (its jump, `cm`
zero) or from the mutex held, and left into the mutex held by that
branch's fall through (`cm` not zero); and the ghost `l := p` before
a release of the pipe's lock, inside its section, which keeps `l`.
The special instructions are the boot's, each acquire's exchange and
its test, and each release, of either lock, a case each
(`special_table`).

The owner words of one pipe's two locks are `p` and `p + NP`; nothing
here needs them distinct from another pipe's: two CPUs whose owner
word is one word are one CPU, whatever lock it is.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-! ## Roles by pc -/

/-- Membership of a pc in a list of closed ranges. -/
def inR (rs : List (Nat × Nat)) (pc : Nat) : Bool :=
  rs.any fun r => decide (r.1 ≤ pc) && decide (pc ≤ r.2)

/-- Inside a section of the pipe's lock, past the exchange's test, to the release. -/
def heldPc (pc : Nat) : Bool :=
  inR [(91, 91), (94, 117), (121, 125), (129, 131), (135, 137), (182, 182), (185, 200), (249, 249), (252, 255), (260, 272), (276, 283), (288, 290), (294, 296), (335, 335), (338, 341), (350, 369), (376, 378), (411, 438), (459, 459), (462, 469), (491, 491), (494, 501), (521, 521), (524, 527), (546, 546), (549, 553), (578, 578), (581, 613), (620, 623), (627, 629), (633, 635)] pc

/-- The call mutex held, past its exchange's test, to its release. -/
def heldCPc (pc : Nat) : Bool :=
  inR [(67, 67), (70, 91), (93, 119), (121, 127), (129, 133), (135, 139), (155, 155), (158, 160), (162, 182), (184, 211), (237, 237), (240, 240), (298, 299), (317, 317), (320, 320), (380, 381), (399, 399), (402, 402), (443, 444)] pc

/-- The call mutex held when `cm` is not 0: a write's call, the mutex taken for a pipe's file only. -/
def heldCmPc (pc : Nat) : Bool :=
  inR [(241, 249), (251, 258), (260, 274), (276, 286), (288, 292), (294, 297), (321, 323), (325, 335), (337, 344), (346, 348), (350, 374), (376, 379), (403, 408), (410, 442)] pc

/-- A pipe-lock acquire's exchange. -/
def casPc (pc : Nat) : Bool :=
  inR [(89, 89), (180, 180), (247, 247), (333, 333), (457, 457), (489, 489), (519, 519), (544, 544), (576, 576)] pc

/-- A call-mutex acquire's exchange. -/
def casCPc (pc : Nat) : Bool :=
  inR [(65, 65), (153, 153), (235, 235), (315, 315), (397, 397)] pc

/-- A pipe-lock release. -/
def relPc (pc : Nat) : Bool :=
  inR [(117, 117), (125, 125), (131, 131), (137, 137), (200, 200), (255, 255), (272, 272), (283, 283), (290, 290), (296, 296), (341, 341), (369, 369), (378, 378), (438, 438), (469, 469), (501, 501), (527, 527), (553, 553), (613, 613), (623, 623), (629, 629), (635, 635)] pc

/-- A call-mutex release. -/
def relCPc (pc : Nat) : Bool :=
  inR [(139, 139), (211, 211), (299, 299), (381, 381), (444, 444)] pc

/-- `l` is `p`: the pipe's lock is the one a call works on. -/
def lpPc (pc : Nat) : Bool :=
  inR [(86, 91), (93, 119), (121, 127), (129, 133), (135, 138), (177, 182), (184, 203), (244, 249), (251, 258), (260, 274), (276, 286), (288, 292), (294, 298), (330, 335), (337, 344), (346, 348), (350, 374), (376, 380), (411, 439), (454, 459), (461, 478), (486, 491), (493, 510), (516, 521), (523, 535), (541, 546), (548, 561), (573, 578), (580, 617), (619, 625), (627, 631), (633, 647), (649, 649)] pc

/-- `l` is `p + NP`: the call mutex is. -/
def lcPc (pc : Nat) : Bool :=
  inR [(62, 67), (69, 72), (139, 155), (157, 160), (162, 162), (211, 212), (232, 237), (239, 240), (299, 300), (312, 317), (319, 320), (381, 382), (394, 399), (401, 402), (444, 445)] pc

/-- The pc after a pipe-lock release: the real release is still running. -/
def tailPc (pc : Nat) : Bool :=
  inR [(118, 118), (126, 126), (132, 132), (138, 138), (201, 201), (256, 256), (273, 273), (284, 284), (291, 291), (297, 297), (342, 342), (370, 370), (379, 379), (439, 439), (470, 470), (502, 502), (528, 528), (554, 554), (614, 614), (624, 624), (630, 630), (636, 636)] pc

/-- The pc after a call-mutex release. -/
def tailCPc (pc : Nat) : Bool :=
  inR [(140, 140), (212, 212), (300, 300), (382, 382), (445, 445)] pc

/-- Pcs nothing jumps to or falls into. -/
def deadPc (pc : Nat) : Bool :=
  inR [(68, 68), (92, 92), (120, 120), (128, 128), (134, 134), (156, 156), (161, 161), (183, 183), (238, 238), (250, 250), (259, 259), (275, 275), (287, 287), (293, 293), (318, 318), (324, 324), (336, 336), (345, 345), (349, 349), (375, 375), (400, 400), (409, 409), (460, 460), (492, 492), (522, 522), (547, 547), (570, 570), (579, 579), (618, 618), (626, 626), (632, 632), (648, 648)] pc

/-- The test of an acquire's exchange. -/
def testPc (pc : Nat) : Bool :=
  inR [(90, 90), (181, 181), (248, 248), (334, 334), (458, 458), (490, 490), (520, 520), (545, 545), (577, 577)] pc

def testCPc (pc : Nat) : Bool :=
  inR [(66, 66), (154, 154), (236, 236), (316, 316), (398, 398)] pc

/-- Inside an acquire: `me` is set, then `self`. -/
def mePc (pc : Nat) : Bool :=
  inR [(63, 69), (87, 93), (151, 157), (178, 184), (233, 239), (245, 251), (313, 319), (331, 337), (395, 401), (455, 461), (487, 493), (517, 523), (542, 548), (574, 580)] pc

def selfPc (pc : Nat) : Bool :=
  inR [(64, 69), (88, 93), (152, 157), (179, 184), (234, 239), (246, 251), (314, 319), (332, 337), (396, 401), (456, 461), (488, 493), (518, 523), (543, 548), (575, 580)] pc

/-- This CPU's thread owns the pipe's lock: from the successful exchange
to the release. -/
def holding (c : Cpu) : Prop := heldPc c.pc = true ∨ (testPc c.pc = true ∧ c.l "old" = 0)

/-- This CPU's thread owns the pipe's call mutex. -/
def holdingC (c : Cpu) : Prop :=
  heldCPc c.pc = true ∨ (heldCmPc c.pc = true ∧ c.l "cm" ≠ 0) ∨ (testCPc c.pc = true ∧ c.l "old" = 0)

/-! ## The invariant -/

structure CpuOK (g : Store) (c : Cpu) : Prop where
  cur    : 1 ≤ c.pc → g "current" c.id = c.id + 1
  me     : mePc c.pc = true → c.l "me" = c.id
  self   : selfPc c.pc = true → c.l "self" = c.id + 1
  lp     : lpPc c.pc = true → c.l "l" = c.l "p"
  lc     : lcPc c.pc = true → c.l "l" = c.l "p" + NP
  holds  : holding c → g "owner" (c.l "l") = c.id + 1
  holdsC : holdingC c → g "owner" (c.l "p" + NP) = c.id + 1
  alive  : deadPc c.pc = false

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor <;>
      simp [init, holding, holdingC, heldPc, heldCPc, heldCmPc, testPc, testCPc, mePc, selfPc,
        lpPc, lcPc, deadPc, inR]

/-- Another CPU's step keeps this CPU's clauses if it leaves its
`current` word alone and the owner word of each lock it holds. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holding c → g' "owner" (c.l "l") = g "owner" (c.l "l"))
    (hownC : holdingC c → g' "owner" (c.l "p" + NP) = g "owner" (c.l "p" + NP)) : CpuOK g' c where
  cur := fun hp => by rw [hcur]; exact h.cur hp
  me := h.me
  self := h.self
  lp := h.lp
  lc := h.lc
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  holdsC := fun hh => by rw [hownC hh]; exact h.holdsC hh
  alive := h.alive

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- Two CPUs whose owner word is one word are one CPU. -/
theorem owner_one (h : Inv s) {c c' : Fin n} {x : Nat}
    (hc : s.g "owner" x = (s.cpu c).id + 1) (hc' : s.g "owner" x = (s.cpu c').id + 1) : c = c' := by
  rw [hc', h.ids, h.ids] at hc
  exact Fin.ext (by omega)

/-- Two holders of one pipe's lock, by `l`, are one CPU. -/
theorem mutex_l (h : Inv s) (c c' : Fin n) (hc : holding (s.cpu c)) (hc' : holding (s.cpu c'))
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' :=
  owner_one h ((h.cpu c).holds hc) (by rw [hl]; exact (h.cpu c').holds hc')

/-! ## Facts of the tables -/

/-- Unfold a role table to its ranges, for `omega`. -/
macro "tables" : tactic =>
  `(tactic| simp only [heldPc, heldCPc, heldCmPc, lpPc, lcPc, testPc, testCPc, casPc, casCPc, relPc,
      relCPc, mePc, selfPc, deadPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at *)

/-- A section of the pipe's lock is where `l` is `p`; so are the tests
of its exchanges, and the call mutex's are where `l` is `p + NP`. -/
theorem held_lp {pc : Nat} (h : heldPc pc = true) : lpPc pc = true := by tables; omega
theorem test_lp {pc : Nat} (h : testPc pc = true) : lpPc pc = true := by tables; omega
theorem testC_lc {pc : Nat} (h : testCPc pc = true) : lcPc pc = true := by tables; omega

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

/-- A branch on `cm`, and where it jumps. -/
def brCm (pc : Nat) : Instr → Bool
  | .br (.ne (.var "cm") (.lit 0)) t => t != pc + 1
  | _ => false
def brTarget : Instr → Nat
  | .br _ t => t
  | _ => 0

/-- An instruction at `pc` that keeps the invariant for a reason in the
program's text: it writes neither a `current` nor an owner word, and
each role its successors have, `pc` has, with the locals the role reads
left alone, or the instruction makes it. -/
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
    (!lpPc q || (lpPc pc && ins.def? != some "l" && ins.def? != some "p") ||
      decide (ins = .assign "l" (.var "p"))) &&
    (!lcPc q || (lcPc pc && ins.def? != some "l" && ins.def? != some "p") ||
      decide (ins = .assign "l" (.add (.var "p") (.lit NP)))) &&
    (!heldPc q || (heldPc pc && ((ins.def? != some "l" && ins.def? != some "p") ||
      decide (ins = .assign "l" (.var "p"))))) &&
    (!heldCPc q || (heldCPc pc && ins.def? != some "p") ||
      (heldCmPc pc && brCm pc ins && q == pc + 1)) &&
    (!heldCmPc q || ((heldCmPc pc || heldCPc pc) && ins.def? != some "p" && ins.def? != some "cm") ||
      (brCm pc ins && q == brTarget ins)) &&
    !testPc q && !testCPc q && !deadPc q

/-- The instructions with a case of their own. -/
def specialPc (pc : Nat) : Bool :=
  pc == 0 || casPc pc || casCPc pc || testPc pc || testCPc pc || relPc pc || relCPc pc

set_option maxRecDepth 100000 in
theorem quiet_table : allPcs prog (fun pc ins => specialPc pc || deadPc pc || edgeOK pc ins) = true := by
  decide +kernel

/-- A branch on `cm` falls through only when `cm` is not 0, jumps only
when it is, and assigns nothing. -/
theorem brCm_fall {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (hb : brCm c.pc ins = true)
    (hq : (execInstr g c v ins).2.pc = c.pc + 1) : c.l "cm" ≠ 0 := by
  unfold brCm at hb
  split at hb
  · simp only [bne_iff_ne, ne_eq] at hb
    simp only [execInstr, Cond.eval, Expr.eval, bne_iff_ne, ne_eq] at hq
    split at hq
    · assumption
    · exact absurd hq hb
  · cases hb

theorem brCm_jump {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (hb : brCm c.pc ins = true)
    (hq : (execInstr g c v ins).2.pc = brTarget ins) : c.l "cm" = 0 := by
  unfold brCm at hb
  split at hb
  · simp only [bne_iff_ne, ne_eq] at hb
    simp only [execInstr, Cond.eval, Expr.eval, bne_iff_ne, ne_eq, brTarget] at hq
    split at hq
    · exact absurd hq.symm hb
    · rename_i hc; simpa using hc
  · cases hb

theorem brCm_def {pc : Nat} {ins : Instr} (hb : brCm pc ins = true) : ins.def? = none := by
  unfold brCm at hb
  split at hb
  · rfl
  · cases hb

/-- A checked instruction keeps its CPU's clauses. -/
theorem CpuOK.quiet {g : Store} {c : Cpu} (h : CpuOK g c) (v : Nat) {ins : Instr}
    (he : edgeOK c.pc ins = true) :
    CpuOK (execInstr g c v ins).1 (execInstr g c v ins).2 := by
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨-, hw⟩, hpc⟩, hall⟩ := he
  have hq := List.all_eq_true.1 hall _ (exec_pc_succs g c v ins)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    bne_iff_ne, ne_eq, beq_iff_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hme, hself⟩, hlp⟩, hlc⟩, hheld⟩, hheldC⟩, hheldCm⟩, htest⟩, htestC⟩, hdead⟩ := hq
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
  refine ⟨fun _ => ?_, fun hm => ?_, fun hs => ?_, fun hl => ?_, fun hl => ?_, fun hh => ?_,
    fun hh => ?_, hdead⟩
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
    · rw [hn] at hl; cases hl
    · rw [exec_keeps g c v hd1, exec_keeps g c v hd2]; exact h.lp hl'
    · simp [execInstr, upd_apply, Expr.eval]
  · rcases hlc with (hn | ⟨⟨hl', hd1⟩, hd2⟩) | rfl
    · rw [hn] at hl; cases hl
    · rw [exec_keeps g c v hd1, exec_keeps g c v hd2]; exact h.lc hl'
    · simp [execInstr, upd_apply, Expr.eval]
  · rcases hh with hh | ⟨hh, -⟩
    · rcases hheld with hn | ⟨hh', hk | rfl⟩
      · rw [hn] at hh; cases hh
      · rw [exec_keeps g c v hk.1, hownw, hid]; exact h.holds (Or.inl hh')
      · have hlp' := h.lp (held_lp hh')
        simp only [execInstr, upd_apply, ite_true, Expr.eval]
        rw [← hlp']; exact h.holds (Or.inl hh')
    · rw [htest] at hh; cases hh
  · rcases hh with hh | ⟨hh, hcm⟩ | ⟨hh, -⟩
    · rcases hheldC with (hn | ⟨hc', hd⟩) | ⟨⟨hm', hb⟩, he⟩
      · rw [hn] at hh; cases hh
      · rw [exec_keeps g c v hd, hownw, hid]; exact h.holdsC (Or.inl hc')
      · have hnone := brCm_def hb
        have hcm := brCm_fall hb he
        rw [exec_keeps g c v (by rw [hnone]; simp), hownw, hid]
        exact h.holdsC (Or.inr (Or.inl ⟨hm', hcm⟩))
    · rcases hheldCm with (hn | ⟨⟨hm' | hc', hd1⟩, hd2⟩) | ⟨hb, he⟩
      · rw [hn] at hh; cases hh
      · rw [exec_keeps g c v hd1, hownw, hid]
        exact h.holdsC (Or.inr (Or.inl ⟨hm', by rwa [exec_keeps g c v hd2] at hcm⟩))
      · rw [exec_keeps g c v hd1, hownw, hid]; exact h.holdsC (Or.inl hc')
      · have hnone := brCm_def hb
        have hz := brCm_jump hb he
        rw [exec_keeps g c v (by rw [hnone]; simp)] at hcm
        exact absurd hz hcm
    · rw [htestC] at hh; cases hh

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
      (fun _ => exec_g_frame ins _ _ v (fun r hr e => (hw r hr).2 e.1.symm))

/-! ## The special instructions -/

def casIns : Instr := .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")
def relIns : Instr := .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)
def testIns (pc : Nat) : Instr := .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) (pc + 3)

/-- Holding the call mutex after an instruction that is no step of it:
held, or held when `cm` is not 0, only where it was. -/
def carry (pc q : Nat) : Bool :=
  (!heldCPc q || heldCPc pc) && (!heldCmPc q || heldCmPc pc || heldCPc pc)

def specialOK (pc : Nat) (ins : Instr) : Bool :=
  (!casPc pc || (decide (ins = casIns) && mePc pc && selfPc pc && lpPc pc && mePc (pc + 1) &&
    selfPc (pc + 1) && lpPc (pc + 1) && !lcPc (pc + 1) && testPc (pc + 1) && !testCPc (pc + 1) &&
    !heldPc (pc + 1) && !deadPc (pc + 1) && carry pc (pc + 1))) &&
  (!casCPc pc || (decide (ins = casIns) && mePc pc && selfPc pc && lcPc pc && mePc (pc + 1) &&
    selfPc (pc + 1) && lcPc (pc + 1) && !lpPc (pc + 1) && testCPc (pc + 1) && !testPc (pc + 1) &&
    !heldCPc (pc + 1) && !heldCmPc (pc + 1) && !heldPc (pc + 1) && !deadPc (pc + 1))) &&
  (!testPc pc || (decide (ins = testIns pc) && mePc pc && selfPc pc && lpPc pc &&
    heldPc (pc + 1) && lpPc (pc + 1) && !lcPc (pc + 1) && !testPc (pc + 1) && !testCPc (pc + 1) &&
    !deadPc (pc + 1) && carry pc (pc + 1) &&
    mePc (pc + 3) && selfPc (pc + 3) && lpPc (pc + 3) && !lcPc (pc + 3) && !heldPc (pc + 3) &&
    !testPc (pc + 3) && !testCPc (pc + 3) && !deadPc (pc + 3) && carry pc (pc + 3))) &&
  (!testCPc pc || (decide (ins = testIns pc) && mePc pc && selfPc pc && lcPc pc &&
    heldCPc (pc + 1) && !heldCmPc (pc + 1) && lcPc (pc + 1) && !lpPc (pc + 1) && !heldPc (pc + 1) &&
    !testPc (pc + 1) && !testCPc (pc + 1) && !deadPc (pc + 1) &&
    mePc (pc + 3) && selfPc (pc + 3) && lcPc (pc + 3) && !lpPc (pc + 3) && !heldCPc (pc + 3) &&
    !heldCmPc (pc + 3) && !heldPc (pc + 3) && !testPc (pc + 3) && !testCPc (pc + 3) &&
    !deadPc (pc + 3))) &&
  (!relPc pc || (decide (ins = relIns) && heldPc pc && lpPc pc && !heldPc (pc + 1) &&
    !testPc (pc + 1) && !testCPc (pc + 1) && !mePc (pc + 1) && !selfPc (pc + 1) &&
    !lcPc (pc + 1) && !deadPc (pc + 1) && carry pc (pc + 1))) &&
  (!relCPc pc || (decide (ins = relIns) && heldCPc pc && lcPc pc && !heldCPc (pc + 1) &&
    !heldCmPc (pc + 1) && !heldPc (pc + 1) && !heldPc pc && !testPc (pc + 1) && !testCPc (pc + 1) &&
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
      simp [execInstr, hp, holding, holdingC, heldPc, heldCPc, heldCmPc, testPc, testCPc, mePc,
        selfPc, lpPc, lcPc, deadPc, inR, Store.set_def, Expr.eval, upd_apply]
  · simp only [upd_ne _ _ _ _ hck]
    refine (h.cpu c).frame ?_ (fun _ => ?_) (fun _ => ?_)
    · simp [execInstr, Store.set_def, Expr.eval, id_ne h hck]
    · simp [execInstr, Store.set_def]
    · simp [execInstr, Store.set_def]

/-- The exchange leaves every word but its lock's owner alone. -/
theorem cas_frame (g : Store) (c : Cpu) (v : Nat) {w : String} {x : Nat}
    (h : ¬ (w = "owner" ∧ x = c.l "l")) : (execInstr g c v casIns).1 w x = g w x :=
  exec_g_frame casIns g c v (fun r hr e => by
    simp only [casIns, Instr.wref?, Option.some.injEq] at hr
    subst hr
    exact h (by simpa [Expr.eval] using e))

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

/-- An exchange takes no word a lock's holder has: that word is not 0. -/
theorem cas_held (g : Store) (c : Cpu) (v : Nat) {x : Nat} (hx : g "owner" x ≠ 0) :
    (execInstr g c v casIns).1 "owner" x = g "owner" x := by
  by_cases e : x = c.l "l"
  · subst e; rw [cas_lose _ _ _ hx]
  · exact cas_frame _ _ _ (fun h => e h.2)

theorem rel_frame (g : Store) (c : Cpu) (v : Nat) {w : String} {x : Nat}
    (h : ¬ (w = "owner" ∧ x = c.l "l")) : (execInstr g c v relIns).1 w x = g w x :=
  exec_g_frame relIns g c v (fun r hr e => by
    simp only [relIns, Instr.wref?, Option.some.injEq] at hr
    subst hr
    exact h (by simpa [Expr.eval] using e))

theorem rel_cpu (g : Store) (c : Cpu) (v : Nat) :
    (execInstr g c v relIns).2 = { c with pc := c.pc + 1, l := upd c.l "_" (g "owner" (c.l "l")) } := by
  simp [relIns, execInstr, Expr.eval]

theorem pc_pos_of_me {pc : Nat} (h : mePc pc = true) : 1 ≤ pc := by
  refine Nat.pos_of_ne_zero fun e => ?_
  rw [e] at h; simp [mePc, inR] at h

/-- Another CPU's exchange keeps this CPU's clauses. -/
theorem Inv.cas_other (h : Inv s) {k c : Fin n} (v : Nat) :
    CpuOK (execInstr s.g (s.cpu k) v casIns).1 (s.cpu c) := by
  refine (h.cpu c).frame (cas_frame _ _ _ (fun e => absurd e.1 (by decide))) (fun hh => ?_)
    (fun hh => ?_)
  · exact cas_held _ _ _ (by rw [(h.cpu c).holds hh]; omega)
  · exact cas_held _ _ _ (by rw [(h.cpu c).holdsC hh]; omega)

/-- Another CPU's release keeps this CPU's clauses: the word it clears
is its own, so no other CPU's. -/
theorem Inv.rel_other (h : Inv s) {k c : Fin n} (v : Nat) (hck : c ≠ k)
    (hk : s.g "owner" ((s.cpu k).l "l") = (s.cpu k).id + 1) :
    CpuOK (execInstr s.g (s.cpu k) v relIns).1 (s.cpu c) := by
  refine (h.cpu c).frame (rel_frame _ _ _ (fun e => absurd e.1 (by decide))) (fun hh => ?_)
    (fun hh => ?_)
  · refine rel_frame _ _ _ (fun e => hck ?_)
    exact owner_one h ((h.cpu c).holds hh) (by rw [e.2]; exact hk)
  · refine rel_frame _ _ _ (fun e => hck ?_)
    exact owner_one h ((h.cpu c).holdsC hh) (by rw [e.2]; exact hk)

/-- Unfold the carry of the call mutex. -/
theorem carry_held {pc q : Nat} (hc : carry pc q = true) {c : Cpu} (hpc : c.pc = pc)
    {c' : Cpu} (hh : holdingC c') (hq : c'.pc = q) (hcm : c'.l "cm" = c.l "cm")
    (htc : testCPc q = false) : holdingC c := by
  simp only [carry, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨h1, h2⟩ := hc
  rcases hh with hh | ⟨hh, hz⟩ | ⟨hh, -⟩
  · rw [hq] at hh
    rcases h1 with h1 | h1
    · rw [h1] at hh; cases hh
    · exact Or.inl (hpc ▸ h1)
  · rw [hq] at hh
    rcases h2 with (h2 | h2) | h2
    · rw [h2] at hh; cases hh
    · exact Or.inr (Or.inl ⟨hpc ▸ h2, hcm ▸ hz⟩)
    · exact Or.inl (hpc ▸ h2)
  · rw [hq, htc] at hh; cases hh

/-- An acquire's exchange of the pipe's lock. -/
theorem Inv.casP (h : Inv s) (k : Fin n) (v : Nat) (hins : prog[(s.cpu k).pc]? = some casIns)
    (hme : mePc (s.cpu k).pc = true) (hself : selfPc (s.cpu k).pc = true)
    (hlp : lpPc (s.cpu k).pc = true) (hlc1 : lcPc ((s.cpu k).pc + 1) = false)
    (htc1 : testCPc ((s.cpu k).pc + 1) = false)
    (hh1 : heldPc ((s.cpu k).pc + 1) = false) (hd1 : deadPc ((s.cpu k).pc + 1) = false)
    (hc1 : carry (s.cpu k).pc ((s.cpu k).pc + 1) = true) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  rw [Model.step_exec prog s k v hins (fun _ _ e => by cases e) (fun _ _ e => by cases e)]
  have kself := hk.self hself
  have kl := hk.lp hlp
  refine ⟨ids_upd' h k _ (by rw [cas_cpu]), fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun hl => ?_, fun hh => ?_,
      fun hh => ?_, ?_⟩
    · rw [cas_frame _ _ _ (fun e => absurd e.1 (by decide)), cas_cpu]
      exact hk.cur (pc_pos_of_me hme)
    · rw [cas_cpu]; simpa [upd_apply] using hk.me hme
    · rw [cas_cpu]; simpa [upd_apply] using kself
    · rw [cas_cpu]; simpa [upd_apply] using kl
    · rw [cas_cpu] at hl; simp [hlc1] at hl
    · rw [cas_cpu] at hh ⊢
      rcases hh with hh | ⟨-, hold⟩
      · simp [hh1] at hh
      · simp only [upd_apply, ite_true] at hold
        simp only [upd_apply, String.reduceEq, ite_false]
        rw [cas_win _ _ _ hold, kself]
    · have hc := carry_held hc1 rfl hh (by rw [cas_cpu]) (by rw [cas_cpu]; simp [upd_apply]) htc1
      rw [cas_cpu]
      simp only [upd_apply, String.reduceEq, ite_false]
      rw [cas_frame _ _ _ (fun e => by rw [kl] at e; simp [NP] at e)]
      exact hk.holdsC hc
    · rw [cas_cpu]; exact hd1
  · simp only [upd_ne _ _ _ _ hck]
    exact h.cas_other v

/-- An acquire's exchange of the call mutex. -/
theorem Inv.casC (h : Inv s) (k : Fin n) (v : Nat) (hins : prog[(s.cpu k).pc]? = some casIns)
    (hme : mePc (s.cpu k).pc = true) (hself : selfPc (s.cpu k).pc = true)
    (hlc : lcPc (s.cpu k).pc = true) (hlp1 : lpPc ((s.cpu k).pc + 1) = false)
    (htp1 : testPc ((s.cpu k).pc + 1) = false)
    (hc1 : heldCPc ((s.cpu k).pc + 1) = false) (hcm1 : heldCmPc ((s.cpu k).pc + 1) = false)
    (hh1 : heldPc ((s.cpu k).pc + 1) = false) (hd1 : deadPc ((s.cpu k).pc + 1) = false) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  rw [Model.step_exec prog s k v hins (fun _ _ e => by cases e) (fun _ _ e => by cases e)]
  have kself := hk.self hself
  have kl := hk.lc hlc
  refine ⟨ids_upd' h k _ (by rw [cas_cpu]), fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun hl => ?_, fun _ => ?_, fun hh => ?_,
      fun hh => ?_, ?_⟩
    · rw [cas_frame _ _ _ (fun e => absurd e.1 (by decide)), cas_cpu]
      exact hk.cur (pc_pos_of_me hme)
    · rw [cas_cpu]; simpa [upd_apply] using hk.me hme
    · rw [cas_cpu]; simpa [upd_apply] using kself
    · rw [cas_cpu] at hl; simp [hlp1] at hl
    · rw [cas_cpu]; simpa [upd_apply] using kl
    · rw [cas_cpu] at hh
      rcases hh with hh | ⟨hh, -⟩
      · simp [hh1] at hh
      · simp [htp1] at hh
    · rw [cas_cpu] at hh ⊢
      rcases hh with hh | ⟨hh, -⟩ | ⟨-, hold⟩
      · simp [hc1] at hh
      · simp [hcm1] at hh
      · simp only [upd_apply, ite_true] at hold
        simp only [upd_apply, String.reduceEq, ite_false]
        rw [← kl, cas_win _ _ _ hold, kself]
    · rw [cas_cpu]; exact hd1
  · simp only [upd_ne _ _ _ _ hck]
    exact h.cas_other v

/-- The test of the pipe's lock's exchange. -/
theorem Inv.testP (h : Inv s) (k : Fin n) (v : Nat)
    (hins : prog[(s.cpu k).pc]? = some (testIns (s.cpu k).pc))
    (ht : testPc (s.cpu k).pc = true)
    (hme : mePc (s.cpu k).pc = true) (hself : selfPc (s.cpu k).pc = true)
    (hlp : lpPc (s.cpu k).pc = true)
    (hlc1 : lcPc ((s.cpu k).pc + 1) = false) (htc1 : testCPc ((s.cpu k).pc + 1) = false)
    (hd1 : deadPc ((s.cpu k).pc + 1) = false) (hc1 : carry (s.cpu k).pc ((s.cpu k).pc + 1) = true)
    (hlc3 : lcPc ((s.cpu k).pc + 3) = false) (hht : heldPc ((s.cpu k).pc + 3) = false)
    (htt : testPc ((s.cpu k).pc + 3) = false) (htc3 : testCPc ((s.cpu k).pc + 3) = false)
    (hdt : deadPc ((s.cpu k).pc + 3) = false) (hc3 : carry (s.cpu k).pc ((s.cpu k).pc + 3) = true) :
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
        fun _ => hk.lp hlp, fun hl => by simp [hlc1] at hl, fun _ => hk.holds (Or.inr ⟨ht, e⟩),
        fun hh => hk.holdsC (carry_held hc1 rfl hh rfl rfl htc1), hd1⟩
    · simp only [e, ite_false]
      refine ⟨fun _ => hk.cur (pc_pos_of_me hme), fun _ => hk.me hme, fun _ => hk.self hself,
        fun _ => hk.lp hlp, fun hl => by simp [hlc3] at hl, fun hh => ?_,
        fun hh => hk.holdsC (carry_held hc3 rfl hh rfl rfl htc3), hdt⟩
      rcases hh with hh | ⟨hh, -⟩
      · simp [hht] at hh
      · simp [htt] at hh
  · simp only [upd_ne _ _ _ _ hck]
    exact (h.cpu c).frame (by simp [testIns, execInstr]) (fun _ => by simp [testIns, execInstr])
      (fun _ => by simp [testIns, execInstr])

/-- The test of the call mutex's exchange. -/
theorem Inv.testC (h : Inv s) (k : Fin n) (v : Nat)
    (hins : prog[(s.cpu k).pc]? = some (testIns (s.cpu k).pc))
    (ht : testCPc (s.cpu k).pc = true)
    (hme : mePc (s.cpu k).pc = true) (hself : selfPc (s.cpu k).pc = true)
    (hlc : lcPc (s.cpu k).pc = true)
    (hlp1 : lpPc ((s.cpu k).pc + 1) = false) (hh1 : heldPc ((s.cpu k).pc + 1) = false)
    (htp1 : testPc ((s.cpu k).pc + 1) = false) (hd1 : deadPc ((s.cpu k).pc + 1) = false)
    (hlp3 : lpPc ((s.cpu k).pc + 3) = false) (hh3 : heldPc ((s.cpu k).pc + 3) = false)
    (hc3 : heldCPc ((s.cpu k).pc + 3) = false) (hcm3 : heldCmPc ((s.cpu k).pc + 3) = false)
    (htp3 : testPc ((s.cpu k).pc + 3) = false) (htc3 : testCPc ((s.cpu k).pc + 3) = false)
    (hdt : deadPc ((s.cpu k).pc + 3) = false) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  rw [Model.step_exec prog s k v hins (fun _ _ e => by cases e) (fun _ _ e => by cases e)]
  refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    simp only [testIns, execInstr, Cond.eval, Expr.eval, beq_iff_eq]
    by_cases e : (s.cpu k).l "old" = 0
    · simp only [e, ite_true]
      refine ⟨fun _ => hk.cur (pc_pos_of_me hme), fun _ => hk.me hme, fun _ => hk.self hself,
        fun hl => by simp [hlp1] at hl, fun _ => hk.lc hlc, fun hh => ?_,
        fun _ => hk.holdsC (Or.inr (Or.inr ⟨ht, e⟩)), hd1⟩
      rcases hh with hh | ⟨hh, -⟩
      · simp [hh1] at hh
      · simp [htp1] at hh
    · simp only [e, ite_false]
      refine ⟨fun _ => hk.cur (pc_pos_of_me hme), fun _ => hk.me hme, fun _ => hk.self hself,
        fun hl => by simp [hlp3] at hl, fun _ => hk.lc hlc, fun hh => ?_, fun hh => ?_, hdt⟩
      · rcases hh with hh | ⟨hh, -⟩
        · simp [hh3] at hh
        · simp [htp3] at hh
      · rcases hh with hh | ⟨hh, -⟩ | ⟨hh, -⟩
        · simp [hc3] at hh
        · simp [hcm3] at hh
        · simp [htc3] at hh
  · simp only [upd_ne _ _ _ _ hck]
    exact (h.cpu c).frame (by simp [testIns, execInstr]) (fun _ => by simp [testIns, execInstr])
      (fun _ => by simp [testIns, execInstr])

/-- A release of the pipe's lock. -/
theorem Inv.relP (h : Inv s) (k : Fin n) (v : Nat) (hins : prog[(s.cpu k).pc]? = some relIns)
    (hh : heldPc (s.cpu k).pc = true) (hlp : lpPc (s.cpu k).pc = true)
    (hh1 : heldPc ((s.cpu k).pc + 1) = false)
    (ht1 : testPc ((s.cpu k).pc + 1) = false) (htc1 : testCPc ((s.cpu k).pc + 1) = false)
    (hme1 : mePc ((s.cpu k).pc + 1) = false) (hs1 : selfPc ((s.cpu k).pc + 1) = false)
    (hlc1 : lcPc ((s.cpu k).pc + 1) = false) (hd1 : deadPc ((s.cpu k).pc + 1) = false)
    (hc1 : carry (s.cpu k).pc ((s.cpu k).pc + 1) = true) : Inv (step prog s k v) := by
  have hk := h.cpu k
  have kl := hk.lp hlp
  have kown := hk.holds (Or.inl hh)
  rw [Model.step_exec prog s k v hins (fun _ _ e => by cases e) (fun _ _ e => by cases e)]
  refine ⟨ids_upd' h k _ (by rw [rel_cpu]), fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    refine ⟨fun _ => ?_, fun hm => ?_, fun hm => ?_, fun _ => ?_, fun hm => ?_, fun hm => ?_,
      fun hm => ?_, ?_⟩
    · have := hk.cur (by
        refine Nat.pos_of_ne_zero fun e => ?_
        rw [e] at hh; simp [heldPc, inR] at hh)
      rw [rel_frame _ _ _ (fun e => absurd e.1 (by decide)), rel_cpu]; exact this
    · rw [rel_cpu] at hm; simp [hme1] at hm
    · rw [rel_cpu] at hm; simp [hs1] at hm
    · rw [rel_cpu]; simpa [upd_apply] using kl
    · rw [rel_cpu] at hm; simp [hlc1] at hm
    · rw [rel_cpu] at hm
      rcases hm with hm | ⟨hm, -⟩
      · simp [hh1] at hm
      · simp [ht1] at hm
    · have hc := carry_held hc1 rfl hm (by rw [rel_cpu]) (by rw [rel_cpu]; simp [upd_apply]) htc1
      rw [rel_cpu]
      simp only [upd_apply, String.reduceEq, ite_false]
      rw [rel_frame _ _ _ (fun e => by rw [kl] at e; simp [NP] at e)]
      exact hk.holdsC hc
    · rw [rel_cpu]; exact hd1
  · simp only [upd_ne _ _ _ _ hck]
    exact h.rel_other v hck kown

/-- A release of the call mutex. -/
theorem Inv.relC (h : Inv s) (k : Fin n) (v : Nat) (hins : prog[(s.cpu k).pc]? = some relIns)
    (hc : heldCPc (s.cpu k).pc = true) (hlc : lcPc (s.cpu k).pc = true)
    (hc1 : heldCPc ((s.cpu k).pc + 1) = false) (hcm1 : heldCmPc ((s.cpu k).pc + 1) = false)
    (hh1 : heldPc ((s.cpu k).pc + 1) = false)
    (ht1 : testPc ((s.cpu k).pc + 1) = false) (htc1 : testCPc ((s.cpu k).pc + 1) = false)
    (hme1 : mePc ((s.cpu k).pc + 1) = false) (hs1 : selfPc ((s.cpu k).pc + 1) = false)
    (hlp1 : lpPc ((s.cpu k).pc + 1) = false) (hd1 : deadPc ((s.cpu k).pc + 1) = false) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  have kl := hk.lc hlc
  have kown : s.g "owner" ((s.cpu k).l "l") = (s.cpu k).id + 1 := by
    rw [kl]; exact hk.holdsC (Or.inl hc)
  rw [Model.step_exec prog s k v hins (fun _ _ e => by cases e) (fun _ _ e => by cases e)]
  refine ⟨ids_upd' h k _ (by rw [rel_cpu]), fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    refine ⟨fun _ => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun _ => ?_, fun hm => ?_,
      fun hm => ?_, ?_⟩
    · have := hk.cur (by
        refine Nat.pos_of_ne_zero fun e => ?_
        rw [e] at hc; simp [heldCPc, inR] at hc)
      rw [rel_frame _ _ _ (fun e => absurd e.1 (by decide)), rel_cpu]; exact this
    · rw [rel_cpu] at hm; simp [hme1] at hm
    · rw [rel_cpu] at hm; simp [hs1] at hm
    · rw [rel_cpu] at hm; simp [hlp1] at hm
    · rw [rel_cpu]; simpa [upd_apply] using kl
    · rw [rel_cpu] at hm
      rcases hm with hm | ⟨hm, -⟩
      · simp [hh1] at hm
      · simp [ht1] at hm
    · rw [rel_cpu] at hm
      rcases hm with hm | ⟨hm, -⟩ | ⟨hm, -⟩
      · simp [hc1] at hm
      · simp [hcm1] at hm
      · simp [htc1] at hm
    · rw [rel_cpu]; exact hd1
  · simp only [upd_ne _ _ _ _ hck]
    exact h.rel_other v hck kown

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
  simp only [specialOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hsp
  obtain ⟨⟨⟨⟨⟨hcas, hcasC⟩, htest⟩, htestC⟩, hrel⟩, hrelC⟩ := hsp
  simp only [specialPc, Bool.or_eq_true, beq_iff_eq] at hspc
  rcases hspc with (((((h0 | hc) | hc) | ht) | ht) | hr) | hr
  · exact h.boot k v h0
  · rcases hcas with hn | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hme⟩, hself⟩, hlp⟩, -⟩, -⟩, -⟩, hlc1⟩, -⟩, htc1⟩, hh1⟩, hd1⟩, hc1⟩
    · rw [hn] at hc; cases hc
    · exact h.casP k v hins hme hself hlp hlc1 htc1 hh1 hd1 hc1
  · rcases hcasC with hn | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hme⟩, hself⟩, hlc⟩, -⟩, -⟩, -⟩, hlp1⟩, -⟩, htp1⟩, hc1⟩, hcm1⟩, hh1⟩, hd1⟩
    · rw [hn] at hc; cases hc
    · exact h.casC k v hins hme hself hlc hlp1 htp1 hc1 hcm1 hh1 hd1
  · rcases htest with hn | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hme⟩, hself⟩, hlp⟩, -⟩, -⟩, hlc1⟩, -⟩, htc1⟩, hd1⟩, hc1⟩, -⟩, -⟩, -⟩, hlc3⟩, hht⟩, htt⟩, htc3⟩, hdt⟩, hc3⟩
    · rw [hn] at ht; cases ht
    · exact h.testP k v hins ht hme hself hlp hlc1 htc1 hd1 hc1 hlc3 hht htt htc3 hdt hc3
  · rcases htestC with hn | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hme⟩, hself⟩, hlc⟩, -⟩, -⟩, -⟩, hlp1⟩, hh1⟩, htp1⟩, -⟩, hd1⟩, -⟩, -⟩, -⟩, hlp3⟩, hc3⟩, hcm3⟩, hh3⟩, htp3⟩, htc3⟩, hdt⟩
    · rw [hn] at ht; cases ht
    · exact h.testC k v hins ht hme hself hlc hlp1 hh1 htp1 hd1 hlp3 hh3 hc3 hcm3 htp3 htc3 hdt
  · rcases hrel with hn | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hh⟩, hlp⟩, hh1⟩, ht1⟩, htc1⟩, hme1⟩, hs1⟩, hlc1⟩, hd1⟩, hc1⟩
    · rw [hn] at hr; cases hr
    · exact h.relP k v hins hh hlp hh1 ht1 htc1 hme1 hs1 hlc1 hd1 hc1
  · rcases hrelC with hn | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hc⟩, hlc⟩, hc1⟩, hcm1⟩, hh1⟩, -⟩, ht1⟩, htc1⟩, hme1⟩, hs1⟩, hlp1⟩, hd1⟩
    · rw [hn] at hr; cases hr
    · exact h.relC k v hins hc hlc hc1 hcm1 hh1 ht1 htc1 hme1 hs1 hlp1 hd1

theorem inv_reach {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-- **The holder of a pipe's lock: its lock is its pipe's, and the owner
word names it.** -/
theorem holds_owner {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hc : holding (s.cpu c)) :
    (s.cpu c).l "l" = (s.cpu c).l "p" ∧ s.g "owner" ((s.cpu c).l "p") = c.val + 1 := by
  have hi := inv_reach h
  have hlp : (s.cpu c).l "l" = (s.cpu c).l "p" := by
    rcases hc with hh | ⟨ht, -⟩
    · exact (hi.cpu c).lp (held_lp hh)
    · exact (hi.cpu c).lp (test_lp ht)
  refine ⟨hlp, ?_⟩
  rw [← hlp, (hi.cpu c).holds hc, hi.ids]

/-- **The holder of a pipe's call mutex: the owner word of `p + NP`
names it.** -/
theorem holdsC_owner {s : Sys n} (h : Reach prog (init n) s) (c : Fin n) (hc : holdingC (s.cpu c)) :
    s.g "owner" ((s.cpu c).l "p" + NP) = c.val + 1 := by
  have hi := inv_reach h
  rw [(hi.cpu c).holdsC hc, hi.ids]

/-- **Mutual exclusion of a pipe's lock**: two CPUs inside sections of
one pipe's lock are one CPU. -/
theorem pipe_mutex {s : Sys n} (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : holding (s.cpu c)) (hc' : holding (s.cpu c'))
    (hp : (s.cpu c).l "p" = (s.cpu c').l "p") : c = c' := by
  have h1 := (holds_owner h c hc).2
  have h2 := (holds_owner h c' hc').2
  rw [hp, h2] at h1
  exact Fin.ext (by omega)

/-- **Mutual exclusion of a pipe's call mutex**: two CPUs holding one
pipe's call mutex are one CPU. -/
theorem call_mutex {s : Sys n} (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : holdingC (s.cpu c)) (hc' : holdingC (s.cpu c'))
    (hp : (s.cpu c).l "p" = (s.cpu c').l "p") : c = c' := by
  have h1 := holdsC_owner h c hc
  have h2 := holdsC_owner h c' hc'
  rw [hp, h2] at h1
  exact Fin.ext (by omega)

/-- info: 'Files.Pipe2.pipe_mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pipe_mutex
/-- info: 'Files.Pipe2.call_mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_mutex

end Files.Pipe2
