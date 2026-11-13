-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe_bytes

/-!
# files/pipe_bound.lean

The pipe's lock section is bounded (INVARIANTS.md, "Bounds are
symbolic constants"), of the program with the lock's specification
(files/pipe.lean's `prog`), stated as the slab's `section_boundedA`
is (memory_management/slab_alloc/slab_thm.lean):

* `section_bounded`: from a reachable state, a run of one CPU alone
  through which it holds a pipe's lock (`holding`, the acquire's
  successful exchange to the release, files/pipe_lock.lean) is at
  most `PIPE_MAX = 22 + 6 * PIPE_SIZE` of its own steps.

The bound counts the section's own steps, not the lock's waiting:
the acquire's spin is before `holding` begins. The longest section
is the write's: twenty-two instructions around a copy loop of at
most PIPE_SIZE turns of six (`k ≤ room ≤ PIPE_SIZE`, the ring's
room); the read's loop is of five a turn over at most PIPE_SIZE
bytes (`got ≤ ln`, the ring's length, at most PIPE_SIZE where the
ring is clean, pipe_ring.lean), the close's and the polls' sections
are straight.

How: a ranking (`prank`) of a holding CPU, a constant per pc
(`rk`) outside the two copy loops and their counts, and in them the
turns left times the turn's length. Every step of a holder that
still holds after it lowers the rank (`rank_dec`): outside the loops
by a check of the program's text (`const_table`, `decide +kernel`:
each successor that holds has a smaller constant), and at the
twenty-seven pcs of the loops and the loads before them by a case
each, from pipe_ring.lean's facts (`r2`, `r3`, `r8`, `w5`, `w17`)
and the clean ring's length at the read's load. The rank of a holder
is at most PIPE_MAX (`rank_le`).

Not here: the same of the program with the lock's real bodies
(the slab's `section_bounded` and `run_refines` read it through
model/Refine.lean's pc map), which waits for that program
(PLAN.md, the pipe's row, g4: files/pipe_c.lean, not yet written);
and the lock's own waiting, which is concurrency/adaptive_bound's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-! ## The bound and the ranking -/

/-- The bound on a pipe's lock section, in model steps of its holder:
the write's twenty-two instructions around its copy loop and the
loop's PIPE_SIZE turns of six. -/
def PIPE_MAX : Nat := 22 + 6 * PSIZE

/-- The rank of a holder at a pc outside the copy loops and their
counts: the steps it has left to its release at most. -/
def rkTab : List (Nat × Nat) :=
  [(61, 5 * PSIZE + 15), (62, 5 * PSIZE + 14), (65, 5 * PSIZE + 13),
   (79, 3), (80, 2), (81, 1), (82, 0),
   (87, 4), (88, 3), (89, 0), (93, 2), (94, 0), (98, 1), (99, 0),
   (134, 6 * PSIZE + 22), (135, 6 * PSIZE + 21), (138, 6 * PSIZE + 20), (139, 6 * PSIZE + 19),
   (140, 0),
   (149, 6 * PSIZE + 18), (150, 6 * PSIZE + 17), (151, 6 * PSIZE + 16), (152, 6 * PSIZE + 15),
   (153, 6 * PSIZE + 14), (154, 6 * PSIZE + 13), (155, 6 * PSIZE + 12),
   (156, 2), (157, 0), (164, 1), (165, 0),
   (183, 6 * PSIZE + 11),
   (196, 3), (197, 2), (198, 1), (199, 0),
   (215, 13), (216, 12), (219, 11), (220, 10), (221, 9), (222, 8), (223, 9), (224, 8),
   (225, 7), (226, 6), (227, 5), (228, 4), (229, 3), (230, 2), (231, 1), (232, 1), (233, 0),
   (244, 9), (245, 8), (248, 7), (249, 6), (250, 5), (251, 4), (252, 3), (253, 2), (254, 1),
   (255, 0),
   (272, 13), (273, 12), (276, 11), (277, 10), (278, 9), (279, 8), (280, 9), (281, 8),
   (282, 7), (283, 6), (284, 5), (285, 4), (286, 3), (287, 2), (288, 1), (289, 1), (290, 0),
   (301, 9), (302, 8), (305, 7), (306, 6), (307, 5), (308, 4), (309, 3), (310, 2), (311, 1),
   (312, 0),
   (327, 4), (328, 3), (331, 2), (332, 1), (333, 0),
   (350, 4), (351, 3), (354, 2), (355, 1), (356, 0)]

def rk (pc : Nat) : Nat := ((rkTab.find? (·.1 == pc)).map (·.2)).getD 0

/-- The pcs whose rank reads the CPU's counts: the read's from its
length's test to its loop's end, the write's from its count's test
to its loop's end. -/
def locPc (pc : Nat) : Bool := inR [(66, 78), (184, 195)] pc

/-- A holder's rank. In a copy loop, the turns left times the turn's
length (five for the read, six for the write) and the place in the
turn; before a loop, its count, or what bounds the count. -/
def prank (c : Cpu) : Nat :=
  if 66 ≤ c.pc ∧ c.pc ≤ 70 then 5 * c.l "ln" + (78 - c.pc)
  else if 71 ≤ c.pc ∧ c.pc ≤ 73 then 5 * c.l "got" + (78 - c.pc)
  else if c.pc = 78 then 5 * (c.l "got" - c.l "i") + 5
  else if 74 ≤ c.pc ∧ c.pc ≤ 77 then 5 * (c.l "got" - c.l "i") + (78 - c.pc)
  else if 184 ≤ c.pc ∧ c.pc ≤ 185 then 6 * c.l "room" + (194 - c.pc)
  else if 186 ≤ c.pc ∧ c.pc ≤ 189 then 6 * c.l "k" + (194 - c.pc)
  else if c.pc = 195 then 6 * (c.l "k" - c.l "i") + 5
  else if 190 ≤ c.pc ∧ c.pc ≤ 194 then 6 * (c.l "k" - c.l "i") + (194 - c.pc)
  else rk c.pc

theorem prank_const {c : Cpu} (h : locPc c.pc = false) : prank c = rk c.pc := by
  simp only [locPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at h
  unfold prank
  (repeat' split) <;> first | rfl | omega

/-! ## Outside the loops, by the program's text -/

/-- A holder's pcs. -/
def holdPc (pc : Nat) : Bool := heldPc pc || testPc pc

/-- The pcs argued by hand: the loops, and the two loads before them
whose successor's rank reads memory or a fact. -/
def handPc (pc : Nat) : Bool := locPc pc || pc == 65 || pc == 183

/-- At a holder's pc outside the hand ones: no switch, and every
successor that holds has a constant rank below this one's. -/
def constOK (pc : Nat) (ins : Instr) : Bool :=
  !holdPc pc || handPc pc ||
    ((match ins with
      | .switch _ _ => false
      | .ctxinit _ _ => false
      | _ => true) &&
     (succs pc ins).all fun q => !holdPc q || (!locPc q && decide (rk q < rk pc)))

set_option maxRecDepth 100000 in
theorem const_table : allPcs prog constOK = true := by
  decide +kernel

/-- Every constant rank is within the bound. -/
theorem rk_le : ∀ pc, rk pc ≤ PIPE_MAX := by
  intro pc
  unfold rk
  generalize hf : rkTab.find? (·.1 == pc) = f
  cases f with
  | none => simp
  | some e =>
    have hm := List.mem_of_find?_eq_some hf
    have hall : ∀ e ∈ rkTab, e.2 ≤ PIPE_MAX := by decide
    simpa using hall e hm

set_option maxRecDepth 16000 in
theorem prog_length : prog.length = 366 := by rw [prog_eq]; rfl

theorem holdPc_lt {pc : Nat} (h : holdPc pc = true) : pc < 366 := by
  simp only [holdPc, heldPc, testPc, inR, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem holding_holdPc {c : Cpu} (h : holding c) : holdPc c.pc = true := by
  rcases h with h | ⟨h, -⟩ <;> simp [holdPc, h]

/-! ## The loops, a case each -/

theorem b65 : prog[65]? = some (.load "ln" (Ref.at "len" (.var "p"))) := by rw [prog_eq]; rfl
theorem b66 : prog[66]? = some (.br (.ne (.var "ln") (.lit 0)) 87) := by rw [prog_eq]; rfl
theorem b67 : prog[67]? = some (.assign "got" (.var "n")) := by rw [prog_eq]; rfl
theorem b68 : prog[68]? = some (.br (.lt (.var "ln") (.var "n")) 71) := by rw [prog_eq]; rfl
theorem b69 : prog[69]? = some (.assign "got" (.var "ln")) := by rw [prog_eq]; rfl
theorem b70 : prog[70]? = some (.jmp 71) := by rw [prog_eq]; rfl
theorem b71 : prog[71]? = some (.load "hd" (Ref.at "head" (.var "p"))) := by rw [prog_eq]; rfl
theorem b72 : prog[72]? = some (.load "gt" (Ref.at "rtot" (.var "p"))) := by rw [prog_eq]; rfl
theorem b73 : prog[73]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
theorem b74 : prog[74]? = some (.br (.lt (.var "i") (.var "got")) 79) := by rw [prog_eq]; rfl
theorem b75 : prog[75]? = some (.load "c" (Ref.at "ring" (.add (.mul (.var "p")
    (.sym "PIPE_SIZE" 4096)) (.mod (.add (.var "hd") (.var "i")) (.sym "PIPE_SIZE" 4096))))) := by
  rw [prog_eq]; rfl
theorem b76 : prog[76]? = some (.store (Ref.at "rbuf" (.add (.mul .cpu (.lit 8192)) (.var "i")))
    (.var "c")) := by rw [prog_eq]; rfl
theorem b77 : prog[77]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
theorem b78 : prog[78]? = some (.jmp 74) := by rw [prog_eq]; rfl
theorem b183 : prog[183]? = some (.assign "k" (.sub (.var "n") (.var "done"))) := by
  rw [prog_eq]; rfl
theorem b184 : prog[184]? = some (.br (.lt (.var "room") (.var "k")) 187) := by rw [prog_eq]; rfl
theorem b185 : prog[185]? = some (.assign "k" (.var "room")) := by rw [prog_eq]; rfl
theorem b186 : prog[186]? = some (.jmp 187) := by rw [prog_eq]; rfl
theorem b187 : prog[187]? = some (.load "hd" (Ref.at "head" (.var "p"))) := by rw [prog_eq]; rfl
theorem b188 : prog[188]? = some (.load "gt" (Ref.at "wtot" (.var "p"))) := by rw [prog_eq]; rfl
theorem b189 : prog[189]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
theorem b190 : prog[190]? = some (.br (.lt (.var "i") (.var "k")) 196) := by rw [prog_eq]; rfl
theorem b191 : prog[191]? = some (.load "c" (Ref.at "wbuf" (.add (.mul .cpu (.lit 8192))
    (.add (.var "done") (.var "i"))))) := by rw [prog_eq]; rfl
theorem b192 : prog[192]? = some (.store (Ref.at "ring" (.add (.mul (.var "p")
    (.sym "PIPE_SIZE" 4096)) (.mod (.add (.add (.var "hd") (.var "ln")) (.var "i"))
    (.sym "PIPE_SIZE" 4096)))) (.var "c")) := by rw [prog_eq]; rfl
theorem b193 : prog[193]? = some (.store (Ref.at "hist" (.add (.mul (.add (.var "gt") (.var "i"))
    (.lit 3)) (.var "p"))) (.var "c")) := by rw [prog_eq]; rfl
theorem b194 : prog[194]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
theorem b195 : prog[195]? = some (.jmp 190) := by rw [prog_eq]; rfl

theorem rk65 : rk 65 = 5 * PSIZE + 13 := by decide
theorem rk79 : rk 79 = 3 := by decide
theorem rk87 : rk 87 = 4 := by decide
theorem rk183 : rk 183 = 6 * PSIZE + 11 := by decide
theorem rk196 : rk 196 = 3 := by decide

set_option hygiene false in
/-- The step of CPU `k` at the hand pc `hp` names, by its instruction
fact, left as the goal on its new CPU. -/
macro "bstep " hi:ident : tactic => `(tactic| (
  rw [Model.step_exec prog s k v (by rw [hp]; exact $hi) (fun _ _ e => by cases e)
    (fun _ _ e => by cases e)]
  simp only [upd_same]))

set_option hygiene false in
/-- What is left after a step: the branch split while its test is a
proposition, then the two ranks by their pcs. -/
macro "bclose" : tactic => `(tactic| (
  simp only [execInstr, Cond.eval, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ne_eq]
  (repeat' split) <;>
  simp only [prank, hp, Expr.eval, Ref.eval_at, Ref.at_name, upd_apply, String.reduceEq,
    ite_true, ite_false, rk65, rk79, rk87, rk183, rk196, PSIZE, Nat.reduceLeDiff, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceMul, Nat.reduceEqDiff, Nat.le_refl, Nat.lt_irrefl, and_self,
    and_true, true_and, and_false, false_and, eq_self_iff_true, true_implies, false_implies,
    implies_true] at * <;>
  omega))

/-- **A holder's step that keeps the lock lowers its rank.** -/
theorem rank_dec {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hk : holding (s.cpu k)) (hk' : holding ((step prog s k v).cpu k)) :
    prank ((step prog s k v).cpu k) < prank (s.cpu k) := by
  obtain ⟨hI, hJ, hR⟩ := all_reach h
  have hsec := hR.sec k
  have hlt := holdPc_lt (holding_holdPc hk)
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rw [List.getElem?_eq_none_iff, prog_length] at hins; omega
  by_cases hh : handPc (s.cpu k).pc = true
  case neg =>
    have hh' : handPc (s.cpu k).pc = false := by simpa using hh
    have hc := allPcs_at const_table hins
    simp only [constOK, holding_holdPc hk, hh', Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
    obtain ⟨hns, hall⟩ := hc
    have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
      constructor
      · rintro a b rfl; simp at hns
      · rintro t p rfl; simp at hns
    rw [Model.step_exec prog s k v hins hnc.1 hnc.2] at hk' ⊢
    simp only [upd_same] at hk' ⊢
    have hq := List.all_eq_true.1 hall _ (exec_pc_succs s.g (s.cpu k) v ins)
    simp only [holding_holdPc hk', Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hq
    have hl : locPc (s.cpu k).pc = false := by
      simp only [handPc, Bool.or_eq_false_iff] at hh'
      exact hh'.1.1
    rw [prank_const hq.1, prank_const hl]
    exact hq.2
  have hp' : 65 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 78 ∨ 183 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 195 := by
    simp only [handPc, locPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
    omega
  -- the facts the hand pcs need, by pc: the clean ring's length at the read's load, the
  -- counts pipe_ring.lean states
  have f65 : (s.cpu k).pc = 65 → s.g "len" ((s.cpu k).l "p") ≤ 4096 := fun e =>
    ((hR.clean_held hI hJ k (by simp [secPc, inR, e]) (by simp [dirtyOn, inR, e])).2).2.1
  have f68 : (s.cpu k).pc = 68 → (s.cpu k).l "got" = (s.cpu k).l "n" := fun e =>
    hsec.r2 (by simp [inR, e])
  have f70 : (s.cpu k).pc = 70 → (s.cpu k).l "got" = (s.cpu k).l "ln" := fun e =>
    hsec.r3 (by simp [inR, e])
  have f77 : (s.cpu k).pc = 77 → (s.cpu k).l "i" < (s.cpu k).l "got" := fun e =>
    hsec.r8 (by simp [inR, e])
  have f183 : (s.cpu k).pc = 183 → (s.cpu k).l "room" = 4096 - (s.cpu k).l "ln" := fun e =>
    hsec.w5 (by simp [inR, e])
  have f194 : (s.cpu k).pc = 194 → (s.cpu k).l "i" < (s.cpu k).l "k" := fun e =>
    hsec.w17 (by simp [inR, e])
  clear hins hk' hsec hR hJ hI h hlt hh hk
  have hpc : (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 66 ∨ (s.cpu k).pc = 67 ∨ (s.cpu k).pc = 68 ∨
      (s.cpu k).pc = 69 ∨ (s.cpu k).pc = 70 ∨ (s.cpu k).pc = 71 ∨ (s.cpu k).pc = 72 ∨
      (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 74 ∨ (s.cpu k).pc = 75 ∨ (s.cpu k).pc = 76 ∨
      (s.cpu k).pc = 77 ∨ (s.cpu k).pc = 78 ∨ (s.cpu k).pc = 183 ∨ (s.cpu k).pc = 184 ∨
      (s.cpu k).pc = 185 ∨ (s.cpu k).pc = 186 ∨ (s.cpu k).pc = 187 ∨ (s.cpu k).pc = 188 ∨
      (s.cpu k).pc = 189 ∨ (s.cpu k).pc = 190 ∨ (s.cpu k).pc = 191 ∨ (s.cpu k).pc = 192 ∨
      (s.cpu k).pc = 193 ∨ (s.cpu k).pc = 194 ∨ (s.cpu k).pc = 195 := by omega
  clear hp'
  rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · bstep b65; bclose
  · bstep b66; bclose
  · bstep b67; bclose
  · bstep b68; bclose
  · bstep b69; bclose
  · bstep b70; bclose
  · bstep b71; bclose
  · bstep b72; bclose
  · bstep b73; bclose
  · bstep b74; bclose
  · bstep b75; bclose
  · bstep b76; bclose
  · bstep b77; bclose
  · bstep b78; bclose
  · bstep b183; bclose
  · bstep b184; bclose
  · bstep b185; bclose
  · bstep b186; bclose
  · bstep b187; bclose
  · bstep b188; bclose
  · bstep b189; bclose
  · bstep b190; bclose
  · bstep b191; bclose
  · bstep b192; bclose
  · bstep b193; bclose
  · bstep b194; bclose
  · bstep b195; bclose

/-- **A rank is within the bound**, a holder's included. -/
theorem rank_le {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) :
    prank (s.cpu k) ≤ PIPE_MAX := by
  obtain ⟨hI, hJ, hR⟩ := all_reach h
  have hsec := hR.sec k
  by_cases hl : locPc (s.cpu k).pc = true
  case neg =>
    rw [prank_const (by simpa using hl)]; exact rk_le _
  have hp' : 66 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 78 ∨ 184 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 195 := by
    simp only [locPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hl
    omega
  rcases hp' with hp | hp
  · -- the read: its length is the pipe's, and the ring is clean before its stores
    have hln := hsec.r1 (by simp only [inR, List.any_cons, List.any_nil, Bool.or_false,
      Bool.and_eq_true, decide_eq_true_eq]; omega)
    have hcl := (hR.clean_held hI hJ k (by simp only [secPc, inR, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
      (by simp only [dirtyOn, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]; omega)).2
    have hlen : s.g "len" ((s.cpu k).l "p") ≤ 4096 := hcl.2.1
    have hgot : 71 ≤ (s.cpu k).pc → (s.cpu k).l "got" ≤ (s.cpu k).l "ln" := fun h71 =>
      (hsec.r4 (by simp only [inR, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_eq_true, decide_eq_true_eq]; omega)).1
    unfold prank PIPE_MAX PSIZE
    (repeat' split) <;> omega
  · -- the write: its count is at most the room, the room at most PIPE_SIZE
    have hroom := hsec.w5 (by simp only [inR, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
    have hk186 : (s.cpu k).pc = 186 → (s.cpu k).l "k" = (s.cpu k).l "room" := fun e =>
      (hsec.w12 (by simp [inR, e])).1
    have hk187 : 187 ≤ (s.cpu k).pc → (s.cpu k).l "k" ≤ (s.cpu k).l "room" := fun h187 =>
      (hsec.w13 (by simp only [inR, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_eq_true, decide_eq_true_eq]; omega)).1
    unfold prank PIPE_MAX PSIZE
    (repeat' split) <;> omega

/-! ## The section's bound -/

/-- Running CPU `k` alone for the choices `vs`. -/
def runK (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runK k (step prog s k v) vs

/-- `k` holds its pipe's lock at every state the run passes through,
the start included and the end excluded. -/
def allIn (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => holding (s.cpu k) ∧ allIn k (step prog s k v) vs

/-- A run through which the lock is held, to an end where it is held
still, is no longer than its first rank. -/
theorem run_len {k : Fin n} : ∀ (vs : List Nat) (s : Sys n), Reach prog (init n) s →
    allIn k s vs → holding ((runK k s vs).cpu k) → vs.length ≤ prank (s.cpu k)
  | [], _, _, _, _ => Nat.zero_le _
  | v :: vs, s, hr, hin, hend => by
    have hnext : holding ((step prog s k v).cpu k) := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin.2.1
    have hd := rank_dec hr k v hin.1 hnext
    have := run_len vs (step prog s k v) (Reach.next k v hr) hin.2 (by simpa [runK] using hend)
    simp only [List.length_cons]; omega

/-- **The section's bound.** A CPU that holds a pipe's lock gives it
up within `PIPE_MAX` of its own steps: a run of `k` alone through
which it holds the lock is that short. The bound counts the
section's own steps; the acquire's waiting comes before `holding`. -/
theorem section_bounded {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : holding ((runK k s vs).cpu k)) : vs.length ≤ PIPE_MAX := by
  cases vs with
  | nil => exact Nat.zero_le _
  | cons v vs =>
    have := run_len (v :: vs) s h hin hend
    have := rank_le h k
    omega

/-- info: 'Files.Pipe.section_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

end Files.Pipe
