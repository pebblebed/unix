-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_bytes

/-!
# files/pipe2_bound.lean

The pipe's lock section is bounded (INVARIANTS.md, "Bounds are
symbolic constants"), of the pipe's program with the lock's
specification (files/pipe2.lean's `prog`; PLAN.md, p3, step 2b), as
the first program's pipe_bound.lean was, stated as the slab's
`section_boundedA` is (memory_management/slab_alloc/slab_thm.lean):

* `section_bounded`: from a reachable state, a run of one CPU alone
  through which it holds a pipe's lock (`holding`, the acquire's
  successful exchange to the release, files/pipe2_lock.lean) is at
  most `PIPE_MAX = max (39 + 6 * PIPE_SIZE) (12 + 5 * PIPE_SIZE +
  23 * PIPE_RECS)` of its own steps.

The bound counts the section's own steps, not the lock's waiting:
the acquire's spin is before `holding` begins. The longest sections
are two. The write's: thirty-nine instructions around a copy loop of
at most PIPE_SIZE turns of six (`k ≤ room ≤ PIPE_SIZE`, the ring's
room). The socket read's (`pipe_read`): twelve instructions around a
loop over the records of twenty-three a turn, at most PIPE_RECS turns
(a turn takes the oldest record, or ends the call with `got = n`, so
a turn that keeps its record is the last and the turns are at most
the records held), beside the copy loops inside it, of five a turn,
whose turns together are at most the bytes held, PIPE_SIZE (a turn's
`t` is at most its record's length, at most `len` where the pipe is
clean, and `len` goes down by `t`). The peek's loop is of five a turn
over at most PIPE_SIZE bytes (`off + got ≤ pz`, `pz` at most the
oldest record's length, at most `len` where the pipe is clean); the
commit's, the faulted write's, the closes' and the polls' sections
are straight.

How: a ranking (`prank`) of a holding CPU and the store (the socket
read's rank reads its pipe's `len`), a constant per pc (`rk`)
outside the loops and their counts. In the peek's and the write's
copy loops, the turns left times the turn's length and the place in
the turn; before them, the count, or what bounds it (`room`). In the
socket read's loop, `23 * rc + 5 * len` at its test (`rc` the records
held, `len` the pipe's word, the bytes held): through a turn,
`rc - 1` turns left after it, the inner loop's turns left times five
and what the turn leaves of `len`; past a turn that ended the call,
`got = n`, nothing of the loop is left. Every step of a holder that
still holds after it lowers the rank (`rank_dec`): outside the hand
pcs by a check of the program's text (`const_table`,
`decide +kernel`: each successor that holds has a smaller constant),
and at the fifty-three pcs of the loops and the instructions before
them by a case each, from pipe2_ring.lean's facts, the clean pipe's
(`clean_facts`: the pipe of a section outside its stores' window is
clean, so `len ≤ PIPE_SIZE`, at most PIPE_RECS records, the oldest
within `len`) and the socket read's two below. The rank of a holder
is at most PIPE_MAX (`rank_le`).

## The socket read's two facts

Two facts of the socket read's loop are not among pipe2_ring.lean's
clauses (`SecOK`); this module proves them of every reachable state
by an induction of its own (`SockInv`, `sock_step`, `sock_reach`),
with the ring layer's `RI` as support, rather than by the ring
layer's tables, which the whole family rebuilds on:

* `take`, from 590 to 609: `t = rl ∨ t = n - got` (`s13` states only
  `t ≤ rl ∧ t ≤ n - got`). `t` is `rl` from 587 (`s11` at 588) and
  `n - got` from 589 when that is less; another CPU's step leaves
  the CPU's locals alone, and its own steps from 590 to 608 write
  none of `t`, `rl`, `n`, `got`; nothing else enters 590 to 609
  (`sock_table`). `rank_dec` reads it at 604: a turn that keeps its
  record ends the call. Without it the clauses allow a turn that
  keeps its record, takes nothing and leaves the call unfinished,
  and bound no number of turns.
* `recs`, in the take's window, 601 to 606: `rc ≤ 16`. `s5` states
  `rc = rcnt` there, but the pipe is clean there only with the stores
  still to come (`s23` ... `s30`, `tkP1` ...), which bound `rcnt - 1`
  once the record empties (the write's `w13` states `rc ≤ 16` for
  its own window). It is the clean pipe's count at 600 (`s5`, at most
  PIPE_RECS records), and nothing in the window writes `rc`. Without
  it the socket read's term of the bound would be
  `17 + 5 * PIPE_SIZE + 23 * PIPE_RECS`.

Not here: the same of the program with the lock's real bodies (read
through model/Refine.lean's pc map), which waits for that program;
and the lock's own waiting, which is concurrency/adaptive_bound's.
-/

set_option warningAsError true

namespace Files.Pipe2
open Model Model.Wait Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

/-! ## The bound and the ranking -/

/-- The bound on a pipe's lock section, in model steps of its holder:
the write's thirty-nine instructions around its copy loop's PIPE_SIZE
turns of six, or the socket read's twelve around its loop's PIPE_RECS
turns of twenty-three and its copy loops' PIPE_SIZE turns of five.
The write's is the larger while `23 * PIPE_RECS ≤ 27 + PIPE_SIZE`. -/
def PIPE_MAX : Nat := max (39 + 6 * PSIZE) (12 + 5 * PSIZE + 23 * PRECS)

/-- The rank of a holder at a pc outside the loops and their counts:
the steps it has left to its release at most. -/
def rkTab : List (Nat × Nat) :=
  -- the peek
  [(90, 5 * PSIZE + 21), (91, 5 * PSIZE + 20), (94, 5 * PSIZE + 19), (95, 5 * PSIZE + 18),
   (96, 5 * PSIZE + 17), (97, 5 * PSIZE + 16), (98, 5 * PSIZE + 15), (99, 5 * PSIZE + 14),
   (100, 5 * PSIZE + 13), (101, 5 * PSIZE + 12),
   (112, 5), (113, 4), (114, 3), (115, 2), (116, 1), (117, 0),
   (121, 6), (122, 5), (123, 4), (124, 1), (125, 0), (129, 3), (130, 1), (131, 0),
   (135, 2), (136, 1), (137, 0),
  -- the commit
   (181, 17), (182, 16), (185, 15), (186, 14), (187, 13), (188, 12), (189, 11), (190, 10),
   (191, 9), (192, 8), (193, 7), (194, 6), (195, 5), (196, 4), (197, 3), (198, 2), (199, 1),
   (200, 0),
  -- the faulted write
   (248, 22), (249, 21), (252, 20), (253, 19), (254, 1), (255, 0),
   (260, 18), (261, 17), (262, 16), (263, 15), (264, 14), (265, 13), (266, 12), (267, 11),
   (268, 10), (269, 9), (270, 8), (271, 1), (272, 0),
   (276, 7), (277, 6), (278, 5), (279, 4), (280, 3), (281, 2), (282, 1), (283, 0),
   (288, 3), (289, 1), (290, 0), (294, 2), (295, 1), (296, 0),
  -- the write
   (334, 6 * PSIZE + 39), (335, 6 * PSIZE + 38), (338, 6 * PSIZE + 37), (339, 6 * PSIZE + 36),
   (340, 1), (341, 0),
   (350, 6 * PSIZE + 35), (351, 6 * PSIZE + 34), (352, 6 * PSIZE + 33), (353, 6 * PSIZE + 32),
   (354, 6 * PSIZE + 31), (355, 6 * PSIZE + 30), (356, 6 * PSIZE + 29), (357, 6 * PSIZE + 28),
   (358, 6 * PSIZE + 27), (359, 6 * PSIZE + 26), (360, 6 * PSIZE + 25), (361, 6 * PSIZE + 24),
   (362, 6 * PSIZE + 23), (363, 6 * PSIZE + 22), (364, 6 * PSIZE + 21), (365, 6 * PSIZE + 20),
   (366, 6 * PSIZE + 19),
   (367, 3), (368, 1), (369, 0), (376, 2), (377, 1), (378, 0),
   (424, 10), (425, 9), (426, 8), (427, 6), (428, 5), (429, 4), (430, 3),
   (431, 7), (432, 6), (433, 5), (434, 4), (435, 3), (436, 2), (437, 1), (438, 0),
  -- the closes and the polls
   (458, 7), (459, 6), (462, 5), (463, 4), (464, 3), (465, 2), (466, 3), (467, 2), (468, 1),
   (469, 0),
   (490, 7), (491, 6), (494, 5), (495, 4), (496, 3), (497, 2), (498, 3), (499, 2), (500, 1),
   (501, 0),
   (520, 5), (521, 4), (524, 3), (525, 2), (526, 1), (527, 0),
   (545, 6), (546, 5), (549, 4), (550, 3), (551, 2), (552, 1), (553, 0),
  -- the socket read
   (577, 23 * PRECS + 5 * PSIZE + 12), (578, 23 * PRECS + 5 * PSIZE + 11),
   (581, 23 * PRECS + 5 * PSIZE + 10), (582, 23 * PRECS + 5 * PSIZE + 9),
   (583, 23 * PRECS + 5 * PSIZE + 8),
   (611, 6), (612, 1), (613, 0), (620, 5), (621, 4), (622, 1), (623, 0),
   (627, 3), (628, 1), (629, 0), (633, 2), (634, 1), (635, 0)]

def rk (pc : Nat) : Nat := ((rkTab.find? (·.1 == pc)).map (·.2)).getD 0

/-- The pcs whose rank reads the CPU's counts or the pipe's `len`: the
peek's from its count's test to its loop's end, the write's from its
count to its loop's end, the socket read's loop. -/
def locPc (pc : Nat) : Bool := inR [(102, 111), (411, 423), (584, 610)] pc

/-- The peek's rank in its count and its copy loop (five a turn). -/
def peekRank (c : Cpu) : Nat :=
  if c.pc ≤ 106 then 5 * c.l "got" + (113 - c.pc)
  else if c.pc ≤ 110 then 5 * (c.l "got" - c.l "i") + (113 - c.pc)
  else 5 * (c.l "got" - c.l "i") + 7

/-- The write's rank in its count and its copy loop (six a turn). -/
def writeRank (c : Cpu) : Nat :=
  if c.pc ≤ 413 then 6 * c.l "room" + (429 - c.pc)
  else if c.pc ≤ 417 then 6 * c.l "k" + (429 - c.pc)
  else if c.pc ≤ 422 then 6 * (c.l "k" - c.l "i") + (429 - c.pc)
  else 6 * (c.l "k" - c.l "i") + 12

/-- The socket read's rank in its loop, `len` the pipe's word: at the
test, its turns left times twenty-three and `len` times five, or
nothing past a turn that ended the call; through a turn, `rc - 1`
turns after it, the inner loop's turns left times five and what the
turn leaves of `len`, and from the take's store of `len` the word
itself; past the record's pop, `rc` turns. -/
def sockRank (g : Store) (c : Cpu) : Nat :=
  if c.pc = 584 then
    (if c.l "got" < c.l "n" then 23 * c.l "rc" + 5 * g "len" (c.l "p") else 0) + 7
  else if c.pc ≤ 594 then 23 * (c.l "rc" - 1) + 5 * g "len" (c.l "p") + (614 - c.pc)
  else if c.pc ≤ 598 then
    5 * (c.l "t" - c.l "i") + 23 * (c.l "rc" - 1) + 5 * (g "len" (c.l "p") - c.l "t") +
      (614 - c.pc)
  else if c.pc = 599 then
    5 * (c.l "t" - c.l "i") + 23 * (c.l "rc" - 1) + 5 * (g "len" (c.l "p") - c.l "t") + 20
  else if c.pc ≤ 601 then 23 * (c.l "rc" - 1) + 5 * (g "len" (c.l "p") - c.l "t") + (618 - c.pc)
  else if c.pc ≤ 607 then 23 * (c.l "rc" - 1) + 5 * g "len" (c.l "p") + (618 - c.pc)
  else if c.pc = 608 then 23 * c.l "rc" + 5 * g "len" (c.l "p") + 10
  else if c.pc = 609 then
    (if c.l "got" + c.l "t" < c.l "n" then 23 * c.l "rc" + 5 * g "len" (c.l "p") else 0) + 9
  else (if c.l "got" < c.l "n" then 23 * c.l "rc" + 5 * g "len" (c.l "p") else 0) + 8

/-- A holder's rank: in a loop or its count, the loop's rank (the
turns left times the turn's length and the place in the turn; before
the loop, its count or what bounds the count); elsewhere the constant
of its pc. -/
def prank (g : Store) (c : Cpu) : Nat :=
  if 102 ≤ c.pc ∧ c.pc ≤ 111 then peekRank c
  else if 411 ≤ c.pc ∧ c.pc ≤ 423 then writeRank c
  else if 584 ≤ c.pc ∧ c.pc ≤ 610 then sockRank g c
  else rk c.pc

theorem prank_const {g : Store} {c : Cpu} (h : locPc c.pc = false) : prank g c = rk c.pc := by
  simp only [locPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at h
  have h1 : ¬(102 ≤ c.pc ∧ c.pc ≤ 111) := by omega
  have h2 : ¬(411 ≤ c.pc ∧ c.pc ≤ 423) := by omega
  have h3 : ¬(584 ≤ c.pc ∧ c.pc ≤ 610) := by omega
  simp only [prank, h1, h2, h3, ↓reduceIte]

theorem prank_peek {g : Store} {c : Cpu} (h : 102 ≤ c.pc ∧ c.pc ≤ 111) :
    prank g c = peekRank c := by
  simp only [prank, h, and_self, ↓reduceIte]

theorem prank_write {g : Store} {c : Cpu} (h : 411 ≤ c.pc ∧ c.pc ≤ 423) :
    prank g c = writeRank c := by
  have h1 : ¬(102 ≤ c.pc ∧ c.pc ≤ 111) := by omega
  simp only [prank, h1, h, and_self, ↓reduceIte]

theorem prank_sock {g : Store} {c : Cpu} (h : 584 ≤ c.pc ∧ c.pc ≤ 610) :
    prank g c = sockRank g c := by
  have h1 : ¬(102 ≤ c.pc ∧ c.pc ≤ 111) := by omega
  have h2 : ¬(411 ≤ c.pc ∧ c.pc ≤ 423) := by omega
  simp only [prank, h1, h2, h, and_self, ↓reduceIte]

/-! ## Outside the loops, by the program's text -/

/-- A holder's pcs. -/
def holdPc (pc : Nat) : Bool := heldPc pc || testPc pc

/-- The pcs argued by hand: the loops, and the three instructions
before them whose successor's rank reads a count or the store. -/
def handPc (pc : Nat) : Bool := locPc pc || pc == 101 || pc == 366 || pc == 583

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
    have hall : ∀ e ∈ rkTab, e.2 ≤ PIPE_MAX := by decide +kernel
    simpa using hall e hm

set_option maxRecDepth 40000 in
theorem prog_length : prog.length = 652 := by rw [prog_eq]; rfl

theorem holdPc_lt {pc : Nat} (h : holdPc pc = true) : pc < 652 := by
  simp only [holdPc, heldPc, testPc, inR, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem holding_holdPc {c : Cpu} (h : holding c) : holdPc c.pc = true := by
  rcases h with h | ⟨h, -⟩ <;> simp [holdPc, h]

/-! ## The clean pipe of a section -/

/-- The pcs of the peek's and the socket read's sections outside the
take's window: the CPU acts on its pipe (pipe2_ring.lean, `actPc`) and
no window is open on it. -/
def cleanPc (pc : Nat) : Bool := inR [(94, 117), (581, 600), (607, 613)] pc

/-- At a pc of `cleanPc`: the CPU acts on its pipe, and the pc is in
no window (the maker's, the takes', the write's). -/
def cleanOK (pc : Nat) : Bool :=
  !cleanPc pc || (actPc pc && !inR [(11, 15), (191, 197), (425, 429), (431, 435), (601, 606)] pc)

set_option maxRecDepth 100000 in
theorem clean_table : (List.range 652).all cleanOK = true := by decide +kernel

/-- **The pipe of a section outside its window is clean.** -/
theorem clean_at {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (hc : cleanPc (s.cpu k).pc = true) : PSOK (ps s.g ((s.cpu k).l "p")) := by
  obtain ⟨hI, hJ, hD, hR⟩ := all3_reach h
  have hlt : (s.cpu k).pc < 652 := by
    simp only [cleanPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  have ht := List.all_eq_true.1 clean_table _ (List.mem_range.2 hlt)
  simp only [cleanOK, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at ht
  refine clean_here hI hJ hR hD k ht.1 ?_
  have hw := ht.2
  simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at hw
  rintro (⟨-, hd⟩ | ⟨-, hd⟩) <;>
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hd <;> omega

theorem Q_len (g : Store) (c : Cpu) : (Q g c).len = g "len" (c.l "p") := rfl

/-- What the clean pipe gives the rank: `len` at most PIPE_SIZE, at
most PIPE_RECS records, the oldest within `len`. -/
theorem clean_facts {s : Sys n} (h : Reach prog (init n) s) (k : Fin n)
    (hc : cleanPc (s.cpu k).pc = true) :
    s.g "len" ((s.cpu k).l "p") ≤ 4096 ∧ (Q s.g (s.cpu k)).rcnt ≤ 16 ∧
    ((Q s.g (s.cpu k)).rcnt ≠ 0 →
      (Q s.g (s.cpu k)).rlen (Q s.g (s.cpu k)).rhead ≤ s.g "len" ((s.cpu k).l "p")) := by
  have hcl := clean_at h k hc
  exact ⟨hcl.2.1, hcl.2.2.2.2.2.1, hcl.first_le⟩

/-- In the take's window: the pipe's `len` as the stores still to come
leave it (`tkP1` ... `tkP5`, pipe2_recs.lean). -/
theorem tkP4_len (q : PS) (rh rl m : Nat) : (tkP4 q rh rl m).len = q.len := by
  unfold tkP4; split <;> rfl

theorem tkP3_len (q : PS) (rh rl gt m : Nat) : (tkP3 q rh rl gt m).len = q.len := by
  simp only [tkP3, tkP4_len]

theorem tkP2_len (q : PS) (rh rl gt m : Nat) : (tkP2 q rh rl gt m).len = q.len := by
  simp only [tkP2, tkP3_len]

theorem tkP1_len (q : PS) (rh rl ln gt m : Nat) : (tkP1 q rh rl ln gt m).len = ln - m := by
  simp only [tkP1, tkP2_len]

/-! ## The instructions argued by hand -/

-- The instructions pipe2_ring_step.lean names (`iN`), and the jumps it does not (`bN`).
set_option maxRecDepth 100000 in
theorem b104 : prog[104]? = some (.jmp 105) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem b111 : prog[111]? = some (.jmp 107) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem b423 : prog[423]? = some (.jmp 418) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem b583 : prog[583]? = some (.assign "rc0" (.var "rc")) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem b590 : prog[590]? = some (.jmp 591) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem b599 : prog[599]? = some (.jmp 595) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem b608 : prog[608]? = some (.jmp 609) := by rw [prog_eq]; rfl
set_option maxRecDepth 100000 in
theorem b610 : prog[610]? = some (.jmp 584) := by rw [prog_eq]; rfl

theorem rk101 : rk 101 = 5 * PSIZE + 12 := by decide +kernel
theorem rk112 : rk 112 = 5 := by decide +kernel
theorem rk366 : rk 366 = 6 * PSIZE + 19 := by decide +kernel
theorem rk367 : rk 367 = 3 := by decide +kernel
theorem rk424 : rk 424 = 10 := by decide +kernel
theorem rk583 : rk 583 = 23 * PRECS + 5 * PSIZE + 8 := by decide +kernel
theorem rk611 : rk 611 = 6 := by decide +kernel

set_option hygiene false in
/-- The step of CPU `k` at the hand pc `hp` names, by its instruction
fact, left as the goal on its new store and CPU. -/
local macro "pstep " hi:ident : tactic => `(tactic| (
  rw [Model.step_exec prog s k v (by rw [hp]; exact $hi) (fun _ _ e => by cases e)
    (fun _ _ e => by cases e)]
  simp only [upd_same]))

/-! ## The socket read's two facts, by induction -/

/-- What the socket read's loop needs beyond pipe2_ring.lean's clauses
(the module's doc): from 590 to 609 the take is the record's length or
the call's rest; in the take's window, at most PIPE_RECS records. -/
structure SockInv (c : Cpu) : Prop where
  take : 590 ≤ c.pc → c.pc ≤ 609 → c.l "t" = c.l "rl" ∨ c.l "t" = c.l "n" - c.l "got"
  recs : 601 ≤ c.pc → c.pc ≤ 606 → c.l "rc" ≤ 16

/-- Outside 588 to 609: no switch, and no successor from 590 to 609. -/
def sockStepOK (pc : Nat) (ins : Instr) : Bool :=
  inR [(588, 609)] pc ||
    ((match ins with
      | .switch _ _ => false
      | .ctxinit _ _ => false
      | _ => true) &&
     (succs pc ins).all fun q => !inR [(590, 609)] q)

set_option maxRecDepth 100000 in
theorem sock_table : allPcs prog sockStepOK = true := by
  decide +kernel

theorem step_cpu_other (s : Sys n) {k c : Fin n} (v : Nat) (h : c ≠ k) :
    (step prog s k v).cpu c = s.cpu c := by
  unfold step; split <;> simp [h]

set_option hygiene false in
/-- The step's `SockInv`: the branch split, the new pc's ranges read,
the locals through the step's update. -/
local macro "sclose" : tactic => `(tactic| (
  simp only [execInstr, Cond.eval, decide_eq_true_eq, beq_iff_eq]
  (repeat' split) <;>
  constructor <;>
  simp only [hp, Expr.eval, upd_apply, String.reduceEq, Nat.reduceLeDiff, Nat.reduceAdd,
    true_implies, false_implies, or_true, ↓reduceIte] at * <;>
  omega))

/-- **One step keeps `SockInv`.** Another CPU's step leaves this CPU
alone; this CPU's step outside 588 to 609 leaves it outside 590 to 609
(`sock_table`); from 588 to 609 a case each: the take set at 588 (by
`s11`, `t = rl` there) and 589, kept by the steps after, which write
none of `t`, `rl`, `n`, `got`; `rc ≤ 16` from the clean pipe's count
at 600 (by `s5`), kept through the window, which writes no `rc`. -/
theorem sock_step {s : Sys n} (h : Reach prog (init n) s) (hS : ∀ c, SockInv (s.cpu c))
    (k : Fin n) (v : Nat) : ∀ c, SockInv ((step prog s k v).cpu c) := by
  intro c
  by_cases hck : c = k
  case neg => rw [step_cpu_other s v hck]; exact hS c
  rw [hck]
  have ih := hS k
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]; exact ih
  by_cases hr : 588 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 609
  case neg =>
    have ht := allPcs_at sock_table hins
    have hr' : inR [(588, 609)] (s.cpu k).pc = false := by
      simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      omega
    simp only [sockStepOK, hr', Bool.false_or, Bool.and_eq_true] at ht
    obtain ⟨hns, hall⟩ := ht
    have hnc : (∀ a b, ins ≠ Instr.switch a b) ∧ (∀ t p, ins ≠ Instr.ctxinit t p) := by
      constructor
      · rintro a b rfl; simp at hns
      · rintro t p rfl; simp at hns
    rw [Model.step_exec prog s k v hins hnc.1 hnc.2]
    simp only [upd_same]
    have hq := List.all_eq_true.1 hall _ (exec_pc_succs s.g (s.cpu k) v ins)
    simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hq
    exact ⟨fun h1 h2 => by omega, fun h1 h2 => by omega⟩
  obtain ⟨-, -, -, hR⟩ := all3_reach h
  have hsec := hR.sec k
  have f588 : (s.cpu k).pc = 588 → (s.cpu k).l "t" = (s.cpu k).l "rl" := fun e =>
    hsec.s11 (by rw [e]; decide)
  have f600 : (s.cpu k).pc = 600 → (s.cpu k).l "rc" ≤ 16 := fun e => by
    have h5 := hsec.s5 (by rw [e]; decide)
    have hc := clean_facts h k (by rw [e]; decide)
    omega
  have ft := ih.take
  have fr := ih.recs
  clear hins hsec hR h hS ih hck
  have hpc : (s.cpu k).pc = 588 ∨ (s.cpu k).pc = 589 ∨ (s.cpu k).pc = 590 ∨
      (s.cpu k).pc = 591 ∨ (s.cpu k).pc = 592 ∨ (s.cpu k).pc = 593 ∨ (s.cpu k).pc = 594 ∨
      (s.cpu k).pc = 595 ∨ (s.cpu k).pc = 596 ∨ (s.cpu k).pc = 597 ∨ (s.cpu k).pc = 598 ∨
      (s.cpu k).pc = 599 ∨ (s.cpu k).pc = 600 ∨ (s.cpu k).pc = 601 ∨ (s.cpu k).pc = 602 ∨
      (s.cpu k).pc = 603 ∨ (s.cpu k).pc = 604 ∨ (s.cpu k).pc = 605 ∨ (s.cpu k).pc = 606 ∨
      (s.cpu k).pc = 607 ∨ (s.cpu k).pc = 608 ∨ (s.cpu k).pc = 609 := by
    omega
  clear hr
  rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp
  · pstep i588; sclose
  · pstep i589; sclose
  · pstep b590; sclose
  · pstep i591; sclose
  · pstep i592; sclose
  · pstep i593; sclose
  · pstep i594; sclose
  · pstep i595; sclose
  · pstep i596; sclose
  · pstep i597; sclose
  · pstep i598; sclose
  · pstep b599; sclose
  · pstep i600; sclose
  · pstep i601; sclose
  · pstep i602; sclose
  · pstep i603; sclose
  · pstep i604; sclose
  · pstep i605; sclose
  · pstep i606; sclose
  · pstep i607; sclose
  · pstep b608; sclose
  · pstep i609; sclose

/-- **The socket read's two facts hold of every reachable state.** -/
theorem sock_reach {s : Sys n} (h : Reach prog (init n) s) : ∀ c, SockInv (s.cpu c) := by
  induction h with
  | refl => exact fun _ => ⟨fun h1 _ => absurd h1 (by simp [init]),
      fun h1 _ => absurd h1 (by simp [init])⟩
  | next k v hr ih => exact sock_step hr ih k v

/-! ## The loops, a case each -/

set_option hygiene false in
/-- What is left after a step: the branch split while its test is a
proposition, then the two ranks by their pcs, the store's `len` read
through the step's store, and the conditions of the socket read's
ranks split. -/
local macro "pclose" : tactic => `(tactic| (
  simp only [execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, ne_eq]
  (repeat' split) <;>
  simp only [prank, peekRank, writeRank, sockRank, hp, Expr.eval, Ref.eval_at, Ref.at_name,
    upd_apply, Store.set_def, String.reduceEq, rk101, rk112, rk366, rk367, rk424, rk583, rk611,
    PSIZE, PRECS, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, and_self,
    and_true, true_and, and_false, false_and, true_implies, false_implies, ↓reduceIte] at * <;>
  (repeat' split) <;>
  omega))

/-- **A holder's step that keeps the lock lowers its rank.** -/
theorem rank_dec {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hk : holding (s.cpu k)) (hk' : holding ((step prog s k v).cpu k)) :
    prank (step prog s k v).g ((step prog s k v).cpu k) < prank s.g (s.cpu k) := by
  obtain ⟨-, -, -, hR⟩ := all3_reach h
  have hS := sock_reach h k
  have hsec := hR.sec k
  have hlt := holdPc_lt (holding_holdPc hk)
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · rw [List.getElem?_eq_none_iff, prog_length] at hins; omega
  by_cases hh : handPc (s.cpu k).pc = true
  case neg =>
    have hh' : handPc (s.cpu k).pc = false := by simpa using hh
    have hc := allPcs_at const_table hins
    simp only [constOK, holding_holdPc hk, hh', Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at hc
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
      exact hh'.1.1.1
    rw [prank_const hq.1, prank_const hl]
    exact hq.2
  have hp' : 101 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 111 ∨ (s.cpu k).pc = 366 ∨
      411 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 423 ∨
      583 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 610 := by
    simp only [handPc, locPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
    omega
  -- the facts the hand pcs need, by pc
  have f101 : (s.cpu k).pc = 101 → (s.cpu k).l "pz" ≤ 4096 := fun e => by
    have h6 := hsec.k6 (by rw [e]; decide)
    have h2 := hsec.k2 (by rw [e]; decide)
    have hc := clean_facts h k (by rw [e]; decide)
    have := hc.2.2 h2
    omega
  have f103 : (s.cpu k).pc = 103 → (s.cpu k).l "k" < (s.cpu k).l "got" := fun e =>
    (hsec.k8 (by rw [e]; decide)).1
  have f110 : (s.cpu k).pc = 110 → (s.cpu k).l "i" < (s.cpu k).l "got" := fun e =>
    hsec.k12 (by rw [e]; decide)
  have f366 : (s.cpu k).pc = 366 → (s.cpu k).l "room" ≤ 4096 := fun e => by
    have := hsec.w9 (by rw [e]; decide); omega
  have f413 : (s.cpu k).pc = 413 → (s.cpu k).l "room" < (s.cpu k).l "k" := fun e => by
    have := hsec.w24 (by rw [e]; decide); omega
  have f422 : (s.cpu k).pc = 422 → (s.cpu k).l "i" < (s.cpu k).l "k" := fun e =>
    hsec.w30 (by rw [e]; decide)
  have f583 : (s.cpu k).pc = 583 →
      (s.cpu k).l "rc" ≤ 16 ∧ s.g "len" ((s.cpu k).l "p") ≤ 4096 := fun e => by
    have h5 := hsec.s5 (by rw [e]; decide)
    have hc := clean_facts h k (by rw [e]; decide)
    omega
  have f594 : (s.cpu k).pc = 594 → (s.cpu k).l "t" ≤ s.g "len" ((s.cpu k).l "p") := fun e => by
    have h4 := hsec.s4 (by rw [e]; decide)
    have h5 := hsec.s5 (by rw [e]; decide)
    have h9 := hsec.s9 (by rw [e]; decide)
    have h10 := hsec.s10 (by rw [e]; decide)
    have h13 := hsec.s13 (by rw [e]; decide)
    have hc := clean_facts h k (by rw [e]; decide)
    have := hc.2.2 (by omega)
    rw [h9] at h10
    omega
  have f598 : (s.cpu k).pc = 598 → (s.cpu k).l "i" < (s.cpu k).l "t" := fun e =>
    hsec.s18 (by rw [e]; decide)
  have f601 : (s.cpu k).pc = 601 → (s.cpu k).l "ln" = s.g "len" ((s.cpu k).l "p") := fun e =>
    hsec.s15 (by rw [e]; decide)
  have f604 : (s.cpu k).pc = 604 → (s.cpu k).l "rl" ≠ (s.cpu k).l "t" →
      (s.cpu k).l "n" ≤ (s.cpu k).l "got" + (s.cpu k).l "t" := fun e => by
    have := hS.take (by omega) (by omega); omega
  clear hins hk' hsec hR h hlt hh hk hS
  rcases hp' with hp' | hp | hp' | hp'
  · have hpc : (s.cpu k).pc = 101 ∨ (s.cpu k).pc = 102 ∨ (s.cpu k).pc = 103 ∨
        (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 105 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 107 ∨
        (s.cpu k).pc = 108 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 110 ∨
        (s.cpu k).pc = 111 := by
      omega
    clear hp'
    rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · pstep i101; pclose
    · pstep i102; pclose
    · pstep i103; pclose
    · pstep b104; pclose
    · pstep i105; pclose
    · pstep i106; pclose
    · pstep i107; pclose
    · pstep i108; pclose
    · pstep i109; pclose
    · pstep i110; pclose
    · pstep b111; pclose
  · pstep i366; pclose
  · have hpc : (s.cpu k).pc = 411 ∨ (s.cpu k).pc = 412 ∨ (s.cpu k).pc = 413 ∨
        (s.cpu k).pc = 414 ∨ (s.cpu k).pc = 415 ∨ (s.cpu k).pc = 416 ∨ (s.cpu k).pc = 417 ∨
        (s.cpu k).pc = 418 ∨ (s.cpu k).pc = 419 ∨ (s.cpu k).pc = 420 ∨ (s.cpu k).pc = 421 ∨
        (s.cpu k).pc = 422 ∨ (s.cpu k).pc = 423 := by
      omega
    clear hp'
    rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · pstep i411; pclose
    · pstep i412; pclose
    · pstep i413; pclose
    · pstep i414; pclose
    · pstep i415; pclose
    · pstep i416; pclose
    · pstep i417; pclose
    · pstep i418; pclose
    · pstep i419; pclose
    · pstep i420; pclose
    · pstep i421; pclose
    · pstep i422; pclose
    · pstep b423; pclose
  · have hpc : (s.cpu k).pc = 583 ∨ (s.cpu k).pc = 584 ∨ (s.cpu k).pc = 585 ∨
        (s.cpu k).pc = 586 ∨ (s.cpu k).pc = 587 ∨ (s.cpu k).pc = 588 ∨ (s.cpu k).pc = 589 ∨
        (s.cpu k).pc = 590 ∨ (s.cpu k).pc = 591 ∨ (s.cpu k).pc = 592 ∨ (s.cpu k).pc = 593 ∨
        (s.cpu k).pc = 594 ∨ (s.cpu k).pc = 595 ∨ (s.cpu k).pc = 596 ∨ (s.cpu k).pc = 597 ∨
        (s.cpu k).pc = 598 ∨ (s.cpu k).pc = 599 ∨ (s.cpu k).pc = 600 ∨ (s.cpu k).pc = 601 ∨
        (s.cpu k).pc = 602 ∨ (s.cpu k).pc = 603 ∨ (s.cpu k).pc = 604 ∨ (s.cpu k).pc = 605 ∨
        (s.cpu k).pc = 606 ∨ (s.cpu k).pc = 607 ∨ (s.cpu k).pc = 608 ∨ (s.cpu k).pc = 609 ∨
        (s.cpu k).pc = 610 := by
      omega
    clear hp'
    rcases hpc with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · pstep b583; pclose
    · pstep i584; pclose
    · pstep i585; pclose
    · pstep i586; pclose
    · pstep i587; pclose
    · pstep i588; pclose
    · pstep i589; pclose
    · pstep b590; pclose
    · pstep i591; pclose
    · pstep i592; pclose
    · pstep i593; pclose
    · pstep i594; pclose
    · pstep i595; pclose
    · pstep i596; pclose
    · pstep i597; pclose
    · pstep i598; pclose
    · pstep b599; pclose
    · pstep i600; pclose
    · pstep i601; pclose
    · pstep i602; pclose
    · pstep i603; pclose
    · pstep i604; pclose
    · pstep i605; pclose
    · pstep i606; pclose
    · pstep i607; pclose
    · pstep b608; pclose
    · pstep i609; pclose
    · pstep b610; pclose

/-! ## The rank's bound -/

set_option hygiene false in
/-- A clause's pc range, from the range `hp` gives. -/
local macro "inr" : tactic => `(tactic| (
  simp only [inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  omega))

/-- **A rank is within the bound**, a holder's included. -/
theorem rank_le {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) :
    prank s.g (s.cpu k) ≤ PIPE_MAX := by
  obtain ⟨-, -, -, hR⟩ := all3_reach h
  have hS := sock_reach h k
  have hsec := hR.sec k
  by_cases hl : locPc (s.cpu k).pc = true
  case neg =>
    rw [prank_const (by simpa using hl)]; exact rk_le _
  have hp' : 102 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 111 ∨
      411 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 423 ∨
      584 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 610 := by
    simp only [locPc, inR, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hl
    omega
  rcases hp' with hp | hp | hp
  · -- the peek: its count at most the piece, the piece at most the clean pipe's len
    have hc := clean_facts h k (by unfold cleanPc; inr)
    have h2 := hsec.k2 (by inr)
    have h6 := hsec.k6 (by inr)
    have hz := hc.2.2 h2
    have hgot : (s.cpu k).l "got" ≤ 4096 := by
      rcases (by omega : (s.cpu k).pc = 102 ∨ (s.cpu k).pc = 103 ∨ 104 ≤ (s.cpu k).pc) with
        e | e | e
      · have := hsec.k7 (by rw [e]; decide); omega
      · have := hsec.k8 (by rw [e]; decide); omega
      · have := hsec.k9 (by inr); omega
    rw [prank_peek hp]; unfold peekRank PIPE_MAX PSIZE PRECS
    (repeat' split) <;> omega
  · -- the write: its count at most the room, the room at most PIPE_SIZE
    have h9 := hsec.w9 (by inr)
    have hk : 414 ≤ (s.cpu k).pc → (s.cpu k).l "k" ≤ (s.cpu k).l "room" := fun h414 => by
      rcases (by omega : (s.cpu k).pc = 414 ∨ 415 ≤ (s.cpu k).pc) with e | e
      · have := hsec.w25 (by rw [e]; decide); omega
      · have := hsec.w26 (by inr); omega
    rw [prank_write hp]; unfold writeRank PIPE_MAX PSIZE PRECS
    (repeat' split) <;> omega
  · -- the socket read: its records at most PIPE_RECS, its pipe's len at most PIPE_SIZE
    have hlen : ((s.cpu k).pc = 601 →
          s.g "len" ((s.cpu k).l "p") - (s.cpu k).l "t" ≤ 4096) ∧
        ((s.cpu k).pc ≠ 601 → s.g "len" ((s.cpu k).l "p") ≤ 4096) ∧
        ((s.cpu k).pc ≠ 607 → (s.cpu k).l "rc" ≤ 16) ∧ (s.cpu k).l "rc" ≤ 17 ∧
        (595 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 599 →
          (s.cpu k).l "t" ≤ s.g "len" ((s.cpu k).l "p")) := by
      rcases (by omega : (s.cpu k).pc ≤ 600 ∨ 607 ≤ (s.cpu k).pc ∨
          601 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 606) with e | e | e
      · have hc := clean_facts h k (by unfold cleanPc; inr)
        have h5 := hsec.s5 (by inr)
        refine ⟨fun _ => by omega, fun _ => hc.1, fun _ => by omega, by omega, fun h1 h2 => ?_⟩
        have h4 := hsec.s4 (by inr)
        have h9 := hsec.s9 (by inr)
        have h10 := hsec.s10 (by inr)
        have h13 := hsec.s13 (by inr)
        have := hc.2.2 (by omega)
        rw [h9] at h10
        omega
      · have hc := clean_facts h k (by unfold cleanPc; inr)
        have hrc : (s.cpu k).l "rc" ≤ (Q s.g (s.cpu k)).rcnt + 1 ∧
            ((s.cpu k).pc ≠ 607 → (s.cpu k).l "rc" ≤ (Q s.g (s.cpu k)).rcnt) := by
          rcases (by omega : (s.cpu k).pc = 607 ∨ 608 ≤ (s.cpu k).pc) with e' | e'
          · have := hsec.s6 (by rw [e']; decide); omega
          · have := hsec.s5 (by inr); omega
        refine ⟨fun _ => by omega, fun _ => hc.1, fun _ => by omega, by omega,
          fun _ _ => by omega⟩
      · have hr := hS.recs e.1 e.2
        have hw : ((s.cpu k).pc = 601 →
            s.g "len" ((s.cpu k).l "p") - (s.cpu k).l "t" ≤ 4096) ∧
            ((s.cpu k).pc ≠ 601 → s.g "len" ((s.cpu k).l "p") ≤ 4096) := by
          rcases (by omega : (s.cpu k).pc = 601 ∨ (s.cpu k).pc = 602 ∨ (s.cpu k).pc = 603 ∨
              (s.cpu k).pc = 604 ∨ (s.cpu k).pc = 605 ∨ (s.cpu k).pc = 606) with
            e' | e' | e' | e' | e' | e'
          · have h15 := hsec.s15 (by rw [e']; decide)
            have := (hsec.s23 (by rw [e']; decide)).2.1
            rw [tkP1_len, h15, Q_len] at this
            exact ⟨fun _ => this, fun ne => absurd e' ne⟩
          · have := (hsec.s24 (by rw [e']; decide)).2.1
            rw [tkP2_len, Q_len] at this
            exact ⟨fun e'' => absurd e'' (by omega), fun _ => this⟩
          · have := (hsec.s25 (by rw [e']; decide)).2.1
            rw [tkP3_len, Q_len] at this
            exact ⟨fun e'' => absurd e'' (by omega), fun _ => this⟩
          · have := (hsec.s26 (by rw [e']; decide)).2.1
            rw [tkP4_len, Q_len] at this
            exact ⟨fun e'' => absurd e'' (by omega), fun _ => this⟩
          · have := (hsec.s29 (by rw [e']; decide)).2.1
            rw [tkP4_len, Q_len] at this
            exact ⟨fun e'' => absurd e'' (by omega), fun _ => this⟩
          · have : s.g "len" ((s.cpu k).l "p") ≤ 4096 := (hsec.s30 (by rw [e']; decide)).2.1
            exact ⟨fun e'' => absurd e'' (by omega), fun _ => this⟩
        exact ⟨hw.1, hw.2, fun _ => hr, by omega, fun _ _ => by omega⟩
    obtain ⟨l1, l2, l3, l4, l5⟩ := hlen
    rw [prank_sock hp]; unfold sockRank PIPE_MAX PSIZE PRECS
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
theorem run_len {k : Fin n} : ∀ (vs : List Nat) (s : Sys n),
    Reach prog (init n) s → allIn k s vs → holding ((runK k s vs).cpu k) →
      vs.length ≤ prank s.g (s.cpu k)
  | [], _, _, _, _ => Nat.zero_le _
  | v :: vs, s, hr, hin, hend => by
    have hnext : holding ((step prog s k v).cpu k) := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin.2.1
    have hd := rank_dec hr k v hin.1 hnext
    have := run_len vs (step prog s k v) (Reach.next k v hr) hin.2
      (by simpa [runK] using hend)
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

/-- info: 'Files.Pipe2.section_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

end Files.Pipe2
