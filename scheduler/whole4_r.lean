-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_bound
import model.Sim

/-!
# scheduler/whole4_r.lean

The loop the kernel runs refines the loop before it (PLAN.md, G8p,
Part 2). `Whole4.prog` (299 instructions: the enqueue reads the
thread's level under the queue's lock, scheduler/runqueue3.lean's) is
`Whole3.prog` (249: the level is chosen before the lock) with

* 41 instructions that write only what Whole3 does not have or never
  reads: the base level's choice and store at an arrival (30, 31),
  and at each of the three enqueues the exchange of `qof`, the load of
  the base and the scan (13 a site: 47 to 59, 107 to 119, 259 to
  271);
* two Whole3 instructions a site with no twin here: `choose ep`
  before the lock (33, 82, 208) and `store qof` near the section's
  end (58, 107, 233).

and, since the pick limited by level (Linear PEB-726):

* 15 instructions more, the limit's (142 to 156), which write only
  locals Whole3 does not keep (`lw` and the scan's) and rest at
  Whole3's `choose nc` (118);
* one pc where the two programs differ: this program's pick clears
  `next` before its scan (176) where Whole3's chooses its limit
  (137). `next` is 0 there already (`NextInv`: the pick is entered
  with it 0 and writes it nowhere before), so the clear changes
  nothing, and Whole3's choice takes this program's `lw`, cut to a
  level. From there to the scan's end the two limits agree (`Level`'s
  third clause), so the scan's test (177, Whole3's 138) goes the
  same way in both.

Every other instruction is the same instruction with its targets
moved by `phi`. So every state this program reaches projects onto a
state Whole3's reaches (`refines`), by model/Sim.lean's relation
(`RMap`: the words `prio`, `lent`, `back` and `qof` and the scan's
locals dropped), and whole3's safety theorems are read across it
(scheduler/whole4_thm.lean) where X12b ported sixty modules.

The induction's step is a theorem of its own, `refines_step`: one
step of the loop is matched by Whole3's, of any related state that
has the three side invariants, with the abstract side's property a
parameter. `refines_all` is that step under the induction. The step
form is what a system with other parties beside the loop needs
(scheduler/whole4_la.lean: a lender; Linear PEB-1171 for the wake
lists' half of the lists' safety, PEB-1165 for the pass's ranking),
since its states are not ones the loop reaches alone.

The one point that is not a table. Whole3 chooses the level before it
takes the ticket; this program computes it after, from memory another
CPU may still write. So the abstract CPU's `ep` cannot be a function
of this program's state between the two, and no forward simulation
with one abstract state exists without an invariant that says whose
the thread is. Instead the theorem is proved for EVERY assignment `e`
of levels to the CPUs whose level is not yet computed (`refines_all`:
for every `e` there is an abstract state whose `ep` is `e k` at each
such CPU). The abstract choice can be any level, so at the choice the
induction takes the `e` it is given; at the scan's end, where this
program's `ep` is at last assigned, it takes the induction's
hypothesis at that value. No ownership is used, and the statement
holds whatever the lending counts hold: with lending on as with it
off.

What is transferred and what is not. Safety is: an invariant of
Whole3's reachable states that speaks of kept words, kept locals and
pcs holds here at `phi`'s preimages. Bounds in awaited steps are not:
a holder's scan is a stutter, so a count of abstract steps says
nothing of this program's; scheduler/whole4_live.lean ranks this
program's own pcs.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Scheduler.Whole4
open Model

variable {n : Nat}

/-! ## The map -/

/-- Whole3's pc for a pc of this program. The base's choice and store
rest at the arrival's `choose kind`; an enqueue's exchange, load and
scan rest at the section's first instruction there, `ei`'s
assignment. -/
def phi (p : Nat) : Nat :=
  if p ≤ 29 then p
  else if p ≤ 32 then 30
  else if p ≤ 34 then p - 2
  else if p ≤ 46 then p - 1
  else if p ≤ 60 then 46
  else if p ≤ 71 then p - 14
  else if p ≤ 94 then p - 13
  else if p ≤ 106 then p - 12
  else if p ≤ 120 then 95
  else if p ≤ 131 then p - 25
  else if p ≤ 141 then p - 24
  else if p ≤ 157 then 118
  else if p ≤ 246 then p - 39
  else if p ≤ 258 then p - 38
  else if p ≤ 272 then 221
  else if p ≤ 283 then p - 51
  else p - 50

theorem phi_big {p : Nat} (h : 284 ≤ p) : phi p = p - 50 := by
  unfold phi
  iterate 16 rw [ite_eq_right (by omega)]

/-- What Whole3 does not have (`prio`, `lent`, `back`) or never reads
(`qof`). -/
def dropW : List String := ["prio", "lent", "back", "qof"]
/-- The scan's locals, the base's choice, the level (its clause is
`Level`, below), the scratch local of an exchange, and the pick's
limit with the locals of its scan (Whole3 chooses its own limit;
`Level`'s third clause). -/
def dropL : List String :=
  ["ebs", "esq", "ebk", "eln", "bp", "ep", "_", "lw", "lbs", "lsq", "lbk", "lln"]

def rm : RMap :=
  { keepW := fun w => !dropW.contains w, keepL := fun x => !dropL.contains x, φ := phi }

/-- The level is chosen in Whole3 and not yet computed here. -/
def undet (p : Nat) : Bool :=
  (35 ≤ p && p ≤ 59 && p != 55) || (95 ≤ p && p ≤ 119 && p != 115) ||
  (247 ≤ p && p ≤ 271 && p != 267)

/-- The level is computed and the section has yet to read it. -/
def det (p : Nat) : Bool :=
  p == 55 || (60 ≤ p && p ≤ 71) || p == 115 || (120 ≤ p && p ≤ 131) ||
  p == 267 || (272 ≤ p && p ≤ 283)

/-- Inside the pick's scan, where its test may still read the limit:
from the test to the jump back to it. -/
def lwScan (p : Nat) : Bool := 177 ≤ p && p ≤ 185

/-- The abstract level: the one given, until this program computes
its own; then this program's. And the abstract limit, inside a
pick's scan: this program's, cut to a level (Whole3 chooses a level;
the scan reads no further than the last, whatever the limit). -/
def Level (e : Fin n → Nat) (c a : Sys n) : Prop :=
  ∀ k, (undet (c.cpu k).pc = true → (a.cpu k).l "ep" = e k) ∧
       (det (c.cpu k).pc = true → (a.cpu k).l "ep" = (c.cpu k).l "ep") ∧
       (lwScan (c.cpu k).pc = true → (a.cpu k).l "lw" = min ((c.cpu k).l "lw") 3)

/-- The relation, for one assignment of the levels to come. -/
def Rel (e : Fin n → Nat) (c a : Sys n) : Prop := rm.absS c = rm.projS a ∧ Level e c a

theorem Level.step {e : Fin n → Nat} {c a c' a' : Sys n} (k : Fin n) (h : Level e c a)
    (hc : ∀ j, j ≠ k → c'.cpu j = c.cpu j) (ha : ∀ j, j ≠ k → a'.cpu j = a.cpu j)
    (hk : (undet (c'.cpu k).pc = true → (a'.cpu k).l "ep" = e k) ∧
          (det (c'.cpu k).pc = true → (a'.cpu k).l "ep" = (c'.cpu k).l "ep") ∧
          (lwScan (c'.cpu k).pc = true → (a'.cpu k).l "lw" = min ((c'.cpu k).l "lw") 3)) :
    Level e c' a' := by
  intro j
  by_cases hj : j = k
  · subst hj; exact hk
  · rw [hc j hj, ha j hj]; exact h j

/-! ## Two steps for one

model/Sim.lean answers a step by none or by the instruction it
matches. Two of this program's instructions a site are answered by
two of Whole3's: the thread's assignment by it and the level's choice,
the level's store by it and `qof`'s. `bump` is the pc's move the
second makes; nothing else of it is kept. -/

/-- CPU `k`'s pc one further. -/
def bump (k : Fin n) (s : Sys n) : Sys n :=
  { s with cpu := upd s.cpu k { s.cpu k with pc := (s.cpu k).pc + 1 } }

/-- The same data instruction in both programs, from related states,
its effect on what is kept the same by hypothesis (so it may read a
dropped local that the two sides agree on), the concrete successor
`skip` abstract instructions on. -/
theorem data_rel (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v v' : Nat}
    {ins : Instr} (he : m.absS c = m.projS a) (h : Pc[(c.cpu k).pc]? = some ins)
    (hA : Pa[(a.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (hbr : ∀ cd t, ins ≠ .br cd t) (hjmp : ∀ t, ins ≠ .jmp t)
    (hg : m.store (execInstr c.g (c.cpu k) v ins).1 = m.store (execInstr a.g (a.cpu k) v' ins).1)
    (hl : m.locals (execInstr c.g (c.cpu k) v ins).2.l =
      m.locals (execInstr a.g (a.cpu k) v' ins).2.l)
    (hφ : m.φ ((c.cpu k).pc + 1) = m.φ (c.cpu k).pc + 1) :
    m.absS (step Pc c k v) = m.projS (step Pa a k v') := by
  rw [step_plain h hpl, step_plain hA hpl]
  refine Sys.ext' hg ?_ ?_
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · simp only [RMap.abs, RMap.proj]
        rw [exec_pc_data _ _ _ hbr hjmp, exec_pc_data _ _ _ hbr hjmp, hφ, rel_pc m he i]
      · simp [RMap.abs, RMap.proj, Model.exec_id, rel_id m he i]
      · simp only [RMap.abs, RMap.proj]; exact hl
    · simp only [RMap.absS, RMap.projS, upd_ne _ _ _ _ hik]; exact rel_cpu m he i
  · funext t; exact rel_ctx m he t

/-- The same, the concrete successor two abstract pcs on. -/
theorem data_bump (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v v' : Nat}
    {ins : Instr} (he : m.absS c = m.projS a) (h : Pc[(c.cpu k).pc]? = some ins)
    (hA : Pa[(a.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (hbr : ∀ cd t, ins ≠ .br cd t) (hjmp : ∀ t, ins ≠ .jmp t)
    (hg : m.store (execInstr c.g (c.cpu k) v ins).1 = m.store (execInstr a.g (a.cpu k) v' ins).1)
    (hl : m.locals (execInstr c.g (c.cpu k) v ins).2.l =
      m.locals (execInstr a.g (a.cpu k) v' ins).2.l)
    (hφ : m.φ ((c.cpu k).pc + 1) = m.φ (c.cpu k).pc + 2) :
    m.absS (step Pc c k v) = bump k (m.projS (step Pa a k v')) := by
  rw [step_plain h hpl, step_plain hA hpl]
  refine Sys.ext' hg ?_ ?_
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.absS, RMap.projS, bump, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · simp only [RMap.abs, RMap.proj]
        rw [exec_pc_data _ _ _ hbr hjmp, exec_pc_data _ _ _ hbr hjmp, hφ, rel_pc m he i]
      · simp [RMap.abs, RMap.proj, Model.exec_id, rel_id m he i]
      · simp only [RMap.abs, RMap.proj]; exact hl
    · simp only [RMap.absS, RMap.projS, bump, upd_ne _ _ _ _ hik]; exact rel_cpu m he i
  · funext t; exact rel_ctx m he t

/-- An abstract instruction that writes only what the map drops and
falls through: its step is the pc's move. -/
theorem extra_bump (m : RMap) {Pa : List Instr} {a : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (hA : Pa[(a.cpu k).pc]? = some ins) (hef : ins.effectFree m = true)
    (hbr : ∀ cd t, ins ≠ .br cd t) (hjmp : ∀ t, ins ≠ .jmp t) :
    m.projS (step Pa a k v) = bump k (m.projS a) := by
  rw [step_plain hA (effectFree_plain hef)]
  refine Sys.ext' ?_ ?_ rfl
  · show m.store _ = m.store _
    exact exec_effectFree_store m hef v
  · funext i
    by_cases hik : i = k
    · subst hik
      simp only [RMap.projS, bump, upd_same]
      refine Cpu.ext' ?_ ?_ ?_
      · simp only [RMap.proj]; exact exec_pc_data _ _ _ hbr hjmp
      · simp [RMap.proj, Model.exec_id]
      · simp only [RMap.proj]; exact exec_effectFree_locals m hef v
    · simp only [RMap.projS, bump, upd_ne _ _ _ _ hik]

/-- A data instruction answered by itself and by the abstract
instruction after it, which writes only what the map drops. -/
theorem data_skip_rel (m : RMap) {Pc Pa : List Instr} {c a : Sys n} {k : Fin n} {v v' v'' : Nat}
    {ins insB : Instr} (he : m.absS c = m.projS a) (h : Pc[(c.cpu k).pc]? = some ins)
    (hA : Pa[(a.cpu k).pc]? = some ins) (hpl : ins.plain = true)
    (hbr : ∀ cd t, ins ≠ .br cd t) (hjmp : ∀ t, ins ≠ .jmp t)
    (hg : m.store (execInstr c.g (c.cpu k) v ins).1 = m.store (execInstr a.g (a.cpu k) v' ins).1)
    (hl : m.locals (execInstr c.g (c.cpu k) v ins).2.l =
      m.locals (execInstr a.g (a.cpu k) v' ins).2.l)
    (hB : Pa[(a.cpu k).pc + 1]? = some insB) (hef : insB.effectFree m = true)
    (hnb : ∀ cd t, insB ≠ .br cd t) (hnj : ∀ t, insB ≠ .jmp t)
    (hφ : m.φ ((c.cpu k).pc + 1) = m.φ (c.cpu k).pc + 2) :
    m.absS (step Pc c k v) = m.projS (step Pa (step Pa a k v') k v'') := by
  have hpc1 : ((step Pa a k v').cpu k).pc = (a.cpu k).pc + 1 := by
    rw [step_cpu hA hpl]; exact exec_pc_data _ _ _ hbr hjmp
  have hB' : Pa[((step Pa a k v').cpu k).pc]? = some insB := by rw [hpc1]; exact hB
  rw [extra_bump m hB' hef hnb hnj]
  exact data_bump m he h hA hpl hbr hjmp hg hl hφ

/-! ## What holds of this program alone -/

/-- A saved context resumes at ENTRY (or is the initial one). -/
def SavedAt (s : Sys n) : Prop := ∀ t, (s.ctx t).pc = 0 ∨ (s.ctx t).pc = ENTRY

private def savesAt (p : Nat) : Instr → Bool
  | .switch _ _ => p + 1 == ENTRY
  | .ctxinit _ pc => pc == ENTRY
  | _ => true

private theorem savesAt_tbl : allPcs prog 299 (fun _ => false) savesAt = true := by decide +kernel

theorem prog_length : prog.length = 299 := by decide

private theorem saved_step {s : Sys n} (h : SavedAt s) (k : Fin n) (v : Nat) :
    SavedAt (step prog s k v) := by
  by_cases bound : (s.cpu k).pc < 299
  · obtain ⟨i, hi, check⟩ := allPcs_get savesAt_tbl bound rfl
    by_cases pl : i.plain = true
    · intro t; rw [step_ctx_plain hi pl]; exact h t
    · cases i with
      | switch a b =>
        simp only [savesAt, beq_iff_eq] at check
        intro t; simp only [step, hi, upd_apply]
        split <;> first | exact Or.inr check | exact h t
      | ctxinit a pc =>
        simp only [savesAt, beq_iff_eq] at check
        intro t; simp only [step, hi, upd_apply]
        split <;> first | exact Or.inr check | exact h t
      | _ => exact absurd rfl pl
  · have endPC : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [prog_length]; omega)
    rwa [step_none endPC]

/-- In step form, of any state (see `refines_step`). -/
theorem savedAt_step {s : Sys n} (h : SavedAt s) (k : Fin n) (v : Nat) :
    SavedAt (step prog s k v) := saved_step h k v

theorem saved_reach {s : Sys n} (hr : Reach prog (init n) s) : SavedAt s :=
  Reach.inv (P := SavedAt) (fun _ => Or.inl rfl) (fun _ k v h => saved_step h k v) hr

/-- Inside a trip of the scan the cursor is below the base. -/
def scanBody (p : Nat) : Bool :=
  (51 ≤ p && p ≤ 54) || (111 ≤ p && p ≤ 114) || (263 ≤ p && p ≤ 266)

def ScanInv (s : Sys n) : Prop :=
  ∀ k, scanBody (s.cpu k).pc = true → (s.cpu k).l "esq" < (s.cpu k).l "ebs"

private def scanEdge : List Nat := [28, 231, 50, 51, 52, 53, 110, 111, 112, 113, 262, 263, 264, 265]

private theorem scan_tbl : allPcs prog 299 scanEdge.contains
    (fun p i => i.plain && (i.succs p).all (fun q => !scanBody q)) = true := by decide +kernel

private theorem scan_step {s : Sys n} (h : ScanInv s) (hs : SavedAt s) (k : Fin n) (v : Nat) :
    ScanInv (step prog s k v) := by
  intro j
  by_cases hj : j = k
  · subst hj
    by_cases bound : (s.cpu j).pc < 299
    · by_cases ex : scanEdge.contains (s.cpu j).pc = true
      · have hk := h j
        simp only [scanEdge, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ex
        rcases ex with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
        · step_simp hp prog_eq with [progL]; simp [scanBody, upd_same]
        · step_simp hp prog_eq with [progL]
          simp only [upd_same, upd_apply]
          intro hb
          split at hb
          · simp [scanBody, ENTRY] at hb
          · rcases hs ((s.cpu j).l "next") with e | e <;> rw [e] at hb <;>
              simp [scanBody, ENTRY] at hb
        all_goals
          have hk' : scanBody (s.cpu j).pc = true → (s.cpu j).l "esq" < (s.cpu j).l "ebs" := hk
          rw [hp] at hk'
          step_simp hp prog_eq with [progL]
          first
          | ((first | guard_hyp hp : (s.cpu j).pc = 50 | guard_hyp hp : (s.cpu j).pc = 110 |
                guard_hyp hp : (s.cpu j).pc = 262)
             by_cases hx : (s.cpu j).l "esq" < (s.cpu j).l "ebs" <;>
               simp [scanBody, upd_apply, hx])
          | ((first | guard_hyp hp : (s.cpu j).pc = 53 | guard_hyp hp : (s.cpu j).pc = 113 |
                guard_hyp hp : (s.cpu j).pc = 265)
             have hlt := hk' (by decide)
             by_cases hx : (s.cpu j).l "ebk" = (s.cpu j).l "eln" <;>
               simp [scanBody, upd_apply, hx, hlt])
          | (have hlt := hk' (by decide)
             simp [scanBody, upd_apply, hlt])
      · obtain ⟨i, hi, chk⟩ := allPcs_get scan_tbl bound (by simpa using ex)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at chk
        intro hb
        rw [chk.2 _ (step_pc_succs (v := v) hi chk.1)] at hb
        exact absurd hb (by simp)
    · have endPC : prog[(s.cpu j).pc]? = none :=
        List.getElem?_eq_none (by rw [prog_length]; omega)
      rw [step_none endPC]; exact h j
  · rw [step_cpu_other prog s k j v hj]; exact h j

/-- The scan's invariant in step form: of any state that has it and
whose saved contexts are at the entry, not only a reachable one
(for the joined system of scheduler/whole4_la.lean; PEB-1171). -/
theorem scanInv_step {s : Sys n} (h : ScanInv s) (hs : SavedAt s) (k : Fin n) (v : Nat) :
    ScanInv (step prog s k v) := scan_step h hs k v

theorem scan_reach {s : Sys n} (hr : Reach prog (init n) s) : ScanInv s := by
  induction hr with
  | refl => intro k hb; simp [init, scanBody] at hb
  | next k v hr ih => exact scan_step ih (saved_reach hr) k v

/-! ## The pick is entered with `next` 0 -/

/-- From the pick's first instruction to its clear of `next`. -/
def pickPre (p : Nat) : Bool := 168 ≤ p && p ≤ 176

/-- There `next` is 0: the selection enters the pick only with it 0
(its test, 167), and nothing writes it before the pick's own clear
(176). So that clear changes nothing, which is what lets Whole3 have
its choice of the limit in that place (`slot_step`). -/
def NextInv (s : Sys n) : Prop :=
  ∀ k, pickPre (s.cpu k).pc = true → (s.cpu k).l "next" = 0

private def nextEdge : List Nat := [28, 231, 167]

private theorem next_tbl : allPcs prog 299 nextEdge.contains
    (fun p i => i.plain &&
      (i.succs p).all (fun q => !pickPre q || (pickPre p && i.def? != some "next"))) = true := by
  decide +kernel

private theorem next_step {s : Sys n} (h : NextInv s) (hs : SavedAt s) (k : Fin n) (v : Nat) :
    NextInv (step prog s k v) := by
  intro j
  by_cases hj : j = k
  · subst hj
    by_cases bound : (s.cpu j).pc < 299
    · by_cases ex : nextEdge.contains (s.cpu j).pc = true
      · simp only [nextEdge, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at ex
        rcases ex with hp | hp | hp
        · step_simp hp prog_eq with [progL]; simp [pickPre, upd_same]
        · step_simp hp prog_eq with [progL]
          simp only [upd_same, upd_apply]
          intro hb
          split at hb
          · simp [pickPre, ENTRY] at hb
          · rcases hs ((s.cpu j).l "next") with e | e <;> rw [e] at hb <;>
              simp [pickPre, ENTRY] at hb
        · by_cases hx : (s.cpu j).l "next" = 0 <;>
            (step_simp hp prog_eq with [progL]; simp [pickPre, upd_same, hx])
      · obtain ⟨i, hi, chk⟩ := allPcs_get next_tbl bound (by simpa using ex)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          bne_iff_ne, ne_eq] at chk
        intro hb
        rcases chk.2 _ (step_pc_succs (v := v) hi chk.1) with h0 | h1
        · rw [h0] at hb; exact absurd hb (by simp)
        · have hns : ∀ x y, i ≠ Instr.switch x y := fun x y e => by
            subst e; exact absurd chk.1 (by simp [Instr.plain])
          rw [step_keeps_local prog s j v hi hns h1.2]; exact h j h1.1
    · have endPC : prog[(s.cpu j).pc]? = none :=
        List.getElem?_eq_none (by rw [prog_length]; omega)
      rw [step_none endPC]; exact h j
  · rw [step_cpu_other prog s k j v hj]; exact h j

/-- In step form, of any state (see `refines_step`). -/
theorem nextInv_step {s : Sys n} (h : NextInv s) (hs : SavedAt s) (k : Fin n) (v : Nat) :
    NextInv (step prog s k v) := next_step h hs k v

theorem next_reach {s : Sys n} (hr : Reach prog (init n) s) : NextInv s := by
  induction hr with
  | refl => intro k hb; simp [init, pickPre] at hb
  | next k v hr ih => exact next_step ih (saved_reach hr) k v

/-! ## The table -/

/-- The pcs argued by name: the context's two, the thread's
assignment before a level's choice, the scan's two ends, the
section's read of the level, the level's store, and the pick's
clear of `next` with the scan's test after it (Whole3's choice of
its limit, and its test). -/
def special : List Nat :=
  [28, 231, 34, 94, 246, 54, 59, 114, 119, 266, 271, 60, 120, 272, 71, 131, 283, 176, 177]

/-- Every other instruction stutters or matches, does not assign the
level on either side, and keeps the level's standing. -/
def ordinary (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (stutterOK rm p ins || matchOK rm Whole3.prog p ins) && ins.def? != some "ep" &&
  (match Whole3.prog[phi p]? with
   | some i => i.def? != some "ep"
   | none => true) &&
  (ins.succs p).all (fun q => undet q == undet p && det q == det p)

set_option maxRecDepth 100000 in
theorem ordinary_tbl : allPcs prog 299 special.contains ordinary = true := by decide +kernel

/-- And the limit's standing: no other instruction lands inside the
scan from outside it, and inside it none assigns the limit on either
side. -/
def lwOK (p : Nat) (ins : Instr) : Bool :=
  (ins.succs p).all (fun q => !lwScan q || lwScan p) &&
  (!lwScan p || (ins.def? != some "lw" &&
    (match Whole3.prog[phi p]? with
     | some i => i.def? != some "lw"
     | none => true)))

set_option maxRecDepth 100000 in
theorem lw_tbl : allPcs prog 299 special.contains lwOK = true := by decide +kernel

theorem ord_step {c a : Sys n} {e : Fin n → Nat} {P : Sys n → Prop} (hP : ∀ (a : Sys n) (k : Fin n) (v : Nat), P a → P (step Whole3.prog a k v))
    (k : Fin n) (v : Nat) {ins : Instr}
    (hi : prog[(c.cpu k).pc]? = some ins) (ho : ordinary (c.cpu k).pc ins = true)
    (hw : lwOK (c.cpu k).pc ins = true)
    (ha : P a) (hrel : Rel e c a) :
    ∃ a', P a' ∧ Rel e (step prog c k v) a' := by
  simp only [ordinary, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    beq_iff_eq] at ho
  obtain ⟨⟨⟨⟨hpl, hsm⟩, hd⟩, hda⟩, hst⟩ := ho
  have hst' := hst _ (step_pc_succs (v := v) hi hpl)
  have hns : ∀ x y, ins ≠ Instr.switch x y := fun x y e => by subst e; simp [Instr.plain] at hpl
  have hepc : ((step prog c k v).cpu k).l "ep" = (c.cpu k).l "ep" :=
    step_keeps_local prog c k v hi hns hd
  -- the limit: inside the scan before and after, or outside after
  simp only [lwOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    List.all_eq_true] at hw
  obtain ⟨hwin, hwk⟩ := hw
  have hin : lwScan ((step prog c k v).cpu k).pc = true → lwScan (c.cpu k).pc = true := fun hq => by
    rcases hwin _ (step_pc_succs (v := v) hi hpl) with h0 | h1
    · rw [h0] at hq; exact absurd hq (by simp)
    · exact h1
  have hlwc : lwScan (c.cpu k).pc = true →
      ((step prog c k v).cpu k).l "lw" = (c.cpu k).l "lw" := fun hq => by
    rcases hwk with h0 | h1
    · rw [h0] at hq; exact absurd hq (by simp)
    · exact step_keeps_local prog c k v hi hns h1.1
  rcases hsm with hs | hm
  · refine ⟨a, ha, stutter_rel rm hrel.1 hi hs, Level.step k hrel.2
      (fun j hj => step_cpu_other prog c k j v hj) (fun _ _ => rfl) ⟨?_, ?_, ?_⟩⟩
    · rw [hst'.1]; exact (hrel.2 k).1
    · rw [hst'.2, hepc]; exact (hrel.2 k).2.1
    · intro hq
      rw [hlwc (hin hq)]; exact (hrel.2 k).2.2 (hin hq)
  · obtain ⟨insA, hA, hk⟩ := matchOK_abs hm
    have hA' : Whole3.prog[(a.cpu k).pc]? = some insA := by rw [rel_pc rm hrel.1 k]; exact hA
    have hA2 : Whole3.prog[phi (c.cpu k).pc]? = some insA := hA
    rw [hA2] at hda
    have hnsA : ∀ x y, insA ≠ Instr.switch x y := fun x y e => by
      subst e; simp [Instr.readsKept] at hk
    have hepa : ((step Whole3.prog a k v).cpu k).l "ep" = (a.cpu k).l "ep" :=
      step_keeps_local Whole3.prog a k v hA' hnsA (by simpa using hda)
    have hlwa : lwScan (c.cpu k).pc = true →
        ((step Whole3.prog a k v).cpu k).l "lw" = (a.cpu k).l "lw" := fun hq => by
      rcases hwk with h0 | h1
      · rw [h0] at hq; exact absurd hq (by simp)
      · have h2 := h1.2
        rw [hA2] at h2
        exact step_keeps_local Whole3.prog a k v hA' hnsA (by simpa using h2)
    refine ⟨step Whole3.prog a k v, hP _ k v ha, match_rel rm hrel.1 hi hm hA' hk,
      Level.step k hrel.2 (fun j hj => step_cpu_other prog c k j v hj)
        (fun j hj => step_cpu_other Whole3.prog a k j v hj) ⟨?_, ?_, ?_⟩⟩
    · rw [hst'.1, hepa]; exact (hrel.2 k).1
    · rw [hst'.2, hepc, hepa]; exact (hrel.2 k).2.1
    · intro hq
      rw [hlwc (hin hq), hlwa (hin hq)]; exact (hrel.2 k).2.2 (hin hq)

/-! ## The pcs argued by name -/

/-- The thread's assignment: Whole3's, and then its choice of the
level, which takes the level given. -/
theorem site_step {c a : Sys n} {e : Fin n → Nat} {P : Sys n → Prop} (hP : ∀ (a : Sys n) (k : Fin n) (v : Nat), P a → P (step Whole3.prog a k v))
    (k : Fin n) (v : Nat) {x : String}
    (hx : rm.keepL x = true)
    (hi : prog[(c.cpu k).pc]? = some (.assign "et" (.var x)))
    (hA3 : Whole3.prog[phi (c.cpu k).pc]? = some (.assign "et" (.var x)))
    (hB3 : Whole3.prog[phi (c.cpu k).pc + 1]? = some (.choose "ep" (.lit 4)))
    (hφ : phi ((c.cpu k).pc + 1) = phi (c.cpu k).pc + 2)
    (hu : undet ((c.cpu k).pc + 1) = true) (hw : lwScan ((c.cpu k).pc + 1) = false) (he : e k < 4)
    (ha : P a) (hrel : Rel e c a) :
    ∃ a', P a' ∧ Rel e (step prog c k v) a' := by
  have hpa := rel_pc rm hrel.1 k
  have hA : Whole3.prog[(a.cpu k).pc]? = some (.assign "et" (.var x)) := by rw [hpa]; exact hA3
  have hB : Whole3.prog[(a.cpu k).pc + 1]? = some (.choose "ep" (.lit 4)) := by rw [hpa]; exact hB3
  have hpc1 : ((step Whole3.prog a k v).cpu k).pc = (a.cpu k).pc + 1 := by
    rw [step_cpu hA rfl]; rfl
  have hB' : Whole3.prog[((step Whole3.prog a k v).cpu k).pc]? = some (.choose "ep" (.lit 4)) := by
    rw [hpc1]; exact hB
  refine ⟨step Whole3.prog (step Whole3.prog a k v) k (e k),
    hP _ k (e k) (hP _ k v ha), ?_, ?_⟩
  · refine data_skip_rel rm hrel.1 hi hA rfl (by simp) (by simp) (rel_g rm hrel.1) ?_ hB rfl
      (by simp) (by simp) hφ
    show rm.locals (upd (c.cpu k).l "et" ((c.cpu k).l x)) =
      rm.locals (upd (a.cpu k).l "et" ((a.cpu k).l x))
    rw [rm.locals_upd_kept (by decide), rm.locals_upd_kept (by decide), rel_locals rm hrel.1 k,
      rel_local rm hrel.1 k hx]
  · refine Level.step k hrel.2 (fun j hj => step_cpu_other prog c k j v hj)
      (fun j hj => by
        rw [step_cpu_other Whole3.prog _ k j (e k) hj, step_cpu_other Whole3.prog a k j v hj]) ?_
    have hpc : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by rw [step_cpu hi rfl]; rfl
    have hep : ((step Whole3.prog (step Whole3.prog a k v) k (e k)).cpu k).l "ep" = e k := by
      rw [step_cpu hB' rfl]
      simp [execInstr, Expr.eval, upd_same, he]
    rw [hpc, hep]
    refine ⟨fun _ => rfl, fun hd => ?_, fun h => absurd h (by rw [hw]; simp)⟩
    have : det ((c.cpu k).pc + 1) = false := by
      revert hu hd; unfold undet det; simp; omega
    rw [this] at hd; exact absurd hd (by simp)

/-- The scan's end: this program's level is assigned, and the
abstract state is the induction's at that level. -/
theorem scan_end_step {c : Sys n} {P : Sys n → Prop} (k : Fin n) (v : Nat) {y : String}
    (hi : prog[(c.cpu k).pc]? = some (.assign "ep" (.var y)))
    (hs : stutterOK rm (c.cpu k).pc (.assign "ep" (.var y)) = true)
    (hu : undet (c.cpu k).pc = true) (hu' : undet ((c.cpu k).pc + 1) = false)
    (hw : lwScan ((c.cpu k).pc + 1) = false)
    (hy : (c.cpu k).l y < 4)
    (ih : ∀ e : Fin n → Nat, (∀ j, e j < 4) →
      ∃ a, P a ∧ Rel e c a)
    (e : Fin n → Nat) (he : ∀ j, e j < 4) :
    ∃ a', P a' ∧ Rel e (step prog c k v) a' := by
  obtain ⟨a, ha, hrel⟩ := ih (upd e k ((c.cpu k).l y)) (fun j => by
    by_cases h : j = k
    · subst h; rw [upd_same]; exact hy
    · rw [upd_ne _ _ _ _ h]; exact he j)
  refine ⟨a, ha, stutter_rel rm hrel.1 hi hs, ?_⟩
  intro j
  by_cases hj : j = k
  · subst hj
    have hc := step_cpu (v := v) hi rfl
    have hpc : ((step prog c j v).cpu j).pc = (c.cpu j).pc + 1 := by rw [hc]; rfl
    have hep : ((step prog c j v).cpu j).l "ep" = (c.cpu j).l y := by
      rw [hc]; simp [execInstr, Expr.eval, upd_same]
    rw [hpc, hu', hep]
    refine ⟨fun h => absurd h (by simp), fun _ => ?_, fun h => absurd h (by rw [hw]; simp)⟩
    have := (hrel.2 j).1 hu
    rwa [upd_same] at this
  · rw [step_cpu_other prog c k j v hj]
    have := hrel.2 j
    rwa [upd_ne _ _ _ _ hj] at this

/-- The section's read of the level, computed on both sides. -/
theorem ei_step {c a : Sys n} {e : Fin n → Nat} {P : Sys n → Prop} (hP : ∀ (a : Sys n) (k : Fin n) (v : Nat), P a → P (step Whole3.prog a k v))
    (k : Fin n) (v : Nat)
    (hi : prog[(c.cpu k).pc]? =
      some (.assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep"))))
    (hA3 : Whole3.prog[phi (c.cpu k).pc]? =
      some (.assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep"))))
    (hφ : phi ((c.cpu k).pc + 1) = phi (c.cpu k).pc + 1)
    (hd : det (c.cpu k).pc = true) (hd' : det ((c.cpu k).pc + 1) = true)
    (hu' : undet ((c.cpu k).pc + 1) = false) (hw : lwScan ((c.cpu k).pc + 1) = false)
    (ha : P a) (hrel : Rel e c a) :
    ∃ a', P a' ∧ Rel e (step prog c k v) a' := by
  have hA : Whole3.prog[(a.cpu k).pc]? =
      some (.assign "ei" (.add (.mul (.var "eq") (.lit 4)) (.var "ep"))) := by
    rw [rel_pc rm hrel.1 k]; exact hA3
  have hep := (hrel.2 k).2.1 hd
  refine ⟨step Whole3.prog a k v, hP _ k v ha, ?_, ?_⟩
  · refine data_rel rm hrel.1 hi hA rfl (by simp) (by simp) (rel_g rm hrel.1) ?_ hφ
    show rm.locals (upd (c.cpu k).l "ei" ((c.cpu k).l "eq" * 4 + (c.cpu k).l "ep")) =
      rm.locals (upd (a.cpu k).l "ei" ((a.cpu k).l "eq" * 4 + (a.cpu k).l "ep"))
    rw [rm.locals_upd_kept (by decide), rm.locals_upd_kept (by decide), rel_locals rm hrel.1 k,
      rel_local rm hrel.1 k (x := "eq") (by decide), hep]
  · refine Level.step k hrel.2 (fun j hj => step_cpu_other prog c k j v hj)
      (fun j hj => step_cpu_other Whole3.prog a k j v hj) ?_
    have hpc : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by rw [step_cpu hi rfl]; rfl
    have h1 : ((step prog c k v).cpu k).l "ep" = (c.cpu k).l "ep" :=
      step_keeps_local prog c k v hi (by simp) (by simp [Instr.def?])
    have h2 : ((step Whole3.prog a k v).cpu k).l "ep" = (a.cpu k).l "ep" :=
      step_keeps_local Whole3.prog a k v hA (by simp) (by simp [Instr.def?])
    rw [hpc, hu', hd', h1, h2]
    exact ⟨fun h => absurd h (by simp), fun _ => hep, fun h => absurd h (by rw [hw]; simp)⟩

/-- The level's store: Whole3's, and then its store of `qof`, which
this program made at the section's start. -/
theorem qlv_step {c a : Sys n} {e : Fin n → Nat} {P : Sys n → Prop} (hP : ∀ (a : Sys n) (k : Fin n) (v : Nat), P a → P (step Whole3.prog a k v))
    (k : Fin n) (v : Nat)
    (hi : prog[(c.cpu k).pc]? = some (.store (Ref.at "qlv" (.var "et")) (.var "ep")))
    (hA3 : Whole3.prog[phi (c.cpu k).pc]? =
      some (.store (Ref.at "qlv" (.var "et")) (.var "ep")))
    (hB3 : Whole3.prog[phi (c.cpu k).pc + 1]? =
      some (.store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1))))
    (hφ : phi ((c.cpu k).pc + 1) = phi (c.cpu k).pc + 2)
    (hd : det (c.cpu k).pc = true) (hd' : det ((c.cpu k).pc + 1) = false)
    (hu' : undet ((c.cpu k).pc + 1) = false) (hw : lwScan ((c.cpu k).pc + 1) = false)
    (ha : P a) (hrel : Rel e c a) :
    ∃ a', P a' ∧ Rel e (step prog c k v) a' := by
  have hpa := rel_pc rm hrel.1 k
  have hA : Whole3.prog[(a.cpu k).pc]? =
      some (.store (Ref.at "qlv" (.var "et")) (.var "ep")) := by rw [hpa]; exact hA3
  have hB : Whole3.prog[(a.cpu k).pc + 1]? =
      some (.store (Ref.at "qof" (.var "et")) (.add (.var "eq") (.lit 1))) := by
    rw [hpa]; exact hB3
  have hep := (hrel.2 k).2.1 hd
  refine ⟨step Whole3.prog (step Whole3.prog a k v) k v,
    hP _ k v (hP _ k v ha), ?_, ?_⟩
  · refine data_skip_rel rm hrel.1 hi hA rfl (by simp) (by simp) ?_ (rel_locals rm hrel.1 k).symm
      hB rfl (by simp) (by simp) hφ
    show rm.store (c.g.set "qlv" ((c.cpu k).l "et") ((c.cpu k).l "ep")) =
      rm.store (a.g.set "qlv" ((a.cpu k).l "et") ((a.cpu k).l "ep"))
    rw [rm.store_set_kept (by decide), rm.store_set_kept (by decide), rel_g rm hrel.1,
      rel_local rm hrel.1 k (x := "et") (by decide), hep]
  · refine Level.step k hrel.2 (fun j hj => step_cpu_other prog c k j v hj)
      (fun j hj => by
        rw [step_cpu_other Whole3.prog _ k j v hj, step_cpu_other Whole3.prog a k j v hj]) ?_
    have hpc : ((step prog c k v).cpu k).pc = (c.cpu k).pc + 1 := by rw [step_cpu hi rfl]; rfl
    rw [hpc, hu', hd']
    exact ⟨fun h => absurd h (by simp), fun h => absurd h (by simp),
      fun h => absurd h (by rw [hw]; simp)⟩

/-- The pick's clear of `next`, which is 0 already (`NextInv`), is
answered by Whole3's choice of its limit, which takes this program's
limit cut to a level. -/
theorem slot_step {c a : Sys n} {e : Fin n → Nat} {P : Sys n → Prop} (hP : ∀ (a : Sys n) (k : Fin n) (v : Nat), P a → P (step Whole3.prog a k v))
    (k : Fin n) (v : Nat) (hp : (c.cpu k).pc = 176) (hn : (c.cpu k).l "next" = 0)
    (ha : P a) (hrel : Rel e c a) :
    ∃ a', P a' ∧ Rel e (step prog c k v) a' := by
  have hi : prog[(c.cpu k).pc]? = some (.assign "next" (.sym "THREAD_NONE" 0)) := by
    rw [hp, prog_eq]; rfl
  have hpa : (a.cpu k).pc = 137 := by rw [rel_pc rm hrel.1 k, hp]; rfl
  have hA : Whole3.prog[(a.cpu k).pc]? = some (.choose "lw" (.lit 4)) := by
    rw [hpa, Whole3.prog_eq]; rfl
  have hna : (a.cpu k).l "next" = 0 := by
    rw [rel_local rm hrel.1 k (x := "next") (by decide)]; exact hn
  have hg := rel_g rm hrel.1
  have hloc := rel_locals rm hrel.1 k
  have hcpu := fun j => rel_cpu rm hrel.1 j
  have hctx := fun t => rel_ctx rm hrel.1 t
  have hid := rel_id rm hrel.1 k
  refine ⟨step Whole3.prog a k (min ((c.cpu k).l "lw") 3),
    hP _ k (min ((c.cpu k).l "lw") 3) ha, ?_, ?_⟩
  · rw [step_plain hi rfl, step_plain hA rfl]
    refine Sys.ext' ?_ ?_ ?_
    · simpa [RMap.absS, RMap.projS, execInstr] using hg
    · funext j
      by_cases hj : j = k
      · subst hj
        refine Cpu.ext' ?_ ?_ ?_
        · simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, execInstr, upd_same, hp, hpa, rm]
          decide
        · simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, execInstr, upd_same]
          exact hid.symm
        · funext x
          have hx := congrFun hloc x
          by_cases hw : x = "lw"
          · subst hw
            simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, RMap.locals, execInstr, upd_same, rm,
              dropL]
          · by_cases hnx : x = "next"
            · subst hnx
              simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, RMap.locals, execInstr, upd_same, upd,
                Expr.eval, hna]
            · simp only [RMap.locals] at hx
              simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, RMap.locals, execInstr, upd_same, upd,
                hw, hnx, hx]
      · simpa [RMap.absS, RMap.projS, upd_ne _ _ _ _ hj] using hcpu j
    · exact funext hctx
  · refine Level.step k hrel.2 (fun j hj => step_cpu_other prog c k j v hj)
      (fun j hj => step_cpu_other Whole3.prog a k j _ hj) ?_
    have hpc : ((step prog c k v).cpu k).pc = 177 := by
      step_simp hp prog_eq with [progL]
      simp [upd_same]
    have hlwc : ((step prog c k v).cpu k).l "lw" = (c.cpu k).l "lw" :=
      step_keeps_local prog c k v hi (by simp) (by simp [Instr.def?])
    have hlwa : ((step Whole3.prog a k (min ((c.cpu k).l "lw") 3)).cpu k).l "lw" =
        min ((c.cpu k).l "lw") 3 := by
      rw [step_cpu hA rfl]
      have : min ((c.cpu k).l "lw") 3 < 4 := by omega
      simp [execInstr, Expr.eval, upd_same, this]
    rw [hpc, hlwc, hlwa]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl⟩

/-- The scan's test goes the same way in both programs: the levels
scanned are the same four, and inside them the two limits agree. -/
theorem test_step {c a : Sys n} {e : Fin n → Nat} {P : Sys n → Prop} (hP : ∀ (a : Sys n) (k : Fin n) (v : Nat), P a → P (step Whole3.prog a k v))
    (k : Fin n) (v : Nat) (hp : (c.cpu k).pc = 177)
    (ha : P a) (hrel : Rel e c a) :
    ∃ a', P a' ∧ Rel e (step prog c k v) a' := by
  have hi : prog[(c.cpu k).pc]? = some (.br (.and (.lt (.var "pp") (.lit 4))
      (.lt (.var "pp") (.add (.var "lw") (.lit 1)))) 186) := by
    rw [hp, prog_eq]; rfl
  have hpa : (a.cpu k).pc = 138 := by rw [rel_pc rm hrel.1 k, hp]; rfl
  have hA : Whole3.prog[(a.cpu k).pc]? = some (.br (.and (.lt (.var "pp") (.lit 4))
      (.lt (.var "pp") (.add (.var "lw") (.lit 1)))) 147) := by
    rw [hpa, Whole3.prog_eq]; rfl
  have hpp : (a.cpu k).l "pp" = (c.cpu k).l "pp" := rel_local rm hrel.1 k (x := "pp") (by decide)
  have hlw := (hrel.2 k).2.2 (by rw [hp]; decide)
  refine ⟨step Whole3.prog a k v, hP _ k v ha,
    br_rel rm hrel.1 hi hA ?_ (by rw [hp]; decide) (by decide), ?_⟩
  · simp only [Cond.eval, Expr.eval, hpp, hlw]
    by_cases h4 : (c.cpu k).l "pp" < 4
    · have : ((c.cpu k).l "pp" < (c.cpu k).l "lw" + 1) ↔
          ((c.cpu k).l "pp" < min ((c.cpu k).l "lw") 3 + 1) := by omega
      simp [h4, this]
    · simp [h4]
  · refine Level.step k hrel.2 (fun j hj => step_cpu_other prog c k j v hj)
      (fun j hj => step_cpu_other Whole3.prog a k j v hj) ?_
    have hlwc : ((step prog c k v).cpu k).l "lw" = (c.cpu k).l "lw" :=
      step_keeps_local prog c k v hi (by simp) (by simp [Instr.def?])
    have hlwa : ((step Whole3.prog a k v).cpu k).l "lw" = (a.cpu k).l "lw" :=
      step_keeps_local Whole3.prog a k v hA (by simp) (by simp [Instr.def?])
    have hpc : ((step prog c k v).cpu k).pc = 178 ∨ ((step prog c k v).cpu k).pc = 186 := by
      rw [step_cpu hi rfl]
      simp only [execInstr, hp]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [hlwc, hlwa]
    rcases hpc with e0 | e0 <;> rw [e0]
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hlw⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩

/-! ## The simulation -/

theorem special_cases : ∀ p ∈ special,
    p = 28 ∨ p = 231 ∨ (p = 34 ∨ p = 94 ∨ p = 246) ∨
    (p = 54 ∨ p = 59 ∨ p = 114 ∨ p = 119 ∨ p = 266 ∨ p = 271) ∨
    (p = 60 ∨ p = 120 ∨ p = 272) ∨ (p = 71 ∨ p = 131 ∨ p = 283) ∨ p = 176 ∨ p = 177 := by decide

/-- **One step of the loop is matched by the loop before it,
whatever levels are still to be computed**: the refinement in STEP
FORM. `P` is any property of the abstract side that a step of
Whole3's program keeps; for `P` "Whole3's program reaches it" this
is the induction step of `refines_all`, whose statement is
unchanged. Its hypotheses on the concrete state are the four side
invariants the closed theorem took from reachability (`SavedAt`,
`ScanInv`, a scan's base a level, and `NextInv` since Linear
PEB-726), so the theorem is of ANY state
that has them and is related, not only of a state the loop reaches
by itself.

What uses the step form (so that nobody takes it for dead weight):
the wake lists' half of the lists' safety with a lender beside the
loop (Linear PEB-1171), where a state of the joined system is not a
state the loop reaches alone and Whole3's wake-list invariant must
be carried through each step of the loop, a lender's step being
another case; and the pass's ranking with lenders (PEB-1165), which
reads that invariant across the same relation. -/
theorem refines_step {P : Sys n → Prop}
    (hP : ∀ (a : Sys n) (k : Fin n) (v : Nat), P a → P (step Whole3.prog a k v))
    {c : Sys n} (hsv : SavedAt c) (hsc : ScanInv c)
    (hbs : ∀ k, (c.cpu k).l "ebs" < RunQueue3.NPRIO) (hnx : NextInv c)
    (ih : ∀ e : Fin n → Nat, (∀ j, e j < 4) → ∃ a, P a ∧ Rel e c a) (k : Fin n) (v : Nat) :
    ∀ e : Fin n → Nat, (∀ j, e j < 4) → ∃ a, P a ∧ Rel e (step prog c k v) a := by
  intro e he
  by_cases bound : (c.cpu k).pc < 299
  · by_cases sp : special.contains (c.cpu k).pc = true
    · have hbs := hbs k
      rcases special_cases _ (by simpa using sp) with hp | hp | hp | hp | hp | hp | hp | hp
      · -- 28: the context prepared
        obtain ⟨a, ha, hrel⟩ := ih e he
        have hi : prog[(c.cpu k).pc]? = some (.ctxinit (.var "t") 232) := by
          rw [hp, prog_eq]; rfl
        have hA : Whole3.prog[(a.cpu k).pc]? = some (.ctxinit (.var "t") 193) := by
          rw [rel_pc rm hrel.1 k, hp, Whole3.prog_eq]; rfl
        refine ⟨step Whole3.prog a k v, hP _ k v ha,
          ctxinit_rel rm hrel.1 hi hA (by decide) (by decide) (by rw [hp]; decide),
          Level.step k hrel.2 (fun j hj => step_cpu_other prog c k j v hj)
            (fun j hj => step_cpu_other Whole3.prog a k j v hj) ?_⟩
        have hpc : ((step prog c k v).cpu k).pc = 29 := by
          step_simp hp prog_eq with [progL]
          simp [upd_same]
        rw [hpc]; simp [undet, det, lwScan]
      · -- 231: the switch
        obtain ⟨a, ha, hrel⟩ := ih e he
        have hi : prog[(c.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
          rw [hp, prog_eq]; rfl
        have hA : Whole3.prog[(a.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
          rw [rel_pc rm hrel.1 k, hp, Whole3.prog_eq]; rfl
        refine ⟨step Whole3.prog a k v, hP _ k v ha,
          switch_rel rm hrel.1 hi hA (by decide) (by decide) (by rw [hp]; decide),
          Level.step k hrel.2 (fun j hj => step_cpu_other prog c k j v hj)
            (fun j hj => step_cpu_other Whole3.prog a k j v hj) ?_⟩
        have hpc : ((step prog c k v).cpu k).pc = 0 ∨ ((step prog c k v).cpu k).pc = 232 := by
          step_simp hp prog_eq with [progL]
          simp only [upd_same, upd_apply]
          split
          · exact Or.inr rfl
          · exact hsv _
        rcases hpc with e0 | e0 <;> rw [e0] <;> simp [undet, det, lwScan]
      · -- the thread's assignment
        obtain ⟨a, ha, hrel⟩ := ih e he
        rcases hp with hp | hp | hp
        · exact site_step hP k v (x := "t") (by decide) (by rw [hp, prog_eq]; rfl)
            (by rw [hp, Whole3.prog_eq]; rfl) (by rw [hp, Whole3.prog_eq]; rfl)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) (he k) ha hrel
        · exact site_step hP k v (x := "wc") (by decide) (by rw [hp, prog_eq]; rfl)
            (by rw [hp, Whole3.prog_eq]; rfl) (by rw [hp, Whole3.prog_eq]; rfl)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) (he k) ha hrel
        · exact site_step hP k v (x := "p") (by decide) (by rw [hp, prog_eq]; rfl)
            (by rw [hp, Whole3.prog_eq]; rfl) (by rw [hp, Whole3.prog_eq]; rfl)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) (he k) ha hrel
      · -- the scan's ends
        have hsq : scanBody (c.cpu k).pc = true → (c.cpu k).l "esq" < 4 := fun hb => by
          have := hsc k hb
          simp only [RunQueue3.NPRIO] at hbs
          omega
        rcases hp with hp | hp | hp | hp | hp | hp
        · exact scan_end_step k v (y := "esq") (by rw [hp, prog_eq]; rfl) (by rw [hp]; decide)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) (hsq (by rw [hp]; decide)) ih e he
        · exact scan_end_step k v (y := "ebs") (by rw [hp, prog_eq]; rfl) (by rw [hp]; decide)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) hbs ih e he
        · exact scan_end_step k v (y := "esq") (by rw [hp, prog_eq]; rfl) (by rw [hp]; decide)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) (hsq (by rw [hp]; decide)) ih e he
        · exact scan_end_step k v (y := "ebs") (by rw [hp, prog_eq]; rfl) (by rw [hp]; decide)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) hbs ih e he
        · exact scan_end_step k v (y := "esq") (by rw [hp, prog_eq]; rfl) (by rw [hp]; decide)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) (hsq (by rw [hp]; decide)) ih e he
        · exact scan_end_step k v (y := "ebs") (by rw [hp, prog_eq]; rfl) (by rw [hp]; decide)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) hbs ih e he
      · -- the section's read of the level
        obtain ⟨a, ha, hrel⟩ := ih e he
        rcases hp with hp | hp | hp
        all_goals
          exact ei_step hP k v (by rw [hp, prog_eq]; rfl) (by rw [hp, Whole3.prog_eq]; rfl)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide)
            (by rw [hp]; decide) ha hrel
      · -- the level's store
        obtain ⟨a, ha, hrel⟩ := ih e he
        rcases hp with hp | hp | hp
        all_goals
          exact qlv_step hP k v (by rw [hp, prog_eq]; rfl) (by rw [hp, Whole3.prog_eq]; rfl)
            (by rw [hp, Whole3.prog_eq]; rfl) (by rw [hp]; decide) (by rw [hp]; decide)
            (by rw [hp]; decide) (by rw [hp]; decide) (by rw [hp]; decide) ha hrel
      · -- 176: the pick's clear of `next`
        obtain ⟨a, ha, hrel⟩ := ih e he
        exact slot_step hP k v hp (hnx k (by rw [hp]; decide)) ha hrel
      · -- 177: the scan's test
        obtain ⟨a, ha, hrel⟩ := ih e he
        exact test_step hP k v hp ha hrel
    · obtain ⟨a, ha, hrel⟩ := ih e he
      obtain ⟨ins, hi, ho⟩ := allPcs_get ordinary_tbl bound (by simpa using sp)
      obtain ⟨ins', hi', hw⟩ := allPcs_get lw_tbl bound (by simpa using sp)
      rw [hi] at hi'; cases hi'
      exact ord_step hP k v hi ho hw ha hrel
  · have endPC : prog[(c.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none endPC]; exact ih e he

/-- **Whole4 refines Whole3, whatever levels are still to be
computed.** For every assignment `e` of a level to each CPU, every
state this program reaches is related to a state Whole3's program
reaches in which a CPU whose level Whole3 has chosen and this program
has not yet computed has chosen `e`'s. -/
theorem refines_all {c : Sys n} (hr : Reach prog (init n) c) :
    ∀ e : Fin n → Nat, (∀ j, e j < 4) → ∃ a, Reach Whole3.prog (init n) a ∧ Rel e c a := by
  induction hr with
  | refl =>
    intro e _
    refine ⟨init n, Reach.refl, ?_, fun k => ?_⟩
    · refine Sys.ext' rfl ?_ ?_
      · funext i; simp [RMap.absS, RMap.projS, RMap.abs, RMap.proj, init, rm, phi]
      · funext t; simp [RMap.absS, RMap.projS, RMap.absT, RMap.projT, init, rm, phi]
    · simp [init, undet, det, lwScan]
  | @next c k v hr ih =>
    exact refines_step (P := fun a => Reach Whole3.prog (init n) a)
      (fun _ k v h => Reach.next k v h) (saved_reach hr) (scan_reach hr)
      (fun k => scan_base_lt hr k) (next_reach hr) ih k v

/-- **Whole4 refines Whole3.** Every state the running loop reaches
projects onto a state the loop before it reaches: the same lock
words, queues, wake lists, thread states and per-CPU words, the pcs
by `phi`. -/
theorem refines {c : Sys n} (hr : Reach prog (init n) c) :
    ∃ a, Reach Whole3.prog (init n) a ∧ rm.absS c = rm.projS a := by
  obtain ⟨a, ha, hrel⟩ := refines_all hr (fun _ => 0) (fun _ => by decide)
  exact ⟨a, ha, hrel.1⟩

/-- The step the switch makes, on both sides: for the theorems that
say where a switch lands. -/
theorem switch_refines {c a : Sys n} (he : rm.absS c = rm.projS a) (k : Fin n) (v : Nat)
    (hp : (c.cpu k).pc = 231) :
    rm.absS (step prog c k v) = rm.projS (step Whole3.prog a k v) := by
  have hi : prog[(c.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hp, prog_eq]; rfl
  have hA : Whole3.prog[(a.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [rel_pc rm he k, hp, Whole3.prog_eq]; rfl
  exact switch_rel rm he hi hA (by decide) (by decide) (by rw [hp]; decide)

/-! ## Reading across -/

/-- A kept word is the same word. -/
theorem word_eq {c a : Sys n} (he : rm.absS c = rm.projS a) (w : String)
    (hw : dropW.contains w = false) : a.g w = c.g w := by
  funext i; exact rel_word rm he (show (!dropW.contains w) = true by rw [hw]; rfl) i

/-- A kept local is the same local. -/
theorem local_eq {c a : Sys n} (he : rm.absS c = rm.projS a) (k : Fin n) (x : String)
    (hx : dropL.contains x = false) : (a.cpu k).l x = (c.cpu k).l x :=
  rel_local rm he k (show (!dropL.contains x) = true by rw [hx]; rfl)

theorem pc_eq {c a : Sys n} (he : rm.absS c = rm.projS a) (k : Fin n) :
    (a.cpu k).pc = phi (c.cpu k).pc := rel_pc rm he k

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4.refines_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refines_all

end Scheduler.Whole4
