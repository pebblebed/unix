-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import proc.proc_tree_frame
import proc.proc_tree_at

/-!
# proc/proc_tree_step.lean

The parentage tree's invariant on the program of proc/proc_tree.lean,
and the three kinds of step that are the same at every pc (HACKING.md,
recipe 13, with the guarded runs of model/Run.lean):

* `Inv.secStep`: a CPU inside a section takes the next instruction of
  its run, or at the run's end releases the lock;
* `Inv.out`: a CPU outside the sections steps and stays outside, by
  one of `Env`'s nine ways; a section another CPU is in is carried
  across by `frame`;
* `Inv.into`: a CPU that holds the lock jumps into a section's body,
  with the section's run from `Stable`.

`view` is a CPU's view by its pc and locals outside the sections;
`CpuOK` its facts about its own locals there; `LockInv` the adaptive
lock's specification, a compare-and-swap of the owner word and an
exchange back.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model Model.Run

variable {n : Nat}

/-! ## Where a CPU is -/

/-- Inside a section: its body or its release. -/
def secPc (pc : Nat) : Prop :=
  (32 ≤ pc ∧ pc ≤ 53) ∨ (65 ≤ pc ∧ pc ≤ 70) ∨ (111 ≤ pc ∧ pc ≤ 132) ∨ (144 ≤ pc ∧ pc ≤ 149) ∨
  (174 ≤ pc ∧ pc ≤ 179) ∨ (190 ≤ pc ∧ pc ≤ 195) ∨ (212 ≤ pc ∧ pc ≤ 288) ∨ (309 ≤ pc ∧ pc ≤ 349) ∨
  (365 ≤ pc ∧ pc ≤ 375)

/-- At a release. -/
def relPc (pc : Nat) : Prop :=
  pc = 53 ∨ pc = 70 ∨ pc = 132 ∨ pc = 149 ∨ pc = 179 ∨ pc = 195 ∨ pc = 288 ∨ pc = 349 ∨ pc = 375

instance : DecidablePred secPc := fun pc => by unfold secPc; infer_instance
instance : DecidablePred relPc := fun pc => by unfold relPc; infer_instance

theorem relPc_sec {pc : Nat} (h : relPc pc) : secPc pc := by
  unfold relPc at h; unfold secPc; omega

/-- Holding the lock: inside a section, or between the
compare-and-swap that took the lock and the jump into the body. -/
def holds (c : Cpu) : Prop :=
  secPc c.pc ∨
  (c.pc = 29 ∨ c.pc = 62 ∨ c.pc = 108 ∨ c.pc = 141 ∨ c.pc = 171 ∨ c.pc = 187 ∨ c.pc = 209 ∨
    c.pc = 306 ∨ c.pc = 362) ∨
  ((c.pc = 28 ∨ c.pc = 61 ∨ c.pc = 107 ∨ c.pc = 140 ∨ c.pc = 170 ∨ c.pc = 186 ∨ c.pc = 208 ∨
    c.pc = 305 ∨ c.pc = 361) ∧ c.l "old" = 0)

def lOn (pc : Nat) : Prop :=
  (24 ≤ pc ∧ pc ≤ 31) ∨ (57 ≤ pc ∧ pc ≤ 64) ∨ (103 ≤ pc ∧ pc ≤ 110) ∨ (136 ≤ pc ∧ pc ≤ 143) ∨
  (166 ≤ pc ∧ pc ≤ 173) ∨ (182 ≤ pc ∧ pc ≤ 189) ∨ (204 ≤ pc ∧ pc ≤ 211) ∨ (301 ≤ pc ∧ pc ≤ 308) ∨
  (357 ≤ pc ∧ pc ≤ 364)

def meOn (pc : Nat) : Prop :=
  pc = 25 ∨ pc = 58 ∨ pc = 104 ∨ pc = 137 ∨ pc = 167 ∨ pc = 183 ∨ pc = 205 ∨ pc = 302 ∨ pc = 358

def selfOn (pc : Nat) : Prop :=
  (26 ≤ pc ∧ pc ≤ 31) ∨ (59 ≤ pc ∧ pc ≤ 64) ∨ (105 ≤ pc ∧ pc ≤ 110) ∨ (138 ≤ pc ∧ pc ≤ 143) ∨
  (168 ≤ pc ∧ pc ≤ 173) ∨ (184 ≤ pc ∧ pc ≤ 189) ∨ (206 ≤ pc ∧ pc ≤ 211) ∨ (303 ≤ pc ∧ pc ≤ 308) ∨
  (359 ≤ pc ∧ pc ≤ 364)

/-- One CPU's part in the lock. -/
def LockCpu (g : Store) (c : Cpu) : Prop :=
  (lOn c.pc → c.l "l" = 1) ∧
  (meOn c.pc → c.l "me" = c.id) ∧
  (selfOn c.pc → c.l "self" = c.id + 1) ∧
  (1 ≤ c.pc → g "current" c.id = c.id + 1) ∧
  (holds c → g "owner" 1 = c.id + 1)

def LockInv (s : Sys n) : Prop := ∀ c, LockCpu s.g (s.cpu c)

/-- No two CPUs hold the lock: the owner word would name both. -/
theorem LockInv.mutex {s : Sys n} (h : LockInv s) (hid : ∀ c, (s.cpu c).id = c.val) {i j : Fin n}
    (hij : i ≠ j) (hi : holds (s.cpu i)) (hj : holds (s.cpu j)) : False := by
  have h1 := (h i).2.2.2.2 hi
  have h2 := (h j).2.2.2.2 hj
  have := hid i
  have := hid j
  exact hij (Fin.ext (by omega))

/-- A step that leaves the lock's two words alone. -/
theorem LockInv.frame {s : Sys n} (h : LockInv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (ho : g' "owner" 1 = s.g "owner" 1) (hc : ∀ i, g' "current" i = s.g "current" i)
    (hk : LockCpu g' c') : LockInv { s with g := g', cpu := upd s.cpu k c' } := by
  intro i
  by_cases hik : i = k
  · subst hik; simpa using hk
  · simp only [upd_apply, hik, ite_false]
    obtain ⟨a, b, c, d, e⟩ := h i
    exact ⟨a, b, c, fun hh => by rw [hc]; exact d hh, fun hh => by rw [ho]; exact e hh⟩

/-- A step that writes the owner word while no other CPU holds the
lock: the take and the release. -/
theorem LockInv.setOwner {s : Sys n} (h : LockInv s) (k : Fin n) (v : Nat) (c' : Cpu)
    (hno : ∀ j, j ≠ k → ¬ holds (s.cpu j)) (hk : LockCpu (s.g.set "owner" 1 v) c') :
    LockInv { s with g := s.g.set "owner" 1 v, cpu := upd s.cpu k c' } := by
  intro i
  by_cases hik : i = k
  · subst hik; simpa using hk
  · simp only [upd_apply, hik, ite_false]
    obtain ⟨a, b, c, d, -⟩ := h i
    exact ⟨a, b, c, fun hh => by simpa [Store.set_def] using d hh, fun hh => absurd hh (hno i hik)⟩

/-- A CPU's first instruction: it names its thread. -/
theorem LockInv.setCurrent {s : Sys n} (h : LockInv s) (hid : ∀ c, (s.cpu c).id = c.val)
    (k : Fin n) (c' : Cpu)
    (hk : LockCpu (s.g.set "current" (s.cpu k).id ((s.cpu k).id + 1)) c') :
    LockInv { s with g := s.g.set "current" (s.cpu k).id ((s.cpu k).id + 1), cpu := upd s.cpu k c' } := by
  intro i
  by_cases hik : i = k
  · subst hik; simpa using hk
  · simp only [upd_apply, hik, ite_false]
    obtain ⟨a, b, c, d, e⟩ := h i
    have hne : (s.cpu i).id ≠ (s.cpu k).id := by
      have := hid i; have := hid k
      intro e; exact hik (Fin.ext (by omega))
    exact ⟨a, b, c, fun hh => by simpa [Store.set_def, hne] using d hh,
      fun hh => by simpa [Store.set_def] using e hh⟩

/-! ## A CPU's view and its facts, outside the sections -/

/-- What a CPU holds that memory does not say, by where it is. Inside
a section this is not read: a section's result names the view its CPU
has after the release. -/
def view (c : Cpu) : View :=
  { owes := if (54 ≤ c.pc ∧ c.pc ≤ 70) ∨ (133 ≤ c.pc ∧ c.pc ≤ 149) ∨ (180 ≤ c.pc ∧ c.pc ≤ 195)
            then c.l "p" else 0,
    hand := if (c.pc = 18 ∧ c.l "old" = 0) ∨ (20 ≤ c.pc ∧ c.pc ≤ 53) ∨ (c.pc = 97 ∧ c.l "old" = 0) ∨
               (99 ≤ c.pc ∧ c.pc ≤ 132) then c.l "np"
            else if 289 ≤ c.pc ∧ c.pc ≤ 292 then (if c.l "parent" = 0 then c.l "p" else 0)
            else if c.pc = 350 ∨ c.pc = 351 then c.l "z" else 0,
    thand := if (c.pc = 11 ∧ c.l "old" = 0) ∨ (13 ≤ c.pc ∧ c.pc ≤ 70) ∨ c.pc = 73 ∨
                (c.pc = 90 ∧ c.l "old" = 0) ∨ (92 ≤ c.pc ∧ c.pc ≤ 149) ∨ c.pc = 152 ∨
                (c.pc = 160 ∧ c.l "old" = 0) ∨ (162 ≤ c.pc ∧ c.pc ≤ 195) then c.l "nth"
             else if c.pc = 290 then c.l "th" else 0,
    tdead := if c.pc = 289 then c.l "th" else 0,
    run := if (c.pc = 80 ∧ c.l "old" = 1) ∨ c.pc = 81 ∨ c.pc = 82 then c.l "a"
           else if 289 ≤ c.pc ∧ c.pc ≤ 295 then 0 else c.l "th",
    grp := if 289 ≤ c.pc ∧ c.pc ≤ 295 then 0 else c.l "grp",
    gk := !decide ((c.pc = 80 ∧ c.l "old" = 1) ∨ c.pc = 81),
    boot := decide (c.id = 0 ∧ (c.l "bt" = 0 ∨ (6 ≤ c.pc ∧ c.pc ≤ 53))) }

/-- Every CPU's view. -/
def views (s : Sys n) : Fin n → View := fun c => view (s.cpu c)

theorem views_upd (s : Sys n) (k : Fin n) (c' : Cpu) (g' : Store) :
    views { s with g := g', cpu := upd s.cpu k c' } = upd (views s) k (view c') := by
  funext c; by_cases hc : c = k
  · subst hc; simp [views]
  · simp [views, upd_apply, hc]

theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b b' : β) :
    upd (upd f a b) a b' = upd f a b' := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

theorem upd_id {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

/-- A CPU's facts about its own locals, outside the sections. -/
def CpuOK (c : Cpu) : Prop :=
  ((6 ≤ c.pc ∧ c.pc ≤ 31) → c.id = 0) ∧
  ((7 ≤ c.pc ∧ c.pc ≤ 31) → c.l "bt" = 1) ∧
  ((8 ≤ c.pc ∧ c.pc ≤ 31) → c.l "parent" = 0) ∧
  ((15 ≤ c.pc ∧ c.pc ≤ 31 ∨ 54 ≤ c.pc ∧ c.pc ≤ 64 ∨ c.pc = 73 ∨ 94 ≤ c.pc ∧ c.pc ≤ 110 ∨
    133 ≤ c.pc ∧ c.pc ≤ 143 ∨ c.pc = 152 ∨ 164 ≤ c.pc ∧ c.pc ≤ 173 ∨ 180 ≤ c.pc ∧ c.pc ≤ 189) →
    c.l "nth" ≠ 0) ∧
  ((c.pc = 16 ∨ c.pc = 95) → c.l "np" < Table.NPROC) ∧
  ((17 ≤ c.pc ∧ c.pc ≤ 31 ∨ 96 ≤ c.pc ∧ c.pc ≤ 110) → c.l "np" ≤ Table.NPROC) ∧
  ((22 ≤ c.pc ∧ c.pc ≤ 31 ∨ 101 ≤ c.pc ∧ c.pc ≤ 110) → c.l "np" ≠ 0) ∧
  ((23 ≤ c.pc ∧ c.pc ≤ 31 ∨ 102 ≤ c.pc ∧ c.pc ≤ 110) → c.l "p" = c.l "np") ∧
  ((54 ≤ c.pc ∧ c.pc ≤ 64 ∨ 133 ≤ c.pc ∧ c.pc ≤ 143) → c.l "p" ≠ 0) ∧
  ((56 ≤ c.pc ∧ c.pc ≤ 64 ∨ 135 ≤ c.pc ∧ c.pc ≤ 143 ∨ 181 ≤ c.pc ∧ c.pc ≤ 189) →
    c.l "tj" = c.l "nth") ∧
  (c.pc = 79 → c.l "a" ≠ 0) ∧
  (((85 ≤ c.pc ∧ c.pc ≤ 295 ∨ 297 ≤ c.pc ∧ c.pc ≤ 375) ∧ ¬ secPc c.pc) → c.l "th" ≠ 0) ∧
  ((87 ≤ c.pc ∧ c.pc ≤ 110) → c.l "parent" = c.l "grp") ∧
  ((165 ≤ c.pc ∧ c.pc ≤ 173 ∨ 180 ≤ c.pc ∧ c.pc ≤ 189 ∨ 201 ≤ c.pc ∧ c.pc ≤ 211 ∨
    299 ≤ c.pc ∧ c.pc ≤ 308) → c.l "p" = c.l "grp") ∧
  ((202 ≤ c.pc ∧ c.pc ≤ 211) → c.l "parent" = c.l "grp") ∧
  ((203 ≤ c.pc ∧ c.pc ≤ 211) → c.l "tj" = c.l "th") ∧
  ((289 ≤ c.pc ∧ c.pc ≤ 292) → c.l "parent" = 0 → c.l "p" ≠ 0) ∧
  (c.pc = 292 → c.l "parent" = 0) ∧
  (c.pc = 295 → c.l "grp" = 0) ∧
  (c.pc = 351 → c.l "z" ≠ 0) ∧
  ((c.pc = 9 ∨ c.pc = 88 ∨ c.pc = 158) → c.l "nth" < NTHR) ∧
  ((10 ≤ c.pc ∧ c.pc ≤ 31 ∨ 54 ≤ c.pc ∧ c.pc ≤ 64 ∨ c.pc = 73 ∨ 89 ≤ c.pc ∧ c.pc ≤ 110 ∨
    133 ≤ c.pc ∧ c.pc ≤ 143 ∨ c.pc = 152 ∨ 159 ≤ c.pc ∧ c.pc ≤ 173 ∨ 180 ≤ c.pc ∧ c.pc ≤ 189) →
    c.l "nth" ≤ NTHR)

theorem CpuOK_sec {c : Cpu} (h : secPc c.pc) : CpuOK c := by
  unfold secPc at h
  unfold CpuOK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro hh <;>
    first
    | omega
    | exact absurd (show secPc c.pc by unfold secPc; exact h) hh.2

/-! ## The invariant -/

/-- A CPU after its release: the next pc, and the exchange's result
in the local nothing reads. -/
def afterRel (c : Cpu) (w : Nat) : Cpu := { c with pc := c.pc + 1, l := upd c.l "_" w }

/-- What a section's run ends with: at its release, everything in
order under the view its CPU has after it. -/
def Post (V : Fin n → View) (k : Fin n) (s1 : Store × Cpu) : Prop :=
  relPc s1.2.pc ∧ s1.2.id = k.val ∧ s1.2.l "l" = 1 ∧
    ∀ w, CpuOK (afterRel s1.2 w) ∧ Stable s1.1 (upd V k (view (afterRel s1.2 w)))

/-- A bound on the run of a section: the table's walk, a parent's
children, a group's threads (no more than there are thread records,
`ThandOK.rng`). -/
def BODY_MAX : Nat := 60 + 30 * Table.NPROC + 8 * Table.NPROC * Table.NPROC + 8 * NTHR

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  lock  : LockInv s
  cpus  : ∀ c, CpuOK (s.cpu c)
  /-- A CPU inside a section reaches its release alone, with everything
  in order there. -/
  run   : ∀ k, secPc (s.cpu k).pc →
            ∃ m, m ≤ BODY_MAX ∧ Wp prog (G (views s) k) m (s.g, s.cpu k) (Post (views s) k)
  /-- With no CPU inside a section, everything is in order now. -/
  quiet : (∀ k, ¬ secPc (s.cpu k).pc) → Stable s.g (views s)

/-! ## What does not read a CPU's own view -/

theorem G_self (V : Fin n → View) (k : Fin n) (w : View) : G (upd V k w) k = G V k := by
  funext g c ins
  have hk : ∀ j, j ≠ k → upd V k w j = V j := fun j hj => upd_ne _ _ _ _ hj
  have e1 : ∀ i, GU (upd V k w) k g i = GU V k g i := fun i => by
    unfold GU
    apply propext
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨a, b, fun j hj => by rw [← hk j hj]; exact d j hj⟩
    · rintro ⟨a, b, d⟩; exact ⟨a, b, fun j hj => by rw [hk j hj]; exact d j hj⟩
  have e2 : ∀ i, GT (upd V k w) k g i = GT V k g i := fun i => by
    unfold GT
    apply propext
    constructor
    · rintro ⟨a, b, d, e⟩; exact ⟨a, b, d, fun j hj => by rw [← hk j hj]; exact e j hj⟩
    · rintro ⟨a, b, d, e⟩; exact ⟨a, b, d, fun j hj => by rw [hk j hj]; exact e j hj⟩
  unfold G
  cases ins <;> simp only [e1, e2]

theorem Post_self (V : Fin n → View) (k : Fin n) (w : View) : Post (upd V k w) k = Post V k := by
  funext s1; simp only [Post, upd_upd]

/-- A section's result past another CPU's step. -/
theorem Post.env {V V' : Fin n → View} {k j : Fin n} {g1 g1' : Store} {c1 : Cpu}
    (h : Post V k (g1, c1)) (he : Env j g1 V g1' V') (hj : j ≠ k) : Post V' k (g1', c1) :=
  ⟨h.1, h.2.1, h.2.2.1, fun w => ⟨(h.2.2.2 w).1, (h.2.2.2 w).2.env (he.upd hj _)⟩⟩

/-! ## The program's text, checked -/

/-- Where an instruction can go next. -/
def nextPcs (ins : Instr) (pc : Nat) : List Nat :=
  match ins with
  | .br _ t => [pc + 1, t]
  | .jmp t => [t]
  | _ => [pc + 1]

theorem execInstr_pc (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.pc ∈ nextPcs ins c.pc := by
  cases ins <;> simp [execInstr, nextPcs]
  case br cond t => by_cases h : cond.eval c = true <;> simp [h]

theorem execInstr_id (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    (execInstr g c v ins).2.id = c.id := by
  cases ins <;> simp [execInstr]

/-- No instruction of a section's body leaves the sections, and every
release is the lock's exchange. -/
def textCheck : Bool :=
  (List.range 377).all fun pc =>
    if relPc pc then
      prog[pc]? == some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0))
    else if secPc pc then
      match prog[pc]? with
      | some ins => (nextPcs ins pc).all fun t => decide (secPc t)
      | none => false
    else true

set_option maxRecDepth 100001 in
theorem textCheck_ok : textCheck = true := by decide +kernel

theorem rel_text {pc : Nat} (h : relPc pc) :
    prog[pc]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by
  have hlt : pc < 377 := by unfold relPc at h; omega
  have h1 := List.all_eq_true.1 textCheck_ok pc (List.mem_range.2 hlt)
  simp only [h, ite_true] at h1
  exact eq_of_beq h1

theorem body_next {pc : Nat} {ins : Instr} (hs : secPc pc) (hr : ¬ relPc pc)
    (hi : prog[pc]? = some ins) : ∀ t, t ∈ nextPcs ins pc → secPc t := by
  have hlt : pc < 377 := by unfold secPc at hs; omega
  have h1 := List.all_eq_true.1 textCheck_ok pc (List.mem_range.2 hlt)
  simp only [hr, hs, ite_false, ite_true, hi] at h1
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.1 h1 t ht)

/-- A guarded instruction leaves the lock's words. -/
theorem G_lock {V : Fin n → View} {k : Fin n} {g : Store} {c : Cpu} {ins : Instr}
    (h : G V k g c ins) (x : String) (hx : x = "owner" ∨ x = "current") (i : Nat) :
    (execInstr g c 0 ins).1 x i = g x i := by
  obtain ⟨hs, -⟩ := h
  cases ins <;> simp [secOK] at hs <;> simp only [execInstr]
  case store r e =>
    have hne : x ≠ r.name := by
      rintro rfl; rcases hx with hx | hx <;> (rw [hx] at hs; revert hs; decide)
    simp [hne]
  case xchg y r e =>
    have hne : x ≠ r.name := by
      rintro rfl
      rcases hx with hx | hx <;> (rw [hx] at hs; simp at hs)
    simp [hne]

/-- The release is not a guarded instruction: a run ends there. -/
theorem G_rel {V : Fin n → View} {k : Fin n} {g : Store} {c : Cpu} :
    ¬ G V k g c (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by
  rintro ⟨hs, -⟩
  revert hs; decide

/-! ## Three kinds of step -/

theorem sec_holds {c : Cpu} (h : secPc c.pc) : holds c := Or.inl h

theorem Same.other (g : Store) {w : String} (hw : treeWord w = false) (i v : Nat) :
    Same g (g.set w i v) := by
  intro x j hx
  have : x ≠ w := by rintro rfl; rw [hw] at hx; cases hx
  simp [this]

theorem Same.rfl' (g : Store) : Same g g := fun _ _ _ => rfl

/-- A CPU inside a section: the next instruction of its run, or the
release at its end. -/
theorem Inv.secStep {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) (hsec : secPc (s.cpu k).pc) :
    Inv (step prog s k v) := by
  obtain ⟨m, hmB, hw⟩ := h.run k hsec
  have hothers : ∀ j, j ≠ k → ¬ holds (s.cpu j) :=
    fun j hj hbj => h.lock.mutex h.ids hj hbj (sec_holds hsec)
  have hlk := h.lock k
  have hpc1 : 1 ≤ (s.cpu k).pc := by unfold secPc at hsec; omega
  cases m with
  | zero =>
    -- the release
    obtain ⟨hrel, hid, hl, hpost⟩ : Post (views s) k (s.g, s.cpu k) := hw
    dsimp only at hrel hid hl hpost
    have hi := rel_text hrel
    have hstep : step prog s k v =
        { s with g := s.g.set "owner" 1 0, cpu := upd s.cpu k (afterRel (s.cpu k) (s.g "owner" 1)) } := by
      simp [step, hi, execInstr, Expr.eval, Ref.eval, Ref.at, hl, afterRel]
    rw [hstep]
    have hpc' : ¬ secPc (afterRel (s.cpu k) (s.g "owner" 1)).pc := by
      unfold relPc at hrel; unfold secPc; simp only [afterRel]; omega
    obtain ⟨hok, hst⟩ := hpost (s.g "owner" 1)
    refine ⟨fun c => ?_, ?_, fun c => ?_, fun j hbj => ?_, fun _ => ?_⟩
    · by_cases hc : c = k
      · subst hc; simpa [afterRel] using h.ids c
      · simpa [upd_apply, hc] using h.ids c
    · refine h.lock.setOwner k 0 _ hothers ?_
      refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun _ => ?_, fun hh => ?_⟩
      · unfold relPc at hrel; unfold lOn at hh; simp only [afterRel] at hh; omega
      · unfold relPc at hrel; unfold meOn at hh; simp only [afterRel] at hh; omega
      · unfold relPc at hrel; unfold selfOn at hh; simp only [afterRel] at hh; omega
      · simpa [afterRel] using hlk.2.2.2.1 hpc1
      · exfalso
        unfold relPc at hrel; unfold holds secPc at hh; simp only [afterRel] at hh; omega
    · by_cases hc : c = k
      · subst hc; simpa using hok
      · simpa [upd_apply, hc] using h.cpus c
    · by_cases hj : j = k
      · subst hj; simp only [upd_same] at hbj; exact absurd hbj hpc'
      · simp only [upd_apply, hj, ite_false] at hbj
        exact absurd (sec_holds hbj) (hothers j hj)
    · rw [views_upd]
      exact hst.env (k := k) (.other (Same.other _ (by decide) _ _))
  | succ m =>
    obtain ⟨ins, hi, hg, hstep, hw'⟩ := hw.step v
    have hnr : ¬ relPc (s.cpu k).pc := fun hr => by
      rw [rel_text hr] at hi
      cases hi; exact G_rel hg
    rw [hstep]
    have hsec' : secPc (execInstr s.g (s.cpu k) 0 ins).2.pc :=
      body_next hsec hnr hi _ (execInstr_pc _ _ _ _)
    have hid' := execInstr_id s.g (s.cpu k) 0 ins
    refine ⟨fun c => ?_, ?_, fun c => ?_, fun j hbj => ?_, fun hq => ?_⟩
    · by_cases hc : c = k
      · subst hc; simpa [hid'] using h.ids c
      · simpa [upd_apply, hc] using h.ids c
    · refine h.lock.frame k _ _ (G_lock hg "owner" (Or.inl rfl) 1)
        (fun i => G_lock hg "current" (Or.inr rfl) i) ?_
      refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun _ => ?_, fun _ => ?_⟩
      · unfold secPc at hsec'; unfold lOn at hh; omega
      · unfold secPc at hsec'; unfold meOn at hh; omega
      · unfold secPc at hsec'; unfold selfOn at hh; omega
      · rw [G_lock hg "current" (Or.inr rfl), hid']; exact hlk.2.2.2.1 hpc1
      · rw [G_lock hg "owner" (Or.inl rfl), hid']; exact hlk.2.2.2.2 (sec_holds hsec)
    · by_cases hc : c = k
      · subst hc; simpa using CpuOK_sec hsec'
      · simpa [upd_apply, hc] using h.cpus c
    · by_cases hj : j = k
      · subst hj
        simp only [upd_same]
        rw [views_upd, G_self, Post_self]
        exact ⟨m, by omega, hw'⟩
      · simp only [upd_apply, hj, ite_false] at hbj
        exact absurd (sec_holds hbj) (hothers j hj)
    · have := hq k
      simp only [upd_same] at this
      exact absurd hsec' this

/-- A CPU outside the sections steps and stays outside. -/
theorem Inv.out {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hns : ¬ secPc (s.cpu k).pc) (hns' : ¬ secPc c'.pc) (hid : c'.id = (s.cpu k).id)
    (hok : CpuOK c') (hlock : LockInv { s with g := g', cpu := upd s.cpu k c' })
    (henv : Env k s.g (views s) g' (upd (views s) k (view c'))) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  refine ⟨fun c => ?_, hlock, fun c => ?_, fun j hbj => ?_, fun hq => ?_⟩
  · by_cases hc : c = k
    · subst hc; simpa [hid] using h.ids c
    · simpa [upd_apply, hc] using h.ids c
  · by_cases hc : c = k
    · subst hc; simpa using hok
    · simpa [upd_apply, hc] using h.cpus c
  · by_cases hj : j = k
    · subst hj; simp only [upd_same] at hbj; exact absurd hbj hns'
    · simp only [upd_apply, hj, ite_false] at hbj ⊢
      obtain ⟨m, hmB, hw⟩ := h.run j hbj
      rw [views_upd]
      refine ⟨m, hmB, Wp.mono ?_ (frame (fun e => hj e.symm) henv hw)⟩
      rintro ⟨g1', c1⟩ ⟨g1, he1, hp1⟩
      exact hp1.env he1 (fun e => hj e.symm)
  · rw [views_upd]
    refine (h.quiet fun j => ?_).env henv
    by_cases hj : j = k
    · subst hj; exact hns
    · have := hq j; simpa [upd_apply, hj] using this

/-- A step outside that changes no word the invariant reads and no
view. -/
theorem Env.same {s : Sys n} {k : Fin n} {g' : Store} {c' : Cpu} (hs : Same s.g g')
    (hv : view c' = view (s.cpu k)) :
    Env k s.g (views s) g' (Model.upd (views s) k (view c')) := by
  have : Model.upd (views s) k (view c') = views s := by rw [hv]; exact upd_id _ _
  rw [this]; exact .other hs

/-- A CPU that holds the lock jumps into a section's body. -/
theorem Inv.into {s : Sys n} (h : Inv s) (k : Fin n) (c' : Cpu)
    (hh : holds (s.cpu k)) (hns : ¬ secPc (s.cpu k).pc) (hsec' : secPc c'.pc)
    (hid : c'.id = (s.cpu k).id)
    (hlock : LockInv { s with cpu := upd s.cpu k c' })
    (hrun : Stable s.g (views s) →
      ∃ m, m ≤ BODY_MAX ∧ Wp prog (G (views s) k) m (s.g, c') (Post (views s) k)) :
    Inv { s with cpu := upd s.cpu k c' } := by
  have hothers : ∀ j, j ≠ k → ¬ secPc (s.cpu j).pc :=
    fun j hj hbj => h.lock.mutex h.ids hj (sec_holds hbj) hh
  refine ⟨fun c => ?_, hlock, fun c => ?_, fun j hbj => ?_, fun hq => ?_⟩
  · by_cases hc : c = k
    · subst hc; simpa [hid] using h.ids c
    · simpa [upd_apply, hc] using h.ids c
  · by_cases hc : c = k
    · subst hc; simpa using CpuOK_sec hsec'
    · simpa [upd_apply, hc] using h.cpus c
  · by_cases hj : j = k
    · subst hj
      simp only [upd_same]
      rw [views_upd, G_self, Post_self]
      exact hrun (h.quiet fun i => by
        by_cases hi : i = j
        · subst hi; exact hns
        · exact hothers i hi)
    · simp only [upd_apply, hj, ite_false] at hbj
      exact absurd hbj (hothers j hj)
  · have := hq k
    simp only [upd_same] at this
    exact absurd hsec' this

end Proc.Tree
