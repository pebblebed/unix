-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem

/-!
# model/Seq.lean

Sequential code, reasoned about as the statement it was written as.

A module whose functions run start to finish under one lock (HACKING.md,
recipe 13) has nothing to say about a pc in the middle of them: what it
proves is a function from the state at entry to the state at exit. This
module gives such a proof its own form, on the structured `Stmt` of
model/Lang.lean rather than on the flat program, and the theorem that
carries it to the flat program the rest of the tree is proved against.

* `Exec B id s g l g' l' m`: the statement `s`, run alone from memory
  `g` and locals `l` on the CPU whose index is `id`, ends in `g'` and
  `l'` after `m` instructions of its flat form. Big-step, for the
  fragment with no choice, no read-modify-write, no switch and no
  early return: assignments, plain loads and stores, `ite`, `while`,
  labels, primitives, and `call`, `ghost` and `block` as their bodies.
* `B : Bounds` names the arrays and their sizes. A load or a store of
  `a[i]` runs only when `i` is below `a`'s bound, so a run that exists
  is a run in which no index left its array: memory safety is part of
  termination, not a second theorem.
* `wp`: the weakest precondition of a loop-free statement, a function
  that `simp` computes; `wp_sound` gives the run, of at most `s.size`
  instructions.
* `Tr N P s Q`: from every state of `P` the statement runs, in at
  most `N` instructions, to a state of `Q`. `Tr.wp`, `Tr.seq`,
  `Tr.ite`, `Tr.while` (an invariant and a variant) and the wrappers
  compose such triples along the statement's own structure, so a
  function with many branches is proved a phase at a time and a
  statement inlined in five places is proved once.
* `Exec.flat`: wherever `compileAt s base r` sits in a program
  (`Emb`), the flat program's own steps (`frun`: `execInstr` at each
  pc, refusing an index out of bounds) take the CPU from `base` to the
  statement's end with the same memory and locals, in the same number
  of steps. `fstep_step`: such a step is model/Sem.lean's `step` of
  that CPU. So a triple is a theorem about the program that is
  compiled, numbered and printed, and its `N` is a section bound.

Nothing here knows about other CPUs. That a statement's run is not
disturbed by them is the lock's business and the module's that takes
it (vm/kva_region_inv.lean's `Wp.congr` is the argument for a core
lock).
-/

set_option warningAsError true

namespace Model
namespace Seq

abbrev Loc := String → Nat

/-- The arrays a module names, each with its size; a name with none is
a scalar or a word the module does not bound. The size may be read
from the locals (a caller's buffer of `n` bytes is bounded by the
parameter `n`, which the module's text must then never assign). -/
abbrev Bounds := String → Loc → Option Nat

/-- Index `i` is inside array `name`, the locals being `l`. -/
def inB (B : Bounds) (name : String) (l : Loc) (i : Nat) : Prop :=
  match B name l with
  | none => True
  | some b => i < b

instance (B : Bounds) (name : String) (l : Loc) (i : Nat) : Decidable (inB B name l i) := by
  unfold inB; split <;> infer_instance

/-! ## Evaluation does not read the pc -/

theorem eval_pc (e : Expr) (p q id : Nat) (l : Loc) :
    e.eval ⟨p, id, l⟩ = e.eval ⟨q, id, l⟩ := by
  induction e <;> simp [Expr.eval, *]

theorem ref_pc (r : Ref) (p q id : Nat) (l : Loc) :
    r.eval ⟨p, id, l⟩ = r.eval ⟨q, id, l⟩ := by
  unfold Ref.eval; split
  · rfl
  · exact eval_pc _ p q id l

theorem cond_pc (b : Cond) (p q id : Nat) (l : Loc) :
    b.eval ⟨p, id, l⟩ = b.eval ⟨q, id, l⟩ := by
  induction b <;> simp [Cond.eval, eval_pc _ p q id l, *]

/-! ## The flat program, one CPU alone -/

/-- An instruction of the sequential fragment, its index in bounds. -/
def okInstr (B : Bounds) (c : Cpu) : Instr → Bool
  | .assign _ _ | .br _ _ | .jmp _ | .label _ | .prim _ => true
  | .load _ r | .store r _ => decide (inB B r.name c.l (r.eval c))
  | _ => false

/-- One step of the flat program by a CPU alone; none off the end, at
an instruction outside the fragment, or at an index out of bounds. -/
def fstep (B : Bounds) (prog : List Instr) (g : Store) (c : Cpu) : Option (Store × Cpu) :=
  match prog[c.pc]? with
  | some ins => if okInstr B c ins then some (execInstr g c 0 ins) else none
  | none => none

/-- Exactly `m` such steps. -/
def frun (B : Bounds) (prog : List Instr) : Nat → Store → Cpu → Option (Store × Cpu)
  | 0, g, c => some (g, c)
  | m + 1, g, c =>
    match fstep B prog g c with
    | some r => frun B prog m r.1 r.2
    | none => none

theorem frun_add {B : Bounds} {prog : List Instr} :
    ∀ {m m' : Nat} {g : Store} {c : Cpu} {g1 : Store} {c1 : Cpu} {r : Store × Cpu},
      frun B prog m g c = some (g1, c1) → frun B prog m' g1 c1 = some r →
      frun B prog (m + m') g c = some r
  | 0, m', g, c, g1, c1, r, h, h' => by
    simp only [frun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using h'
  | m + 1, m', g, c, g1, c1, r, h, h' => by
    have e : m + 1 + m' = (m + m') + 1 := by omega
    rw [e]
    unfold frun at h ⊢
    cases hs : fstep B prog g c with
    | none => simp [hs] at h
    | some r1 =>
      simp only [hs] at h ⊢
      exact frun_add h h'

/-- A step of the fragment is the system's step of that CPU. -/
theorem fstep_step {B : Bounds} {prog : List Instr} {n : Nat} {s : Sys n} {k : Fin n}
    {r : Store × Cpu} (h : fstep B prog s.g (s.cpu k) = some r) (v : Nat) :
    step prog s k v = { s with g := r.1, cpu := upd s.cpu k r.2 } := by
  unfold fstep at h
  cases hi : prog[(s.cpu k).pc]? with
  | none => simp [hi] at h
  | some ins =>
    simp only [hi] at h
    by_cases hs : okInstr B (s.cpu k) ins = true
    · simp only [hs, ite_true, Option.some.injEq] at h
      subst h
      cases ins <;> simp [okInstr] at hs <;> simp [step, hi, execInstr]
    · simp [hs] at h

/-- A step of the fragment leaves the CPU's index alone. -/
theorem fstep_id {B : Bounds} {prog : List Instr} {g : Store} {c : Cpu} {r : Store × Cpu}
    (h : fstep B prog g c = some r) : r.2.id = c.id := by
  unfold fstep at h
  cases hi : prog[c.pc]? with
  | none => simp [hi] at h
  | some ins =>
    simp only [hi] at h
    by_cases hs : okInstr B c ins = true
    · simp only [hs, ite_true, Option.some.injEq] at h
      subst h
      cases ins <;> simp [okInstr] at hs <;> simp [execInstr]
    · simp [hs] at h

theorem frun_one {B : Bounds} {prog : List Instr} {g : Store} {c : Cpu} {ins : Instr}
    (hi : prog[c.pc]? = some ins) (hok : okInstr B c ins = true) :
    frun B prog 1 g c = some (execInstr g c 0 ins) := by
  simp [frun, fstep, hi, hok]

/-! ## The statement, run alone -/

/-- `s` runs from `(g, l)` to `(g', l')` in `m` instructions of its
flat form, every index in bounds. -/
inductive Exec (B : Bounds) (id : Nat) : Stmt → Store → Loc → Store → Loc → Nat → Prop
  | skip {g l} : Exec B id .skip g l g l 0
  | seq {a b g l g1 l1 g2 l2 m1 m2} :
      Exec B id a g l g1 l1 m1 → Exec B id b g1 l1 g2 l2 m2 →
      Exec B id (.seq a b) g l g2 l2 (m1 + m2)
  | assign {x e g l} : Exec B id (.assign x e) g l g (upd l x (e.eval ⟨0, id, l⟩)) 1
  | load {x r g l} : inB B r.name l (r.eval ⟨0, id, l⟩) →
      Exec B id (.load x r) g l g (upd l x (g r.name (r.eval ⟨0, id, l⟩))) 1
  | store {r e g l} : inB B r.name l (r.eval ⟨0, id, l⟩) →
      Exec B id (.store r e) g l (g.set r.name (r.eval ⟨0, id, l⟩) (e.eval ⟨0, id, l⟩)) l 1
  | iteT {c t e g l g' l' m} : c.eval ⟨0, id, l⟩ = true → Exec B id t g l g' l' m →
      Exec B id (.ite c t e) g l g' l' (1 + m + 1)
  | iteF {c t e g l g' l' m} : c.eval ⟨0, id, l⟩ = false → Exec B id e g l g' l' m →
      Exec B id (.ite c t e) g l g' l' (1 + m)
  | whileT {c body g l g1 l1 g2 l2 m1 m2} : c.eval ⟨0, id, l⟩ = true →
      Exec B id body g l g1 l1 m1 → Exec B id (.while c body) g1 l1 g2 l2 m2 →
      Exec B id (.while c body) g l g2 l2 (1 + m1 + 1 + m2)
  | whileF {c body g l} : c.eval ⟨0, id, l⟩ = false → Exec B id (.while c body) g l g l 1
  | label {n g l} : Exec B id (.label n) g l g l 1
  | prim {n g l} : Exec B id (.prim n) g l g l 1
  | call {t body g l g' l' m} : Exec B id body g l g' l' m → Exec B id (.call t body) g l g' l' m
  | ghost {body g l g' l' m} : Exec B id body g l g' l' m → Exec B id (.ghost body) g l g' l' m
  | block {body g l g' l' m} : Exec B id body g l g' l' m → Exec B id (.block body) g l g' l' m

/-! ## Where a statement's code sits in a program -/

/-- `code` is the program's instructions from `base`. -/
def Emb (prog : List Instr) (base : Nat) (code : List Instr) : Prop :=
  ∀ i, i < code.length → prog[base + i]? = code[i]?

theorem Emb.left {prog : List Instr} {base : Nat} {xs ys : List Instr}
    (h : Emb prog base (xs ++ ys)) : Emb prog base xs := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem Emb.right {prog : List Instr} {base : Nat} {xs ys : List Instr}
    (h : Emb prog base (xs ++ ys)) : Emb prog (base + xs.length) ys := by
  intro i hi
  have := h (xs.length + i) (by simp; omega)
  rw [Nat.add_assoc, this, List.getElem?_append_right (by omega)]
  simp

theorem Emb.head {prog : List Instr} {base : Nat} {x : Instr} {xs : List Instr}
    (h : Emb prog base (x :: xs)) : prog[base]? = some x := by
  simpa using h 0 (by simp)

theorem Emb.tail {prog : List Instr} {base : Nat} {x : Instr} {xs : List Instr}
    (h : Emb prog base (x :: xs)) : Emb prog (base + 1) xs := by
  intro i hi
  have := h (i + 1) (by simp; omega)
  rw [Nat.add_assoc, Nat.add_comm 1 i, this]
  simp

/-- A program holds itself. -/
theorem Emb.self (prog : List Instr) : Emb prog 0 prog := by
  intro i _; simp

theorem compileAt_ite (c : Cond) (t e : Stmt) (base r : Nat) :
    compileAt (.ite c t e) base r =
      .br c (base + 1 + (compileAt t (base + 1) r).length + 1) ::
        (compileAt t (base + 1) r ++
          .jmp (base + 1 + (compileAt t (base + 1) r).length + 1 +
                (compileAt e (base + 1 + (compileAt t (base + 1) r).length + 1) r).length) ::
            compileAt e (base + 1 + (compileAt t (base + 1) r).length + 1) r) := by
  simp [compileAt]

theorem compileAt_while (c : Cond) (body : Stmt) (base r : Nat) :
    compileAt (.«while» c body) base r =
      .br c (base + 1 + (compileAt body (base + 1) r).length + 1) ::
        (compileAt body (base + 1) r ++ [.jmp base]) := by
  simp [compileAt]

/-! ## The run is the flat program's -/

theorem Exec.flat {B : Bounds} {id : Nat} {prog : List Instr} {s : Stmt} {g : Store} {l : Loc}
    {g' : Store} {l' : Loc} {m : Nat} (h : Exec B id s g l g' l' m) :
    ∀ (base r pcE : Nat), Emb prog base (compileAt s base r) →
      pcE = base + (compileAt s base r).length →
      frun B prog m g ⟨base, id, l⟩ = some (g', ⟨pcE, id, l'⟩) := by
  induction h with
  | skip =>
    intro base r pcE _ hpc
    simp [compileAt] at hpc
    simp [frun, hpc]
  | seq _ _ iha ihb =>
    intro base r pcE hE hpc
    simp only [compileAt, List.length_append] at hE hpc
    exact frun_add (iha base r _ hE.left rfl) (ihb _ r pcE hE.right (by omega))
  | assign =>
    intro base r pcE hE hpc
    simp only [compileAt, List.length_cons, List.length_nil] at hE hpc
    rw [frun_one (c := ⟨base, id, _⟩) hE.head rfl]
    simp [execInstr, hpc, eval_pc _ base 0]
  | load hb =>
    intro base r pcE hE hpc
    simp only [compileAt, List.length_cons, List.length_nil] at hE hpc
    rw [frun_one (c := ⟨base, id, _⟩) hE.head (by simpa [okInstr, ref_pc _ base 0] using hb)]
    simp [execInstr, hpc, ref_pc _ base 0]
  | store hb =>
    intro base r pcE hE hpc
    simp only [compileAt, List.length_cons, List.length_nil] at hE hpc
    rw [frun_one (c := ⟨base, id, _⟩) hE.head (by simpa [okInstr, ref_pc _ base 0] using hb)]
    simp [execInstr, hpc, ref_pc _ base 0, eval_pc _ base 0]
  | @iteT c t e g0 l0 g1 l1 m0 hc _ ih =>
    intro base r pcE hE hpc
    rw [compileAt_ite] at hE hpc
    simp only [List.length_cons, List.length_append] at hpc
    have hbr := frun_one (B := B) (g := g0) (c := ⟨base, id, l0⟩) hE.head rfl
    simp only [execInstr, cond_pc _ base 0, hc, ite_true] at hbr
    have hjm := frun_one (B := B) (g := g1) (c := ⟨base + 1 + _, id, l1⟩) hE.tail.right.head rfl
    simp only [execInstr] at hjm
    refine frun_add (frun_add hbr (ih (base + 1) r _ hE.tail.left rfl)) ?_
    rw [hjm]; simp only [Option.some.injEq, Prod.mk.injEq, true_and, Cpu.mk.injEq, and_true]; omega
  | @iteF c t e g0 l0 g1 l1 m0 hc _ ih =>
    intro base r pcE hE hpc
    rw [compileAt_ite] at hE hpc
    simp only [List.length_cons, List.length_append] at hpc
    have hbr := frun_one (B := B) (g := g0) (c := ⟨base, id, l0⟩) hE.head rfl
    simp only [execInstr, cond_pc _ base 0, hc, Bool.false_eq_true, ite_false] at hbr
    exact frun_add hbr (ih _ r pcE hE.tail.right.tail (by omega))
  | @whileT c body g0 l0 g1 l1 g2 l2 m1 m2 hc _ _ ihb ihw =>
    intro base r pcE hE hpc
    have hE' := hE
    rw [compileAt_while] at hE
    have hbr := frun_one (B := B) (g := g0) (c := ⟨base, id, l0⟩) hE.head rfl
    simp only [execInstr, cond_pc _ base 0, hc, ite_true] at hbr
    have hjm := frun_one (B := B) (g := g1) (c := ⟨base + 1 + _, id, l1⟩) hE.tail.right.head rfl
    simp only [execInstr] at hjm
    exact frun_add (frun_add (frun_add hbr (ihb (base + 1) r _ hE.tail.left rfl)) hjm)
      (ihw base r pcE hE' hpc)
  | @whileF c body g0 l0 hc =>
    intro base r pcE hE hpc
    rw [compileAt_while] at hE hpc
    simp only [List.length_cons, List.length_append, List.length_nil] at hpc
    have hbr := frun_one (B := B) (g := g0) (c := ⟨base, id, l0⟩) hE.head rfl
    simp only [execInstr, cond_pc _ base 0, hc, Bool.false_eq_true, ite_false] at hbr
    rw [hbr]; simp only [Option.some.injEq, Prod.mk.injEq, true_and, Cpu.mk.injEq, and_true]
    omega
  | label =>
    intro base r pcE hE hpc
    simp only [compileAt, List.length_cons, List.length_nil] at hE hpc
    rw [frun_one (c := ⟨base, id, _⟩) hE.head rfl]
    simp [execInstr, hpc]
  | prim =>
    intro base r pcE hE hpc
    simp only [compileAt, List.length_cons, List.length_nil] at hE hpc
    rw [frun_one (c := ⟨base, id, _⟩) hE.head rfl]
    simp [execInstr, hpc]
  | call _ ih =>
    intro base r pcE hE hpc
    exact ih base r pcE (by simpa [compileAt] using hE) (by simpa [compileAt] using hpc)
  | ghost _ ih =>
    intro base r pcE hE hpc
    exact ih base r pcE (by simpa [compileAt] using hE) (by simpa [compileAt] using hpc)
  | block _ ih =>
    intro base r pcE hE hpc
    exact ih base _ pcE (by simpa [compileAt] using hE) (by simpa [compileAt] using hpc)

/-! ## Weakest preconditions and triples -/

/-- The weakest precondition of a loop-free statement of the fragment;
`False` of anything else, so that a proof by `wp` is a proof that the
statement is in the fragment. -/
def wp (B : Bounds) (id : Nat) : Stmt → (Store → Loc → Prop) → Store → Loc → Prop
  | .skip, Q, g, l => Q g l
  | .seq a b, Q, g, l => wp B id a (fun g1 l1 => wp B id b Q g1 l1) g l
  | .assign x e, Q, g, l => Q g (upd l x (e.eval ⟨0, id, l⟩))
  | .load x r, Q, g, l =>
      inB B r.name l (r.eval ⟨0, id, l⟩) ∧ Q g (upd l x (g r.name (r.eval ⟨0, id, l⟩)))
  | .store r e, Q, g, l =>
      inB B r.name l (r.eval ⟨0, id, l⟩) ∧
        Q (g.set r.name (r.eval ⟨0, id, l⟩) (e.eval ⟨0, id, l⟩)) l
  | .ite c t e, Q, g, l =>
      (c.eval ⟨0, id, l⟩ = true → wp B id t Q g l) ∧
        (c.eval ⟨0, id, l⟩ = false → wp B id e Q g l)
  | .label _, Q, g, l => Q g l
  | .prim _, Q, g, l => Q g l
  | .call _ b, Q, g, l => wp B id b Q g l
  | .ghost b, Q, g, l => wp B id b Q g l
  | .block b, Q, g, l => wp B id b Q g l
  | _, _, _, _ => False

theorem wp_sound {B : Bounds} {id : Nat} :
    ∀ (s : Stmt) (Q : Store → Loc → Prop) (g : Store) (l : Loc), wp B id s Q g l →
      ∃ g' l' m, Exec B id s g l g' l' m ∧ m ≤ s.size ∧ Q g' l' := by
  intro s
  induction s with
  | skip => intro Q g l h; exact ⟨g, l, 0, .skip, Nat.le_refl _, h⟩
  | seq a b iha ihb =>
    intro Q g l h
    obtain ⟨g1, l1, m1, e1, hm1, h1⟩ := iha _ g l h
    obtain ⟨g2, l2, m2, e2, hm2, h2⟩ := ihb Q g1 l1 h1
    exact ⟨g2, l2, m1 + m2, .seq e1 e2, by simp only [Stmt.size]; omega, h2⟩
  | assign x e => intro Q g l h; exact ⟨_, _, 1, .assign, Nat.le_refl _, h⟩
  | load x r => intro Q g l h; exact ⟨_, _, 1, .load h.1, Nat.le_refl _, h.2⟩
  | store r e => intro Q g l h; exact ⟨_, _, 1, .store h.1, Nat.le_refl _, h.2⟩
  | ite c t e iht ihe =>
    intro Q g l h
    cases hc : c.eval ⟨0, id, l⟩ with
    | true =>
      obtain ⟨g', l', m, ex, hm, hq⟩ := iht Q g l (h.1 hc)
      exact ⟨g', l', 1 + m + 1, .iteT hc ex, by simp only [Stmt.size]; omega, hq⟩
    | false =>
      obtain ⟨g', l', m, ex, hm, hq⟩ := ihe Q g l (h.2 hc)
      exact ⟨g', l', 1 + m, .iteF hc ex, by simp only [Stmt.size]; omega, hq⟩
  | label n => intro Q g l h; exact ⟨_, _, 1, .label, Nat.le_refl _, h⟩
  | prim n => intro Q g l h; exact ⟨_, _, 1, .prim, Nat.le_refl _, h⟩
  | call t b ih =>
    intro Q g l h
    obtain ⟨g', l', m, ex, hm, hq⟩ := ih Q g l h
    exact ⟨g', l', m, .call ex, hm, hq⟩
  | ghost b ih =>
    intro Q g l h
    obtain ⟨g', l', m, ex, hm, hq⟩ := ih Q g l h
    exact ⟨g', l', m, .ghost ex, hm, hq⟩
  | block b ih =>
    intro Q g l h
    obtain ⟨g', l', m, ex, hm, hq⟩ := ih Q g l h
    exact ⟨g', l', m, .block ex, hm, hq⟩
  | _ => intro Q g l h; exact h.elim

/-- From every state of `P`, `s` runs in at most `N` instructions,
every index in bounds, to a state of `Q`. -/
def Tr (B : Bounds) (id : Nat) (N : Nat) (P : Store → Loc → Prop) (s : Stmt)
    (Q : Store → Loc → Prop) : Prop :=
  ∀ g l, P g l → ∃ g' l' m, Exec B id s g l g' l' m ∧ m ≤ N ∧ Q g' l'

variable {B : Bounds} {id : Nat}

theorem Tr.wp {P Q : Store → Loc → Prop} {s : Stmt} (h : ∀ g l, P g l → wp B id s Q g l) :
    Tr B id s.size P s Q :=
  fun g l hp => wp_sound s Q g l (h g l hp)

theorem Tr.conseq {N N' : Nat} {P P' Q Q' : Store → Loc → Prop} {s : Stmt}
    (h : Tr B id N P s Q) (hN : N ≤ N') (hP : ∀ g l, P' g l → P g l)
    (hQ : ∀ g l, Q g l → Q' g l) : Tr B id N' P' s Q' := by
  intro g l hp
  obtain ⟨g', l', m, ex, hm, hq⟩ := h g l (hP g l hp)
  exact ⟨g', l', m, ex, by omega, hQ _ _ hq⟩

theorem Tr.seq {N1 N2 : Nat} {P R Q : Store → Loc → Prop} {a b : Stmt}
    (h1 : Tr B id N1 P a R) (h2 : Tr B id N2 R b Q) : Tr B id (N1 + N2) P (.seq a b) Q := by
  intro g l hp
  obtain ⟨g1, l1, m1, e1, hm1, h1'⟩ := h1 g l hp
  obtain ⟨g2, l2, m2, e2, hm2, h2'⟩ := h2 g1 l1 h1'
  exact ⟨g2, l2, m1 + m2, .seq e1 e2, by omega, h2'⟩

theorem Tr.ite {N : Nat} {P Q : Store → Loc → Prop} {c : Cond} {t e : Stmt}
    (ht : Tr B id N (fun g l => P g l ∧ c.eval ⟨0, id, l⟩ = true) t Q)
    (he : Tr B id N (fun g l => P g l ∧ c.eval ⟨0, id, l⟩ = false) e Q) :
    Tr B id (N + 2) P (.ite c t e) Q := by
  intro g l hp
  cases hc : c.eval ⟨0, id, l⟩ with
  | true =>
    obtain ⟨g', l', m, ex, hm, hq⟩ := ht g l ⟨hp, hc⟩
    exact ⟨g', l', 1 + m + 1, .iteT hc ex, by omega, hq⟩
  | false =>
    obtain ⟨g', l', m, ex, hm, hq⟩ := he g l ⟨hp, hc⟩
    exact ⟨g', l', 1 + m, .iteF hc ex, by omega, hq⟩

/-- A loop, by an invariant `I` and a variant `V` that each pass
lowers: at most `V` passes of at most `Nb` instructions each, with
the test before each and the jump after, and the last test. -/
theorem Tr.while {Nb : Nat} {I : Store → Loc → Prop} {V : Store → Loc → Nat} {c : Cond}
    {body : Stmt}
    (hb : ∀ v, Tr B id Nb (fun g l => I g l ∧ c.eval ⟨0, id, l⟩ = true ∧ V g l = v) body
                  (fun g l => I g l ∧ V g l < v)) :
    ∀ V0, Tr B id ((Nb + 2) * V0 + 1) (fun g l => I g l ∧ V g l ≤ V0) (.«while» c body)
            (fun g l => I g l ∧ c.eval ⟨0, id, l⟩ = false) := by
  intro V0
  induction V0 with
  | zero =>
    intro g l ⟨hi, hv⟩
    cases hc : c.eval ⟨0, id, l⟩ with
    | false => exact ⟨g, l, 1, .whileF hc, by omega, hi, hc⟩
    | true =>
      obtain ⟨_, _, _, _, _, _, hlt⟩ := hb (V g l) g l ⟨hi, hc, rfl⟩
      omega
  | succ V0 ih =>
    intro g l ⟨hi, hv⟩
    cases hc : c.eval ⟨0, id, l⟩ with
    | false => exact ⟨g, l, 1, .whileF hc, by omega, hi, hc⟩
    | true =>
      obtain ⟨g1, l1, m1, e1, hm1, hi1, hlt⟩ := hb (V g l) g l ⟨hi, hc, rfl⟩
      obtain ⟨g2, l2, m2, e2, hm2, hq⟩ := ih g1 l1 ⟨hi1, by omega⟩
      refine ⟨g2, l2, 1 + m1 + 1 + m2, .whileT hc e1 e2, ?_, hq⟩
      have : (Nb + 2) * (V0 + 1) = (Nb + 2) * V0 + (Nb + 2) := Nat.mul_succ _ _
      omega

theorem Tr.call {N : Nat} {P Q : Store → Loc → Prop} {t : String} {s : Stmt}
    (h : Tr B id N P s Q) : Tr B id N P (.call t s) Q := by
  intro g l hp
  obtain ⟨g', l', m, ex, hm, hq⟩ := h g l hp
  exact ⟨g', l', m, .call ex, hm, hq⟩

theorem Tr.block {N : Nat} {P Q : Store → Loc → Prop} {s : Stmt}
    (h : Tr B id N P s Q) : Tr B id N P (.block s) Q := by
  intro g l hp
  obtain ⟨g', l', m, ex, hm, hq⟩ := h g l hp
  exact ⟨g', l', m, .block ex, hm, hq⟩

theorem Tr.mono {N N' : Nat} {P Q : Store → Loc → Prop} {s : Stmt}
    (h : Tr B id N P s Q) (hN : N ≤ N') : Tr B id N' P s Q :=
  h.conseq hN (fun _ _ hp => hp) (fun _ _ hq => hq)

theorem Tr.pre {N : Nat} {P P' Q : Store → Loc → Prop} {s : Stmt}
    (h : Tr B id N P s Q) (hP : ∀ g l, P' g l → P g l) : Tr B id N P' s Q :=
  h.conseq (Nat.le_refl _) hP (fun _ _ hq => hq)

theorem Tr.post {N : Nat} {P Q Q' : Store → Loc → Prop} {s : Stmt}
    (h : Tr B id N P s Q) (hQ : ∀ g l, Q g l → Q' g l) : Tr B id N P s Q' :=
  h.conseq (Nat.le_refl _) (fun _ _ hp => hp) hQ

theorem Tr.skip {P : Store → Loc → Prop} : Tr B id 0 P .skip P :=
  fun g l hp => ⟨g, l, 0, .skip, Nat.le_refl _, hp⟩

/-- A branch whose test the precondition decides. -/
theorem Tr.ite_true {N : Nat} {P Q : Store → Loc → Prop} {c : Cond} {t e : Stmt}
    (hc : ∀ g l, P g l → c.eval ⟨0, id, l⟩ = true) (ht : Tr B id N P t Q) :
    Tr B id (N + 2) P (.ite c t e) Q := by
  intro g l hp
  obtain ⟨g', l', m, ex, hm, hq⟩ := ht g l hp
  exact ⟨g', l', 1 + m + 1, .iteT (hc g l hp) ex, by omega, hq⟩

theorem Tr.ite_false {N : Nat} {P Q : Store → Loc → Prop} {c : Cond} {t e : Stmt}
    (hc : ∀ g l, P g l → c.eval ⟨0, id, l⟩ = false) (he : Tr B id N P e Q) :
    Tr B id (N + 2) P (.ite c t e) Q := by
  intro g l hp
  obtain ⟨g', l', m, ex, hm, hq⟩ := he g l hp
  exact ⟨g', l', 1 + m, .iteF (hc g l hp) ex, by omega, hq⟩

/-- A triple, read of the flat program: wherever the statement's code
sits, the CPU at its first instruction with `P` runs alone, in at most
`N` steps and with every index in bounds, to its end with `Q`. -/
theorem Tr.flat {N : Nat} {P Q : Store → Loc → Prop} {s : Stmt} {prog : List Instr}
    (h : Tr B id N P s Q) (base r : Nat) (hE : Emb prog base (compileAt s base r))
    (g : Store) (l : Loc) (hp : P g l) :
    ∃ g' l' m, m ≤ N ∧
      frun B prog m g ⟨base, id, l⟩ =
        some (g', ⟨base + (compileAt s base r).length, id, l'⟩) ∧ Q g' l' := by
  obtain ⟨g', l', m, ex, hm, hq⟩ := h g l hp
  exact ⟨g', l', m, hm, ex.flat base r _ hE rfl, hq⟩

end Seq
end Model
