-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Frame

/-!
# model/Clause.lean

A per-pc invariant as data, and the one lemma that carries its
clauses over a step (HACKING.md, "Slow step theorems": the clauses
carried).

A step theorem over a per-pc invariant of N clauses proved, at each pc,
all N clauses of the new record from all N of the old: a second a pc at
N = 140 (the first descriptor table's), whatever the instruction, though
a dozen clauses are in force at a pc and one or two change. Which
clauses a step cannot change is in the text of the invariant and of the
instruction, so it is read off them:

* `Fm`: a positive formula of tests of the pc (`pc`: a decidable
  predicate of a number) and tests of locals (`loc`: a predicate of
  the CPU with the locals it reads, and the proof that it reads no
  more). `Fm.eval t c` is the proposition; a role written as a
  disjunction of ranges and local tests is `eval` of its formula by
  `rfl`. `t` is a parameter for roles that have one (a table, a
  lock);
* `Fm.may q`, `Fm.must p`: the formula can hold at pc `q`; it holds
  at pc `p` whatever the locals. `Fm.imp p q x`: the formula at `q`,
  after a step from `p` that assigns `x`, gives the formula at `p`
  before it. All three are Bools of numerals, for the kernel;
* `Cl`: a clause, `ante.eval → fact`, with the locals and the
  shared words the fact reads. `Cl.ok p q x w`: out of force at
  `q`, or in force at `p` too with nothing it reads written, `x`
  being the local the step assigns and `w` the word it stores to.
  `AllCl.carry`: the clauses that pass are carried; the ones
  excepted (`ex`, by index) are what is left to prove (`Obls`, a
  conjunction of `OblAt`);
* `HE`: an entry of a list of what a CPU holds, `if cond then v
  else []` or the reverse; `flat` is the list. `HE.ok`: the entry
  is the same list after the step; `flat_split` and `hrest_keep`:
  a count in the list is the excepted entries' (`hsum`) and the
  others' (`hrest`), and the others' is what it was, so a step
  that drops one reference argues one entry.

A module gives its invariant's clauses as a list of `Cl` and proves
once that the list is its structure (files/fdg_data.lean, generated
from files/fdg.lean's text by files/fdg_regen.py; model/clause_gen.py
reads the text). A pc's proof is then `by decide +kernel` of
`carryOK` and the excepted clauses (`carry_loc`, `carry_glob`,
`held_via`, at the end of this file); an instruction with none
excepted, writing no word, needs no proof of its own.
-/

namespace Model

/-- The local a step assigns, or the word it stores to, is not among
`rd`. -/
def notIn (x : Option String) (rd : List String) : Bool :=
  match x with
  | none => true
  | some y => !rd.contains y

theorem notIn_frame {x : Option String} {rd : List String} (h : notIn x rd = true)
    {α : Type} {l l' : String → α} (hl : ∀ y, x ≠ some y → l' y = l y) :
    ∀ y ∈ rd, l' y = l y := by
  intro y hy
  apply hl
  intro e
  subst e
  simp [notIn] at h
  exact h hy

/-- A positive formula of tests of the pc and tests of locals. -/
inductive Fm where
  | pc (r : Nat → Prop) (d : DecidablePred r)
  | loc (rd : List String) (f : Nat → Cpu → Prop)
      (fr : ∀ (t : Nat) (c c' : Cpu), (∀ y ∈ rd, c'.l y = c.l y) → c'.id = c.id →
        (f t c' ↔ f t c))
  | and (a b : Fm)
  | or (a b : Fm)

namespace Fm

/-- The proposition a formula is, of a CPU and a parameter. -/
def eval (t : Nat) (c : Cpu) : Fm → Prop
  | .pc r _ => r c.pc
  | .loc _ f _ => f t c
  | .and a b => a.eval t c ∧ b.eval t c
  | .or a b => a.eval t c ∨ b.eval t c

/-- The formula can hold at pc `q`. -/
def may (q : Nat) : Fm → Bool
  | .pc r d => @decide (r q) (d q)
  | .loc .. => true
  | .and a b => a.may q && b.may q
  | .or a b => a.may q || b.may q

/-- The formula holds at pc `p`, whatever the locals. -/
def must (p : Nat) : Fm → Bool
  | .pc r d => @decide (r p) (d p)
  | .loc .. => false
  | .and a b => a.must p && b.must p
  | .or a b => a.must p || b.must p

/-- The formula's parts each pass: a test of locals reads nothing
written, a part that can hold at `q` and need not at `p` passes by
its own parts. -/
def core (p q : Nat) (x : Option String) : Fm → Bool
  | .pc _ _ => false
  | .loc rd _ _ => notIn x rd
  | .and a b => (!a.may q || a.must p || a.core p q x) && (!b.may q || b.must p || b.core p q x)
  | .or a b => (!a.may q || a.must p || a.core p q x) && (!b.may q || b.must p || b.core p q x)

/-- The formula at `q`, after a step from `p` that assigns `x`,
gives the formula at `p` before the step. -/
def imp (p q : Nat) (x : Option String) (f : Fm) : Bool :=
  !f.may q || f.must p || f.core p q x

theorem may_sound {t : Nat} {c : Cpu} {f : Fm} (h : f.eval t c) : f.may c.pc = true := by
  induction f with
  | pc r d => exact @decide_eq_true _ (d c.pc) h
  | loc => rfl
  | and a b iha ihb => simp only [may, Bool.and_eq_true]; exact ⟨iha h.1, ihb h.2⟩
  | or a b iha ihb =>
    simp only [may, Bool.or_eq_true]
    exact h.elim (fun h => Or.inl (iha h)) (fun h => Or.inr (ihb h))

theorem must_sound {t : Nat} {c : Cpu} {f : Fm} (h : f.must c.pc = true) : f.eval t c := by
  induction f with
  | pc r d => exact @of_decide_eq_true _ (d c.pc) h
  | loc => exact absurd h (by simp [must])
  | and a b iha ihb =>
    simp only [must, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | or a b iha ihb =>
    simp only [must, Bool.or_eq_true] at h
    exact h.elim (fun h => Or.inl (iha h)) (fun h => Or.inr (ihb h))

theorem imp_sound {t : Nat} {c c' : Cpu} {x : Option String} {f : Fm}
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (h : f.imp c.pc c'.pc x = true) (he : f.eval t c') : f.eval t c := by
  induction f with
  | pc r d =>
    simp only [imp, may, must, core, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact absurd (@decide_eq_true _ (d c'.pc) he) (by simp [h])
    · exact @of_decide_eq_true _ (d c.pc) h
  | loc rd f fr =>
    simp only [imp, may, must, core, Bool.not_true, Bool.false_or] at h
    exact (fr t c c' (notIn_frame h hl) hid).1 he
  | and a b iha ihb =>
    simp only [imp, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | h) | h
    · exact absurd (may_sound he) (by simp [h])
    · exact must_sound h
    · simp only [core, Bool.and_eq_true] at h
      exact ⟨iha (by simpa [imp] using h.1) he.1, ihb (by simpa [imp] using h.2) he.2⟩
  | or a b iha ihb =>
    simp only [imp, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | h) | h
    · exact absurd (may_sound he) (by simp [h])
    · exact must_sound h
    · simp only [core, Bool.and_eq_true] at h
      exact he.elim (fun he => Or.inl (iha (by simpa [imp] using h.1) he))
        (fun he => Or.inr (ihb (by simpa [imp] using h.2) he))

/-- Both ways: the formula is the same proposition before and
after. -/
theorem same_sound {t : Nat} {c c' : Cpu} {x : Option String} {f : Fm}
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (h : f.imp c.pc c'.pc x = true) (h' : f.imp c'.pc c.pc x = true) :
    f.eval t c' ↔ f.eval t c :=
  ⟨imp_sound hl hid h, imp_sound (fun y hy => (hl y hy).symm) hid.symm h'⟩

end Fm

/-- A clause of a per-pc invariant: `ante.eval 0 c → fact g c`, with
the locals (`rd`) and the shared words (`rw`) the fact reads. -/
structure Cl where
  ante : Fm
  rd : List String
  rw : List String
  fact : Store → Cpu → Prop
  fr : ∀ (g g' : Store) (c c' : Cpu), (∀ w ∈ rw, g' w = g w) → (∀ y ∈ rd, c'.l y = c.l y) →
    c'.id = c.id → fact g c → fact g' c'

/-- The clause, of a store and a CPU. -/
def Cl.holds (g : Store) (c : Cpu) (cl : Cl) : Prop := cl.ante.eval 0 c → cl.fact g c

/-- The clause is out of force at `q`, or was in force at `p` and
the step from `p` assigns no local and stores to no word it
reads. -/
def Cl.ok (p q : Nat) (x w : Option String) (cl : Cl) : Bool :=
  !cl.ante.may q || (cl.ante.imp p q x && notIn x cl.rd && notIn w cl.rw)

theorem Cl.ok_sound {g g' : Store} {c c' : Cpu} {x w : Option String} {cl : Cl}
    (hg : ∀ u, w ≠ some u → g' u = g u)
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (h : cl.ok c.pc c'.pc x w = true) (hc : cl.holds g c) : cl.holds g' c' := by
  intro ha
  simp only [Cl.ok, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd (Fm.may_sound ha) (by simp [h])
  · exact cl.fr g g' c c' (notIn_frame h3 hg) (notIn_frame h2 hl) hid
      (hc (Fm.imp_sound hl hid h1 ha))

/-- Every clause of a list. -/
def AllCl (g : Store) (c : Cpu) : List Cl → Prop
  | [] => True
  | cl :: r => cl.holds g c ∧ AllCl g c r

/-- Every clause from index `i` on passes, but those excepted. -/
def carryOK (p q : Nat) (x w : Option String) (ex : List Nat) : Nat → List Cl → Bool
  | _, [] => true
  | i, cl :: r => (ex.contains i || cl.ok p q x w) && carryOK p q x w ex (i + 1) r

/-- The clause at index `i`, of a store and a CPU: what is left to
prove of a clause excepted. A module states it once a clause in the
clause's own words (`OblAt g c L 7 = (range → fact)`, by `rfl`). -/
def OblAt (g : Store) (c : Cpu) (L : List Cl) (i : Nat) : Prop :=
  match L[i]? with
  | some cl => cl.holds g c
  | none => True

/-- The clauses excepted, as goals: a conjunction over the indices. -/
def Obls (g : Store) (c : Cpu) (L : List Cl) : List Nat → Prop
  | [] => True
  | i :: r => OblAt g c L i ∧ Obls g c L r

theorem Obls.get {g : Store} {c : Cpu} {L : List Cl} {ex : List Nat} (h : Obls g c L ex)
    {i : Nat} (hi : ex.contains i = true) {cl : Cl} (hc : L[i]? = some cl) : cl.holds g c := by
  induction ex with
  | nil => simp at hi
  | cons j r ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with hi | hi
    · have := h.1
      rw [← hi] at this
      simpa only [OblAt, hc] using this
    · exact ih h.2 hi

theorem AllCl.get {g : Store} {c : Cpu} {L : List Cl} (h : AllCl g c L) {i : Nat} {cl : Cl}
    (hc : L[i]? = some cl) : cl.holds g c := by
  induction L generalizing i with
  | nil => simp at hc
  | cons a r ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; rw [← hc]; exact h.1
    | succ i => simp only [List.getElem?_cons_succ] at hc; exact ih h.2 hc

theorem AllCl.of_get {g : Store} {c : Cpu} {L : List Cl}
    (h : ∀ (i : Nat) (cl : Cl), L[i]? = some cl → cl.holds g c) : AllCl g c L := by
  induction L with
  | nil => trivial
  | cons a r ih =>
    refine ⟨h 0 a rfl, ih (fun i cl hc => h (i + 1) cl ?_)⟩
    rw [List.getElem?_cons_succ]; exact hc

theorem carryOK_get {p q : Nat} {x w : Option String} {ex : List Nat} {L : List Cl} {i0 : Nat}
    (h : carryOK p q x w ex i0 L = true) {i : Nat} {cl : Cl} (hc : L[i]? = some cl) :
    (ex.contains (i0 + i) || cl.ok p q x w) = true := by
  induction L generalizing i0 i with
  | nil => simp at hc
  | cons a r ih =>
    simp only [carryOK, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      rw [← hc]; exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc
      have := ih h.2 hc
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

/-- **The clauses carried.** After a step from pc `p` to pc `q` that
assigns at most the local `x` and stores to at most the word `w`,
the clauses of `L` hold of the new store and CPU if they held of
the old, the check passes, and the excepted ones hold. -/
theorem AllCl.carry {g g' : Store} {c c' : Cpu} {p q : Nat} {x w : Option String}
    (ex : List Nat) (L : List Cl) (h : AllCl g c L) (hp : c.pc = p) (hq : c'.pc = q)
    (hg : ∀ u, w ≠ some u → g' u = g u)
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (hk : carryOK p q x w ex 0 L = true) (hex : Obls g' c' L ex) : AllCl g' c' L := by
  subst hp; subst hq
  refine AllCl.of_get (fun i cl hc => ?_)
  have hk' := carryOK_get hk hc
  rw [Nat.zero_add] at hk'
  cases he : ex.contains i with
  | true => exact hex.get he hc
  | false =>
    rw [he, Bool.false_or] at hk'
    exact Cl.ok_sound hg hl hid hk' (h.get hc)

/-- An entry of a list of what a CPU holds: `if cond then v c else
[]` (`pos`) or `if cond then [] else v c`, `v` reading the locals
`rd`. `dec` is the instance the list's own definition decides the
condition by, so that `val` is the definition's term. -/
structure HE where
  cond : Fm
  rd : List String
  pos : Bool
  v : Cpu → List Nat
  hv : ∀ c c' : Cpu, (∀ y ∈ rd, c'.l y = c.l y) → c'.id = c.id → v c' = v c
  dec : ∀ c, Decidable (cond.eval 0 c)

/-- The entry's list, of a CPU. -/
def HE.val (e : HE) (c : Cpu) : List Nat :=
  match e.pos with
  | true => @ite _ (e.cond.eval 0 c) (e.dec c) (e.v c) []
  | false => @ite _ (e.cond.eval 0 c) (e.dec c) [] (e.v c)

/-- The entry is the same list after the step: its condition is the
same proposition, and its value is not asked for or reads nothing
written. -/
def HE.ok (p q : Nat) (x : Option String) (e : HE) : Bool :=
  e.cond.imp p q x && e.cond.imp q p x &&
    ((if e.pos then !e.cond.may q else e.cond.must q) || notIn x e.rd)

theorem HE.val_keep (e : HE) {c c' : Cpu} {x : Option String}
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (hk : e.ok c.pc c'.pc x = true) : e.val c' = e.val c := by
  simp only [HE.ok, Bool.and_eq_true, Bool.or_eq_true] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  have hiff := Fm.same_sound (t := 0) hl hid h1 h2
  unfold HE.val
  cases hpos : e.pos with
  | true =>
    simp only [hpos, ite_true, Bool.not_eq_true'] at h3 ⊢
    by_cases hc : e.cond.eval 0 c
    · have hc' := hiff.2 hc
      rcases h3 with h3 | h3
      · exact absurd (Fm.may_sound hc') (by simp [h3])
      · simp only [hc, hc', ite_true]; exact e.hv c c' (notIn_frame h3 hl) hid
    · have hc' : ¬ e.cond.eval 0 c' := fun h => hc (hiff.1 h)
      simp only [hc, hc', ite_false]
  | false =>
    simp only [hpos, Bool.false_eq_true, ite_false] at h3 ⊢
    by_cases hc : e.cond.eval 0 c
    · have hc' := hiff.2 hc
      simp only [hc, hc', ite_true]
    · have hc' : ¬ e.cond.eval 0 c' := fun h => hc (hiff.1 h)
      rcases h3 with h3 | h3
      · exact absurd (Fm.must_sound (t := 0) h3) hc'
      · simp only [hc, hc', ite_false]; exact e.hv c c' (notIn_frame h3 hl) hid

/-- The list a CPU holds: its entries' lists, appended. -/
def flat (c : Cpu) : List HE → List Nat
  | [] => []
  | [e] => e.val c
  | e :: r => e.val c ++ flat c r

theorem flat_count (c : Cpu) (a : Nat) (e : HE) (r : List HE) :
    (flat c (e :: r)).count a = (e.val c).count a + (flat c r).count a := by
  cases r with
  | nil => simp [flat]
  | cons e2 r => simp [flat, List.count_append]

/-- Every entry from index `i` on is the same list after the step,
but those excepted. -/
def keepOK (p q : Nat) (x : Option String) (ex : List Nat) : Nat → List HE → Bool
  | _, [] => true
  | i, e :: r => (ex.contains i || e.ok p q x) && keepOK p q x ex (i + 1) r

/-- How often `a` is in the excepted entries' lists. -/
def hsum (c : Cpu) (a : Nat) (ex : List Nat) : Nat → List HE → Nat
  | _, [] => 0
  | i, e :: r =>
    cond (ex.contains i) ((e.val c).count a + hsum c a ex (i + 1) r) (hsum c a ex (i + 1) r)

/-- How often `a` is in the list of the entry at index `j`: a module
states it once an entry in the entry's own words, by `rfl`. -/
def HAt (L : List HE) (c : Cpu) (a : Nat) (j : Nat) : Nat :=
  match L[j]? with
  | some e => (e.val c).count a
  | none => 0

/-- How often `a` is in the other entries' lists. -/
def hrest (c : Cpu) (a : Nat) (ex : List Nat) : Nat → List HE → Nat
  | _, [] => 0
  | i, e :: r =>
    cond (ex.contains i) (hrest c a ex (i + 1) r) ((e.val c).count a + hrest c a ex (i + 1) r)

/-- A count in the list is the excepted entries' and the others'. -/
theorem flat_split (c : Cpu) (a : Nat) (ex : List Nat) (L : List HE) (i : Nat) :
    (flat c L).count a = hrest c a ex i L + hsum c a ex i L := by
  induction L generalizing i with
  | nil => rfl
  | cons e r ih =>
    rw [flat_count, ih (i + 1)]
    simp only [hrest, hsum]
    cases ex.contains i with
    | true => simp only [Bool.cond_true]; omega
    | false => simp only [Bool.cond_false]; omega

/-- **The held lists carried.** After a step every entry passes but
those excepted, the others' count is what it was: a step that drops
one reference argues one entry. -/
theorem hrest_keep {c c' : Cpu} {x : Option String} {ex : List Nat}
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id) (a : Nat) (L : List HE) (i : Nat)
    (hk : keepOK c.pc c'.pc x ex i L = true) : hrest c' a ex i L = hrest c a ex i L := by
  induction L generalizing i with
  | nil => rfl
  | cons e r ih =>
    simp only [keepOK, Bool.and_eq_true, Bool.or_eq_true] at hk
    simp only [hrest]
    rw [ih (i + 1) hk.2]
    cases hc : ex.contains i with
    | true => rfl
    | false =>
      rcases hk.1 with h1 | h1
      · rw [hc] at h1; exact absurd h1 (by simp)
      · rw [e.val_keep hl hid h1]

theorem hsum_nil (c : Cpu) (a : Nat) (L : List HE) (i : Nat) : hsum c a [] i L = 0 := by
  induction L generalizing i with
  | nil => rfl
  | cons e r ih => simp only [hsum, List.contains_nil, Bool.cond_false]; exact ih (i + 1)

/-! The checks are for the kernel (`decide +kernel`). The elaborator
must not run them: a check of the wrong step offered to a lemma (a
closer that tries a branch's two targets in turn) is then refused at
once, where unfolding the two to compare them takes minutes. -/
attribute [irreducible] carryOK keepOK Fm.imp

/-- The instruction writes no shared word. -/
def Instr.noW (ins : Instr) : Bool := ins.wref?.isNone

theorem exec_noW {ins : Instr} (h : ins.noW = true) (g : Store) (c : Cpu) (v : Nat) :
    (execInstr g c v ins).1 = g := by
  funext w x
  refine Wait.exec_g_frame ins g c v ?_
  intro r hr
  simp [Instr.noW, hr] at h

/-- What a plain instruction that writes no word does to its CPU, as
the carry lemmas ask for it. -/
theorem exec_frame (g : Store) (c : Cpu) (v : Nat) (ins : Instr) :
    ∀ y, ins.def? ≠ some y → (execInstr g c v ins).2.l y = c.l y :=
  fun _ hy => Wait.exec_keeps g c v hy

/-- An assignment's frame, for a record written out. -/
theorem upd_frame (l : String → Nat) (x : String) (e : Nat) :
    ∀ y, some x ≠ some y → upd l x e y = l y := by
  intro y hy
  exact upd_ne _ _ _ _ (fun e => hy (by rw [e]))

/-- A store's frame, for a store written out. -/
theorem set_frame (g : Store) (w : String) (i v : Nat) :
    ∀ u, some w ≠ some u → g.set w i v u = g u := by
  intro u hu
  funext j
  have : u ≠ w := fun e => hu (by rw [e])
  simp [Store.set_def, this]

/-! ## The closers

What a step module's macros do with the checks its windows make
(files/fdg_step.lean is the worked example). They name the theorem's
own variables (`h`, `k`, `s`, `hp`) and the module's own `LocOK.carry`
and `GlobOK.carry`, so they are written without hygiene and resolve
where they are used. -/

/-- The frame of a step written out: its locals but the one assigned,
its words but the one stored to. -/
macro "frame_l" : tactic => `(tactic| first | exact fun _ _ => rfl | exact upd_frame _ _ _)
macro "frame_g" : tactic => `(tactic| first | exact fun _ _ => rfl | exact set_frame _ _ _ _)

set_option hygiene false in
/-- `LocOK` of the new record by the clauses carried: `hc` is the
kernel's check of the step's text against the clauses, made in the
window; `tac` closes a clause the check excepts. -/
macro "carry_loc " hc:ident tac:tactic:max : tactic =>
  `(tactic| (refine LocOK.carry $hc (h.loc k) hp rfl ?_ rfl ?_
             · frame_l
             · repeat' apply And.intro
               all_goals first | exact trivial | $tac:tactic))

set_option hygiene false in
/-- `GlobOK` of the new record and store, likewise. -/
macro "carry_glob " hc:ident tac:tactic:max : tactic =>
  `(tactic| (refine GlobOK.carry $hc (h.glob k) hp rfl ?_ ?_ rfl ?_
             · frame_g
             · frame_l
             · repeat' apply And.intro
               all_goals first | exact trivial | $tac:tactic))

/-- An equation of counts in a held list before and after: the
window's check `hk` (the entries of the list the step cannot change,
by the kernel) splits each count into the excepted entries' and the
others', which is the same before and after and stays folded
(`split`, `sub`: the module's `heldF_split` and `heldF_sub`); the
excepted entries (`hs` names them) are opened by `opn` and the
arithmetic closed by `fin`. -/
syntax "held_via " ident ident ident ident tactic:max tactic:max : tactic
set_option hygiene false in
macro_rules
  | `(tactic| held_via $split $sub $hk $hs $opn $fin) =>
    `(tactic| (rw [$split:ident $hk:ident (s.cpu k)]
               rw [$sub:ident $hk:ident hp]
               rotate_left
               · exact rfl
               · frame_l
               · exact rfl
               first | rw [$hs:ident, $hs:ident] | rw [hsum_nil, hsum_nil]
               try $opn:tactic
               $fin:tactic))

end Model
