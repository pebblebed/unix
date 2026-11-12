-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem

/-!
# model/Run.lean

A statement run alone, once, wherever it is inlined (HACKING.md,
recipe 13: sequential code under one lock). model/Seq.lean, landed
the same day by another row, is the same idea as a logic: triples
composed along the statement, a weakest precondition, array bounds,
for statements with no read-modify-write and no early return. This
module is the evaluator for the statements that have them (a lookup
that returns from inside its loop, an exchange inside a section): it
computes the result and leaves the reasoning to its client. One
module should come of the two, by `ret` and the read-modify-writes
entering Seq.lean's `Exec`; until then a body with neither is better
proved there.

A section of a lock holds no choice, and what it reads and writes no
other CPU writes while it runs, so its effect is a function of memory
and its CPU's locals. Recipe 13 proves that function by running the
compiled instructions from the section's first pc, which ties the
theorem to those pcs: a body inlined at three places is proved three
times. This module runs the statement instead.

* `evalS id fuel s g l`: the big-step result of a choice-free
  statement `s` from memory `g` and locals `l` on the CPU with index
  `id`: the memory and locals it ends with, whether it ended by a
  `ret`, and how many instructions the compiled form executes. `none`
  when the fuel runs out, or `s` holds a `choose`, a `fence`, a
  `switch` or a `ctxinit`.
* `runN prog m s`: `m` instructions of one CPU run alone on `prog`,
  the same instructions `Model.step` executes (`run1_step`).
* `evalS_run`: if the compiled form of `s` is in `prog` at `b`
  (`Emb`), and `evalS` gives a result, then `runN` from pc `b` takes
  exactly the result's count of instructions and ends with the
  result's memory and locals, at the statement's end, or at the
  enclosing block's end `r` if it returned.

So a body is evaluated once, as a statement, and the result holds at
every place the body is inlined; a module that inlines it shows `Emb`
there, which is a fact about its program's text.

Nothing here is about more than one CPU. That a section's run is what
happens when other CPUs step in between is the client's frame
argument; `Wp` and `Wp.sim` are its general part, for sections that
write a word other CPUs also write outside the lock.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Model
namespace Run

/-! ## A CPU alone on a program -/

/-- The instructions a run alone may execute: no choice, no switch. -/
def seqInstr : Instr → Bool
  | .choose _ _ | .switch _ _ | .ctxinit _ _ | .fence => false
  | _ => true

/-- One instruction of a CPU alone. -/
def run1 (prog : List Instr) (s : Store × Cpu) : Option (Store × Cpu) :=
  match prog[s.2.pc]? with
  | some ins => if seqInstr ins then some (execInstr s.1 s.2 0 ins) else none
  | none => none

/-- `m` instructions of a CPU alone. -/
def runN (prog : List Instr) : Nat → Store × Cpu → Option (Store × Cpu)
  | 0, s => some s
  | m + 1, s =>
    match run1 prog s with
    | some s' => runN prog m s'
    | none => none

theorem runN_add (prog : List Instr) : ∀ (m k : Nat) (s : Store × Cpu),
    runN prog (m + k) s = (runN prog m s).bind (runN prog k)
  | 0, k, s => by simp [runN]
  | m + 1, k, s => by
    have e : m + 1 + k = (m + k) + 1 := by omega
    rw [e]
    simp only [runN]
    cases h : run1 prog s with
    | none => simp
    | some s' => simp only; exact runN_add prog m k s'

/-- A run of `m` then a run of `k`. -/
theorem runN_trans {prog : List Instr} {m k : Nat} {s s' s'' : Store × Cpu}
    (h1 : runN prog m s = some s') (h2 : runN prog k s' = some s'') :
    runN prog (m + k) s = some s'' := by
  rw [runN_add, h1]; exact h2

theorem runN_one {prog : List Instr} {s s' : Store × Cpu} (h : run1 prog s = some s') :
    runN prog 1 s = some s' := by
  simp [runN, h]

/-- A step alone is the system's step, whatever the environment's
value. -/
theorem run1_step {n : Nat} {prog : List Instr} {s : Sys n} {k : Fin n} {r : Store × Cpu}
    (h : run1 prog (s.g, s.cpu k) = some r) (v : Nat) :
    step prog s k v = { s with g := r.1, cpu := upd s.cpu k r.2 } := by
  unfold run1 at h
  cases hi : prog[(s.cpu k).pc]? with
  | none => simp [hi] at h
  | some ins =>
    simp only [hi] at h
    by_cases hs : seqInstr ins = true
    · simp only [hs, ite_true, Option.some.injEq] at h
      subst h
      cases ins <;> simp [seqInstr] at hs <;> simp [step, hi, execInstr]
    · simp [hs] at h

/-! ## Evaluation does not read the pc -/

theorem Expr.eval_pc (p p' id : Nat) (l : String → Nat) (e : Expr) :
    e.eval ⟨p, id, l⟩ = e.eval ⟨p', id, l⟩ := by
  induction e with
  | lit n => rfl
  | var x => rfl
  | cpu => rfl
  | sym n v => rfl
  | add a b iha ihb => simp [Expr.eval, iha, ihb]
  | mul a b iha ihb => simp [Expr.eval, iha, ihb]
  | mod a b iha ihb => simp [Expr.eval, iha, ihb]
  | sub a b iha ihb => simp [Expr.eval, iha, ihb]

theorem Ref.eval_pc (p p' id : Nat) (l : String → Nat) (r : Ref) :
    r.eval ⟨p, id, l⟩ = r.eval ⟨p', id, l⟩ := by
  unfold Ref.eval
  cases r.idx with
  | none => rfl
  | some i => exact Expr.eval_pc p p' id l i

theorem Cond.eval_pc (p p' id : Nat) (l : String → Nat) (c : Cond) :
    c.eval ⟨p, id, l⟩ = c.eval ⟨p', id, l⟩ := by
  induction c with
  | tt => rfl
  | eq a b => simp [Cond.eval, Expr.eval_pc p p' id l a, Expr.eval_pc p p' id l b]
  | ne a b => simp [Cond.eval, Expr.eval_pc p p' id l a, Expr.eval_pc p p' id l b]
  | lt a b => simp [Cond.eval, Expr.eval_pc p p' id l a, Expr.eval_pc p p' id l b]
  | and a b iha ihb => simp [Cond.eval, iha, ihb]
  | or a b iha ihb => simp [Cond.eval, iha, ihb]

/-! ## The big step -/

/-- What a statement ends with: memory, locals, whether by a `ret`,
and the instructions executed. -/
structure Out where
  g   : Store
  l   : String → Nat
  ret : Bool
  n   : Nat

/-- The CPU a statement is evaluated on. -/
def cpuOf (id : Nat) (l : String → Nat) : Cpu := { pc := 0, id := id, l := l }

/-- An instruction's effect on memory and locals, one instruction
executed. -/
def atom (id : Nat) (g : Store) (l : String → Nat) (ins : Instr) : Out :=
  let r := execInstr g (cpuOf id l) 0 ins
  { g := r.1, l := r.2.l, ret := false, n := 1 }

/-- The big-step result of a choice-free statement. -/
def evalS (id : Nat) : Nat → Stmt → Store → (String → Nat) → Option Out
  | 0, _, _, _ => none
  | f + 1, s, g, l =>
    match s with
    | .skip => some { g := g, l := l, ret := false, n := 0 }
    | .seq a b =>
      match evalS id f a g l with
      | some o =>
        if o.ret then some o
        else match evalS id f b o.g o.l with
          | some o2 => some { o2 with n := o.n + o2.n }
          | none => none
      | none => none
    | .assign x e => some (atom id g l (.assign x e))
    | .load x r => some (atom id g l (.load x r))
    | .store r e => some (atom id g l (.store r e))
    | .fetchAdd x r e => some (atom id g l (.fetchAdd x r e))
    | .cas x r a b => some (atom id g l (.cas x r a b))
    | .xchg x r e => some (atom id g l (.xchg x r e))
    | .label n => some (atom id g l (.label n))
    | .prim n => some (atom id g l (.prim n))
    | .ite c t e =>
      if c.eval (cpuOf id l) then
        match evalS id f t g l with
        | some o => some { o with n := o.n + (if o.ret then 1 else 2) }
        | none => none
      else
        match evalS id f e g l with
        | some o => some { o with n := o.n + 1 }
        | none => none
    | .«while» c body =>
      if c.eval (cpuOf id l) then
        match evalS id f body g l with
        | some o =>
          if o.ret then some { o with n := o.n + 1 }
          else match evalS id f (.«while» c body) o.g o.l with
            | some o2 => some { o2 with n := o.n + 2 + o2.n }
            | none => none
        | none => none
      else some { g := g, l := l, ret := false, n := 1 }
    | .call _ b => evalS id f b g l
    | .ghost b => evalS id f b g l
    | .block b =>
      match evalS id f b g l with
      | some o => some { o with ret := false }
      | none => none
    | .ret => some { g := g, l := l, ret := true, n := 1 }
    | _ => none

/-! ## The compiled form in a program -/

/-- `code` is in `prog` at `b`. -/
def Emb (prog code : List Instr) (b : Nat) : Prop :=
  ∀ i, i < code.length → prog[b + i]? = code[i]?

theorem Emb.left {prog xs ys : List Instr} {b : Nat} (h : Emb prog (xs ++ ys) b) : Emb prog xs b := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem?_append_left hi]

theorem Emb.right {prog xs ys : List Instr} {b : Nat} (h : Emb prog (xs ++ ys) b) :
    Emb prog ys (b + xs.length) := by
  intro i hi
  have := h (xs.length + i) (by simp; omega)
  rw [show b + xs.length + i = b + (xs.length + i) by omega, this,
    List.getElem?_append_right (by omega)]
  simp

theorem Emb.head {prog : List Instr} {x : Instr} {xs : List Instr} {b : Nat}
    (h : Emb prog (x :: xs) b) : prog[b]? = some x := by
  have := h 0 (by simp)
  simpa using this

theorem Emb.tail {prog : List Instr} {x : Instr} {xs : List Instr} {b : Nat}
    (h : Emb prog (x :: xs) b) : Emb prog xs (b + 1) := by
  have := Emb.right (xs := [x]) (ys := xs) (by simpa using h)
  simpa using this

/-- `Emb` as an equation of lists, which `decide` or `rfl` checks on
a program's text. -/
theorem Emb.of_eq {prog code : List Instr} {b : Nat}
    (h : (prog.drop b).take code.length = code) : Emb prog code b := by
  intro i hi
  have : code[i]? = ((prog.drop b).take code.length)[i]? := by rw [h]
  rw [this, List.getElem?_take]
  simp [hi]

theorem compileAt_length : ∀ (s : Stmt) (b r : Nat), (compileAt s b r).length = s.size
  | .skip, _, _ => rfl
  | .seq a c, b, r => by
    simp [compileAt, Stmt.size, compileAt_length a, compileAt_length c]
  | .assign _ _, _, _ => rfl
  | .load _ _, _, _ => rfl
  | .store _ _, _, _ => rfl
  | .fetchAdd _ _ _, _, _ => rfl
  | .cas _ _ _ _, _, _ => rfl
  | .xchg _ _ _, _, _ => rfl
  | .choose _ _, _, _ => rfl
  | .ite _ t e, b, r => by
    simp [compileAt, Stmt.size, compileAt_length t, compileAt_length e]; omega
  | .«while» _ body, b, r => by
    simp [compileAt, Stmt.size, compileAt_length body]; omega
  | .label _, _, _ => rfl
  | .prim _, _, _ => rfl
  | .fence, _, _ => rfl
  | .switch _ _, _, _ => rfl
  | .ctxinit _ _, _, _ => rfl
  | .call _ body, b, r => by simp [compileAt, Stmt.size, compileAt_length body]
  | .ghost body, b, r => by simp [compileAt, Stmt.size, compileAt_length body]
  | .block body, b, _ => by simp [compileAt, Stmt.size, compileAt_length body]
  | .ret, _, _ => rfl

/-- One atomic instruction at `b`: the run's step. -/
theorem run_atom {prog : List Instr} {b id : Nat} {g : Store} {l : String → Nat} {ins : Instr}
    (hi : prog[b]? = some ins) (hs : seqInstr ins = true)
    (hpc : (execInstr g ⟨b, id, l⟩ 0 ins).2 =
      { pc := b + 1, id := id, l := (execInstr g (cpuOf id l) 0 ins).2.l })
    (hg : (execInstr g ⟨b, id, l⟩ 0 ins).1 = (execInstr g (cpuOf id l) 0 ins).1) :
    runN prog (atom id g l ins).n (g, ⟨b, id, l⟩) =
      some ((atom id g l ins).g, ⟨b + 1, id, (atom id g l ins).l⟩) := by
  have : run1 prog (g, ⟨b, id, l⟩) = some (execInstr g ⟨b, id, l⟩ 0 ins) := by
    simp [run1, hi, hs]
  simp only [atom]
  rw [runN_one this]
  congr 1
  exact Prod.ext hg hpc

theorem compileAt_ite (c : Cond) (t e : Stmt) (b r : Nat) :
    compileAt (.ite c t e) b r =
      .br c (b + 1 + t.size + 1) ::
        (compileAt t (b + 1) r ++ (.jmp (b + 1 + t.size + 1 + e.size) :: compileAt e (b + 1 + t.size + 1) r)) := by
  simp [compileAt, compileAt_length]

theorem compileAt_while (c : Cond) (body : Stmt) (b r : Nat) :
    compileAt (.«while» c body) b r =
      .br c (b + 1 + body.size + 1) :: (compileAt body (b + 1) r ++ [.jmp b]) := by
  simp [compileAt, compileAt_length]

theorem run_br {prog : List Instr} {b id t : Nat} {g : Store} {l : String → Nat} {c : Cond}
    (hi : prog[b]? = some (.br c t)) :
    runN prog 1 (g, ⟨b, id, l⟩) = some (g, ⟨if c.eval (cpuOf id l) then b + 1 else t, id, l⟩) := by
  have : run1 prog (g, ⟨b, id, l⟩) = some (execInstr g ⟨b, id, l⟩ 0 (.br c t)) := by
    simp [run1, hi, seqInstr]
  rw [runN_one this]
  simp only [execInstr, cpuOf, Cond.eval_pc b 0 id l]
  rfl

theorem run_jmp {prog : List Instr} {b id t : Nat} {g : Store} {l : String → Nat}
    (hi : prog[b]? = some (.jmp t)) :
    runN prog 1 (g, ⟨b, id, l⟩) = some (g, ⟨t, id, l⟩) := by
  have : run1 prog (g, ⟨b, id, l⟩) = some (execInstr g ⟨b, id, l⟩ 0 (.jmp t)) := by
    simp [run1, hi, seqInstr]
  rw [runN_one this]
  simp [execInstr]

set_option hygiene false in
/-- An atomic statement's run. -/
macro "atom_case" he:ident h:ident : tactic =>
  `(tactic| (
      simp only [evalS, Option.some.injEq] at $h:ident
      subst $h:ident
      have hi := Emb.head (by simpa only [compileAt] using $he:ident)
      have hr := run_atom (g := g) (l := l) (id := id) hi rfl
        (by simp [execInstr, cpuOf, Expr.eval_pc b 0 id l, Ref.eval_pc b 0 id l])
        (by simp [execInstr, cpuOf, Expr.eval_pc b 0 id l, Ref.eval_pc b 0 id l] <;> rfl)
      simpa [atom, Stmt.size] using hr))

/-- The compiled form of a statement, run alone from its first
instruction, does what the statement's big step says, in that many
instructions, and ends at the statement's end, or at `r` after a
`ret`. -/
theorem evalS_run {prog : List Instr} {id : Nat} :
    ∀ (f : Nat) (s : Stmt) (g : Store) (l : String → Nat) (o : Out) (b r : Nat),
      evalS id f s g l = some o → Emb prog (compileAt s b r) b →
      runN prog o.n (g, ⟨b, id, l⟩) = some (o.g, ⟨if o.ret then r else b + s.size, id, o.l⟩)
  | 0, _, _, _, _, _, _, h, _ => by simp [evalS] at h
  | f + 1, s, g, l, o, b, r, h, he => by
    cases s with
    | skip =>
      simp only [evalS, Option.some.injEq] at h
      subst h; simp [runN, Stmt.size]
    | seq a c =>
      simp only [evalS] at h
      simp only [compileAt] at he
      have hea : Emb prog (compileAt a b r) b := he.left
      have hec : Emb prog (compileAt c (b + a.size) r) (b + a.size) := by
        have := he.right; rwa [compileAt_length] at this
      cases ha : evalS id f a g l with
      | none => simp [ha] at h
      | some oa =>
        simp only [ha] at h
        have ra := evalS_run f a g l oa b r ha hea
        by_cases hr : oa.ret = true
        · simp only [hr, ite_true, Option.some.injEq] at h
          subst h; simpa [hr] using ra
        · simp only [hr, Bool.false_eq_true, ite_false] at h
          cases hc : evalS id f c oa.g oa.l with
          | none => simp [hc] at h
          | some oc =>
            simp only [hc, Option.some.injEq] at h
            subst h
            have rc := evalS_run f c oa.g oa.l oc (b + a.size) r hc hec
            simp only [hr, Bool.false_eq_true, ite_false] at ra
            have := runN_trans ra rc
            simpa [Stmt.size, Nat.add_assoc] using this
    | assign x e => atom_case he h
    | load x rf => atom_case he h
    | store rf e => atom_case he h
    | fetchAdd x rf e => atom_case he h
    | cas x rf a c => atom_case he h
    | xchg x rf e => atom_case he h
    | label n => atom_case he h
    | prim n => atom_case he h
    | ite c t e =>
      simp only [evalS] at h
      rw [compileAt_ite] at he
      have hbr := run_br (g := g) (l := l) (id := id) he.head
      have het : Emb prog (compileAt t (b + 1) r) (b + 1) := he.tail.left
      have hrest := he.tail.right
      rw [compileAt_length] at hrest
      by_cases hc : c.eval (cpuOf id l) = true
      · simp only [hc, ite_true] at h hbr
        cases ht : evalS id f t g l with
        | none => simp [ht] at h
        | some ot =>
          simp only [ht, Option.some.injEq] at h
          subst h
          have rt := evalS_run f t g l ot (b + 1) r ht het
          have r1 := runN_trans hbr rt
          by_cases hr : ot.ret = true
          · simp only [hr, ite_true] at r1 ⊢
            rw [Nat.add_comm ot.n 1]; exact r1
          · simp only [hr, Bool.false_eq_true, ite_false] at r1 ⊢
            have r2 := runN_trans r1 (run_jmp (g := ot.g) (l := ot.l) (id := id) hrest.head)
            have e : ot.n + 2 = 1 + ot.n + 1 := by omega
            rw [e, r2]; simp [Stmt.size]; omega
      · simp only [hc, Bool.false_eq_true, ite_false] at h hbr
        cases hev : evalS id f e g l with
        | none => simp [hev] at h
        | some oe =>
          simp only [hev, Option.some.injEq] at h
          subst h
          have re := evalS_run f e g l oe (b + 1 + t.size + 1) r hev hrest.tail
          have r1 := runN_trans hbr re
          rw [Nat.add_comm oe.n 1, r1]
          by_cases hr : oe.ret = true <;> simp [hr, Stmt.size] <;> omega
    | «while» c body =>
      have he0 := he
      simp only [evalS] at h
      rw [compileAt_while] at he
      have hbr := run_br (g := g) (l := l) (id := id) he.head
      have heb : Emb prog (compileAt body (b + 1) r) (b + 1) := he.tail.left
      have hrest := he.tail.right
      rw [compileAt_length] at hrest
      by_cases hc : c.eval (cpuOf id l) = true
      · simp only [hc, ite_true] at h hbr
        cases hb : evalS id f body g l with
        | none => simp [hb] at h
        | some ob =>
          simp only [hb] at h
          have rb := evalS_run f body g l ob (b + 1) r hb heb
          have r1 := runN_trans hbr rb
          by_cases hr : ob.ret = true
          · simp only [hr, ite_true, Option.some.injEq] at h
            subst h
            simp only [hr, ite_true] at r1 ⊢
            rw [Nat.add_comm ob.n 1]; exact r1
          · simp only [hr, Bool.false_eq_true, ite_false] at h r1
            cases hw : evalS id f (.«while» c body) ob.g ob.l with
            | none => simp [hw] at h
            | some ow =>
              simp only [hw, Option.some.injEq] at h
              subst h
              have r2 := runN_trans r1 (run_jmp (g := ob.g) (l := ob.l) (id := id) hrest.head)
              have rw' := evalS_run f (.«while» c body) ob.g ob.l ow b r hw he0
              have r3 := runN_trans r2 rw'
              have e : ob.n + 2 + ow.n = 1 + ob.n + 1 + ow.n := by omega
              simp only [e]; exact r3
      · simp only [hc, Bool.false_eq_true, ite_false, Option.some.injEq] at h hbr
        subst h
        rw [hbr]; simp [Stmt.size]; omega
    | call tx body =>
      simp only [evalS] at h
      simp only [compileAt] at he
      simpa [Stmt.size] using evalS_run f body g l o b r h he
    | ghost body =>
      simp only [evalS] at h
      simp only [compileAt] at he
      simpa [Stmt.size] using evalS_run f body g l o b r h he
    | block body =>
      simp only [evalS] at h
      simp only [compileAt] at he
      cases hb : evalS id f body g l with
      | none => simp [hb] at h
      | some ob =>
        simp only [hb, Option.some.injEq] at h
        subst h
        have rb := evalS_run f body g l ob b (b + body.size) hb he
        simpa [Stmt.size] using rb
    | ret =>
      simp only [evalS, Option.some.injEq] at h
      subst h
      simp only [compileAt] at he
      simpa using run_jmp (g := g) (l := l) (id := id) he.head
    | choose x bd => simp [evalS] at h
    | fence => simp [evalS] at h
    | switch a c => simp [evalS] at h
    | ctxinit t pc => simp [evalS] at h

/-! ### The big step, a constructor at a time -/

theorem evalS_seq (id f : Nat) (a b : Stmt) (g : Store) (l : String → Nat) :
    evalS id (f + 1) (.seq a b) g l =
      match evalS id f a g l with
      | some o =>
        if o.ret then some o
        else match evalS id f b o.g o.l with
          | some o2 => some { o2 with n := o.n + o2.n }
          | none => none
      | none => none := by simp only [evalS]

theorem evalS_ite (id f : Nat) (c : Cond) (t e : Stmt) (g : Store) (l : String → Nat) :
    evalS id (f + 1) (.ite c t e) g l =
      if c.eval (cpuOf id l) then
        match evalS id f t g l with
        | some o => some { o with n := o.n + (if o.ret then 1 else 2) }
        | none => none
      else
        match evalS id f e g l with
        | some o => some { o with n := o.n + 1 }
        | none => none := by simp only [evalS]

theorem evalS_while (id f : Nat) (c : Cond) (body : Stmt) (g : Store) (l : String → Nat) :
    evalS id (f + 1) (.«while» c body) g l =
      if c.eval (cpuOf id l) then
        match evalS id f body g l with
        | some o =>
          if o.ret then some { o with n := o.n + 1 }
          else match evalS id f (.«while» c body) o.g o.l with
            | some o2 => some { o2 with n := o.n + 2 + o2.n }
            | none => none
        | none => none
      else some { g := g, l := l, ret := false, n := 1 } := by simp only [evalS]

theorem evalS_call (id f : Nat) (tx : String) (b : Stmt) (g : Store) (l : String → Nat) :
    evalS id (f + 1) (.call tx b) g l = evalS id f b g l := by simp only [evalS]

theorem evalS_ghost (id f : Nat) (b : Stmt) (g : Store) (l : String → Nat) :
    evalS id (f + 1) (.ghost b) g l = evalS id f b g l := by simp only [evalS]

theorem evalS_block (id f : Nat) (b : Stmt) (g : Store) (l : String → Nat) :
    evalS id (f + 1) (.block b) g l =
      match evalS id f b g l with
      | some o => some { o with ret := false }
      | none => none := by simp only [evalS]

/-- More fuel changes nothing. -/
theorem evalS_mono {id : Nat} : ∀ (f : Nat) (s : Stmt) (g : Store) (l : String → Nat) (o : Out),
    evalS id f s g l = some o → evalS id (f + 1) s g l = some o
  | 0, _, _, _, _, h => by simp [evalS] at h
  | f + 1, s, g, l, o, h => by
    cases s with
    | seq a c =>
      rw [evalS_seq] at h ⊢
      cases ha : evalS id f a g l with
      | none => simp [ha] at h
      | some oa =>
        rw [ha] at h
        rw [evalS_mono f a g l oa ha]
        by_cases hr : oa.ret = true
        · simpa [hr] using h
        · simp only [hr, Bool.false_eq_true, ite_false] at h ⊢
          cases hc : evalS id f c oa.g oa.l with
          | none => simp [hc] at h
          | some oc => rw [hc] at h; rw [evalS_mono f c oa.g oa.l oc hc]; exact h
    | ite c t e =>
      rw [evalS_ite] at h ⊢
      by_cases hc : c.eval (cpuOf id l) = true
      · simp only [hc, ite_true] at h ⊢
        cases ht : evalS id f t g l with
        | none => simp [ht] at h
        | some ot => rw [ht] at h; rw [evalS_mono f t g l ot ht]; exact h
      · simp only [hc, Bool.false_eq_true, ite_false] at h ⊢
        cases hev : evalS id f e g l with
        | none => simp [hev] at h
        | some oe => rw [hev] at h; rw [evalS_mono f e g l oe hev]; exact h
    | «while» c body =>
      rw [evalS_while] at h ⊢
      by_cases hc : c.eval (cpuOf id l) = true
      · simp only [hc, ite_true] at h ⊢
        cases hb : evalS id f body g l with
        | none => simp [hb] at h
        | some ob =>
          rw [hb] at h
          rw [evalS_mono f body g l ob hb]
          by_cases hr : ob.ret = true
          · simpa [hr] using h
          · simp only [hr, Bool.false_eq_true, ite_false] at h ⊢
            cases hw : evalS id f (.«while» c body) ob.g ob.l with
            | none => simp [hw] at h
            | some ow => rw [hw] at h; rw [evalS_mono f _ ob.g ob.l ow hw]; exact h
      · simpa [hc] using h
    | call tx body => rw [evalS_call] at h ⊢; exact evalS_mono f body g l o h
    | ghost body => rw [evalS_ghost] at h ⊢; exact evalS_mono f body g l o h
    | block body =>
      rw [evalS_block] at h ⊢
      cases hb : evalS id f body g l with
      | none => simp [hb] at h
      | some ob => rw [hb] at h; rw [evalS_mono f body g l ob hb]; exact h
    | skip => simpa [evalS] using h
    | assign x e => simpa [evalS] using h
    | load x rf => simpa [evalS] using h
    | store rf e => simpa [evalS] using h
    | fetchAdd x rf e => simpa [evalS] using h
    | cas x rf a c => simpa [evalS] using h
    | xchg x rf e => simpa [evalS] using h
    | label n => simpa [evalS] using h
    | prim n => simpa [evalS] using h
    | ret => simpa [evalS] using h
    | choose x bd => simp [evalS] at h
    | fence => simp [evalS] at h
    | switch a c => simp [evalS] at h
    | ctxinit t pc => simp [evalS] at h

theorem evalS_fuel {id : Nat} {f : Nat} {s : Stmt} {g : Store} {l : String → Nat} {o : Out}
    (h : evalS id f s g l = some o) : ∀ k, evalS id (f + k) s g l = some o
  | 0 => h
  | k + 1 => evalS_mono (f + k) s g l o (evalS_fuel h k)

/-! ## The big step without the fuel

`Ev id s g l o`: some fuel gives `o`. What a client states and
composes; a straight-line statement's is `⟨f, rfl⟩`. -/

def Ev (id : Nat) (s : Stmt) (g : Store) (l : String → Nat) (o : Out) : Prop :=
  ∃ f, evalS id f s g l = some o

theorem Ev.run {prog : List Instr} {id : Nat} {s : Stmt} {g : Store} {l : String → Nat} {o : Out}
    (h : Ev id s g l o) {b r : Nat} (he : Emb prog (compileAt s b r) b) :
    runN prog o.n (g, ⟨b, id, l⟩) = some (o.g, ⟨if o.ret then r else b + s.size, id, o.l⟩) := by
  obtain ⟨f, hf⟩ := h
  exact evalS_run f s g l o b r hf he

variable {id : Nat} {g : Store} {l : String → Nat}

theorem Ev.seq {a b : Stmt} {oa ob : Out} (h1 : Ev id a g l oa) (hr : oa.ret = false)
    (h2 : Ev id b oa.g oa.l ob) : Ev id (.seq a b) g l { ob with n := oa.n + ob.n } := by
  obtain ⟨f1, e1⟩ := h1
  obtain ⟨f2, e2⟩ := h2
  refine ⟨f1 + f2 + 1, ?_⟩
  have e2' := evalS_fuel e2 f1
  rw [Nat.add_comm f2 f1] at e2'
  rw [evalS_seq, evalS_fuel e1 f2]
  simp [hr, e2']

theorem Ev.seq_ret {a b : Stmt} {oa : Out} (h1 : Ev id a g l oa) (hr : oa.ret = true) :
    Ev id (.seq a b) g l oa := by
  obtain ⟨f1, e1⟩ := h1
  exact ⟨f1 + 1, by rw [evalS_seq, e1]; simp [hr]⟩

theorem Ev.ite_true {c : Cond} {t e : Stmt} {o : Out} (hc : c.eval (cpuOf id l) = true)
    (h : Ev id t g l o) : Ev id (.ite c t e) g l { o with n := o.n + (if o.ret then 1 else 2) } := by
  obtain ⟨f, ef⟩ := h
  exact ⟨f + 1, by rw [evalS_ite, ef]; simp [hc]⟩

theorem Ev.ite_false {c : Cond} {t e : Stmt} {o : Out} (hc : c.eval (cpuOf id l) = false)
    (h : Ev id e g l o) : Ev id (.ite c t e) g l { o with n := o.n + 1 } := by
  obtain ⟨f, ef⟩ := h
  exact ⟨f + 1, by rw [evalS_ite, ef]; simp [hc]⟩

theorem Ev.while_false {c : Cond} {body : Stmt} (hc : c.eval (cpuOf id l) = false) :
    Ev id (.«while» c body) g l { g := g, l := l, ret := false, n := 1 } :=
  ⟨1, by rw [evalS_while]; simp [hc]⟩

theorem Ev.while_true {c : Cond} {body : Stmt} {ob ow : Out} (hc : c.eval (cpuOf id l) = true)
    (hb : Ev id body g l ob) (hr : ob.ret = false) (hw : Ev id (.«while» c body) ob.g ob.l ow) :
    Ev id (.«while» c body) g l { ow with n := ob.n + 2 + ow.n } := by
  obtain ⟨f1, e1⟩ := hb
  obtain ⟨f2, e2⟩ := hw
  refine ⟨f1 + f2 + 1, ?_⟩
  have e2' := evalS_fuel e2 f1
  rw [Nat.add_comm f2 f1] at e2'
  rw [evalS_while, evalS_fuel e1 f2]
  simp [hc, hr, e2']

theorem Ev.while_ret {c : Cond} {body : Stmt} {ob : Out} (hc : c.eval (cpuOf id l) = true)
    (hb : Ev id body g l ob) (hr : ob.ret = true) :
    Ev id (.«while» c body) g l { ob with n := ob.n + 1 } := by
  obtain ⟨f1, e1⟩ := hb
  exact ⟨f1 + 1, by rw [evalS_while, e1]; simp [hc, hr]⟩

theorem Ev.block {b : Stmt} {o : Out} (h : Ev id b g l o) :
    Ev id (.block b) g l { o with ret := false } := by
  obtain ⟨f, ef⟩ := h
  exact ⟨f + 1, by rw [evalS_block, ef]⟩

theorem Ev.call {tx : String} {b : Stmt} {o : Out} (h : Ev id b g l o) : Ev id (.call tx b) g l o := by
  obtain ⟨f, ef⟩ := h
  exact ⟨f + 1, by rw [evalS_call, ef]⟩

theorem Ev.ghost {b : Stmt} {o : Out} (h : Ev id b g l o) : Ev id (.ghost b) g l o := by
  obtain ⟨f, ef⟩ := h
  exact ⟨f + 1, by rw [evalS_ghost, ef]⟩

/-! ## Guarded runs

A section's body may write a word other CPUs write outside the lock
(an allocator's mark, cleared for a record the section itself frees).
Then the section's effect is a function of memory only while no other
CPU writes the cells the section will write, which is a fact about
each such write when it happens: a guard. `Wp prog G m s post` is a
run of exactly `m` instructions from `s`, each allowed by `G` in the
memory it executes in, ending in `post`. A client's frame argument is
`Wp.sim`: another CPU's step relates two memories by `R`; if every
guarded instruction keeps them related, the run from the one is a run
from the other. A statement none of whose instructions needs a guard
runs guarded as it runs alone (`Ev.wp`). -/

/-- After exactly `m` instructions of a CPU alone, each allowed by
`G`, `post`. -/
def Wp (prog : List Instr) (G : Store → Cpu → Instr → Prop) :
    Nat → Store × Cpu → (Store × Cpu → Prop) → Prop
  | 0, s, post => post s
  | m + 1, s, post => ∃ ins, prog[s.2.pc]? = some ins ∧ seqInstr ins = true ∧ G s.1 s.2 ins ∧
      Wp prog G m (execInstr s.1 s.2 0 ins) post

section
variable {prog : List Instr} {G : Store → Cpu → Instr → Prop}

theorem Wp.mono {post post' : Store × Cpu → Prop} (hpp : ∀ s, post s → post' s) :
    ∀ {m : Nat} {s : Store × Cpu}, Wp prog G m s post → Wp prog G m s post'
  | 0, _, h => hpp _ h
  | m + 1, _, h => by
    obtain ⟨ins, hi, hs, hg, hw⟩ := h
    exact ⟨ins, hi, hs, hg, Wp.mono hpp hw⟩

/-- A run of `j` into a run of at most `B` is a run of at most
`j + B`. -/
theorem Wp.bind {post : Store × Cpu → Prop} {B B' : Nat} :
    ∀ {j : Nat} {s : Store × Cpu}, j + B ≤ B' →
      Wp prog G j s (fun s' => ∃ m, m ≤ B ∧ Wp prog G m s' post) → ∃ m, m ≤ B' ∧ Wp prog G m s post
  | 0, _, hB, h => by
    obtain ⟨m, hm, hw⟩ := h
    exact ⟨m, by omega, hw⟩
  | j + 1, _, hB, h => by
    obtain ⟨ins, hi, hs, hg, hw⟩ := h
    obtain ⟨m, hm, hw'⟩ := Wp.bind (B' := B' - 1) (by omega) hw
    exact ⟨m + 1, by omega, ins, hi, hs, hg, hw'⟩

/-- A run of at most `B1` into a run of at most `B2`. -/
theorem Wp.seq {post Q : Store × Cpu → Prop} {B1 B2 B' : Nat} {s : Store × Cpu}
    (hB : B1 + B2 ≤ B') (h1 : ∃ m, m ≤ B1 ∧ Wp prog G m s Q)
    (h2 : ∀ s', Q s' → ∃ m, m ≤ B2 ∧ Wp prog G m s' post) : ∃ m, m ≤ B' ∧ Wp prog G m s post := by
  obtain ⟨m, hm, hw⟩ := h1
  exact Wp.bind (j := m) (B := B2) (by omega) (Wp.mono h2 hw)

/-- One guarded instruction. -/
theorem Wp.one {s : Store × Cpu} {ins : Instr} (hi : prog[s.2.pc]? = some ins)
    (hs : seqInstr ins = true) (hg : G s.1 s.2 ins) :
    Wp prog G 1 s (fun s' => s' = execInstr s.1 s.2 0 ins) :=
  ⟨ins, hi, hs, hg, rfl⟩

/-- The first instruction of a guarded run is the system's step. -/
theorem Wp.step {n m : Nat} {s : Sys n} {k : Fin n} {post : Store × Cpu → Prop}
    (h : Wp prog G (m + 1) (s.g, s.cpu k) post) (v : Nat) :
    ∃ ins, prog[(s.cpu k).pc]? = some ins ∧ G s.g (s.cpu k) ins ∧
      step prog s k v = { s with g := (execInstr s.g (s.cpu k) 0 ins).1,
                                 cpu := upd s.cpu k (execInstr s.g (s.cpu k) 0 ins).2 } ∧
      Wp prog G m (execInstr s.g (s.cpu k) 0 ins) post := by
  obtain ⟨ins, hi, hs, hg, hw⟩ := h
  have hr : run1 prog (s.g, s.cpu k) = some (execInstr s.g (s.cpu k) 0 ins) := by
    simp only [run1]; rw [hi]; simp [hs]
  exact ⟨ins, hi, hg, run1_step hr v, hw⟩

/-- Two memories related by `R`, which every guarded instruction
keeps: a run from the one is a run from the other, to related
memories and the same CPU. -/
theorem Wp.sim {G' : Store → Cpu → Instr → Prop} {R : Store → Store → Prop}
    (hsim : ∀ g g' c ins, R g g' → seqInstr ins = true → G g c ins →
      G' g' c ins ∧ (execInstr g' c 0 ins).2 = (execInstr g c 0 ins).2 ∧
        R (execInstr g c 0 ins).1 (execInstr g' c 0 ins).1) {post : Store × Cpu → Prop} :
    ∀ {m : Nat} {g g' : Store} {c : Cpu}, R g g' → Wp prog G m (g, c) post →
      Wp prog G' m (g', c) (fun s' => ∃ g1, R g1 s'.1 ∧ post (g1, s'.2))
  | 0, g, _, _, hR, h => ⟨g, hR, h⟩
  | m + 1, g, g', c, hR, h => by
    obtain ⟨ins, hi, hs, hg, hw⟩ := h
    obtain ⟨hg', hc, hR'⟩ := hsim g g' c ins hR hs hg
    refine ⟨ins, hi, hs, hg', ?_⟩
    have e : execInstr g' c 0 ins = ((execInstr g' c 0 ins).1, (execInstr g c 0 ins).2) :=
      Prod.ext rfl hc
    rw [e]
    exact Wp.sim hsim hR' hw

/-- A run alone of code that is in `prog` at `b`, on the program that
holds nothing else, is a guarded run on `prog` when the guard allows
every instruction of the code. The other program's padding is not
runnable, so the run never left the code. -/
theorem runN_wp {code : List Instr} {b : Nat} (he : Emb prog code b)
    (hG : ∀ ins, ins ∈ code → ∀ g c, G g c ins) :
    ∀ (m : Nat) (s s' : Store × Cpu), runN (List.replicate b .fence ++ code) m s = some s' →
      Wp prog G m s (fun r => r = s')
  | 0, s, s', h => by simp only [runN, Option.some.injEq] at h; exact h
  | m + 1, s, s', h => by
    simp only [runN] at h
    cases h1 : run1 (List.replicate b .fence ++ code) s with
    | none => simp [h1] at h
    | some s1 =>
      simp only [h1] at h
      simp only [run1] at h1
      cases hi : (List.replicate b Instr.fence ++ code)[s.2.pc]? with
      | none => simp [hi] at h1
      | some ins =>
        simp only [hi] at h1
        by_cases hs : seqInstr ins = true
        · simp only [hs, ite_true, Option.some.injEq] at h1
          by_cases hlt : s.2.pc < b
          · rw [List.getElem?_append_left (by simpa using hlt)] at hi
            simp only [List.getElem?_replicate, hlt, ite_true, Option.some.injEq] at hi
            subst hi; cases hs
          · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hlt)] at hi
            simp only [List.length_replicate] at hi
            have hlen : s.2.pc - b < code.length := by
              cases hl : decide (s.2.pc - b < code.length) with
              | true => exact of_decide_eq_true hl
              | false =>
                have := of_decide_eq_false hl
                rw [List.getElem?_eq_none (Nat.le_of_not_lt this)] at hi; cases hi
            have hp := he (s.2.pc - b) hlen
            have epc : b + (s.2.pc - b) = s.2.pc := by omega
            rw [epc, hi] at hp
            have hmem : ins ∈ code := List.mem_of_getElem? hi
            subst h1
            exact ⟨ins, hp, hs, hG ins hmem s.1 s.2, runN_wp he hG m _ s' h⟩
        · simp [hs] at h1

/-- A statement's big step as a guarded run, where it is inlined. -/
theorem Ev.wp {id : Nat} {s : Stmt} {g : Store} {l : String → Nat} {o : Out} (h : Ev id s g l o)
    {b r : Nat} (he : Emb prog (compileAt s b r) b)
    (hG : ∀ ins, ins ∈ compileAt s b r → ∀ g c, G g c ins) :
    Wp prog G o.n (g, ⟨b, id, l⟩)
      (fun s' => s' = (o.g, ⟨if o.ret then r else b + s.size, id, o.l⟩)) := by
  have he' : Emb (List.replicate b Instr.fence ++ compileAt s b r) (compileAt s b r) b := by
    intro i _
    rw [List.getElem?_append_right (by simp)]
    simp
  exact runN_wp he hG _ _ _ (h.run he')

end

/-! ### Checked

A loop with a `ret` inside a block: `x` counts from 1; at 3 the body
returns, which ends the block and not the statement after it. Thirteen
instructions are executed, and the compiled form run alone from pc 5
of a program that holds it there agrees. -/
namespace SeqCheck

def s : Stmt :=
  .seq (.block (.seq (.assign "x" (.lit 1))
        (.«while» .tt (.seq (.ite (.eq (.var "x") (.lit 3)) .ret .skip)
                           (.assign "x" (.add (.var "x") (.lit 1)))))))
       (.assign "y" (.var "x"))

def prog : List Instr := List.replicate 5 (.label "pad") ++ compile s 5

example : (evalS 0 20 s (fun _ _ => 0) (fun _ => 0)).map (fun o => (o.l "x", o.l "y", o.ret, o.n)) =
    some (3, 3, false, 13) := by decide

example : (runN prog 13 (fun _ _ => 0, ⟨5, 0, fun _ => 0⟩)).map (fun r => (r.2.pc, r.2.l "y")) =
    some (5 + s.size, 3) := by decide

end SeqCheck

/-- info: 'Model.Run.evalS_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evalS_run

end Run
end Model
