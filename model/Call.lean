-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine

/-!
# model/Call.lean

Calls by contract (PLAN.md, "x-calls-by-contract").

model/Refine.lean lets a client of a proved procedure prove its
invariant over the program with the procedure's abstract body and
read it off the program with the real body, and asks for the link a
check of the whole program with the real body inlined, by a pc map
written for that client: `simOK rmap progC progA`, by `decide`. The
callee's body is then checked again in every client, and every
client's map is a table of the callee's length.

Here the link is a theorem, proved once for every client. A callee is
a `Spec`: the body a client's proof sees, the body that runs, and the
pc map of the second onto the first, each counted from the body's own
first instruction. A `Contract` is the callees with the words and
locals that are theirs alone. Of a contract, once and of the callees
alone, `Contract.ok`: each real body, compiled as a program of its
own, passes model/Refine.lean's `simOK` against its abstract body by
its map (and the bodies are closed, the map is as long as the body
and begins at the abstract body's first instruction, no jump leaves
the body). Of a client, written as one statement `sA` with the
abstract bodies at its calls, one pass over the ABSTRACT program:
`respects (K.rmap sA) (compile sA 0)`, which says its instructions
read nothing that is the callees' own. Then

    Contract.simOK_inline :
      simOK (K.rmap sA) (compile (K.inline sA) 0) (compile sA 0) = true
    Contract.refines : every state the client reaches with the real
      bodies projects to a state it reaches with the abstract ones

where `K.inline sA` is the client with each call of an abstract body
made the call of its real one (the call's text kept), and `K.rmap sA`
keeps every word and local but the callees' own, with the pc map
`K.phi sA` constructed from the client's statement: its own
instructions go to themselves, moved by the bodies' sizes, and a
body's go by its callee's map. No instruction of the program with the
real bodies is examined, and no table is written.

`simOK_inline_of` is the same for a client whose theorems are stated
with its own map, one that keeps a part of what the contract's keeps
(a list of the client's words): the client's map must drop the
callees' own (`K.drops`) and the abstract program must read only what
it keeps (`respects` again, of that map).

How. `frag` is the induction over the client's statement: where the
abstract statement's instructions sit in the abstract program and
the map is the constructed one, each instruction of the statement
with the real bodies stutters or matches. A client's own instruction
matches itself (`leaf`), a branch or a jump matches with its targets
moved, and at a call of a callee `lift` carries the callee's own
check to where the client put the two bodies: a closed statement
compiles to the same instructions at any place, moved
(`compileAt_of_closed`), and `simOK`'s tests are of differences of
pcs.

What a call recognises. `K.inline` and `K.phi` find a call's callee
by the call's body being a spec's abstract body, by decidable
equality of statements; the text is not read. A call of anything
else is the client's own code and is entered.

What this does not carry is what model/Refine.lean does not: liveness
(a real body that never returns is a stutter), and anything said of
the flat program's own pcs or instructions: a bound counted in
instructions, x86-TSO (model/TSO.lean's storeFree and model/DRF.lean
read the listing), and emission, which compares printed text. A
`switch` or a `ctxinit` among a client's own instructions fails
`respects`, as it fails `simOK`.
-/

set_option warningAsError true

namespace Model

deriving instance DecidableEq for Stmt

namespace Call

/-- One callee: the body a client's proof sees, the body that runs,
and the pc map of the second onto the first, each relative to the
body's own first instruction. -/
structure Spec where
  abs : Stmt
  conc : Stmt
  map : List Nat

/-- A contract: the callees, and the words and locals that are the
callees' own, which a client's projection drops. -/
structure Contract where
  privW : List String
  privL : List String
  specs : List Spec

/-- A callee's own map: its table, and past it the abstract body's end. -/
def Spec.phi0 (sp : Spec) (i : Nat) : Nat := sp.map.getD i sp.abs.size

/-- An instruction moved `d` places down a listing. -/
def shift (d : Nat) : Instr → Instr
  | .br c t => .br c (t + d)
  | .jmp t => .jmp (t + d)
  | i => i

/-- No `ret` outside a `block`: the statement compiles to the same
instructions whatever the enclosing function's end. -/
def closed : Stmt → Bool
  | .ret => false
  | .seq a b => closed a && closed b
  | .ite _ t e => closed t && closed e
  | .«while» _ b => closed b
  | .call _ b => closed b
  | .ghost b => closed b
  | _ => true

/-- Every successor of every instruction is in the listing or is its
end. -/
def succsIn (code : List Instr) : Bool :=
  (List.range code.length).all fun p =>
    match code[p]? with
    | some ins => (ins.succs p).all (fun q => decide (q ≤ code.length))
    | none => true

namespace Contract
variable (K : Contract)

/-- A client keeps every word but the callees' own, -/
def keepW (w : String) : Bool := !K.privW.contains w
/-- and every local but theirs. -/
def keepL (x : String) : Bool := !K.privL.contains x

/-- The contract's map with a given pc map. -/
def rmapOf (f : Nat → Nat) : RMap := { keepW := K.keepW, keepL := K.keepL, φ := f }

/-- The callee whose abstract body is `b`. -/
def find (b : Stmt) : Option Spec := K.specs.find? (fun sp => decide (sp.abs = b))

/-- The client with the real bodies: each call of an abstract body
becomes the call of its real one, the text kept. -/
def inline : Stmt → Stmt
  | .seq a b => .seq (inline a) (inline b)
  | .ite c t e => .ite c (inline t) (inline e)
  | .«while» c b => .«while» c (inline b)
  | .call text b =>
    match K.find b with
    | some sp => .call text sp.conc
    | none => .call text (inline b)
  | .ghost b => .ghost (inline b)
  | .block b => .block (inline b)
  | s => s

/-- The pc map, constructed: the client's own instructions go to
themselves, moved by the bodies' sizes; a body's by its callee's map. -/
def phi : Stmt → Nat → Nat
  | .skip, _ => 0
  | .seq a b, i =>
    if i < (K.inline a).size then phi a i else a.size + phi b (i - (K.inline a).size)
  | .ite _ t e, i =>
    if i = 0 then 0
    else if i ≤ (K.inline t).size + 1 then 1 + phi t (i - 1)
    else t.size + 2 + phi e (i - (K.inline t).size - 2)
  | .«while» _ b, i =>
    if i = 0 then 0
    else if i ≤ (K.inline b).size + 1 then 1 + phi b (i - 1)
    else b.size + 2
  | .call _ b, i =>
    match K.find b with
    | some sp => sp.phi0 i
    | none => phi b i
  | .ghost b, i => phi b i
  | .block b, i => phi b i
  | _, i => i

/-- A callee alone meets the contract: its real body, as a program of
its own, stutter-refines its abstract one by its map. -/
def specOK (sp : Spec) : Bool :=
  closed sp.abs && closed sp.conc && sp.map.length == sp.conc.size && sp.phi0 0 == 0 &&
  succsIn (compile sp.conc 0) &&
  simOK (K.rmapOf (sp.phi0)) (compile sp.conc 0) (compile sp.abs 0)

/-- Every callee meets the contract: the theorem about the callees
alone, a `decide` over their bodies and no client's. -/
def ok : Bool := K.specs.all K.specOK

/-- A client's map: the contract's kept words and locals, and the pc
map constructed from the client's statement. -/
def rmap (sA : Stmt) : RMap := K.rmapOf (K.phi sA)

end Contract

/-! ## Compilation: lengths, moving, closed statements -/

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

theorem compileAt_shift (d : Nat) : ∀ (s : Stmt) (b r : Nat),
    compileAt s (b + d) (r + d) = (compileAt s b r).map (shift d)
  | .skip, _, _ => rfl
  | .seq a c, b, r => by
    simp only [compileAt, List.map_append, compileAt_length]
    rw [compileAt_shift d a b r, ← compileAt_shift d c (b + a.size) r]
    congr 2; omega
  | .assign _ _, _, _ => rfl
  | .load _ _, _, _ => rfl
  | .store _ _, _, _ => rfl
  | .fetchAdd _ _ _, _, _ => rfl
  | .cas _ _ _ _, _, _ => rfl
  | .xchg _ _ _, _, _ => rfl
  | .choose _ _, _, _ => rfl
  | .ite _ t e, b, r => by
    simp only [compileAt, List.map_append, compileAt_length, List.map_cons, List.map_nil, shift]
    rw [← compileAt_shift d t (b + 1) r, ← compileAt_shift d e (b + 1 + t.size + 1) r]
    have e1 : b + d + 1 = b + 1 + d := by omega
    have e2 : b + 1 + d + t.size + 1 = b + 1 + t.size + 1 + d := by omega
    have e3 : b + 1 + t.size + 1 + d + e.size = b + 1 + t.size + 1 + e.size + d := by omega
    rw [e1, e2, e3]
  | .«while» _ body, b, r => by
    simp only [compileAt, List.map_append, compileAt_length, List.map_cons, List.map_nil, shift]
    rw [← compileAt_shift d body (b + 1) r]
    have e1 : b + d + 1 = b + 1 + d := by omega
    have e2 : b + 1 + d + body.size + 1 = b + 1 + body.size + 1 + d := by omega
    rw [e1, e2]
  | .label _, _, _ => rfl
  | .prim _, _, _ => rfl
  | .fence, _, _ => rfl
  | .switch _ _, _, _ => rfl
  | .ctxinit _ _, _, _ => rfl
  | .call _ body, b, r => by simp only [compileAt]; exact compileAt_shift d body b r
  | .ghost body, b, r => by simp only [compileAt]; exact compileAt_shift d body b r
  | .block body, b, r => by
    simp only [compileAt]
    rw [← compileAt_shift d body b (b + body.size)]
    congr 1; omega
  | .ret, _, _ => rfl

theorem compileAt_closed : ∀ (s : Stmt) (b r r' : Nat), closed s = true →
    compileAt s b r = compileAt s b r'
  | .skip, _, _, _, _ => rfl
  | .seq a c, b, r, r', h => by
    simp only [closed, Bool.and_eq_true] at h
    simp only [compileAt, compileAt_length]
    rw [compileAt_closed a b r r' h.1, compileAt_closed c _ r r' h.2]
  | .assign _ _, _, _, _, _ => rfl
  | .load _ _, _, _, _, _ => rfl
  | .store _ _, _, _, _, _ => rfl
  | .fetchAdd _ _ _, _, _, _, _ => rfl
  | .cas _ _ _ _, _, _, _, _ => rfl
  | .xchg _ _ _, _, _, _, _ => rfl
  | .choose _ _, _, _, _, _ => rfl
  | .ite _ t e, b, r, r', h => by
    simp only [closed, Bool.and_eq_true] at h
    simp only [compileAt, compileAt_length]
    rw [compileAt_closed t _ r r' h.1, compileAt_closed e _ r r' h.2]
  | .«while» _ body, b, r, r', h => by
    simp only [closed] at h
    simp only [compileAt, compileAt_length]
    rw [compileAt_closed body _ r r' h]
  | .label _, _, _, _, _ => rfl
  | .prim _, _, _, _, _ => rfl
  | .fence, _, _, _, _ => rfl
  | .switch _ _, _, _, _, _ => rfl
  | .ctxinit _ _, _, _, _, _ => rfl
  | .call _ body, b, r, r', h => by
    simp only [closed] at h
    simp only [compileAt]; exact compileAt_closed body b r r' h
  | .ghost body, b, r, r', h => by
    simp only [closed] at h
    simp only [compileAt]; exact compileAt_closed body b r r' h
  | .block _, _, _, _, _ => rfl
  | .ret, _, _, _, h => by simp [closed] at h

/-- A closed statement anywhere is its own program, moved. -/
theorem compileAt_of_closed {s : Stmt} (h : closed s = true) (b r : Nat) :
    compileAt s b r = (compile s 0).map (shift b) := by
  have := compileAt_shift b s 0 0
  simp only [Nat.zero_add] at this
  rw [compileAt_closed s b r b h, this]; rfl

/-! ## A callee's check, in a client -/

theorem effectFree_shift (m : RMap) (d : Nat) (ins : Instr) :
    (shift d ins).effectFree m = ins.effectFree m := by
  cases ins <;> rfl

theorem readsKept_shift (m : RMap) (d : Nat) (ins : Instr) :
    (shift d ins).readsKept m = ins.readsKept m := by
  cases ins <;> rfl

theorem succs_shift (d p : Nat) (ins : Instr) {q : Nat} (h : q ∈ (shift d ins).succs (d + p)) :
    ∃ q0, q0 ∈ ins.succs p ∧ q = d + q0 := by
  cases ins <;> simp [shift, Instr.succs] at h ⊢ <;> omega

theorem absSucc_shift (d pa : Nat) (ins : Instr) {q : Nat} (h : ins.absSucc pa = some q) :
    (shift d ins).absSucc (d + pa) = some (d + q) := by
  cases ins with
  | jmp t => simp [shift, Instr.absSucc] at h ⊢; omega
  | br c t =>
    cases c <;> simp [shift, Instr.absSucc] at h ⊢; omega
  | label _ => simp [shift, Instr.absSucc] at h ⊢; omega
  | prim _ => simp [shift, Instr.absSucc] at h ⊢; omega
  | fence => simp [shift, Instr.absSucc] at h ⊢; omega
  | _ => simp [Instr.absSucc] at h

theorem Expr.kept_phi (m : RMap) (f : Nat → Nat) (e : Expr) : e.kept { m with φ := f } = e.kept m := by
  induction e <;> simp_all [Expr.kept]

theorem Cond.kept_phi (m : RMap) (f : Nat → Nat) (c : Cond) : c.kept { m with φ := f } = c.kept m := by
  induction c <;> simp_all [Cond.kept, Expr.kept_phi]

theorem Ref.idxKept_phi (m : RMap) (f : Nat → Nat) (r : Ref) : r.idxKept { m with φ := f } = r.idxKept m := by
  cases r with | mk nm idx => cases idx <;> simp [Ref.idxKept, Expr.kept_phi]

theorem readsKept_phi (m : RMap) (f : Nat → Nat) (ins : Instr) :
    ins.readsKept { m with φ := f } = ins.readsKept m := by
  cases ins <;> simp [Instr.readsKept, Expr.kept_phi, Cond.kept_phi, Ref.idxKept_phi]

theorem effectFree_phi (m : RMap) (f : Nat → Nat) (ins : Instr) :
    ins.effectFree { m with φ := f } = ins.effectFree m := by
  cases ins <;> rfl

/-- What `simOK` asks of the instruction at `p`. -/
def instrOK (m : RMap) (Pa : List Instr) (p : Nat) (ins : Instr) : Bool :=
  stutterOK m p ins || matchOK m Pa p ins

theorem simOK_iff (m : RMap) (Pc Pa : List Instr) :
    simOK m Pc Pa = true ↔ ∀ p ins, Pc[p]? = some ins → instrOK m Pa p ins = true := by
  unfold simOK
  rw [List.all_eq_true]
  constructor
  · intro h p ins hp
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hp
    have := h p (List.mem_range.2 hlt)
    rw [hp] at this; exact this
  · intro h p _
    cases hp : Pc[p]? with
    | none => rfl
    | some ins => exact h p ins hp

/-- A body that refines its abstract one as a program of its own does
so wherever a client puts the two. -/
theorem lift (m : RMap) (f0 : Nat → Nat) (cC cA Pa : List Instr) (bC bA : Nat)
    (hsim : simOK { m with φ := f0 } cC cA = true) (hin : succsIn cC = true)
    (hφ : ∀ i, i ≤ cC.length → m.φ (bC + i) = bA + f0 i)
    (hA : ∀ j ins, cA[j]? = some ins → Pa[bA + j]? = some (shift bA ins))
    (i : Nat) (ins : Instr) (hi : (cC.map (shift bC))[i]? = some ins) :
    instrOK m Pa (bC + i) ins = true := by
  rw [List.getElem?_map] at hi
  cases h0 : cC[i]? with
  | none => rw [h0] at hi; simp at hi
  | some ins0 =>
    rw [h0] at hi; simp at hi; subst hi
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h0
    have hsucc : ∀ q ∈ ins0.succs i, q ≤ cC.length := by
      have := List.all_eq_true.1 hin i (List.mem_range.2 hlt)
      rw [h0] at this
      intro q hq
      exact of_decide_eq_true (List.all_eq_true.1 this q hq)
    have hφs : ∀ q ∈ (shift bC ins0).succs (bC + i), ∃ q0, q0 ∈ ins0.succs i ∧ m.φ q = bA + f0 q0 := by
      intro q hq
      obtain ⟨q0, hq0, rfl⟩ := succs_shift bC i ins0 hq
      exact ⟨q0, hq0, hφ q0 (hsucc q0 hq0)⟩
    have hφi := hφ i (Nat.le_of_lt hlt)
    have h := (simOK_iff _ _ _).1 hsim i ins0 h0
    unfold instrOK at h ⊢
    rw [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · left
      simp only [stutterOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h ⊢
      rw [effectFree_phi] at h
      refine ⟨by rw [effectFree_shift]; exact h.1, fun q hq => ?_⟩
      obtain ⟨q0, hq0, e⟩ := hφs q hq
      rw [e, hφi, h.2 q0 hq0]
    · right
      unfold matchOK at h ⊢
      show (match Pa[m.φ (bC + i)]? with | none => false | some insA => _) = true
      cases hA0 : cA[f0 i]? with
      | none => rw [show ({ m with φ := f0 } : RMap).φ i = f0 i from rfl, hA0] at h; simp at h
      | some insA0 =>
        rw [show ({ m with φ := f0 } : RMap).φ i = f0 i from rfl, hA0] at h
        rw [hφi, hA _ _ hA0]
        simp only [Bool.or_eq_true] at h ⊢
        rcases h with h | h
        · left
          have h1 : m.φ (bC + i + 1) = bA + f0 (i + 1) := hφ (i + 1) hlt
          have ht : ∀ t ∈ ins0.succs i, m.φ (t + bC) = f0 t + bA := fun t ht => by
            rw [Nat.add_comm t, hφ t (hsucc t ht)]; omega
          cases ins0 <;> cases insA0 <;>
            simp [shift, Cond.kept_phi, Expr.kept_phi, Ref.idxKept_phi, Instr.readsKept] at h ⊢ <;>
            (try simp only [Instr.succs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq] at ht) <;>
            first
            | exact ⟨h.1, by omega⟩
            | exact ⟨⟨h.1.1, by omega⟩, by omega⟩
            | omega
        · right
          simp only [Bool.and_eq_true] at h ⊢
          obtain ⟨hef, hq⟩ := h
          rw [effectFree_phi] at hef
          refine ⟨by rw [effectFree_shift]; exact hef, ?_⟩
          cases hs : insA0.absSucc (f0 i) with
          | none => rw [hs] at hq; simp at hq
          | some q =>
            rw [hs] at hq
            rw [absSucc_shift bA (f0 i) insA0 hs]
            simp only [List.all_eq_true, beq_iff_eq] at hq ⊢
            intro r hr
            obtain ⟨q0, hq0, e⟩ := hφs r hr
            rw [e, hq q0 hq0]

/-! ## The constructed map -/

theorem ifN {c : Prop} [Decidable c] {α : Type} (h : ¬c) (a b : α) : (if c then a else b) = b := by
  simp [h]
theorem ifP {c : Prop} [Decidable c] {α : Type} (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

namespace Contract
variable (K : Contract)

@[simp] theorem rmapOf_phi (f : Nat → Nat) : (K.rmapOf f).φ = f := rfl

theorem find_abs {b : Stmt} {sp : Spec} (h : K.find b = some sp) : sp.abs = b ∧ sp ∈ K.specs := by
  unfold find at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

theorem specOK_of (hK : K.ok = true) {b : Stmt} {sp : Spec} (h : K.find b = some sp) :
    K.specOK sp = true := List.all_eq_true.1 hK sp (K.find_abs h).2

/-- The map sends a statement's end to its abstract end. -/
theorem phi_end (hK : K.ok = true) : ∀ s : Stmt, K.phi s (K.inline s).size = s.size := by
  intro s
  induction s with
  | seq a b iha ihb =>
    simp only [phi, inline, Stmt.size]
    rw [ifN (by omega), Nat.add_sub_cancel_left, ihb]
  | ite c t e iht ihe =>
    simp only [phi, inline, Stmt.size]
    rw [ifN (by omega), ifN (by omega)]
    rw [show 1 + (K.inline t).size + 1 + (K.inline e).size - (K.inline t).size - 2 = (K.inline e).size by omega,
      ihe]; omega
  | «while» c b ih =>
    simp only [phi, inline, Stmt.size]
    rw [ifN (by omega), ifN (by omega)]; omega
  | call text b ih =>
    simp only [phi, inline]
    cases h : K.find b with
    | none => simpa [Stmt.size] using ih
    | some sp =>
      have hok := K.specOK_of hK h
      simp only [specOK, Bool.and_eq_true, beq_iff_eq] at hok
      simp only [Stmt.size, Spec.phi0]
      rw [← hok.1.1.1.2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _)]
      simp [(K.find_abs h).1]
  | ghost b ih => simpa [phi, inline, Stmt.size] using ih
  | block b ih => simpa [phi, inline, Stmt.size] using ih
  | _ => simp [phi, inline, Stmt.size]

/-- The map sends a statement's first pc to its abstract first pc. -/
theorem phi_zero (hK : K.ok = true) : ∀ s : Stmt, K.phi s 0 = 0 := by
  intro s
  induction s with
  | seq a b iha ihb =>
    simp only [phi]
    by_cases h : 0 < (K.inline a).size
    · rw [ifP h]; exact iha
    · have h0 : (K.inline a).size = 0 := by omega
      have := K.phi_end hK a
      rw [h0, iha] at this
      rw [ifN h, h0, Nat.sub_zero, ihb]; omega
  | call text b ih =>
    simp only [phi]
    cases h : K.find b with
    | none => exact ih
    | some sp =>
      have hok := K.specOK_of hK h
      simp only [specOK, Bool.and_eq_true, beq_iff_eq] at hok
      exact hok.1.1.2
  | ghost b ih => simpa [phi] using ih
  | block b ih => simpa [phi] using ih
  | _ => simp [phi]

/-! ## The client's check, by its structure -/

/-- `a == a` on `Nat`, by computation. Without it instance search
proves it through `Nat.instTransOrd`, which rests on
`Classical.choice`, and so would every client's carry. -/
local instance (priority := high) natReflBEq : ReflBEq Nat := ⟨decide_eq_true rfl⟩

theorem getElem?_single {α : Type} {a b : α} {i : Nat} (h : [a][i]? = some b) : i = 0 ∧ a = b := by
  cases i with
  | zero => simpa using h
  | succ i => simp at h

/-- One of the client's own instructions, the same in both programs. -/
theorem leaf (m : RMap) (Pa : List Instr) (hr : respects m Pa = true) {ins : Instr} {bA bC : Nat}
    (hb : ∀ c t, ins ≠ .br c t) (hj : ∀ t, ins ≠ .jmp t)
    (hA : Pa[bA]? = some ins) (h0 : m.φ bC = bA) (h1 : m.φ (bC + 1) = bA + 1) :
    instrOK m Pa bC ins = true := by
  have hk : ins.readsKept m = true := List.all_eq_true.1 hr ins (List.mem_of_getElem? hA)
  unfold instrOK matchOK
  rw [h0, hA, Bool.or_eq_true]; right
  cases ins <;> simp_all [Instr.readsKept]

theorem app_left {α : Type} {l1 l2 : List α} {j : Nat} {x : α} (h : l1[j]? = some x) :
    (l1 ++ l2)[j]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem app_right {α : Type} {l1 l2 : List α} {j k : Nat} {x : α} (hk : k = l1.length + j)
    (h : l2[j]? = some x) : (l1 ++ l2)[k]? = some x := by
  subst hk; rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h

theorem app_cases {α : Type} {l1 l2 : List α} {i : Nat} {x : α} (h : (l1 ++ l2)[i]? = some x) :
    l1[i]? = some x ∨ ∃ k, i = l1.length + k ∧ l2[k]? = some x := by
  by_cases hi : i < l1.length
  · left; rwa [List.getElem?_append_left hi] at h
  · right
    rw [List.getElem?_append_right (by omega)] at h
    exact ⟨i - l1.length, by omega, h⟩

theorem phi_seq_a (hK : K.ok = true) (a b : Stmt) {i : Nat} (hi : i ≤ (K.inline a).size) :
    K.phi (.seq a b) i = K.phi a i := by
  simp only [phi]
  by_cases h : i < (K.inline a).size
  · rw [ifP h]
  · have e : i = (K.inline a).size := by omega
    rw [ifN h, e, Nat.sub_self, K.phi_zero hK, K.phi_end hK]; rfl

theorem phi_seq_b (a b : Stmt) (i : Nat) :
    K.phi (.seq a b) ((K.inline a).size + i) = a.size + K.phi b i := by
  simp only [phi]
  rw [ifN (by omega), Nat.add_sub_cancel_left]

theorem phi_ite_t (c : Cond) (t e : Stmt) {i : Nat} (hi : i ≤ (K.inline t).size) :
    K.phi (.ite c t e) (1 + i) = 1 + K.phi t i := by
  simp only [phi]
  rw [ifN (by omega), ifP (by omega), Nat.add_sub_cancel_left]

theorem phi_ite_e (c : Cond) (t e : Stmt) (i : Nat) :
    K.phi (.ite c t e) (1 + (K.inline t).size + 1 + i) = 1 + t.size + 1 + K.phi e i := by
  simp only [phi]
  rw [ifN (by omega), ifN (by omega)]
  rw [show 1 + (K.inline t).size + 1 + i - (K.inline t).size - 2 = i by omega]; omega

theorem phi_while_b (c : Cond) (b : Stmt) {i : Nat} (hi : i ≤ (K.inline b).size) :
    K.phi (.«while» c b) (1 + i) = 1 + K.phi b i := by
  simp only [phi]
  rw [ifN (by omega), ifP (by omega), Nat.add_sub_cancel_left]

theorem phi_while_end (c : Cond) (b : Stmt) :
    K.phi (.«while» c b) (1 + (K.inline b).size + 1) = 1 + b.size + 1 := by
  simp only [phi]
  rw [ifN (by omega), ifN (by omega)]; omega

set_option hygiene false in
/-- One of the client's own data instructions. -/
macro "leaf_case" : tactic =>
  `(tactic| (intro bA bC rA rC hA hφ _ i ins hi
             simp only [inline, compileAt] at hi
             obtain ⟨rfl, rfl⟩ := getElem?_single hi
             exact leaf _ Pa hr (by intros; simp) (by intros; simp)
               (by simpa [compileAt] using hA 0 _ rfl)
               (by simpa [phi] using hφ 0 (Nat.zero_le _))
               (by simpa [phi, inline, Stmt.size] using hφ 1 (by simp [inline, Stmt.size]))))

/-- The client's check, by the client's structure: where the abstract
statement's instructions sit in `Pa` and the map is the constructed
one, every instruction of the statement with the real bodies stutters
or matches. -/
theorem frag (hK : K.ok = true) (f : Nat → Nat) (Pa : List Instr)
    (hr : respects (K.rmapOf f) Pa = true) :
    ∀ (s : Stmt) (bA bC rA rC : Nat),
      (∀ j ins, (compileAt s bA rA)[j]? = some ins → Pa[bA + j]? = some ins) →
      (∀ i, i ≤ (K.inline s).size → f (bC + i) = bA + K.phi s i) →
      f rC = rA →
      ∀ i ins, (compileAt (K.inline s) bC rC)[i]? = some ins →
        instrOK (K.rmapOf f) Pa (bC + i) ins = true := by
  intro s
  induction s with
  | skip => intro bA bC rA rC hA hφ _ i ins hi; simp [inline, compileAt] at hi
  | seq a b iha ihb =>
    intro bA bC rA rC hA hφ hrr i ins hi
    simp only [inline, compileAt, compileAt_length] at hi hA
    rcases app_cases hi with h | ⟨k, rfl, h⟩
    · have hlt : i < (K.inline a).size := by
        have := (List.getElem?_eq_some_iff.1 h).1; rwa [compileAt_length] at this
      exact iha bA bC rA rC (fun j ins hj => hA j ins (app_left hj))
        (fun i' hi' => by
          have := hφ i' (by simp only [inline, Stmt.size]; omega)
          rwa [K.phi_seq_a hK a b hi'] at this) hrr i ins h
    · rw [compileAt_length]
      have := ihb (bA + a.size) (bC + (K.inline a).size) rA rC
        (fun j ins hj => by
          rw [Nat.add_assoc]; exact hA _ ins (app_right (by rw [compileAt_length]) hj))
        (fun i' hi' => by
          have := hφ ((K.inline a).size + i') (by simp only [inline, Stmt.size]; omega)
          rw [K.phi_seq_b] at this
          rw [Nat.add_assoc, this]; omega) hrr k ins h
      rwa [Nat.add_assoc] at this
  | ite c t e iht ihe =>
    intro bA bC rA rC hA hφ hrr i ins hi
    simp only [inline, compileAt, compileAt_length] at hi hA
    have hφ0 : f bC = bA := by simpa [phi] using hφ 0 (Nat.zero_le _)
    have hφt : ∀ i', i' ≤ (K.inline t).size → f (bC + 1 + i') = bA + 1 + K.phi t i' := fun i' hi' => by
      have := hφ (1 + i') (by simp only [inline, Stmt.size]; omega)
      rw [K.phi_ite_t c t e hi'] at this
      rw [Nat.add_assoc, this]; omega
    have hφe : ∀ i', i' ≤ (K.inline e).size →
        f (bC + 1 + (K.inline t).size + 1 + i') = bA + 1 + t.size + 1 + K.phi e i' := fun i' hi' => by
      have := hφ (1 + (K.inline t).size + 1 + i') (by simp only [inline, Stmt.size]; omega)
      rw [K.phi_ite_e] at this
      rw [show bC + 1 + (K.inline t).size + 1 + i' = bC + (1 + (K.inline t).size + 1 + i') by omega, this]
      omega
    rcases app_cases hi with h1 | ⟨k, rfl, h1⟩
    · rcases app_cases h1 with h2 | ⟨k, rfl, h2⟩
      · rcases app_cases h2 with h3 | ⟨k, rfl, h3⟩
        · -- the branch
          obtain ⟨rfl, rfl⟩ := getElem?_single h3
          have hbr := hA 0 _ (app_left (app_left (app_left rfl)))
          have hk : c.kept (K.rmapOf f) = true := by
            have := List.all_eq_true.1 hr _ (List.mem_of_getElem? hbr)
            simpa [Instr.readsKept] using this
          have e1 := hφt 0 (Nat.zero_le _)
          have e2 := hφe 0 (Nat.zero_le _)
          rw [K.phi_zero hK] at e1 e2
          unfold instrOK matchOK
          rw [Bool.or_eq_true]; right
          simp only [Nat.add_zero] at hbr e1 e2 ⊢
          show (match Pa[f bC]? with | none => false | some insA => _) = true
          rw [hφ0, hbr]
          simp only [rmapOf] at hk ⊢
          simp [hk, hφ0, e1, e2]
        · -- the then-arm
          have := iht (bA + 1) (bC + 1) rA rC
            (fun j ins hj => by
              rw [Nat.add_assoc]; exact hA _ ins (app_left (app_left (app_right rfl hj))))
            hφt hrr k ins h3
          rwa [Nat.add_assoc] at this
      · -- the jump over the else-arm
        obtain ⟨rfl, rfl⟩ := getElem?_single h2
        have hj := hA (1 + t.size) _ (app_left (app_right (j := 0) (by simp [compileAt_length]; omega) rfl))
        have e1 := hφt (K.inline t).size (Nat.le_refl _)
        have e2 := hφe (K.inline e).size (Nat.le_refl _)
        rw [K.phi_end hK] at e1 e2
        unfold instrOK matchOK
        rw [Bool.or_eq_true]; right
        simp only [List.length_append, List.length_cons, List.length_nil, compileAt_length, Nat.add_zero,
          Nat.zero_add] at hj e1 e2 ⊢
        show (match Pa[f (bC + (1 + (K.inline t).size))]? with | none => false | some insA => _) = true
        rw [← Nat.add_assoc, e1, Nat.add_assoc, hj]
        simp only [rmapOf]
        simp [e2]
    · -- the else-arm
      have := ihe (bA + 1 + t.size + 1) (bC + 1 + (K.inline t).size + 1) rA rC
        (fun j ins hj => by
          have := hA (1 + t.size + 1 + j) ins (app_right (by simp [compileAt_length]; omega) hj)
          rwa [show bA + (1 + t.size + 1 + j) = bA + 1 + t.size + 1 + j by omega] at this)
        hφe hrr k ins h1
      simp only [List.length_append, List.length_cons, List.length_nil, compileAt_length]
      rwa [show bC + 1 + (K.inline t).size + 1 + k = bC + (0 + 1 + (K.inline t).size + 1 + k) by omega] at this
  | «while» c b ih =>
    intro bA bC rA rC hA hφ hrr i ins hi
    simp only [inline, compileAt, compileAt_length] at hi hA
    have hφ0 : f bC = bA := by simpa [phi] using hφ 0 (Nat.zero_le _)
    have hφb : ∀ i', i' ≤ (K.inline b).size → f (bC + 1 + i') = bA + 1 + K.phi b i' := fun i' hi' => by
      have := hφ (1 + i') (by simp only [inline, Stmt.size]; omega)
      rw [K.phi_while_b c b hi'] at this
      rw [Nat.add_assoc, this]; omega
    have hφe : f (bC + 1 + (K.inline b).size + 1) = bA + 1 + b.size + 1 := by
      have := hφ (1 + (K.inline b).size + 1) (by simp only [inline, Stmt.size]; omega)
      rw [K.phi_while_end] at this
      rw [show bC + 1 + (K.inline b).size + 1 = bC + (1 + (K.inline b).size + 1) by omega, this]; omega
    rcases app_cases hi with h1 | ⟨k, rfl, h1⟩
    · rcases app_cases h1 with h2 | ⟨k, rfl, h2⟩
      · -- the branch
        obtain ⟨rfl, rfl⟩ := getElem?_single h2
        have hbr := hA 0 _ (app_left (app_left rfl))
        have hk : c.kept (K.rmapOf f) = true := by
          have := List.all_eq_true.1 hr _ (List.mem_of_getElem? hbr)
          simpa [Instr.readsKept] using this
        have e1 := hφb 0 (Nat.zero_le _)
        rw [K.phi_zero hK] at e1
        unfold instrOK matchOK
        rw [Bool.or_eq_true]; right
        simp only [Nat.add_zero] at hbr e1 ⊢
        show (match Pa[f bC]? with | none => false | some insA => _) = true
        rw [hφ0, hbr]
        simp only [rmapOf] at hk ⊢
        simp [hk, hφ0, e1, hφe]
      · -- the body
        have := ih (bA + 1) (bC + 1) rA rC
          (fun j ins hj => by
            rw [Nat.add_assoc]; exact hA _ ins (app_left (app_right rfl hj)))
          hφb hrr k ins h2
        rwa [Nat.add_assoc] at this
    · -- the jump back
      obtain ⟨rfl, rfl⟩ := getElem?_single h1
      have hj := hA (1 + b.size) _ (app_right (j := 0) (by simp [compileAt_length]; omega) rfl)
      have e1 := hφb (K.inline b).size (Nat.le_refl _)
      rw [K.phi_end hK] at e1
      unfold instrOK matchOK
      rw [Bool.or_eq_true]; right
      simp only [List.length_append, List.length_cons, List.length_nil, compileAt_length, Nat.add_zero,
        Nat.zero_add] at hj e1 ⊢
      show (match Pa[f (bC + (1 + (K.inline b).size))]? with | none => false | some insA => _) = true
      rw [← Nat.add_assoc, e1, Nat.add_assoc, hj]
      simp only [rmapOf]
      simp [hφ0]
  | call text b ih =>
    intro bA bC rA rC hA hφ hrr i ins hi
    cases h : K.find b with
    | none =>
      simp only [inline, h, compileAt] at hi
      exact ih bA bC rA rC (by simpa [compileAt] using hA)
        (fun i' hi' => by simpa [phi, h] using hφ i' (by simpa [inline, h, Stmt.size] using hi')) hrr i ins hi
    | some sp =>
      obtain ⟨rfl, -⟩ := K.find_abs h
      have hok := K.specOK_of hK h
      simp only [specOK, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨c1, c2⟩, hlen⟩, -⟩, hin⟩, hsim⟩ := hok
      simp only [inline, h, compileAt] at hi
      rw [compileAt_of_closed c2] at hi
      refine lift (K.rmapOf f) sp.phi0 (compile sp.conc 0) (compile sp.abs 0) Pa bC bA hsim hin
        (fun i' hi' => ?_) (fun j ins hj => ?_) i ins hi
      · have := hφ i' (by simpa [inline, h, Stmt.size, compile, compileAt_length] using hi')
        simpa [phi, h] using this
      · refine hA j _ ?_
        simp only [compileAt]
        rw [compileAt_of_closed c1, List.getElem?_map, hj]; rfl
  | ghost b ih =>
    intro bA bC rA rC hA hφ hrr i ins hi
    simp only [inline, compileAt] at hi
    exact ih bA bC rA rC (by simpa [compileAt] using hA)
      (fun i' hi' => by simpa [phi] using hφ i' (by simpa [inline, Stmt.size] using hi')) hrr i ins hi
  | block b ih =>
    intro bA bC rA rC hA hφ _ i ins hi
    simp only [inline, compileAt] at hi
    refine ih bA bC (bA + b.size) (bC + (K.inline b).size) (by simpa [compileAt] using hA)
      (fun i' hi' => by simpa [phi] using hφ i' (by simpa [inline, Stmt.size] using hi')) ?_ i ins hi
    have := hφ (K.inline b).size (by simp [inline, Stmt.size])
    simpa [phi, K.phi_end hK] using this
  | ret =>
    intro bA bC rA rC hA hφ hrr i ins hi
    simp only [inline, compileAt] at hi
    obtain ⟨rfl, rfl⟩ := getElem?_single hi
    have hj : Pa[bA]? = some (.jmp rA) := by simpa [compileAt] using hA 0 _ rfl
    have hφ0 : f bC = bA := by simpa [phi] using hφ 0 (Nat.zero_le _)
    unfold instrOK matchOK
    rw [Bool.or_eq_true]; right
    show (match Pa[f (bC + 0)]? with | none => false | some insA => _) = true
    rw [Nat.add_zero, hφ0, hj]
    simp only [rmapOf]
    simp [hrr]
  | _ => leaf_case

/-! ## The map, tabulated

`phi` is a recursion on the statement, so one value costs a walk of
the client and a check that asks it at every pc costs the client
squared. `phiTab` is the same map as a list, built in one pass over
the statement with the abstract pc carried down and the list built
from the right; `phiT` reads it, and past the list is the abstract
program's end. `phiT_eq`: it IS `phi`, for a statement past whose end
`phi` is the abstract end (`tight`: one that ends in a loop, as every
test does), so a client whose map is `phiT` rests on nothing but the
construction. -/

/-- The map of `s` as a list, each entry moved by `off`, before `acc`. -/
def tabAux : Stmt → Nat → List Nat → List Nat
  | .skip, _, acc => acc
  | .seq a b, off, acc => tabAux a off (tabAux b (off + a.size) acc)
  | .ite _ t e, off, acc =>
    off :: tabAux t (off + 1) ((off + 1 + t.size) :: tabAux e (off + t.size + 2) acc)
  | .«while» _ b, off, acc => off :: tabAux b (off + 1) ((off + 1 + b.size) :: acc)
  | .call _ b, off, acc =>
    match K.find b with
    | some sp => sp.map.map (off + ·) ++ acc
    | none => tabAux b off acc
  | .ghost b, off, acc => tabAux b off acc
  | .block b, off, acc => tabAux b off acc
  | _, off, acc => off :: acc

/-- The map as a list: an entry for each pc of the client with the
real bodies. -/
def phiTab (s : Stmt) : List Nat := K.tabAux s 0 []

/-- The map, read from the list; past the list, the abstract
program's end. -/
def phiT (s : Stmt) (p : Nat) : Nat := (K.phiTab s).getD p s.size

/-- Past the statement's end the constructed map is the abstract end:
the statement's last part is a loop, a callee's call or nothing. -/
def tight : Stmt → Bool
  | .skip => true
  | .seq _ b => tight b
  | .ite _ _ e => tight e
  | .«while» _ _ => true
  | .call _ b =>
    match K.find b with
    | some _ => true
    | none => tight b
  | .ghost b => tight b
  | .block b => tight b
  | _ => false

theorem map_range_getD {α β : Type} (f : α → β) (l : List α) (d : α) :
    l.map f = (List.range l.length).map (fun i => f (l.getD i d)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map] at h1
    simp [List.getD, List.getElem?_eq_getElem h1]

theorem range_split (a b : Nat) (f : Nat → Nat) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map (fun i => f (a + i)) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

theorem range_one (f : Nat → Nat) : (List.range 1).map f = [f 0] := rfl

theorem map_range_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left (fun i hi => h i (List.mem_range.1 hi))

theorem tabAux_eq (hK : K.ok = true) : ∀ (s : Stmt) (off : Nat) (acc : List Nat),
    K.tabAux s off acc = (List.range (K.inline s).size).map (fun i => off + K.phi s i) ++ acc := by
  intro s
  induction s with
  | skip => intro off acc; simp [tabAux, inline, Stmt.size]
  | seq a b iha ihb =>
    intro off acc
    simp only [tabAux, inline, Stmt.size]
    rw [iha, ihb, range_split, List.append_assoc]
    congr 1
    · exact map_range_congr fun i hi => by rw [K.phi_seq_a hK a b (Nat.le_of_lt hi)]
    · congr 1
      exact map_range_congr fun i _ => by rw [K.phi_seq_b]; omega
  | ite c t e iht ihe =>
    intro off acc
    simp only [tabAux, inline, Stmt.size]
    have h0 : K.phi (.ite c t e) 0 = 0 := by simp [phi]
    have h1 : K.phi (.ite c t e) (1 + (K.inline t).size) = 1 + t.size := by
      rw [K.phi_ite_t c t e (Nat.le_refl _), K.phi_end hK]
    have e1 : (List.range (K.inline t).size).map (fun i => off + K.phi (.ite c t e) (1 + i)) =
        (List.range (K.inline t).size).map (fun i => off + 1 + K.phi t i) :=
      map_range_congr fun i hi => by rw [K.phi_ite_t c t e (Nat.le_of_lt hi)]; omega
    have e2 : (List.range (K.inline e).size).map
          (fun i => off + K.phi (.ite c t e) (1 + (K.inline t).size + 1 + i)) =
        (List.range (K.inline e).size).map (fun i => off + t.size + 2 + K.phi e i) :=
      map_range_congr fun i _ => by rw [K.phi_ite_e]; omega
    rw [iht, ihe, range_split, range_split, range_split, range_one, range_one]
    simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
    rw [h0, h1, e1, e2]
    simp only [Nat.add_zero, Nat.add_assoc]
  | «while» c b ih =>
    intro off acc
    simp only [tabAux, inline, Stmt.size]
    have h0 : K.phi (.«while» c b) 0 = 0 := by simp [phi]
    have h1 : K.phi (.«while» c b) (1 + (K.inline b).size) = 1 + b.size := by
      rw [K.phi_while_b c b (Nat.le_refl _), K.phi_end hK]
    have e1 : (List.range (K.inline b).size).map (fun i => off + K.phi (.«while» c b) (1 + i)) =
        (List.range (K.inline b).size).map (fun i => off + 1 + K.phi b i) :=
      map_range_congr fun i hi => by rw [K.phi_while_b c b (Nat.le_of_lt hi)]; omega
    rw [ih, range_split, range_split, range_one, range_one]
    simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
    rw [h0, h1, e1]
    simp only [Nat.add_zero, Nat.add_assoc]
  | call text b ih =>
    intro off acc
    cases h : K.find b with
    | none => simpa [tabAux, inline, phi, h, Stmt.size] using ih off acc
    | some sp =>
      have hok := K.specOK_of hK h
      simp only [specOK, Bool.and_eq_true, beq_iff_eq] at hok
      simp only [tabAux, inline, phi, h, Stmt.size]
      rw [← hok.1.1.1.2, map_range_getD (off + ·) sp.map sp.abs.size]; rfl
  | ghost b ih => intro off acc; simpa [tabAux, inline, phi, Stmt.size] using ih off acc
  | block b ih => intro off acc; simpa [tabAux, inline, phi, Stmt.size] using ih off acc
  | _ => intro off acc; simp [tabAux, inline, phi, Stmt.size, List.range_succ]

/-- The list is the constructed map at every pc. -/
theorem phiTab_eq (hK : K.ok = true) (s : Stmt) :
    K.phiTab s = (List.range (K.inline s).size).map (K.phi s) := by
  unfold phiTab
  rw [K.tabAux_eq hK]
  simp

theorem phiTab_length (hK : K.ok = true) (s : Stmt) : (K.phiTab s).length = (K.inline s).size := by
  rw [K.phiTab_eq hK]; simp

/-- Past a tight statement's end the constructed map is its abstract
end. -/
theorem phi_past (hK : K.ok = true) : ∀ (s : Stmt), K.tight s = true → ∀ i,
    (K.inline s).size ≤ i → K.phi s i = s.size := by
  intro s
  induction s with
  | skip => intro _ i _; simp [phi, Stmt.size]
  | seq a b iha ihb =>
    intro ht i hi
    simp only [inline, Stmt.size] at hi ⊢
    simp only [tight] at ht
    simp only [phi]
    rw [ifN (by omega), ihb ht (i - (K.inline a).size) (by omega)]
  | ite c t e iht ihe =>
    intro ht i hi
    simp only [inline, Stmt.size] at hi ⊢
    simp only [tight] at ht
    simp only [phi]
    rw [ifN (by omega), ifN (by omega), ihe ht (i - (K.inline t).size - 2) (by omega)]
    omega
  | «while» c b ih =>
    intro _ i hi
    simp only [inline, Stmt.size] at hi ⊢
    simp only [phi]
    rw [ifN (by omega), ifN (by omega)]; omega
  | call text b ih =>
    intro ht i hi
    cases h : K.find b with
    | none =>
      simp only [inline, h, Stmt.size] at hi
      simp only [tight, h] at ht
      simpa [phi, h, Stmt.size] using ih ht i hi
    | some sp =>
      have hok := K.specOK_of hK h
      simp only [specOK, Bool.and_eq_true, beq_iff_eq] at hok
      simp only [inline, h, Stmt.size] at hi
      simp only [phi, h, Stmt.size, Spec.phi0]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hok.1.1.1.2]; exact hi)]
      simp [(K.find_abs h).1]
  | ghost b ih =>
    intro ht i hi
    simpa [phi, inline, Stmt.size] using ih (by simpa [tight] using ht) i (by simpa [inline, Stmt.size] using hi)
  | block b ih =>
    intro ht i hi
    simpa [phi, inline, Stmt.size] using ih (by simpa [tight] using ht) i (by simpa [inline, Stmt.size] using hi)
  | _ => intro ht; simp [tight] at ht

/-- **The tabulated map is the constructed one**, for a statement
that ends in a loop. -/
theorem phiT_eq (hK : K.ok = true) (s : Stmt) (ht : K.tight s = true) : K.phiT s = K.phi s := by
  funext p
  unfold phiT
  rw [K.phiTab_eq hK]
  by_cases h : p < (K.inline s).size
  · simp [List.getD, h]
  · simp [List.getD, h, K.phi_past hK s ht p (by omega)]

/-- The tabulated map sends the first pc to the first. -/
theorem phiT_zero (hK : K.ok = true) (s : Stmt) (ht : K.tight s = true) : K.phiT s 0 = 0 := by
  rw [K.phiT_eq hK s ht]; exact K.phi_zero hK s

/-- Past the list the tabulated map is the abstract program's end. -/
theorem phiT_past (s : Stmt) {p : Nat} (h : (K.phiTab s).length ≤ p) : K.phiT s p = s.size := by
  unfold phiT
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- `f p v` for each of the first `n` pcs `p` and the list's entry `v`
there (`d` past the list), in one walk down the list. -/
def walkAll (f : Nat → Nat → Bool) (d : Nat) : List Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | [], p, n + 1 => f p d && walkAll f d [] (p + 1) n
  | x :: xs, p, n + 1 => f p x && walkAll f d xs (p + 1) n

theorem walkAll_get (f : Nat → Nat → Bool) (d : Nat) : ∀ (n : Nat) (l : List Nat) (p : Nat),
    walkAll f d l p n = true → ∀ i, i < n → f (p + i) (l.getD i d) = true := by
  intro n
  induction n with
  | zero => intro l p _ i hi; omega
  | succ n ih =>
    intro l p h i hi
    cases l with
    | nil =>
      simp only [walkAll, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
        have := ih [] (p + 1) h.2 i (by omega)
        rw [show p + (i + 1) = p + 1 + i by omega]; simpa using this
    | cons x xs =>
      simp only [walkAll, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
        have := ih xs (p + 1) h.2 i (by omega)
        rw [show p + (i + 1) = p + 1 + i by omega]; simpa using this

/-- **A check of the map at every pc, in one walk.** Asking the
tabulated map at each pc builds the list each time, in the kernel's
evaluation; this asks the list once. -/
theorem phiT_all (s : Stmt) (f : Nat → Nat → Bool) (n : Nat)
    (h : walkAll f s.size (K.phiTab s) 0 n = true) {p : Nat} (hp : p < n) : f p (K.phiT s p) = true := by
  have := walkAll_get f s.size n (K.phiTab s) 0 h p hp
  rwa [Nat.zero_add] at this

/-! ## The theorems -/

/-- **A call by contract.** A client written with the abstract bodies
whose instructions read nothing of the callees' own, with the real
bodies in their place, passes `simOK` by the constructed map: no
check of the program with the real bodies is run. -/
theorem simOK_inline (hK : K.ok = true) (sA : Stmt)
    (hr : respects (K.rmap sA) (compile sA 0) = true) :
    simOK (K.rmap sA) (compile (K.inline sA) 0) (compile sA 0) = true := by
  rw [simOK_iff]
  intro p ins hp
  have := K.frag hK (K.phi sA) (compile sA 0) hr sA 0 0 0 0
    (fun j ins hj => by simpa [compile] using hj) (fun i _ => by simp) (K.phi_zero hK sA) p ins hp
  rw [Nat.zero_add] at this; exact this

/-- Every state the client reaches with the real bodies projects to a
state it reaches with the abstract ones. -/
theorem refines (hK : K.ok = true) (sA : Stmt) (hr : respects (K.rmap sA) (compile sA 0) = true)
    {n : Nat} {s : Sys n} (h : Reach (compile (K.inline sA) 0) (init n) s) :
    ∃ s', Reach (compile sA 0) (init n) s' ∧ (K.rmap sA).absS s = (K.rmap sA).projS s' :=
  Reach_refines _ hr (K.simOK_inline hK sA hr) (K.phi_zero hK sA) h

/-- A map drops everything the contract's does. -/
def drops (m : RMap) : Bool :=
  K.privW.all (fun w => !m.keepW w) && K.privL.all (fun x => !m.keepL x)

end Contract

/-- `simOK` for a map that keeps less, where the abstract program
still reads kept state only. -/
theorem simOK_coarse {m m' : RMap} {Pc Pa : List Instr} (hφ : m'.φ = m.φ)
    (hW : ∀ w, m.keepW w = false → m'.keepW w = false)
    (hL : ∀ x, m.keepL x = false → m'.keepL x = false)
    (hr : respects m' Pa = true) (h : simOK m Pc Pa = true) : simOK m' Pc Pa = true := by
  rw [simOK_iff] at h ⊢
  intro p ins hp
  have hef : ins.effectFree m = true → ins.effectFree m' = true := by
    cases ins <;> simp [Instr.effectFree] <;> intros <;> simp_all
  have h := h p ins hp
  unfold instrOK at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · left
    simp only [stutterOK, Bool.and_eq_true] at h ⊢
    rw [hφ]; exact ⟨hef h.1, h.2⟩
  · right
    unfold matchOK at h ⊢
    rw [hφ]
    cases hA : Pa[m.φ p]? with
    | none => rw [hA] at h; simp at h
    | some insA =>
      rw [hA] at h
      have hkA : insA.readsKept m' = true := List.all_eq_true.1 hr insA (List.mem_of_getElem? hA)
      simp only [Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · left
        cases ins <;> cases insA <;> simp [Instr.readsKept] at h hkA ⊢ <;> simp_all
      · right
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨hef h.1, h.2⟩

namespace Contract
variable (K : Contract)

/-- The same for a client's own map that keeps a part of what the
contract's keeps: the form for a module whose theorems are stated
with its own list of kept words. -/
theorem simOK_inline_of (hK : K.ok = true) (sA : Stmt) (m : RMap) (hφ : m.φ = K.phi sA)
    (hd : K.drops m = true) (hrK : respects (K.rmap sA) (compile sA 0) = true)
    (hr : respects m (compile sA 0) = true) :
    simOK m (compile (K.inline sA) 0) (compile sA 0) = true := by
  simp only [drops, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hd
  refine simOK_coarse hφ (fun w hw => ?_) (fun x hx => ?_) hr (K.simOK_inline hK sA hrK)
  · exact hd.1 w (by simpa [rmap, rmapOf, keepW] using hw)
  · exact hd.2 x (by simpa [rmap, rmapOf, keepL] using hx)

/-! The composition theorem and the tabulated map rest on `propext`
and `Quot.sound` and nothing else: no client's carry takes
`Classical.choice` from here. -/

/-- info: 'Model.Call.Contract.simOK_inline' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms simOK_inline
/-- info: 'Model.Call.Contract.refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refines
/-- info: 'Model.Call.Contract.simOK_inline_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms simOK_inline_of
/-- info: 'Model.Call.Contract.phiT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms phiT_eq
/-- info: 'Model.Call.Contract.phiT_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms phiT_all

end Contract
end Call
end Model
