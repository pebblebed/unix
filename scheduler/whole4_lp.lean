-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lo

/-!
# scheduler/whole4_lp.lean

A typing of thread ids for the two listings (Linear PEB-1171): the
checker and its soundness for one instruction. NO THEOREM OF A
REACHABLE STATE IS HERE: the invariant built on this and its hand
edges are scheduler/whole4_ly.lean's, its two instances
scheduler/whole4_lz.lean's.

## What is typed

A predicate `P` on thread ids, true of 0. A VALUE has one of four
types, for the CPU numbered `i` that holds it:

    U   anything
    S   a thread with P (or NONE, which is 0)
    W   S, or the wake list's pending link (65)
    C   S, or CPU `i`'s own idle thread, `i + 1`

A WORD of the store has the type `wty` gives its array, decided by
name and not by prose:

    S   qhead, qtail, qnext, qprev, whead     at every index
    W   wnext                                 at every index
    C   current, prev, next                   at index `i`, for the
                                              CPU numbered `i`
    U   every other array

and of `qof`, typed U, the invariant says one thing more: a thread
that names a queue has P (`qof[τ] ≠ 0 → P τ`).

A LOCAL has the type an environment `Γ pc x` gives it at each pc:
the environment is a parameter here, and each listing's is a decided
function in the file that uses this one.

## What the checker asks of an instruction (`tyChk`)

It is plain; every tracked local it does not assign keeps a type
its successor's environment allows (`flowOK`); and

    assign x e    `e`'s type (`ety`: a typed local, NONE, the
                  pending link; anything else is U) is allowed for
                  `x` after
    load x r      the type of the word read (`rty`: a C word only
                  at index `me`, where `me` is the CPU's number) is
                  allowed for `x` after
    store r e     `wOK`: into an S or W word, a value of that type;
                  into a C word, at index `me`, a C value; into
                  `qof`, the literal 0, or anything at the index of
                  an S-typed local; into any other array, anything
    xchg x r e    both of the above
    fetchAdd, cas only on an untyped array that is not `qof`; the
                  local is untyped after
    choose x      `x` is untyped after

A local outside the tracked list is untyped at every pc.

`ty_exec`: an instruction that passes, run by a CPU whose locals
are typed on a store whose words are typed, leaves both typed. `P`
is fixed across the one instruction; a predicate that grows with
the state (a context once prepared stays prepared) is weakened to
the new state afterwards (`Ty.holds_mono`).
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

/-- The wake list's pending link, as the loop's listing has it. -/
def WPENDING : Nat := 65

/-- The type of a value. -/
inductive Ty where
  | U | S | W | C
  deriving DecidableEq, Repr

/-- A value of type `a` is a value of type `b`. -/
def Ty.le : Ty → Ty → Bool
  | _, .U => true
  | .S, .S => true
  | .S, .W => true
  | .S, .C => true
  | .W, .W => true
  | .C, .C => true
  | _, _ => false

/-- What a value of a type satisfies, held by the CPU numbered `i`. -/
def Ty.holds (P : Nat → Prop) (i : Nat) : Ty → Nat → Prop
  | .U, _ => True
  | .S, τ => P τ
  | .W, τ => P τ ∨ τ = WPENDING
  | .C, τ => P τ ∨ τ = i + 1

theorem Ty.holds_le {P : Nat → Prop} {i τ : Nat} {a b : Ty} (h : a.le b = true)
    (ha : a.holds P i τ) : b.holds P i τ := by
  cases a <;> cases b <;> simp_all [Ty.le, Ty.holds]

theorem Ty.holds_mono {P Q : Nat → Prop} (hPQ : ∀ τ, P τ → Q τ) {t : Ty} {i τ : Nat}
    (h : t.holds P i τ) : t.holds Q i τ := by
  cases t
  · trivial
  · exact hPQ _ h
  · exact h.imp (hPQ _) id
  · exact h.imp (hPQ _) id

/-- Off type C, the holder does not matter. -/
theorem Ty.holds_idx {P : Nat → Prop} {t : Ty} (ht : t ≠ .C) {i j τ : Nat}
    (h : t.holds P i τ) : t.holds P j τ := by
  cases t <;> first | exact h | exact absurd rfl ht

theorem Ty.holds_zero {P : Nat → Prop} (P0 : P 0) (t : Ty) (i : Nat) : t.holds P i 0 := by
  cases t <;> simp [Ty.holds, P0]

/-- The type of an array's words. -/
def wty : String → Ty
  | "qhead" | "qtail" | "qnext" | "qprev" | "whead" => .S
  | "wnext" => .W
  | "current" | "prev" | "next" => .C
  | _ => .U

/-- Every word holds a value of its type, and a thread that names a
queue has `P`. -/
def WordsTyped (P : Nat → Prop) (g : Store) : Prop :=
  (∀ w i, (wty w).holds P i (g w i)) ∧ ∀ τ, g "qof" τ ≠ 0 → P τ

/-- Every local holds a value of the type the environment gives it
at the CPU's pc. -/
def LocalsTyped (P : Nat → Prop) (Γ : Nat → String → Ty) (c : Cpu) : Prop :=
  ∀ x, (Γ c.pc x).holds P c.id (c.l x)

/-- The type of an expression: a local's, NONE's, the pending
link's; anything else is untyped. -/
def ety (Γp : String → Ty) : Expr → Ty
  | .var y => Γp y
  | .lit v => if v = 0 then .S else .U
  | .sym _ v => if v = 0 then .S else if v = WPENDING then .W else .U
  | _ => .U

/-- The type of the word a reference reads: a C word only at `me`. -/
def rty (meOK : Bool) (r : Ref) : Ty :=
  match wty r.name with
  | .C => if meOK && decide (r.idx = some (.var "me")) then .C else .U
  | t => t

/-- `e` may be stored at `r`. -/
def wOK (meOK : Bool) (Γp : String → Ty) (r : Ref) (e : Expr) : Bool :=
  if r.name = "qof" then
    decide (e = .lit 0) ||
      (match r.idx with
       | some (.var y) => Γp y == .S
       | _ => false)
  else
    match wty r.name with
    | .U => true
    | .C => meOK && decide (r.idx = some (.var "me")) && (ety Γp e).le .C
    | t => (ety Γp e).le t

/-- Every tracked local the instruction does not assign keeps a
type the successor allows. -/
def flowOK (Γ : Nat → String → Ty) (L : List String) (p q : Nat) (d : Option String) : Bool :=
  L.all fun y => d == some y || (Γ p y).le (Γ q y)

/-- The instruction at `p` respects the typing. -/
def tyChk (Γ : Nat → String → Ty) (L : List String) (meOK : Nat → Bool) (p : Nat)
    (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun q => flowOK Γ L p q i.def?) &&
  match i with
  | .assign x e => (i.succs p).all fun q => (ety (Γ p) e).le (Γ q x)
  | .load x r => (i.succs p).all fun q => (rty (meOK p) r).le (Γ q x)
  | .store r e => wOK (meOK p) (Γ p) r e
  | .xchg x r e =>
      wOK (meOK p) (Γ p) r e && (i.succs p).all fun q => (rty (meOK p) r).le (Γ q x)
  | .fetchAdd x r _ =>
      wty r.name == .U && r.name != "qof" && (i.succs p).all fun q => Γ q x == .U
  | .cas x r _ _ =>
      wty r.name == .U && r.name != "qof" && (i.succs p).all fun q => Γ q x == .U
  | .choose x _ => (i.succs p).all fun q => Γ q x == .U
  | _ => true

/-! ## Soundness -/

variable {P : Nat → Prop}

theorem ety_sound (P0 : P 0) {Γp : String → Ty} {c : Cpu}
    (hl : ∀ x, (Γp x).holds P c.id (c.l x)) (e : Expr) :
    (ety Γp e).holds P c.id (e.eval c) := by
  cases e with
  | var y => exact hl y
  | lit v =>
    simp only [ety, Expr.eval]
    split
    · next e0 => rw [e0]; exact P0
    · trivial
  | sym s v =>
    simp only [ety, Expr.eval]
    split
    · next e0 => rw [e0]; exact P0
    · split
      · next e1 => exact Or.inr e1
      · trivial
  | _ => trivial

theorem rty_sound {g : Store} (hw : WordsTyped P g) {meOK : Bool} {c : Cpu}
    (hme : meOK = true → c.l "me" = c.id) (r : Ref) :
    (rty meOK r).holds P c.id (g r.name (r.eval c)) := by
  unfold rty
  have hv := hw.1 r.name (r.eval c)
  cases ht : wty r.name with
  | U => trivial
  | S => rw [ht] at hv; exact hv
  | W => rw [ht] at hv; exact hv
  | C =>
    rw [ht] at hv
    simp only
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have ei : r.eval c = c.id := by
        unfold Ref.eval; rw [hc.2]; exact hme hc.1
      rw [ei] at hv ⊢; exact hv
    · trivial

/-- A typed write keeps the words typed. -/
theorem set_typed {g : Store} (hw : WordsTyped P g) {w : String} {i val : Nat}
    (hv : (wty w).holds P i val) (hq : w = "qof" → val ≠ 0 → P i) :
    WordsTyped P (g.set w i val) := by
  refine ⟨fun w' i' => ?_, fun τ => ?_⟩
  · simp only [Store.set_def]
    split
    · next e => rw [e.1, e.2]; exact hv
    · exact hw.1 w' i'
  · simp only [Store.set_def]
    split
    · next e => rw [e.2]; exact hq e.1.symm
    · exact hw.2 τ

theorem wOK_sound (P0 : P 0) {meOK : Bool} {Γp : String → Ty} {c : Cpu} {r : Ref} {e : Expr}
    (h : wOK meOK Γp r e = true) (hme : meOK = true → c.l "me" = c.id)
    (hl : ∀ x, (Γp x).holds P c.id (c.l x)) :
    (wty r.name).holds P (r.eval c) (e.eval c) ∧
    (r.name = "qof" → e.eval c ≠ 0 → P (r.eval c)) := by
  unfold wOK at h
  split at h
  · next hq =>
    refine ⟨by rw [hq]; trivial, fun _ hne => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · rw [h] at hne; exact absurd rfl hne
    · cases hi : r.idx with
      | none => rw [hi] at h; cases h
      | some ix =>
        rw [hi] at h
        cases ix with
        | var y =>
          simp only [beq_iff_eq] at h
          have := hl y
          rw [h] at this
          unfold Ref.eval; rw [hi]; exact this
        | _ => cases h
  · next hq =>
    refine ⟨?_, fun e0 => absurd e0 hq⟩
    have he := ety_sound P0 hl e
    cases ht : wty r.name with
    | U => trivial
    | S => rw [ht] at h; exact Ty.holds_idx (by decide) (Ty.holds_le h he)
    | W => rw [ht] at h; exact Ty.holds_idx (by decide) (Ty.holds_le h he)
    | C =>
      rw [ht] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have ei : r.eval c = c.id := by
        unfold Ref.eval; rw [h.1.2]; exact hme h.1.1
      rw [ei]; exact Ty.holds_le h.2 he

/-- **An instruction that passes the checker keeps the typing**: of
the CPU's locals and of the store's words. -/
theorem ty_exec (P0 : P 0) {Γ : Nat → String → Ty} {L : List String} {meOK : Nat → Bool}
    (hΓ : ∀ p y, y ∉ L → Γ p y = .U) {c : Cpu} {ins : Instr}
    (hchk : tyChk Γ L meOK c.pc ins = true) (hme : meOK c.pc = true → c.l "me" = c.id)
    (g : Store) (v : Nat) (hl : LocalsTyped P Γ c) (hw : WordsTyped P g) :
    LocalsTyped P Γ (execInstr g c v ins).2 ∧ WordsTyped P (execInstr g c v ins).1 := by
  unfold tyChk at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨pl, hflow⟩, hins⟩ := hchk
  have hq := exec_pc_succs g c v pl
  -- a local the instruction does not assign
  have keep : ∀ x, ins.def? ≠ some x →
      (Γ (execInstr g c v ins).2.pc x).holds P c.id (c.l x) := fun x hx => by
    by_cases hx' : x ∈ L
    · have := hflow _ hq
      simp only [flowOK, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at this
      rcases this x hx' with e | e
      · exact absurd e hx
      · exact Ty.holds_le e (hl x)
    · rw [hΓ _ x hx']; trivial
  -- the assigned local, given its value's type
  have assigned : ∀ (x : String) (val : Nat) (t : Ty), t.holds P c.id val →
      (∀ q, q ∈ ins.succs c.pc → t.le (Γ q x) = true) → ins.def? = some x →
      ∀ y, (Γ (execInstr g c v ins).2.pc y).holds P c.id (upd c.l x val y) :=
    fun x val t hv hle hd y => by
      by_cases e : y = x
      · subst e; rw [upd_same]; exact Ty.holds_le (hle _ hq) hv
      · rw [upd_ne _ _ _ _ e]; exact keep y (fun h => e (Option.some.inj (hd ▸ h)).symm)
  have untyped : ∀ (x : String) (val : Nat),
      (∀ q, q ∈ ins.succs c.pc → (Γ q x == Ty.U) = true) → ins.def? = some x →
      ∀ y, (Γ (execInstr g c v ins).2.pc y).holds P c.id (upd c.l x val y) :=
    fun x val hU hd => assigned x val .U trivial (fun q hq' => by
      have := hU q hq'; rw [beq_iff_eq] at this; rw [this]; rfl) hd
  cases ins with
  | assign x e =>
    simp only [List.all_eq_true] at hins
    exact ⟨assigned x _ _ (ety_sound P0 hl e) hins rfl, hw⟩
  | load x r =>
    simp only [List.all_eq_true] at hins
    exact ⟨assigned x _ _ (rty_sound hw hme r) hins rfl, hw⟩
  | store r e =>
    obtain ⟨hv, hqf⟩ := wOK_sound P0 hins hme hl
    exact ⟨fun y => keep y (by simp [Instr.def?]), set_typed hw hv hqf⟩
  | xchg x r e =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hins
    obtain ⟨hv, hqf⟩ := wOK_sound P0 hins.1 hme hl
    exact ⟨assigned x _ _ (rty_sound hw hme r) hins.2 rfl, set_typed hw hv hqf⟩
  | fetchAdd x r e =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hins
    refine ⟨untyped x _ (fun q hq' => by rw [beq_iff_eq]; exact hins.2 q hq') rfl,
      set_typed hw (by rw [hins.1.1]; trivial) (fun e0 => absurd e0 hins.1.2)⟩
  | cas x r a b =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hins
    refine ⟨untyped x _ (fun q hq' => by rw [beq_iff_eq]; exact hins.2 q hq') rfl, ?_⟩
    simp only [execInstr]
    split
    · exact set_typed hw (by rw [hins.1.1]; trivial) (fun e0 => absurd e0 hins.1.2)
    · exact hw
  | choose x b =>
    simp only [List.all_eq_true, beq_iff_eq] at hins
    exact ⟨untyped x _ (fun q hq' => by rw [beq_iff_eq]; exact hins q hq') rfl, hw⟩
  | br cd t => exact ⟨fun y => keep y (by simp [Instr.def?]), hw⟩
  | jmp t => exact ⟨fun y => keep y (by simp [Instr.def?]), hw⟩
  | label s => exact ⟨fun y => keep y (by simp [Instr.def?]), hw⟩
  | prim s => exact ⟨fun y => keep y (by simp [Instr.def?]), hw⟩
  | fence => exact ⟨fun y => keep y (by simp [Instr.def?]), hw⟩
  | switch a b => simp [Instr.plain] at pl
  | ctxinit a b => simp [Instr.plain] at pl

/-- info: 'Scheduler.Whole4.ty_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ty_exec

end Scheduler.Whole4
