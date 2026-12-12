-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Flag
import model.Call

/-!
# model/FlagStmt.lean

Strengthenings and windowed forms of `model/Flag.lean` (Linear PEB-1122),
kept in their own module so `model/Flag.lean` and the pinned adaptive-lock
contract (`concurrency/adaptive_contract.pin`) stay unchanged.

Three pieces:

1. **Statement-level flag freedom (`stmtFlagFree`)**. `Model.compileAt`
   discards `.call text body`'s `text` (`model/Lang.lean:243`), so
   `writesFlag : Instr → Bool` cannot see a `.call` that writes the
   interrupt flag with a `.skip` body (such as `arch/x86_64/hal/fpu_defer.lean`'s
   `.call "was = intr_disable()" .skip`). `stmtFlagFree` walks the `Stmt`
   before compilation and rejects every `.prim` and every `.call` text
   mentioning any flag writer (`flagWords`, including every writer
   `arch/x86_64/hal/intr.h` and `intr_prims.h` export). `stmtFlagFree_compile`
   proves `stmtFlagFree s = true → flagFree (compileAt s base r) = true`, so
   `unmasked_of_stmtFlagFree` yields `Unmasked (compile s 0)`.

2. **Unmasked outside named primitives (`FlagRunOr`, `unmasked_outside`)**.
   For programs that invoke an external cross-call shootdown primitive
   (`.prim "kva_flush_run"`, `.prim "space_flush"`, `"space_flush_one"`,
   `"space_flush_all"`) under an adaptive lock, `writesFlagOr extra` counts
   those primitives as flag-writing too; `unmasked_outside` proves that any
   path avoiding the named shootdown pcs preserves `IF = false`.

3. **Windowed flag tracking (`MaskReach`, `maskReach_inv`)**. For programs
   that explicitly bracket bounded masked stretches with `.prim "intr_off"`
   and `.prim "intr_on"` (`concurrency/xcall2.lean`, `vm/space_switch.lean`),
   `MaskReach prog arm pc0 m0 pc m` follows the program's control-flow edges
   within `arm`, setting `m' = true` on `intr_off`, `m' = false` on `intr_on`,
   and preserving `m` on all other instructions. `maskReach_inv` checks a
   decidable window predicate `win : Nat → Bool` once over the listing and
   proves `m = win pc` at every reachable state, hence `m = false` outside
   the declared windows.
-/

set_option warningAsError true

namespace Files.Unmasked
open Model

/-! ## Statement-level flag freedom (closing the `.call` hole) -/

/-- Structural prefix/infix check on character lists so `decide` reduces it. -/
def strPrefixOf : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && strPrefixOf p s

def strInfixOf (w : List Char) : List Char → Bool
  | [] => w.isEmpty
  | c :: s => strPrefixOf w (c :: s) || strInfixOf w s

def strMentions (w t : String) : Bool := strInfixOf w.toList t.toList

/-- Every interrupt-flag writer name in the tree, including every writer
exported by `arch/x86_64/hal/intr.h` (`intr_disable`, `intr_set`,
`intr_wait`; `intr_enabled` only reads `IF`) and `intr_prims.h`
(`cli()`, `sti()`, `hlt()`). -/
def flagWords : List String :=
  ["intr_off", "intr_on", "intr_disable", "intr_restore", "intr_set", "intr_wait",
   "cli(", "sti(", "hlt("]

/-- Whether a primitive name or `.call` text names a flag writer. -/
def flagText (t : String) : Bool :=
  flagPrims.contains t || flagWords.any fun w => strMentions w t

/-- No `.prim` and no `.call` text anywhere in `s` names a flag writer. -/
def stmtFlagFree : Stmt → Bool
  | .skip | .assign _ _ | .load _ _ | .store _ _ | .fetchAdd _ _ _
  | .cas _ _ _ _ | .xchg _ _ _ | .choose _ _ | .label _ | .fence
  | .switch _ _ | .ctxinit _ _ | .ret => true
  | .prim p => !flagText p
  | .seq a b | .ite _ a b => stmtFlagFree a && stmtFlagFree b
  | .«while» _ b | .ghost b | .block b => stmtFlagFree b
  | .call text b => !flagText text && stmtFlagFree b

private theorem flagFree_append {xs ys : List Instr}
    (hx : flagFree xs = true) (hy : flagFree ys = true) :
    flagFree (xs ++ ys) = true := by
  unfold flagFree at *
  rw [List.all_append, hx, hy]
  rfl

/-- **Statement-level flag freedom implies instruction-level flag freedom.**
Every instruction produced by `compileAt s base r` is flag-free when
`stmtFlagFree s = true`. -/
theorem stmtFlagFree_compile (s : Stmt) :
    ∀ (base r : Nat), stmtFlagFree s = true → flagFree (compileAt s base r) = true := by
  induction s with
  | skip => intro _ _ _; rfl
  | assign _ _ => intro _ _ _; rfl
  | load _ _ => intro _ _ _; rfl
  | store _ _ => intro _ _ _; rfl
  | fetchAdd _ _ _ => intro _ _ _; rfl
  | cas _ _ _ _ => intro _ _ _; rfl
  | xchg _ _ _ => intro _ _ _; rfl
  | choose _ _ => intro _ _ _; rfl
  | label _ => intro _ _ _; rfl
  | fence => intro _ _ _; rfl
  | switch _ _ => intro _ _ _; rfl
  | ctxinit _ _ => intro _ _ _; rfl
  | ret => intro _ _ _; rfl
  | prim p =>
    intro _ _ h
    unfold stmtFlagFree flagText at h
    cases hc : flagPrims.contains p
    · simp only [compileAt, flagFree, List.all_cons, List.all_nil, Bool.and_true,
                 writesFlag, hc, Bool.not_false]
    · rw [hc] at h; cases h
  | seq a b iha ihb =>
    intro base r h
    simp only [stmtFlagFree, Bool.and_eq_true] at h
    simp only [compileAt]
    exact flagFree_append (iha base r h.1) (ihb (base + (compileAt a base r).length) r h.2)
  | ite c t e iht ihe =>
    intro base r h
    simp only [stmtFlagFree, Bool.and_eq_true] at h
    simp only [compileAt]
    have h1 : flagFree [.br c (base + 1 + (compileAt t (base + 1) r).length + 1)] = true := rfl
    have h2 : flagFree [.jmp (base + 1 + (compileAt t (base + 1) r).length + 1 +
                (compileAt e (base + 1 + (compileAt t (base + 1) r).length + 1) r).length)] = true := rfl
    exact flagFree_append
      (flagFree_append (flagFree_append h1 (iht (base + 1) r h.1)) h2)
      (ihe (base + 1 + (compileAt t (base + 1) r).length + 1) r h.2)
  | «while» c b ihb =>
    intro base r h
    simp only [stmtFlagFree] at h
    simp only [compileAt]
    have h1 : flagFree [.br c (base + 1 + (compileAt b (base + 1) r).length + 1)] = true := rfl
    have h2 : flagFree [.jmp base] = true := rfl
    exact flagFree_append (flagFree_append h1 (ihb (base + 1) r h)) h2
  | call text b ihb =>
    intro base r h
    simp only [stmtFlagFree, Bool.and_eq_true] at h
    simp only [compileAt]
    exact ihb base r h.2
  | ghost b ihb =>
    intro base r h
    simp only [stmtFlagFree] at h
    simp only [compileAt]
    exact ihb base r h
  | block b ihb =>
    intro base r h
    simp only [stmtFlagFree] at h
    simp only [compileAt]
    exact ihb base (base + b.size) h

/-- From `stmtFlagFree s = true` directly to `Unmasked (compile s 0)`. -/
theorem unmasked_of_stmtFlagFree {s : Stmt} (h : stmtFlagFree s = true) :
    Unmasked (compile s 0) :=
  unmasked_of_free (stmtFlagFree_compile s 0 0 h)

/-- Statement-level flag check allowing a named list of external primitives
(e.g. cross-call shootdown primitives) while still forbidding all direct
flag writers in `.prim` and `.call` texts. -/
def stmtFlagFreeOr (allowed : List String) : Stmt → Bool
  | .skip | .assign _ _ | .load _ _ | .store _ _ | .fetchAdd _ _ _
  | .cas _ _ _ _ | .xchg _ _ _ | .choose _ _ | .label _ | .fence
  | .switch _ _ | .ctxinit _ _ | .ret => true
  | .prim p => allowed.contains p || !flagText p
  | .seq a b | .ite _ a b => stmtFlagFreeOr allowed a && stmtFlagFreeOr allowed b
  | .«while» _ b | .ghost b | .block b => stmtFlagFreeOr allowed b
  | .call text b => !flagText text && stmtFlagFreeOr allowed b

/-! ## Unmasked outside named external primitives (e.g. TLB shootdowns) -/

/-- Whether an instruction writes the flag directly or is one of the named
external primitives (such as `kva_flush_run` or `space_flush*`) that masks
internally. -/
def writesFlagOr (extra : List String) : Instr → Bool
  | .prim p => flagPrims.contains p || extra.contains p
  | _ => false

/-- One instruction's effect on the flag when `extra` primitives may also
mask: every other instruction preserves `m`. -/
def FlagStepOr (extra : List String) (prog : List Instr) (pc : Nat) (m m' : Bool) : Prop :=
  ∀ i, prog[pc]? = some i → writesFlagOr extra i = false → m' = m

/-- A path of pcs stepping the flag under `FlagStepOr`. -/
inductive FlagRunOr (extra : List String) (prog : List Instr) :
    Bool → List Nat → Bool → Prop
  | done (m : Bool) : FlagRunOr extra prog m [] m
  | step {m m' m'' : Bool} {pc : Nat} {rest : List Nat} :
      pc < prog.length → FlagStepOr extra prog pc m m' →
      FlagRunOr extra prog m' rest m'' →
      FlagRunOr extra prog m (pc :: rest) m''

/-- Decidable check: every pc where `writesFlagOr extra` holds satisfies `exc pc`. -/
def flagFreeOutside (extra : List String) (prog : List Instr) (exc : Nat → Bool) : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | some i => !writesFlagOr extra i || exc pc
    | none => true

theorem flagFreeOutside_at {extra : List String} {prog : List Instr} {exc : Nat → Bool}
    (h : flagFreeOutside extra prog exc = true) {pc : Nat} {i : Instr}
    (hi : prog[pc]? = some i) (hnot : exc pc = false) :
    writesFlagOr extra i = false := by
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.mp hi).1
  have hall := List.all_eq_true.mp h pc (List.mem_range.mpr hlt)
  rw [hi, hnot] at hall
  simpa using hall

private theorem flagRunOr_eq {extra : List String} {prog : List Instr} {exc : Nat → Bool}
    (h : flagFreeOutside extra prog exc = true) {m m' : Bool} {pcs : List Nat}
    (r : FlagRunOr extra prog m pcs m') (hav : ∀ pc ∈ pcs, exc pc = false) : m' = m := by
  induction r with
  | done => rfl
  | @step m0 m1 m2 pc rest hlt hs _ ih =>
    have hpc : exc pc = false := hav pc (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, exc p = false := fun p hp => hav p (List.mem_cons_of_mem _ hp)
    obtain ⟨i, hi⟩ : ∃ i, prog[pc]? = some i :=
      ⟨prog[pc], List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩⟩
    rw [ih hrest, hs i hi (flagFreeOutside_at h hi hpc)]

/-- **Unmasked outside the excepted pcs**: entered unmasked, along any path
of instructions avoiding `exc`, the flag stays `false` even when `extra`
primitives are counted as flag-writing. -/
theorem unmasked_outside {extra : List String} {prog : List Instr} {exc : Nat → Bool}
    (h : flagFreeOutside extra prog exc = true) {pcs : List Nat} {m' : Bool}
    (hav : ∀ pc ∈ pcs, exc pc = false)
    (r : FlagRunOr extra prog false pcs m') : m' = false :=
  flagRunOr_eq h r hav

/-! ## Lifting `unmasked_outside` across a `Model.Call.Contract`

When none of a contract's concrete bodies contain any instruction matching
`writesFlagOr extra` (and each body is closed), every instruction in
`compile (K.inline sA) 0` matching `writesFlagOr extra` is a client
instruction sitting at `K.phi sA pc` in `compile sA 0`. Thus
`flagFreeOutside` on the abstract program lifts directly to `progLend`
without expanding `progLend` or naming any of its pcs. -/

/-- Every concrete body of contract `K` is closed and has no instruction
matching `writesFlagOr extra`. -/
def contractFlagFreeOr (K : Model.Call.Contract) (extra : List String) : Bool :=
  K.specs.all fun sp =>
    Model.Call.closed sp.conc &&
    (compile sp.conc 0).all fun i => !writesFlagOr extra i

private theorem writesFlagOr_shift (extra : List String) (d : Nat) (i : Instr) :
    writesFlagOr extra (Model.Call.shift d i) = writesFlagOr extra i := by
  cases i <;> rfl

private theorem getElem?_append_left {α : Type} {xs ys : List α} {k : Nat}
    (h : k < xs.length) : (xs ++ ys)[k]? = xs[k]? := by
  rw [List.getElem?_append_left h]

private theorem getElem?_append_right {α : Type} {xs ys : List α} {k : Nat}
    (h : xs.length ≤ k) : (xs ++ ys)[k]? = ys[k - xs.length]? := by
  rw [List.getElem?_append_right h]

private theorem contract_writesFlagOr_map (K : Model.Call.Contract) (extra : List String)
    (hK : contractFlagFreeOr K extra = true) :
    ∀ (sA : Stmt) (bC rC bA rA pc : Nat) (i : Instr),
      (compileAt (K.inline sA) bC rC)[pc]? = some i →
      writesFlagOr extra i = true →
      (compileAt sA bA rA)[K.phi sA pc]? = some i := by
  intro sA
  induction sA with
  | skip =>
    intro _ _ _ _ pc i hi _
    simp [Model.Call.Contract.inline, compileAt] at hi
  | assign _ _ | load _ _ | store _ _ | fetchAdd _ _ _ | cas _ _ _ _ | xchg _ _ _
  | choose _ _ | label _ | fence | switch _ _ | ctxinit _ _ | ret =>
    intro _ _ _ _ pc i hi hw
    simp only [Model.Call.Contract.inline, compileAt] at hi
    cases pc with
    | zero => simp at hi; subst hi; simp [writesFlagOr] at hw
    | succ _ => simp at hi
  | prim p =>
    intro _ _ _ _ pc i hi _
    simp only [Model.Call.Contract.inline, compileAt] at hi
    cases pc with
    | zero => simp at hi; subst hi; simp [Model.Call.Contract.phi, compileAt]
    | succ _ => simp at hi
  | seq a b iha ihb =>
    intro bC rC bA rA pc i hi hw
    simp only [Model.Call.Contract.inline, compileAt, Model.Call.Contract.phi] at hi ⊢
    have hlenC : (compileAt (K.inline a) bC rC).length = (K.inline a).size :=
      Model.Call.compileAt_length _ _ _
    have hlenA : (compileAt a bA rA).length = a.size := Model.Call.compileAt_length _ _ _
    by_cases hlt : pc < (K.inline a).size
    · rw [getElem?_append_left (by omega)] at hi
      have hsub := iha bC rC bA rA pc i hi hw
      have hphi_lt : K.phi a pc < (compileAt a bA rA).length :=
        (List.getElem?_eq_some_iff.mp hsub).1
      simp only [hlt, ↓reduceIte]
      rw [getElem?_append_left hphi_lt]
      exact hsub
    · rw [getElem?_append_right (by omega), hlenC] at hi
      have hsub := ihb (bC + (K.inline a).size) rC (bA + a.size) rA (pc - (K.inline a).size) i hi hw
      simp only [hlt, ↓reduceIte]
      rw [getElem?_append_right (by omega), hlenA, Nat.add_sub_cancel_left]
      exact hsub
  | ite c t e iht ihe =>
    intro bC rC bA rA pc i hi hw
    simp only [Model.Call.Contract.inline, compileAt, Model.Call.Contract.phi] at hi ⊢
    have hlenT : (compileAt (K.inline t) (bC + 1) rC).length = (K.inline t).size :=
      Model.Call.compileAt_length _ _ _
    have hlenTA : (compileAt t (bA + 1) rA).length = t.size := Model.Call.compileAt_length _ _ _
    by_cases h0 : pc = 0
    · subst h0; simp at hi; subst hi; simp [writesFlagOr] at hw
    · have hi1 : (compileAt (K.inline t) (bC + 1) rC ++
          [Instr.jmp (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1 +
            (compileAt (K.inline e) (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1) rC).length)] ++
          compileAt (K.inline e) (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1) rC)[pc - 1]? = some i := by
        have h1 : ([Instr.br c (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1)] ++
            compileAt (K.inline t) (bC + 1) rC ++
            [Instr.jmp (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1 +
              (compileAt (K.inline e) (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1) rC).length)] ++
            compileAt (K.inline e) (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1) rC) =
            Instr.br c (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1) ::
            (compileAt (K.inline t) (bC + 1) rC ++
            [Instr.jmp (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1 +
              (compileAt (K.inline e) (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1) rC).length)] ++
            compileAt (K.inline e) (bC + 1 + (compileAt (K.inline t) (bC + 1) rC).length + 1) rC) := by
          simp [List.append_assoc]
        rw [h1] at hi
        cases pc with
        | zero => exact absurd rfl h0
        | succ k => simpa using hi
      by_cases hlt : pc - 1 < (K.inline t).size
      · rw [List.append_assoc, getElem?_append_left (by omega)] at hi1
        have hsub := iht (bC + 1) rC (bA + 1) rA (pc - 1) i hi1 hw
        have hphi_lt : K.phi t (pc - 1) < t.size := hlenTA ▸ (List.getElem?_eq_some_iff.mp hsub).1
        have hle : pc ≤ (K.inline t).size + 1 := by omega
        simp only [h0, hle, ↓reduceIte]
        have hA : ([Instr.br c (bA + 1 + (compileAt t (bA + 1) rA).length + 1)] ++
            compileAt t (bA + 1) rA ++
            [Instr.jmp (bA + 1 + (compileAt t (bA + 1) rA).length + 1 +
              (compileAt e (bA + 1 + (compileAt t (bA + 1) rA).length + 1) rA).length)] ++
            compileAt e (bA + 1 + (compileAt t (bA + 1) rA).length + 1) rA) =
            Instr.br c (bA + 1 + (compileAt t (bA + 1) rA).length + 1) ::
            (compileAt t (bA + 1) rA ++
            [Instr.jmp (bA + 1 + (compileAt t (bA + 1) rA).length + 1 +
              (compileAt e (bA + 1 + (compileAt t (bA + 1) rA).length + 1) rA).length)] ++
            compileAt e (bA + 1 + (compileAt t (bA + 1) rA).length + 1) rA) := by
          simp [List.append_assoc]
        rw [hA, Nat.add_comm 1 (K.phi t (pc - 1))]
        simp only [List.getElem?_cons_succ]
        rw [List.append_assoc, getElem?_append_left (by omega)]
        exact hsub
      · by_cases heq : pc = (K.inline t).size + 1
        · rw [List.append_assoc, getElem?_append_right (by omega), hlenT] at hi1
          have hzero : pc - 1 - (K.inline t).size = 0 := by omega
          rw [hzero] at hi1; simp at hi1; subst hi1; simp [writesFlagOr] at hw
        · have hnotle : ¬ pc ≤ (K.inline t).size + 1 := by omega
          rw [List.append_assoc, getElem?_append_right (by omega), hlenT] at hi1
          have hpos : pc - 1 - (K.inline t).size = (pc - (K.inline t).size - 2) + 1 := by omega
          rw [hpos] at hi1; simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at hi1
          have hsub := ihe (bC + 1 + (K.inline t).size + 1) rC
            (bA + 1 + t.size + 1) rA (pc - (K.inline t).size - 2) i (by simpa [hlenT] using hi1) hw
          simp only [h0, hnotle, ↓reduceIte]
          have hlenPrefix : ([Instr.br c (bA + 1 + (compileAt t (bA + 1) rA).length + 1)] ++
              compileAt t (bA + 1) rA ++
              [Instr.jmp (bA + 1 + (compileAt t (bA + 1) rA).length + 1 +
                (compileAt e (bA + 1 + (compileAt t (bA + 1) rA).length + 1) rA).length)]).length =
              t.size + 2 := by simp [hlenTA]
          rw [getElem?_append_right (by omega), hlenPrefix, Nat.add_sub_cancel_left]
          simpa [hlenTA] using hsub
  | «while» c b ihb =>
    intro bC rC bA rA pc i hi hw
    simp only [Model.Call.Contract.inline, compileAt, Model.Call.Contract.phi] at hi ⊢
    have hlenB : (compileAt (K.inline b) (bC + 1) rC).length = (K.inline b).size :=
      Model.Call.compileAt_length _ _ _
    have hlenBA : (compileAt b (bA + 1) rA).length = b.size := Model.Call.compileAt_length _ _ _
    by_cases h0 : pc = 0
    · subst h0; simp at hi; subst hi; simp [writesFlagOr] at hw
    · have hi1 : (compileAt (K.inline b) (bC + 1) rC ++ [Instr.jmp bC])[pc - 1]? = some i := by
        have h1 : ([Instr.br c (bC + 1 + (compileAt (K.inline b) (bC + 1) rC).length + 1)] ++
            compileAt (K.inline b) (bC + 1) rC ++ [Instr.jmp bC]) =
            Instr.br c (bC + 1 + (compileAt (K.inline b) (bC + 1) rC).length + 1) ::
            (compileAt (K.inline b) (bC + 1) rC ++ [Instr.jmp bC]) := by simp
        rw [h1] at hi
        cases pc with
        | zero => exact absurd rfl h0
        | succ k => simpa using hi
      by_cases hlt : pc - 1 < (K.inline b).size
      · rw [getElem?_append_left (by omega)] at hi1
        have hsub := ihb (bC + 1) rC (bA + 1) rA (pc - 1) i hi1 hw
        have hphi_lt : K.phi b (pc - 1) < b.size := hlenBA ▸ (List.getElem?_eq_some_iff.mp hsub).1
        have hle : pc ≤ (K.inline b).size + 1 := by omega
        simp only [h0, hle, ↓reduceIte]
        have hA : ([Instr.br c (bA + 1 + (compileAt b (bA + 1) rA).length + 1)] ++
            compileAt b (bA + 1) rA ++ [Instr.jmp bA]) =
            Instr.br c (bA + 1 + (compileAt b (bA + 1) rA).length + 1) ::
            (compileAt b (bA + 1) rA ++ [Instr.jmp bA]) := by simp
        rw [hA, Nat.add_comm 1 (K.phi b (pc - 1))]
        simp only [List.getElem?_cons_succ]
        rw [getElem?_append_left (by omega)]
        exact hsub
      · rw [getElem?_append_right (by omega), hlenB] at hi1
        cases hk : pc - 1 - (K.inline b).size with
        | zero => rw [hk] at hi1; simp at hi1; subst hi1; simp [writesFlagOr] at hw
        | succ _ => rw [hk] at hi1; simp at hi1
  | call text b ihb =>
    intro bC rC bA rA pc i hi hw
    simp only [Model.Call.Contract.inline, Model.Call.Contract.phi] at hi ⊢
    cases hf : K.find b with
    | none =>
      rw [hf] at hi; simp only [compileAt] at hi ⊢
      exact ihb bC rC bA rA pc i hi hw
    | some sp =>
      rw [hf] at hi; simp only [compileAt] at hi
      have hmem : sp ∈ K.specs := List.mem_of_find?_eq_some hf
      have hsp := List.all_eq_true.mp hK sp hmem
      simp only [Bool.and_eq_true] at hsp
      rw [Model.Call.compileAt_of_closed hsp.1 bC rC] at hi
      have hmi : i ∈ (compile sp.conc 0).map (Model.Call.shift bC) := List.mem_of_getElem? hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmi
      have hfj := List.all_eq_true.mp hsp.2 j hj
      rw [writesFlagOr_shift] at hw
      rw [hw] at hfj; cases hfj
  | ghost b ihb =>
    intro bC rC bA rA pc i hi hw
    simp only [Model.Call.Contract.inline, Model.Call.Contract.phi, compileAt] at hi ⊢
    exact ihb bC rC bA rA pc i hi hw
  | block b ihb =>
    intro bC rC bA rA pc i hi hw
    simp only [Model.Call.Contract.inline, Model.Call.Contract.phi, compileAt] at hi ⊢
    exact ihb bC (bC + (K.inline b).size) bA (bA + b.size) pc i hi hw

/-- **Contract lifting of `unmasked_outside`**: if a contract's concrete bodies
contain no `writesFlagOr extra` instruction and the abstract program satisfies
`flagFreeOutside extra (compile sA 0) exc = true`, then any `FlagRunOr` of
the inlined program avoiding `{pc | exc (K.phi sA pc) = true}` stays unmasked.
No pc and no length of `compile (K.inline sA) 0` is examined or named. -/
theorem contract_unmasked_outside {K : Model.Call.Contract} {extra : List String}
    {sA : Stmt} {exc : Nat → Bool}
    (hK : contractFlagFreeOr K extra = true)
    (hA : flagFreeOutside extra (compile sA 0) exc = true)
    {pcs : List Nat} {m' : Bool}
    (hav : ∀ pc ∈ pcs, exc (K.phi sA pc) = false)
    (r : FlagRunOr extra (compile (K.inline sA) 0) false pcs m') : m' = false := by
  have hL : flagFreeOutside extra (compile (K.inline sA) 0) (fun pc => exc (K.phi sA pc)) = true := by
    unfold flagFreeOutside
    rw [List.all_eq_true]
    intro pc _
    cases hi : (compile (K.inline sA) 0)[pc]? with
    | none => rfl
    | some i =>
      cases hw : writesFlagOr extra i with
      | false => simp [hw]
      | true =>
        have hmap := contract_writesFlagOr_map K extra hK sA 0 0 0 0 pc i hi hw
        cases he : exc (K.phi sA pc) with
        | true => simp [he]
        | false =>
          have hnf := flagFreeOutside_at hA hmap he
          rw [hw] at hnf; cases hnf
  exact unmasked_outside hL hav r

/-! ## Windowed flag tracking (programs that mask on purpose) -/

/-- Exact flag-writing effect of `intr_off` and `intr_on` on a thread-level
stretch entered unmasked (`arch/x86_64/hal/intr.lean`): `intr_off` sets
`masked = true`, `intr_on` restores `masked = false`, all other instructions
preserve `m`. -/
def nextFlag : Instr → Bool → Bool
  | .prim "intr_off", _ => true
  | .prim "intr_on", _ => false
  | _, m => m

/-- Every flag-writing instruction in `prog` is `"intr_off"` or `"intr_on"`. -/
def onlyIntrOffOn (prog : List Instr) : Bool :=
  prog.all fun i =>
    !writesFlag i || i == .prim "intr_off" || i == .prim "intr_on"

/-- Control-flow successors of instruction `i` at `pc`. -/
def ctrlSuccs (pc : Nat) : Instr → List Nat
  | .jmp t => [t]
  | .br _ t => [pc + 1, t]
  | _ => [pc + 1]

/-- One control-flow step inside `arm` tracking the interrupt flag. -/
def MaskStep (prog : List Instr) (arm : Nat → Bool)
    (pc : Nat) (m : Bool) (pc' : Nat) (m' : Bool) : Prop :=
  arm pc = true ∧ arm pc' = true ∧
  ∃ i, prog[pc]? = some i ∧ pc' ∈ ctrlSuccs pc i ∧ m' = nextFlag i m

/-- Reachable `(pc, masked)` pairs along control-flow paths within `arm`. -/
inductive MaskReach (prog : List Instr) (arm : Nat → Bool) (pc0 : Nat) (m0 : Bool) :
    Nat → Bool → Prop
  | init : MaskReach prog arm pc0 m0 pc0 m0
  | step {pc m pc' m'} :
      MaskReach prog arm pc0 m0 pc m →
      MaskStep prog arm pc m pc' m' →
      MaskReach prog arm pc0 m0 pc' m'

/-- Decidable check that `win` is an exact invariant of `MaskStep` on `arm`:
for every `pc` in `arm` and every successor `pc'` of `prog[pc]?` in `arm`,
`win pc' = nextFlag i (win pc)`. -/
def maskInvChk (prog : List Instr) (arm win : Nat → Bool) : Bool :=
  (List.range prog.length).all fun pc =>
    if arm pc then
      match prog[pc]? with
      | some i => (ctrlSuccs pc i).all fun pc' =>
          if arm pc' then win pc' == nextFlag i (win pc) else true
      | none => true
    else true

theorem maskInvChk_step {prog : List Instr} {arm win : Nat → Bool}
    (h : maskInvChk prog arm win = true) {pc pc' : Nat} {m m' : Bool}
    (hs : MaskStep prog arm pc m pc' m') (hm : m = win pc) :
    m' = win pc' := by
  rcases hs with ⟨ha, ha', i, hi, hmem, hm'⟩
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.mp hi).1
  have hall := List.all_eq_true.mp h pc (List.mem_range.mpr hlt)
  rw [ha, hi] at hall
  simp only [↓reduceIte] at hall
  have hsucc := List.all_eq_true.mp hall pc' hmem
  rw [ha'] at hsucc
  simp only [↓reduceIte, beq_iff_eq] at hsucc
  rw [hm', hm, hsucc]

/-- **Exact masked-window invariant**: if `maskInvChk prog arm win = true`
and `m0 = win pc0`, then at every state `(pc, m)` reachable along `arm`,
`m = win pc`. In particular, outside `win` (`win pc = false`), the CPU is
unmasked (`m = false`). -/
theorem maskReach_inv {prog : List Instr} {arm win : Nat → Bool}
    (h : maskInvChk prog arm win = true) {pc0 : Nat} {m0 : Bool}
    (h0 : m0 = win pc0) {pc : Nat} {m : Bool}
    (hr : MaskReach prog arm pc0 m0 pc m) : m = win pc := by
  induction hr with
  | init => exact h0
  | step _ hs ih => exact maskInvChk_step h hs ih

theorem maskReach_unmasked {prog : List Instr} {arm win : Nat → Bool}
    (h : maskInvChk prog arm win = true) {pc0 : Nat}
    (h0 : win pc0 = false) {pc : Nat} {m : Bool}
    (hr : MaskReach prog arm pc0 false pc m) (hout : win pc = false) :
    m = false := by
  rw [maskReach_inv h h0.symm hr, hout]

/-- info: 'Files.Unmasked.stmtFlagFree_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stmtFlagFree_compile
/-- info: 'Files.Unmasked.unmasked_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unmasked_outside
/-- info: 'Files.Unmasked.maskReach_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms maskReach_inv

end Files.Unmasked
