-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_apart
import concurrency.lendlock2_step
import concurrency.adaptive_contract
import model.Progress

/-!
# concurrency/lendlock2_equiv.lean

Exact lockstep bisimulation tying `concurrency/lendlock2_apart.lean`'s
renamed lending bodies (`Apart.acquire`, `Apart.release`, which meet
`Behind` in `concurrency/adaptive_lending.lean`) to `concurrency/lendlock2.lean`'s
test program `prog` (Linear PEB-1098, stage two, checkpoint one).

`progApart` is the compiled test harness of `lendlock2` with `Apart.acquire`
(229 instructions, pcs 15..243) and `Apart.release` (115 instructions,
pcs 256..370) inlined verbatim, and the harness's own locals and shared
words renamed by `Apart.ownL` and `Apart.ownW`:

* `progApart_bodies`: `progApart` literally contains `compile Apart.acquire 15`
  at pcs 15..243 and `compile Apart.release 256` at pcs 256..370.
* `ownL_inj`, `ownW_inj`: both renamings are strictly injective on all
  strings (no shared or present-private name begins with `"ll_"`).
* `equiv_step`, `equiv_runTrace`, `equiv_init_runTrace`: `Equiv` is an
  exact 1-to-1 lockstep bisimulation between `lendlock2.prog` and
  `progApart` over every trace `σ : Trace n` (zero stutters). Inside
  `block` (pcs 46..242) and `wakeone` (pcs 274..365), `Apart`'s
  `"ll_tself"` mirrors `prog`'s `"self"`; at pc 46 (`block`'s entry),
  `Inv` ensures `current[cpu] = self`, so `progApart`'s kept `"self"`
  remains equal to `prog`'s `"self"` throughout `block` and after its
  return, while after `wakeone` returns neither program reads `"self"`
  before overwriting it.
* `equiv_reach_fwd`, `equiv_reach_bwd`: reachable states of `prog` and
  `progApart` correspond bijectively under `Equiv`.
* `equiv_live`: any `Live` / `Awaited` liveness bound proved of
  `lendlock2.prog` transfers verbatim (with the identical symbolic bound)
  to `progApart`.

No sorry, no custom axioms.
-/

set_option warningAsError true

namespace Concurrency.LendLock2.Apart
open Model Concurrency.LendLock2

/-! ## The test harness with the renamed bodies -/

/-- `lendlock2.test` parameterized by its acquire and release bodies. -/
def testWith (acq rel : Stmt) : Stmt :=
  .seq initCpu
    (.«while» .tt (seqs [
      .choose "op" (.lit 5),
      .ite (.eq (.var "op") (.lit 0))
        (seqs [.choose "l" (.lit NLOCKS),
               .assign "l" (.add (.var "l") (.lit 1)),
               .fetchAdd "u" (getsOf (.var "l")) (.lit 2),
               .ite (.eq (.mod (.var "u") (.lit 2)) (.lit 0))
                 (seqs [.load "kc" (clsOf (.var "l")),
                        .assign "nc" chainE,
                        .ite (.lt (.var "tc") (.var "nc"))
                          (seqs [acq,
                                 .xchg "_" (belowOf (.var "l")) (.var "top"),
                                 .assign "top" (.var "l"),
                                 .assign "tc" (.var "nc")])
                          (.fetchAdd "_" (putsOf (.var "l")) (.lit 2))])
                 .skip])
        (.ite (.eq (.var "op") (.lit 1))
          (.ite (.eq (.var "top") (.lit 0)) .skip
            (seqs [.assign "l" (.var "top"),
                   .load "nb" (belowOf (.var "l")),
                   rel,
                   .fetchAdd "_" (putsOf (.var "l")) (.lit 2),
                   .assign "top" (.var "nb"),
                   .ite (.eq (.var "nb") (.lit 0))
                     (.assign "tc" (.lit 0))
                     (.seq (.load "kc" (clsOf (.var "nb"))) (.assign "tc" chainE))]))
          (.ite (.eq (.var "op") (.lit 2))
            (seqs [.load "self" (curOf .cpu),
                   .xchg "_" (stateOf (.var "self")) (.lit RUNNABLE),
                   .xchg "_" (stateOf (.var "self")) (.lit RUNNING)])
            (.ite (.eq (.var "op") (.lit 3)) recycle retire)))]))

theorem testWith_raw :
    testWith Concurrency.LendLock2.acquire Concurrency.LendLock2.release =
      Concurrency.LendLock2.test := rfl

/-- The `lendlock2` test harness with `Apart.acquire` and `Apart.release`
embedded verbatim and the harness's own names mapped by `ownL` / `ownW`. -/
def testApart : Stmt :=
  rnS ownL ownW (testWith (acquireWith Apart.block) (releaseWith Apart.wakeone))

/-- Compiled `testApart`. -/
def progApart : List Instr := compile testApart 0

set_option maxRecDepth 100000 in
theorem progApart_length : progApart.length = 412 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `progApart` literally embeds `Apart.acquire` at pcs 15..243 and
`Apart.release` at pcs 256..370. -/
theorem progApart_bodies :
    (progApart.drop 15).take 229 = compile Apart.acquire 15 ∧
    (progApart.drop 256).take 115 = compile Apart.release 256 := by decide +kernel

/-! ## Injectivity of `ownL` and `ownW` -/

private theorem append_left_cancel_str {p a b : String} (h : p ++ a = p ++ b) : a = b := by
  have hd : (p ++ a).toList = (p ++ b).toList := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at hd
  exact String.ext_iff.2 hd

private theorem no_ll_prefix_L {x : String}
    (hx : (sharedLocals.contains x || Concurrency.Adaptive.Spec.privateLocals.contains x) = true)
    (y : String) : x ≠ "ll_" ++ y := by
  intro heq
  have hx' : x ∈ sharedLocals ∨ x ∈ Concurrency.Adaptive.Spec.privateLocals := by
    simpa [Bool.or_eq_true, List.contains_iff_mem] using hx
  have hpref : ∀ s ∈ sharedLocals ++ Concurrency.Adaptive.Spec.privateLocals,
      s.toList.take 3 ≠ ['l', 'l', '_'] := by decide
  have hmem : x ∈ sharedLocals ++ Concurrency.Adaptive.Spec.privateLocals := by
    rcases hx' with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
  have h1 := hpref x hmem
  have h2 : ("ll_" ++ y).toList.take 3 = ['l', 'l', '_'] := by
    simp [String.toList_append]
  rw [heq] at h1
  exact h1 h2

private theorem no_ll_prefix_W {w : String}
    (hw : (sharedWords.contains w || Concurrency.Adaptive.Spec.privateWords.contains w) = true)
    (u : String) : w ≠ "ll_" ++ u := by
  intro heq
  have hw' : w ∈ sharedWords ∨ w ∈ Concurrency.Adaptive.Spec.privateWords := by
    simpa [Bool.or_eq_true, List.contains_iff_mem] using hw
  have hpref : ∀ s ∈ sharedWords ++ Concurrency.Adaptive.Spec.privateWords,
      s.toList.take 3 ≠ ['l', 'l', '_'] := by decide
  have hmem : w ∈ sharedWords ++ Concurrency.Adaptive.Spec.privateWords := by
    rcases hw' with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
  have h1 := hpref w hmem
  have h2 : ("ll_" ++ u).toList.take 3 = ['l', 'l', '_'] := by
    simp [String.toList_append]
  rw [heq] at h1
  exact h1 h2

theorem ownL_inj {x y : String} (h : ownL x = ownL y) : x = y := by
  unfold ownL at h
  cases hx : (sharedLocals.contains x || Concurrency.Adaptive.Spec.privateLocals.contains x) <;>
  cases hy : (sharedLocals.contains y || Concurrency.Adaptive.Spec.privateLocals.contains y)
  · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at h
    exact append_left_cancel_str h
  · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd h.symm (no_ll_prefix_L hy x)
  · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd h (no_ll_prefix_L hx y)
  · simpa only [hx, hy, ↓reduceIte] using h

theorem ownW_inj {w u : String} (h : ownW w = ownW u) : w = u := by
  unfold ownW at h
  cases hw : (sharedWords.contains w || Concurrency.Adaptive.Spec.privateWords.contains w) <;>
  cases hu : (sharedWords.contains u || Concurrency.Adaptive.Spec.privateWords.contains u)
  · simp only [hw, hu, Bool.false_eq_true, ↓reduceIte] at h
    exact append_left_cancel_str h
  · simp only [hw, hu, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd h.symm (no_ll_prefix_W hu w)
  · simp only [hw, hu, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd h (no_ll_prefix_W hw u)
  · simpa only [hw, hu, ↓reduceIte] using h

@[simp] theorem ownL_self : ownL "self" = "self" := by decide
@[simp] theorem ownL_tself : ownL "tself" = "ll_tself" := by decide
@[simp] theorem ownW_current : ownW "current" = "current" := by decide
@[simp] theorem ownW_owner : ownW "owner" = "owner" := by decide

/-! ## Instruction-level renaming correspondence -/

/-- Rename an instruction's locals by `f` and words by `g`, keeping
control-flow targets intact. -/
def rnInstr (f g : String → String) : Instr → Instr
  | .assign x e => .assign (f x) (rnE f e)
  | .load x r => .load (f x) (rnR f g r)
  | .store r e => .store (rnR f g r) (rnE f e)
  | .fetchAdd x r e => .fetchAdd (f x) (rnR f g r) (rnE f e)
  | .cas x r a b => .cas (f x) (rnR f g r) (rnE f a) (rnE f b)
  | .xchg x r e => .xchg (f x) (rnR f g r) (rnE f e)
  | .choose x b => .choose (f x) (rnE f b)
  | .br c t => .br (rnC f c) t
  | i => i

/-- PCs inside `block` (46..242) or `wakeone` (274..365). -/
def inTs (p : Nat) : Bool :=
  decide (46 ≤ p ∧ p ≤ 242) || decide (274 ≤ p ∧ p ≤ 365)

/-- The local renaming active at pc `p`. -/
def fAt (p : Nat) (x : String) : String :=
  if inTs p then ownL (selfApart x) else ownL x

/-- PCs where the original `"self"` local is kept equal in both programs:
the acquire body (17..243, including `block`) and the test's off-CPU and
recycle sections (381..382, 387..395). -/
def selfLive (p : Nat) : Bool :=
  decide (17 ≤ p ∧ p ≤ 243) || p == 381 || p == 382 || decide (387 ≤ p ∧ p ≤ 395)

/-- PCs inside `block` or `wakeone` past their initial `load self current[cpu]`. -/
def tselfLive (p : Nat) : Bool :=
  decide (47 ≤ p ∧ p ≤ 242) || decide (275 ≤ p ∧ p ≤ 365)

/-- Whether an expression reads only locals allowed at `p`: never `"tself"`,
and `"self"` only when `selfLive p` (outside `inTs`) or `tselfLive p` (inside `inTs`). -/
def exprOK (p : Nat) : Expr → Bool
  | .var x => x != "tself" && (x != "self" || (if inTs p then tselfLive p else selfLive p))
  | .add a b | .mul a b | .mod a b | .sub a b => exprOK p a && exprOK p b
  | _ => true

def refOK (p : Nat) (r : Ref) : Bool :=
  match r.idx with
  | none => true
  | some i => exprOK p i

def condOK (p : Nat) : Cond → Bool
  | .eq a b | .ne a b | .lt a b => exprOK p a && exprOK p b
  | .and a b | .or a b => condOK p a && condOK p b
  | .tt => true

/-- Per-instruction static check of the bisimulation:
1. Plain instruction (`switch`/`ctxinit` absent),
2. `progApart[p]` is `rnInstr (fAt p) ownW ins`,
3. All read operands obey `exprOK p`, and `"tself"` is never assigned,
4. For every successor `q`:
   - `selfLive q` holds only if `p = 46` or (`inTs p = false` and either `def? = some "self"` or `selfLive p`) or (`inTs p = true` and `def? ≠ some "self"` and `selfLive p`),
   - `tselfLive q` holds only if `inTs p = true` and either `def? = some "self"` or (`tselfLive p` and `def? ≠ some "self"`). -/
def instrReadsOK (p : Nat) : Instr → Bool
  | .assign x e => x != "tself" && exprOK p e
  | .load x r => x != "tself" && refOK p r
  | .store r e => refOK p r && exprOK p e
  | .fetchAdd x r e => x != "tself" && refOK p r && exprOK p e
  | .cas x r a b => x != "tself" && refOK p r && exprOK p a && exprOK p b
  | .xchg x r e => x != "tself" && refOK p r && exprOK p e
  | .choose x b => x != "tself" && exprOK p b
  | .br c _ => condOK p c
  | .jmp _ | .label _ | .prim _ | .fence => true
  | .switch _ _ | .ctxinit _ _ => false

def succLiveOK (p : Nat) (d : Option String) (q : Nat) : Bool :=
  (!selfLive q ||
    p == 46 ||
    (!inTs p && (d == some "self" || selfLive p)) ||
    (inTs p && d != some "self" && selfLive p)) &&
  (!tselfLive q ||
    (inTs p && (d == some "self" || tselfLive p)))

def stepCheckOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (progApart[p]? == some (rnInstr (fAt p) ownW ins)) &&
  instrReadsOK p ins &&
  (ins.nextPcs p).all (succLiveOK p ins.def?)

set_option maxRecDepth 100000 in
/-- **Every one of the 412 instructions passes the bisimulation check.** -/
theorem progApart_table :
    (List.range 412).all (fun p =>
      match Concurrency.LendLock2.prog[p]? with
      | some ins => stepCheckOK p ins
      | none => false) = true := by decide +kernel

theorem progApart_at {p : Nat} {ins : Instr} (hp : p < 412)
    (hi : Concurrency.LendLock2.prog[p]? = some ins) : stepCheckOK p ins = true := by
  have h := List.all_eq_true.1 progApart_table p (List.mem_range.2 hp)
  simpa [hi] using h

/-! ## The lockstep bisimulation -/

/-- **Exact lockstep state equivalence** between `lendlock2.prog` (`s`) and
`progApart` (`sA`). -/
structure Equiv {n : Nat} (s sA : Sys n) : Prop where
  mem : ∀ w i, sA.g (ownW w) i = s.g w i
  id : ∀ k : Fin n, (sA.cpu k).id = (s.cpu k).id
  pc : ∀ k : Fin n, (sA.cpu k).pc = (s.cpu k).pc
  loc : ∀ k : Fin n, ∀ x, x ≠ "self" → x ≠ "tself" → (sA.cpu k).l (ownL x) = (s.cpu k).l x
  self : ∀ k : Fin n, selfLive (s.cpu k).pc = true → (sA.cpu k).l "self" = (s.cpu k).l "self"
  tself : ∀ k : Fin n, tselfLive (s.cpu k).pc = true → (sA.cpu k).l "ll_tself" = (s.cpu k).l "self"

theorem equiv_init (n : Nat) : Equiv (init n) (init n) where
  mem _ _ := rfl
  id _ := rfl
  pc _ := rfl
  loc _ _ _ _ := rfl
  self _ _ := rfl
  tself _ _ := rfl

private theorem eval_rnE {c cA : Cpu} {p : Nat} (hid : cA.id = c.id)
    (hloc : ∀ x, x ≠ "self" → x ≠ "tself" → cA.l (ownL x) = c.l x)
    (hself : selfLive p = true → cA.l "self" = c.l "self")
    (htself : tselfLive p = true → cA.l "ll_tself" = c.l "self") :
    ∀ {e : Expr}, exprOK p e = true → (rnE (fAt p) e).eval cA = e.eval c
  | .lit _, _ => rfl
  | .sym _ _, _ => rfl
  | .cpu, _ => hid
  | .var x, hx => by
    simp only [exprOK, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at hx
    obtain ⟨hnt, hself'⟩ := hx
    simp only [rnE, Expr.eval, fAt]
    by_cases hs : x = "self"
    · subst hs
      rcases hself' with hne | hlive
      · exact absurd rfl hne
      · cases ht : inTs p <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at hlive ⊢
        · rw [ownL_self]; exact hself hlive
        · simp only [selfApart, ↓reduceIte, ownL_tself]; exact htself hlive
    · cases inTs p <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hloc x hs hnt
      · simp only [selfApart, hs, ↓reduceIte]; exact hloc x hs hnt
  | .add a b, hx => by
    simp only [exprOK, Bool.and_eq_true] at hx
    simp only [rnE, Expr.eval, eval_rnE hid hloc hself htself hx.1, eval_rnE hid hloc hself htself hx.2]
  | .mul a b, hx => by
    simp only [exprOK, Bool.and_eq_true] at hx
    simp only [rnE, Expr.eval, eval_rnE hid hloc hself htself hx.1, eval_rnE hid hloc hself htself hx.2]
  | .mod a b, hx => by
    simp only [exprOK, Bool.and_eq_true] at hx
    simp only [rnE, Expr.eval, eval_rnE hid hloc hself htself hx.1, eval_rnE hid hloc hself htself hx.2]
  | .sub a b, hx => by
    simp only [exprOK, Bool.and_eq_true] at hx
    simp only [rnE, Expr.eval, eval_rnE hid hloc hself htself hx.1, eval_rnE hid hloc hself htself hx.2]

private theorem eval_rnR {c cA : Cpu} {p : Nat} (hid : cA.id = c.id)
    (hloc : ∀ x, x ≠ "self" → x ≠ "tself" → cA.l (ownL x) = c.l x)
    (hself : selfLive p = true → cA.l "self" = c.l "self")
    (htself : tselfLive p = true → cA.l "ll_tself" = c.l "self")
    {r : Ref} (hr : refOK p r = true) :
    (rnR (fAt p) ownW r).eval cA = r.eval c ∧ (rnR (fAt p) ownW r).name = ownW r.name := by
  refine ⟨?_, rfl⟩
  cases r with
  | mk nm idx =>
    cases idx with
    | none => rfl
    | some i => exact eval_rnE hid hloc hself htself hr

private theorem eval_rnC {c cA : Cpu} {p : Nat} (hid : cA.id = c.id)
    (hloc : ∀ x, x ≠ "self" → x ≠ "tself" → cA.l (ownL x) = c.l x)
    (hself : selfLive p = true → cA.l "self" = c.l "self")
    (htself : tselfLive p = true → cA.l "ll_tself" = c.l "self") :
    ∀ {k : Cond}, condOK p k = true → (rnC (fAt p) k).eval cA = k.eval c
  | .tt, _ => rfl
  | .eq a b, hk => by
    simp only [condOK, Bool.and_eq_true] at hk
    simp only [rnC, Cond.eval, eval_rnE hid hloc hself htself hk.1, eval_rnE hid hloc hself htself hk.2]
  | .ne a b, hk => by
    simp only [condOK, Bool.and_eq_true] at hk
    simp only [rnC, Cond.eval, eval_rnE hid hloc hself htself hk.1, eval_rnE hid hloc hself htself hk.2]
  | .lt a b, hk => by
    simp only [condOK, Bool.and_eq_true] at hk
    simp only [rnC, Cond.eval, eval_rnE hid hloc hself htself hk.1, eval_rnE hid hloc hself htself hk.2]
  | .and a b, hk => by
    simp only [condOK, Bool.and_eq_true] at hk
    simp only [rnC, Cond.eval, eval_rnC hid hloc hself htself hk.1, eval_rnC hid hloc hself htself hk.2]
  | .or a b, hk => by
    simp only [condOK, Bool.and_eq_true] at hk
    simp only [rnC, Cond.eval, eval_rnC hid hloc hself htself hk.1, eval_rnC hid hloc hself htself hk.2]

private theorem mem_set_equiv {g gA : Store} (h : ∀ w i, gA (ownW w) i = g w i)
    (nm : String) (idx val : Nat) :
    ∀ w i, (gA.set (ownW nm) idx val) (ownW w) i = (g.set nm idx val) w i := by
  intro w i
  simp only [Store.set_def]
  have heq : (ownW w = ownW nm) ↔ (w = nm) := ⟨ownW_inj, congrArg ownW⟩
  by_cases h1 : w = nm ∧ i = idx
  · simp only [h1.1, h1.2, and_self, ↓reduceIte]
  · have h2 : ¬ (ownW w = ownW nm ∧ i = idx) := fun ⟨a, b⟩ => h1 ⟨heq.1 a, b⟩
    simp only [h1, h2, ↓reduceIte]
    exact h w i

private theorem fAt_ne_ownL {p : Nat} {x y : String} (hx1 : x ≠ "self") (hx2 : x ≠ "tself") :
    fAt p y = ownL x ↔ y = x := by
  unfold fAt
  cases inTs p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨ownL_inj, congrArg ownL⟩
  · simp only [↓reduceIte]
    constructor
    · intro h
      have h1 := ownL_inj h
      unfold selfApart at h1
      split at h1
      · exact absurd h1.symm hx2
      · exact h1
    · intro h; subst h; simp [selfApart, hx1]

private theorem fAt_eq_self {p : Nat} {y : String} :
    fAt p y = "self" ↔ inTs p = false ∧ y = "self" := by
  unfold fAt
  cases h : inTs p
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    rw [← ownL_self]
    exact ⟨ownL_inj, congrArg ownL⟩
  · simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
    intro h1
    rw [← ownL_self] at h1
    have h2 := ownL_inj h1
    unfold selfApart at h2
    split at h2
    · exact absurd h2 (by decide)
    · rename_i hne; exact hne h2

private theorem fAt_eq_tself {p : Nat} {y : String} (hy : y ≠ "tself") :
    fAt p y = "ll_tself" ↔ inTs p = true ∧ y = "self" := by
  unfold fAt
  cases h : inTs p
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
    intro h1
    rw [← ownL_tself] at h1
    exact hy (ownL_inj h1)
  · simp only [↓reduceIte, true_and]
    rw [← ownL_tself]
    constructor
    · intro h1
      have h2 := ownL_inj h1
      unfold selfApart at h2
      split at h2
      · assumption
      · exact absurd h2 hy
    · intro h1; subst h1; simp [selfApart]

private theorem rnInstr_plain {f g : String → String} {ins : Instr} (h : ins.plain = true) :
    (rnInstr f g ins).plain = true := by
  cases ins <;> first | rfl | exact h

private theorem exec_loc_step {c cA : Cpu} {p q : Nat} {d : Option String} {val : Nat}
    (hloc : ∀ x, x ≠ "self" → x ≠ "tself" → cA.l (ownL x) = c.l x)
    (hself : selfLive p = true → cA.l "self" = c.l "self")
    (htself : tselfLive p = true → cA.l "ll_tself" = c.l "self")
    (hnt : ∀ y, d = some y → y ≠ "tself")
    (hsucc : succLiveOK p d q = true)
    (h46 : p = 46 → d = some "self" ∧ val = c.l "self") :
    let l' := match d with | some y => upd c.l y val | none => c.l
    let lA' := match d with | some y => upd cA.l (fAt p y) val | none => cA.l
    (∀ x, x ≠ "self" → x ≠ "tself" → lA' (ownL x) = l' x) ∧
    (selfLive q = true → lA' "self" = l' "self") ∧
    (tselfLive q = true → lA' "ll_tself" = l' "self") := by
  dsimp only
  simp only [succLiveOK, Bool.and_eq_true] at hsucc
  obtain ⟨hsL, htL⟩ := hsucc
  refine ⟨fun x hx1 hx2 => ?_, fun hsq => ?_, fun htq => ?_⟩
  · cases d with
    | none => exact hloc x hx1 hx2
    | some y =>
      dsimp only
      by_cases e : x = y
      · subst e
        have hf : fAt p x = ownL x := (fAt_ne_ownL hx1 hx2).2 rfl
        rw [hf, upd_same, upd_same]
      · have hne : ownL x ≠ fAt p y := fun h => e ((fAt_ne_ownL hx1 hx2).1 h.symm).symm
        rw [upd_ne _ _ _ _ hne, upd_ne _ _ _ _ e]
        exact hloc x hx1 hx2
  · simp only [hsq, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hsL
    rcases hsL with (hp46 | ⟨hni, hd | hsl⟩) | ⟨⟨hi, hnd⟩, hsl⟩
    · obtain ⟨hd, hval⟩ := h46 hp46
      subst hd
      dsimp only
      have hne : "self" ≠ fAt p "self" := fun h => by
        have := fAt_eq_self.1 h.symm
        rw [hp46] at this; exact absurd this.1 (by decide)
      rw [upd_same, upd_ne _ _ _ _ hne, hval]
      exact hself (by rw [hp46]; decide)
    · subst hd
      dsimp only
      have hf : fAt p "self" = "self" := fAt_eq_self.2 ⟨hni, rfl⟩
      rw [hf, upd_same, upd_same]
    · cases d with
      | none => exact hself hsl
      | some y =>
        dsimp only
        by_cases e : y = "self"
        · subst e
          have hf : fAt p "self" = "self" := fAt_eq_self.2 ⟨hni, rfl⟩
          rw [hf, upd_same, upd_same]
        · have hne : "self" ≠ fAt p y := fun h => e (fAt_eq_self.1 h.symm).2
          rw [upd_ne _ _ _ _ hne, upd_ne _ _ _ _ (Ne.symm e)]
          exact hself hsl
    · cases d with
      | none => exact hself hsl
      | some y =>
        dsimp only
        have e : y ≠ "self" := fun e' => hnd (by rw [e'])
        have hne : "self" ≠ fAt p y := fun h => by
          have := (fAt_eq_self.1 h.symm).1; rw [hi] at this; cases this
        rw [upd_ne _ _ _ _ hne, upd_ne _ _ _ _ (Ne.symm e)]
        exact hself hsl
  · simp only [htq, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at htL
    obtain ⟨hi, hd | htsl⟩ := htL
    · subst hd
      dsimp only
      have hf : fAt p "self" = "ll_tself" := (fAt_eq_tself (by decide)).2 ⟨hi, rfl⟩
      rw [hf, upd_same, upd_same]
    · cases d with
      | none => exact htself htsl
      | some y =>
        dsimp only
        have hy := hnt y rfl
        by_cases e : y = "self"
        · subst e
          have hf : fAt p "self" = "ll_tself" := (fAt_eq_tself (by decide)).2 ⟨hi, rfl⟩
          rw [hf, upd_same, upd_same]
        · have hne : "ll_tself" ≠ fAt p y := fun h => e ((fAt_eq_tself hy).1 h.symm).2
          rw [upd_ne _ _ _ _ hne, upd_ne _ _ _ _ (Ne.symm e)]
          exact htself htsl

/-- **One-step lockstep bisimulation.** Any step `(k, v)` from an `Inv` state
of `lendlock2.prog` matches the identical step `(k, v)` of `progApart`. -/
theorem equiv_step {n : Nat} {s sA : Sys n} (hI : Inv s) (hE : Equiv s sA)
    (k : Fin n) (v : Nat) : Equiv (step Concurrency.LendLock2.prog s k v) (step progApart sA k v) := by
  by_cases hp : (s.cpu k).pc < 412
  · cases hi : Concurrency.LendLock2.prog[(s.cpu k).pc]? with
    | none =>
      exfalso
      rw [List.getElem?_eq_none_iff, Concurrency.LendLock2.prog_length] at hi
      omega
    | some ins =>
      have hck := progApart_at hp hi
      simp only [stepCheckOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
      obtain ⟨⟨⟨hpl, hiA⟩, hrOK⟩, hsucc⟩ := hck
      have hiA' : progApart[(sA.cpu k).pc]? = some (rnInstr (fAt (s.cpu k).pc) ownW ins) := by
        rw [hE.pc k]; exact hiA
      rw [step_plain hi hpl, step_plain hiA' (rnInstr_plain hpl)]
      -- Helper to lift the per-CPU result on `k` to all CPUs `j : Fin n`.
      have lift : ∀ {g' gA' : Store} {c' cA' : Cpu},
          (∀ w i, gA' (ownW w) i = g' w i) →
          cA'.id = c'.id → cA'.pc = c'.pc →
          (∀ x, x ≠ "self" → x ≠ "tself" → cA'.l (ownL x) = c'.l x) →
          (selfLive c'.pc = true → cA'.l "self" = c'.l "self") →
          (tselfLive c'.pc = true → cA'.l "ll_tself" = c'.l "self") →
          Equiv { g := g', cpu := upd s.cpu k c', ctx := s.ctx }
                { g := gA', cpu := upd sA.cpu k cA', ctx := sA.ctx } := by
        intro g' gA' c' cA' hm hid' hpc' hl' hs' ht'
        refine ⟨hm, fun j => ?_, fun j => ?_, fun j x h1 h2 => ?_, fun j hj => ?_, fun j hj => ?_⟩
        · by_cases ej : j = k
          · subst ej; simpa using hid'
          · simp [upd_ne _ _ _ _ ej, hE.id j]
        · by_cases ej : j = k
          · subst ej; simpa using hpc'
          · simp [upd_ne _ _ _ _ ej, hE.pc j]
        · by_cases ej : j = k
          · subst ej; simpa using hl' x h1 h2
          · simp [upd_ne _ _ _ _ ej, hE.loc j x h1 h2]
        · by_cases ej : j = k
          · subst ej; simp only [upd_same] at hj ⊢; exact hs' hj
          · simp only [upd_ne _ _ _ _ ej] at hj ⊢; exact hE.self j hj
        · by_cases ej : j = k
          · subst ej; simp only [upd_same] at hj ⊢; exact ht' hj
          · simp only [upd_ne _ _ _ _ ej] at hj ⊢; exact hE.tself j hj
      have hid := hE.id k
      have hpc := hE.pc k
      have hloc := hE.loc k
      have hself := hE.self k
      have htself := hE.tself k
      have h46_ins : (s.cpu k).pc = 46 → ins = .load "self" (Ref.at "current" .cpu) := by
        intro h46
        have hprog46 : Concurrency.LendLock2.prog[46]? = some (.load "self" (Ref.at "current" .cpu)) := by
          rw [Concurrency.LendLock2.prog_eq]; rfl
        rw [h46, hprog46] at hi
        exact Option.some.inj hi.symm
      cases ins with
      | assign x e =>
        simp only [instrReadsOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hrOK
        have hev := eval_rnE hid hloc hself htself hrOK.2
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun y hy => by cases hy; exact hrOK.1) hsq
          (fun h46 => by have := h46_ins h46; cases this) (val := e.eval (s.cpu k))
        simp only [rnInstr, execInstr, hev]
        exact lift hE.mem hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | load x r =>
        simp only [instrReadsOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hrOK
        obtain ⟨hev, hnm⟩ := eval_rnR hid hloc hself htself hrOK.2
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hval : sA.g (rnR (fAt (s.cpu k).pc) ownW r).name
            ((rnR (fAt (s.cpu k).pc) ownW r).eval (sA.cpu k)) = s.g r.name (r.eval (s.cpu k)) := by
          rw [hev, hnm, hE.mem]
        have hL := exec_loc_step hloc hself htself (fun y hy => by cases hy; exact hrOK.1) hsq
          (fun h46 => by
            have h := h46_ins h46
            cases h
            refine ⟨rfl, ?_⟩
            have hcur := (hI.cpu k).cur (by omega)
            have hsid := (hI.cpu k).selfId (by omega)
            simpa [Ref.eval, Ref.at, Expr.eval, hcur] using hsid.symm)
          (val := s.g r.name (r.eval (s.cpu k)))
        simp only [rnInstr, execInstr, hval]
        exact lift hE.mem hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | store r e =>
        simp only [instrReadsOK, Bool.and_eq_true] at hrOK
        obtain ⟨hrv, hnm⟩ := eval_rnR hid hloc hself htself hrOK.1
        have hev := eval_rnE hid hloc hself htself hrOK.2
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun _ hy => by cases hy) hsq
          (fun h46 => by have := h46_ins h46; cases this) (val := 0)
        simp only [rnInstr, execInstr, hrv, hnm, hev]
        exact lift (mem_set_equiv hE.mem r.name _ _) hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | fetchAdd x r e =>
        simp only [instrReadsOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hrOK
        obtain ⟨hrv, hnm⟩ := eval_rnR hid hloc hself htself hrOK.1.2
        have hev := eval_rnE hid hloc hself htself hrOK.2
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun y hy => by cases hy; exact hrOK.1.1) hsq
          (fun h46 => by have := h46_ins h46; cases this) (val := s.g r.name (r.eval (s.cpu k)))
        simp only [rnInstr, execInstr, hrv, hnm, hev, hE.mem]
        exact lift (mem_set_equiv hE.mem r.name _ _) hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | cas x r a b =>
        simp only [instrReadsOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hrOK
        obtain ⟨hrv, hnm⟩ := eval_rnR hid hloc hself htself hrOK.1.1.2
        have hea := eval_rnE hid hloc hself htself hrOK.1.2
        have heb := eval_rnE hid hloc hself htself hrOK.2
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun y hy => by cases hy; exact hrOK.1.1.1) hsq
          (fun h46 => by have := h46_ins h46; cases this) (val := s.g r.name (r.eval (s.cpu k)))
        simp only [rnInstr, execInstr, hrv, hnm, hea, heb, hE.mem]
        split
        · exact lift (mem_set_equiv hE.mem r.name _ _) hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
        · exact lift hE.mem hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | xchg x r e =>
        simp only [instrReadsOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hrOK
        obtain ⟨hrv, hnm⟩ := eval_rnR hid hloc hself htself hrOK.1.2
        have hev := eval_rnE hid hloc hself htself hrOK.2
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun y hy => by cases hy; exact hrOK.1.1) hsq
          (fun h46 => by have := h46_ins h46; cases this) (val := s.g r.name (r.eval (s.cpu k)))
        simp only [rnInstr, execInstr, hrv, hnm, hev, hE.mem]
        exact lift (mem_set_equiv hE.mem r.name _ _) hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | choose x b =>
        simp only [instrReadsOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hrOK
        have hev := eval_rnE hid hloc hself htself hrOK.2
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun y hy => by cases hy; exact hrOK.1) hsq
          (fun h46 => by have := h46_ins h46; cases this)
          (val := if v < b.eval (s.cpu k) then v else 0)
        simp only [rnInstr, execInstr, hev]
        exact lift hE.mem hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | br c t =>
        have hec := eval_rnC hid hloc hself htself hrOK
        simp only [rnInstr, execInstr, hec]
        by_cases hc : c.eval (s.cpu k) = true
        · simp only [hc, ↓reduceIte]
          have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
          simp only [Instr.def?] at hsq
          have hL := exec_loc_step hloc hself htself (fun _ hy => by cases hy) hsq
            (fun h46 => by have := h46_ins h46; cases this) (val := 0)
          exact lift hE.mem hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          have hsq := hsucc t (by simp [Instr.nextPcs])
          simp only [Instr.def?] at hsq
          have hL := exec_loc_step hloc hself htself (fun _ hy => by cases hy) hsq
            (fun h46 => by have := h46_ins h46; cases this) (val := 0)
          exact lift hE.mem hid rfl hL.1 hL.2.1 hL.2.2
      | jmp t =>
        have hsq := hsucc t (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun _ hy => by cases hy) hsq
          (fun h46 => by have := h46_ins h46; cases this) (val := 0)
        simp only [rnInstr, execInstr]
        exact lift hE.mem hid rfl hL.1 hL.2.1 hL.2.2
      | label _ =>
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun _ hy => by cases hy) hsq
          (fun h46 => by have := h46_ins h46; cases this) (val := 0)
        simp only [rnInstr, execInstr]
        exact lift hE.mem hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | prim _ =>
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun _ hy => by cases hy) hsq
          (fun h46 => by have := h46_ins h46; cases this) (val := 0)
        simp only [rnInstr, execInstr]
        exact lift hE.mem hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | fence =>
        have hsq := hsucc ((s.cpu k).pc + 1) (by simp [Instr.nextPcs])
        simp only [Instr.def?] at hsq
        have hL := exec_loc_step hloc hself htself (fun _ hy => by cases hy) hsq
          (fun h46 => by have := h46_ins h46; cases this) (val := 0)
        simp only [rnInstr, execInstr]
        exact lift hE.mem hid (by rw [hpc]) hL.1 hL.2.1 hL.2.2
      | switch _ _ => simp [instrReadsOK] at hrOK
      | ctxinit _ _ => simp [instrReadsOK] at hrOK
  · have h1 : Concurrency.LendLock2.prog[(s.cpu k).pc]? = none := by
      rw [List.getElem?_eq_none_iff, Concurrency.LendLock2.prog_length]; omega
    have h2 : progApart[(sA.cpu k).pc]? = none := by
      rw [List.getElem?_eq_none_iff, progApart_length, hE.pc k]; omega
    rw [step_none h1, step_none h2]
    exact hE

/-! ## Trace, reachability, and liveness transfer -/

/-- **Trace bisimulation**: from any reachable `s` equivalent to `sA`, every
trace `σ` keeps `Equiv`. -/
theorem equiv_runTrace {n : Nat} {s sA : Sys n} (hI : Inv s) (hE : Equiv s sA) (σ : Trace n) :
    Equiv (runTrace Concurrency.LendLock2.prog s σ) (runTrace progApart sA σ) := by
  induction σ generalizing s sA with
  | nil => exact hE
  | cons x σ ih =>
    simp only [runTrace_cons]
    exact ih (inv_step hI x.1 x.2) (equiv_step hI hE x.1 x.2)

/-- From `init n`, every trace reaches equivalent states in `prog` and `progApart`. -/
theorem equiv_init_runTrace {n : Nat} (σ : Trace n) :
    Equiv (runTrace Concurrency.LendLock2.prog (init n) σ) (runTrace progApart (init n) σ) :=
  equiv_runTrace inv_init (equiv_init n) σ

/-- Forward reachability transfer: every state `lendlock2.prog` reaches has an
equivalent state reachable in `progApart`. -/
theorem equiv_reach_fwd {n : Nat} {s : Sys n}
    (hr : Reach Concurrency.LendLock2.prog (init n) s) :
    ∃ sA, Reach progApart (init n) sA ∧ Equiv s sA := by
  induction hr with
  | refl => exact ⟨init n, .refl, equiv_init n⟩
  | next k v hr ih =>
    obtain ⟨sA, hrA, hE⟩ := ih
    exact ⟨step progApart sA k v, hrA.next k v, equiv_step (inv_reach hr) hE k v⟩

/-- Backward reachability transfer from any `Inv` starting state `s0`. -/
theorem equiv_reach_bwd_from {n : Nat} {s0 sA0 sA : Sys n}
    (hI0 : Inv s0) (hE0 : Equiv s0 sA0) (hrA : Reach progApart sA0 sA) :
    ∃ s, Reach Concurrency.LendLock2.prog s0 s ∧ Inv s ∧ Equiv s sA := by
  induction hrA with
  | refl => exact ⟨s0, .refl, hI0, hE0⟩
  | next k v _ ih =>
    obtain ⟨s, hr, hIs, hE⟩ := ih
    exact ⟨step Concurrency.LendLock2.prog s k v, hr.next k v,
      inv_step hIs k v, equiv_step hIs hE k v⟩

/-- Backward reachability transfer: every state `progApart` reaches is
equivalent to a state reachable in `lendlock2.prog`. -/
theorem equiv_reach_bwd {n : Nat} {sA : Sys n} (hrA : Reach progApart (init n) sA) :
    ∃ s, Reach Concurrency.LendLock2.prog (init n) s ∧ Equiv s sA := by
  obtain ⟨s, hr, _, hE⟩ := equiv_reach_bwd_from inv_init (equiv_init n) hrA
  exact ⟨s, hr, hE⟩

/-- **Awaited transfer**: any `Awaited` derivation on `progApart` corresponds
verbatim (same trace `σ`, same awaited step count `c`) to one on `lendlock2.prog`. -/
theorem equiv_awaited {n : Nat} {P PA : Sys n → Prop} {Aw AwA : Sys n → Fin n → Prop}
    (hP : ∀ {s sA}, Equiv s sA → (PA sA ↔ P s))
    (hAw : ∀ {s sA k}, Equiv s sA → (AwA sA k ↔ Aw s k))
    {s sA : Sys n} (hI : Inv s) (hE : Equiv s sA) {σ : Trace n} {c : Nat}
    (ha : Awaited progApart PA AwA sA σ c) :
    Awaited Concurrency.LendLock2.prog P Aw s σ c := by
  induction ha generalizing s with
  | nil _ => exact .nil s
  | @hit sA k v σ c hp haw _ ih =>
    exact .hit ((hP hE).1 hp) ((hAw hE).1 haw)
      (ih (inv_step hI k v) (equiv_step hI hE k v))
  | @miss sA k v σ c hp hnaw _ ih =>
    exact .miss ((hP hE).1 hp) (fun h => hnaw ((hAw hE).2 h))
      (ih (inv_step hI k v) (equiv_step hI hE k v))

/-- **Liveness transfer**: any `Live` liveness bound proved of `lendlock2.prog`
from `Sound` states transfers verbatim, with the exact same `bound S D`, to
`progApart` (which embeds `Apart.acquire` and `Apart.release` directly). -/
theorem equiv_live {n : Nat}
    {Sound : Sys n → Prop} {Want : Sys n → Nat → Prop}
    {Aw : Nat → Nat → Nat → Sys n → Fin n → Prop} {bound : Nat → Nat → Nat}
    (hInv : ∀ {s0}, Sound s0 → Inv s0)
    (hLive : Concurrency.Adaptive.Spec.Live Concurrency.LendLock2.prog Sound Want Aw bound)
    {SoundA : Sys n → Prop} {WantA : Sys n → Nat → Prop}
    {AwA : Nat → Nat → Nat → Sys n → Fin n → Prop}
    (hS0 : ∀ {sA0}, SoundA sA0 → ∃ s0, Sound s0 ∧ Equiv s0 sA0)
    (hW : ∀ {s sA l}, Equiv s sA → (WantA sA l ↔ Want s l))
    (hAw : ∀ {S D l s sA k}, Equiv s sA → (AwA S D l sA k ↔ Aw S D l s k)) :
    Concurrency.Adaptive.Spec.Live progApart SoundA WantA AwA bound := by
  intro S D sA0 sA hSA0 hS hD l σ c hrA haA
  obtain ⟨s0, hSound0, hE0⟩ := hS0 hSA0
  obtain ⟨s, hr, hIs, hE⟩ := equiv_reach_bwd_from (hInv hSound0) hE0 hrA
  exact hLive hSound0 hS hD l hr
    (equiv_awaited (P := fun s => Want s l) (PA := fun sA => WantA sA l)
      (Aw := Aw S D l) (AwA := AwA S D l)
      (fun h => hW (l := l) h) (fun h => hAw (S := S) (D := D) (l := l) h) hIs hE haA)

/-! ## Safety corollaries on `progApart` -/

/-- Mutual exclusion on `progApart`, transferred from `lendlock2_step.lean`. -/
theorem mutual_exclusion_apart {n : Nat} {sA : Sys n} (h : Reach progApart (init n) sA)
    (c c' : Fin n) (y : Nat)
    (h1 : (y = (sA.cpu c).l "ll_top" ∧ y ≠ 0 ∧ ((sA.cpu c).pc ≤ 256 ∨ 378 ≤ (sA.cpu c).pc)) ∨
      ((((sA.cpu c).pc = 19 ∨ (sA.cpu c).pc = 41) ∧ (sA.cpu c).l "old" = 0) ∨
        (sA.cpu c).pc = 20 ∨ (42 ≤ (sA.cpu c).pc ∧ (sA.cpu c).pc ≤ 44) ∨
        (sA.cpu c).pc = 244 ∨ (sA.cpu c).pc = 245) ∧ y = (sA.cpu c).l "l")
    (h2 : (y = (sA.cpu c').l "ll_top" ∧ y ≠ 0 ∧ ((sA.cpu c').pc ≤ 256 ∨ 378 ≤ (sA.cpu c').pc)) ∨
      ((((sA.cpu c').pc = 19 ∨ (sA.cpu c').pc = 41) ∧ (sA.cpu c').l "old" = 0) ∨
        (sA.cpu c').pc = 20 ∨ (42 ≤ (sA.cpu c').pc ∧ (sA.cpu c').pc ≤ 44) ∨
        (sA.cpu c').pc = 244 ∨ (sA.cpu c').pc = 245) ∧ y = (sA.cpu c').l "l") :
    c = c' := by
  obtain ⟨s, hr, hE⟩ := equiv_reach_bwd h
  have htop : ∀ j, (sA.cpu j).l "ll_top" = (s.cpu j).l "top" := fun j =>
    hE.loc j "top" (by decide) (by decide)
  have hl : ∀ j, (sA.cpu j).l "l" = (s.cpu j).l "l" := fun j =>
    hE.loc j "l" (by decide) (by decide)
  have hold : ∀ j, (sA.cpu j).l "old" = (s.cpu j).l "old" := fun j =>
    hE.loc j "old" (by decide) (by decide)
  refine mutual_exclusion hr c c' y ?_ ?_
  · rw [htop c, hl c, hold c, hE.pc c] at h1; exact h1
  · rw [htop c', hl c', hold c', hE.pc c'] at h2; exact h2

/-- info: 'Concurrency.LendLock2.Apart.progApart_bodies' depends on axioms: [propext] -/
#guard_msgs in #print axioms progApart_bodies

/-- info: 'Concurrency.LendLock2.Apart.equiv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equiv_step

/-- info: 'Concurrency.LendLock2.Apart.equiv_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equiv_live

/-- info: 'Concurrency.LendLock2.Apart.mutual_exclusion_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_apart

end Concurrency.LendLock2.Apart
